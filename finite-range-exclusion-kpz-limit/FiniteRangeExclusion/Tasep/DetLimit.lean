/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.KernelLimit
public import FiniteRangeExclusion.Tasep.HeatBound
public import FiniteRangeExclusion.Fredholm.Step
public import FiniteRangeExclusion.Fredholm.Product

/-!
# The limit of the TASEP determinant

The finite determinant for the joint distribution of several particles converges to the Fredholm
determinant of the limit kernel.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

namespace FiniteRangeExclusion.Tasep

open Donsker Airy Fredholm

/-- The conjugated kernel of TASEP between the site `z` of level `m` and `z'` of level `m'`. -/
noncomputable def Kent {n : ℕ} (y : Fin (n + 1) → ℤ) (t : ℝ) (m : ℕ) (z : ℤ) (m' : ℕ) (z' : ℤ) :
    ℝ :=
  (∑' w : ℤ, Afun t m (y (Fin.last n) + z - w)
      * walkSum (yNat y) (Bfun t m' (y (Fin.last n) + z')) (m' + 1) 0 w)
    - (if m < m' ∧ z' < z then
        (((z - z').toNat - 1).choose (m' - m - 1) : ℝ) * (1 / 2) ^ (z - z').toNat
      else 0)

theorem Kt_eq_Kent {n : ℕ} (y : Fin (n + 1) → ℤ) (t : ℝ) (a : ℕ → ℕ) (p q : Pts a (n + 1)) :
    Kt y t a p q = Kent y t p.1 (p.2 : ℕ) q.1 (q.2 : ℕ) := by
  unfold Kt Kent
  have e : (((p.2 : ℕ) : ℤ) - ((q.2 : ℕ) : ℤ)).toNat = (p.2 : ℕ) - (q.2 : ℕ) := by omega
  rw [e]
  push_cast
  congr 1
  refine if_congr (and_congr_right fun _ => ?_) rfl rfl
  omega

/-- The limit of the walk side paired with the Poisson side. -/
noncomputable def limitMain {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (T : ℝ) (h : ℝ → ℝ) (Xp u Xq u' : ℝ) : ℝ :=
  ∫ a : ℝ, S T Xp (u + a)
    * ∫ ω, limitVal h (fun σ z => S T (-Xq - σ) (u' + z)) a (twoSided (√2) W ω) ∂(P.prod P)

/-- The limit kernel on `Fin k × ℝ`. -/
noncomputable def limitKernel {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (T : ℝ) (h : ℝ → ℝ) {k : ℕ} (X : Fin k → ℝ) (x y : Fin k × ℝ) : ℝ :=
  limitMain P W T h (X x.1) x.2 (X y.1) y.2
    - (if x.1 < y.1 then
        Real.exp (-(x.2 - y.2) ^ 2 / (4 * (X x.1 - X y.1)))
          / Real.sqrt (4 * Real.pi * (X x.1 - X y.1))
      else 0)

section Level

variable {n k : ℕ} (m : Fin k → Fin (n + 1)) (a : Fin k → ℕ)

/-- The thresholds, level by level. -/
def levelFun (j : ℕ) : ℕ := ∑ p, if (m p : ℕ) = j then a p else 0

theorem levelFun_apply (hm : Function.Injective m) (p : Fin k) : levelFun m a (m p) = a p := by
  unfold levelFun
  rw [Finset.sum_eq_single p]
  · rw [if_pos rfl]
  · intro q _ hq
    rw [if_neg fun h => hq (hm (Fin.ext h))]
  · exact fun h => absurd (Finset.mem_univ p) h

/-- The constrained points, indexed by the chosen levels. -/
def levelMap (hm : Function.Injective m) (x : Σ p : Fin k, Fin (a p)) :
    Pts (levelFun m a) (n + 1) :=
  ⟨m x.1, ⟨x.2, by rw [levelFun_apply m a hm]; exact x.2.isLt⟩⟩

theorem levelMap_bijective (hm : Function.Injective m) :
    Function.Bijective (levelMap m a hm) := by
  constructor
  · rintro ⟨p, z⟩ ⟨q, z'⟩ h
    unfold levelMap at h
    rw [Sigma.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have : p = q := hm h1
    subst this
    have h3 := eq_of_heq h2
    rw [Fin.mk.injEq] at h3
    rw [Fin.ext h3]
  · rintro ⟨j, z⟩
    have hz : 0 < levelFun m a j := lt_of_le_of_lt (Nat.zero_le _) z.isLt
    unfold levelFun at hz
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz.ne'
    have hpj : (m p : ℕ) = (j : ℕ) := by
      by_contra h
      exact hp (if_neg h)
    have hj : m p = j := Fin.ext hpj
    subst hj
    refine ⟨⟨p, ⟨z, ?_⟩⟩, rfl⟩
    have := z.isLt
    rwa [levelFun_apply m a hm] at this

theorem det_Kt_levels (hm : Function.Injective m) (y : Fin (n + 1) → ℤ) (t : ℝ) :
    (1 - Matrix.of (Kt y t (levelFun m a))).det
      = (1 - Matrix.of fun x x' : Σ p : Fin k, Fin (a p) =>
          Kent y t (m x.1) (x.2 : ℕ) (m x'.1) (x'.2 : ℕ)).det := by
  set e := Equiv.ofBijective _ (levelMap_bijective m a hm) with he
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  rw [Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply, Matrix.submatrix_one_equiv]
  congr 1
  ext x x'
  rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply, Kt_eq_Kent]
  rfl

end Level

/-- A finite determinant as a Fredholm determinant on a union of cells of `Fin k × ℝ`. -/
theorem fredholmDet_cells {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (K : Fin k → ℤ → Fin k → ℤ → ℝ) :
    fredholmDet ((Measure.count : Measure (Fin k)).prod volume)
        (Fredholm.cut {x : Fin k × ℝ | 0 ≤ ⌊(b x.1 - x.2) / δ⌋ ∧ ⌊(b x.1 - x.2) / δ⌋ < a x.1}
          fun x y => δ⁻¹ * K x.1 ⌊(b x.1 - x.2) / δ⌋ y.1 ⌊(b y.1 - y.2) / δ⌋)
      = (1 - Matrix.of fun x x' : Σ p : Fin k, Fin (a p) =>
          K x.1 (x.2 : ℕ) x'.1 (x'.2 : ℕ)).det := by
  classical
  set μ := (Measure.count : Measure (Fin k)).prod (volume : Measure ℝ) with hμ
  set Z : Fin k × ℝ → ℤ := fun x => ⌊(b x.1 - x.2) / δ⌋ with hZ
  set s : Set (Fin k × ℝ) := {x | 0 ≤ Z x ∧ Z x < a x.1} with hs
  have hZm : Measurable Z := by
    refine measurable_from_prod_countable_right fun p => ?_
    exact Int.measurable_floor.comp ((measurable_const.sub measurable_id).div_const _)
  have hsm : MeasurableSet s := by
    have ha : Measurable fun x : Fin k × ℝ => (a x.1 : ℤ) :=
      (measurable_of_countable fun p : Fin k => (a p : ℤ)).comp measurable_fst
    exact (measurableSet_le measurable_const hZm).inter (measurableSet_lt hZm ha)
  set K' : Fin k × ℝ → Fin k × ℝ → ℝ := fun x y => δ⁻¹ * K x.1 (Z x) y.1 (Z y) with hK'
  have hK'm : Measurable (Function.uncurry K') := by
    have h1 : Measurable fun q : (Fin k × ℤ) × (Fin k × ℤ) => δ⁻¹ * K q.1.1 q.1.2 q.2.1 q.2.2 :=
      measurable_of_countable _
    exact h1.comp (((measurable_fst.comp measurable_fst).prodMk
      (hZm.comp measurable_fst)).prodMk ((measurable_fst.comp measurable_snd).prodMk
      (hZm.comp measurable_snd)))
  change fredholmDet μ (Fredholm.cut s K') = _
  rw [← fredholmDet_restrict μ hsm K']
  rcases isEmpty_or_nonempty (Σ p : Fin k, Fin (a p)) with he | ⟨⟨i0⟩⟩
  · have hse : s = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have h1 : (Z x).toNat < a x.1 := by
        have := hx.1
        have := hx.2
        omega
      exact he.false ⟨x.1, ⟨_, h1⟩⟩
    rw [hse, Measure.restrict_empty]
    have : ∀ n, fredholmTerm (0 : Measure (Fin k × ℝ)) K' n = if n = 0 then 1 else 0 := by
      intro n
      unfold fredholmTerm
      cases n with
      | zero =>
        rw [Measure.pi_of_empty (fun _ : Fin 0 => (0 : Measure (Fin k × ℝ)))]
        simp
      | succ n =>
        have : Measure.pi (fun _ : Fin (n + 1) => (0 : Measure (Fin k × ℝ))) = 0 := by
          rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
          simp
        rw [this, integral_zero_measure, mul_zero, if_neg (Nat.succ_ne_zero n)]
    unfold fredholmDet
    rw [tsum_congr this, tsum_ite_eq, Matrix.det_isEmpty]
  set g : s → Σ p : Fin k, Fin (a p) := fun x =>
    ⟨x.1.1, ⟨(Z x.1).toNat, by
      have := x.2.1
      have := x.2.2
      omega⟩⟩ with hg
  set ν : Measure s := Measure.comap Subtype.val μ with hν
  have hmap : ν.map Subtype.val = μ.restrict s := map_comap_subtype_coe hsm μ
  have : SigmaFinite ν := (MeasurableEmbedding.subtype_coe hsm).sigmaFinite_comap μ
  have : SigmaFinite (ν.map Subtype.val) := by rw [hmap]; infer_instance
  rw [← hmap, fredholmDet_map ν Subtype.val measurable_subtype_coe K' hK'm]
  letI : MeasurableSpace (Σ p : Fin k, Fin (a p)) := ⊤
  have : MeasurableSingletonClass (Σ p : Fin k, Fin (a p)) := ⟨fun _ => trivial⟩
  have hfib : ∀ i : Σ p : Fin k, Fin (a p),
      Subtype.val '' (g ⁻¹' {i}) = {i.1} ×ˢ Ioc (b i.1 - δ * ((i.2 : ℕ) + 1)) (b i.1 - δ * (i.2 : ℕ))
    := by
    intro i
    ext ⟨p, u⟩
    have hfl : Z (p, u) = ((i.2 : ℕ) : ℤ)
        ↔ u ∈ Ioc (b p - δ * ((i.2 : ℕ) + 1)) (b p - δ * (i.2 : ℕ)) := by
      simp only [hZ]
      rw [Int.floor_eq_iff, mem_Ioc, le_div_iff₀ hδ, div_lt_iff₀ hδ]
      push_cast
      constructor
      · rintro ⟨h1, h2⟩
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        constructor <;> linarith
    constructor
    · rintro ⟨x, hx, hxe⟩
      have h1 : g x = i := hx
      have h2 : x.1.1 = i.1 := congrArg Sigma.fst h1
      have h3 : (Z x.1).toNat = (i.2 : ℕ) := by
        have := congrArg (fun j : Σ p : Fin k, Fin (a p) => (j.2 : ℕ)) h1
        exact this
      rw [hxe] at h2 h3
      have h4 : Z (p, u) = ((i.2 : ℕ) : ℤ) := by
        have := x.2.1
        rw [hxe] at this
        omega
      refine ⟨h2, ?_⟩
      have h5 := hfl.1 h4
      rw [show p = i.1 from h2] at h5
      exact h5
    · rintro ⟨h1, h2⟩
      have hp : p = i.1 := h1
      subst hp
      have h4 := hfl.2 h2
      have hx : (i.1, u) ∈ s := by
        refine ⟨by rw [h4]; exact Int.natCast_nonneg _, ?_⟩
        rw [h4]
        exact_mod_cast i.2.isLt
      refine ⟨⟨(i.1, u), hx⟩, ?_, rfl⟩
      change g ⟨(i.1, u), hx⟩ = i
      rcases i with ⟨p, z⟩
      simp only [hg]
      congr 1
      apply Fin.ext
      simp only [h4, Int.toNat_natCast]
  have hgm : Measurable g := by
    refine measurable_to_countable' fun i => ?_
    have h1 : g ⁻¹' {i} = Subtype.val ⁻¹' (Subtype.val '' (g ⁻¹' {i})) :=
      (preimage_image_eq _ Subtype.val_injective).symm
    rw [h1, hfib]
    exact measurable_subtype_coe ((measurableSet_singleton _).prod measurableSet_Ioc)
  have hstep : ν.map g = ENNReal.ofReal δ • Measure.count := by
    refine Measure.ext_of_singleton fun i => ?_
    rw [Measure.map_apply hgm (measurableSet_singleton _), Measure.smul_apply,
      Measure.count_singleton, smul_eq_mul, mul_one, hν,
      (MeasurableEmbedding.subtype_coe hsm).comap_apply, hfib, hμ, Measure.prod_prod,
      Measure.count_singleton, one_mul, Real.volume_Ioc]
    congr 1
    ring
  have hfin := fredholmDet_step ν g hgm hδ hstep
    (fun x x' => K x.1 (x.2 : ℕ) x'.1 (x'.2 : ℕ))
  rw [← hfin]
  congr 1
  funext x x'
  have e : ∀ x : s, (((g x).2 : ℕ) : ℤ) = Z x.1 := fun x => Int.toNat_of_nonneg x.2.1
  simp only [hK', e]
  rfl

end FiniteRangeExclusion.Tasep
