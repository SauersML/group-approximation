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
    exact congrArg (Sigma.mk p) (Fin.ext h3)
  · rintro ⟨j, z⟩
    have hz : 0 < levelFun m a j := lt_of_le_of_lt (Nat.zero_le _) z.isLt
    unfold levelFun at hz
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz.ne'
    have hpj : (m p : ℕ) = (j : ℕ) := by
      by_contra h
      exact hp (if_neg h)
    have hj : m p = j := Fin.ext hpj
    subst hj
    exact ⟨⟨p, ⟨z, lt_of_lt_of_eq z.isLt (levelFun_apply m a hm p)⟩⟩, rfl⟩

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
    exact Int.measurable_floor.comp (by fun_prop : Measurable fun y : ℝ => (b p - y) / δ)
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
  have : SigmaFinite (ν.map Subtype.val) := by rw [hmap]; infer_instance
  have : SigmaFinite ν :=
    SigmaFinite.of_map ν measurable_subtype_coe.aemeasurable this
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

theorem measurable_cut {α : Type*} [MeasurableSpace α] {s : Set α} {K : α → α → ℝ}
    (hs : MeasurableSet s) (hK : Measurable (Function.uncurry K)) :
    Measurable (Function.uncurry (Fredholm.cut s K)) := by
  classical
  exact Measurable.ite ((measurable_fst hs).inter (measurable_snd hs)) hK measurable_const

set_option maxHeartbeats 2000000 in
/-- **The limit of the determinant for finitely many particles.** -/
theorem tendsto_det_Kent {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {k : ℕ}
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C) {δ t : α → ℝ} {c : α → ℤ} {n : α → ℕ}
    {y : (i : α) → Fin (n i + 1) → ℤ} {m : (i : α) → Fin k → Fin (n i + 1)}
    (hm : ∀ i, StrictMono (m i)) {a : α → Fin k → ℕ} {X s : Fin k → ℝ}
    (hXa : ∀ p q, p < q → X q < X p)
    (hδ : ∀ i, 0 < δ i) (h0 : Tendsto δ l (𝓝 0))
    (htime : Tendsto (fun i => δ i ^ 3 * t i) l (𝓝 (2 * T)))
    (hX : ∀ p, Tendsto (fun i => δ i ^ 2 * (t i / 4 - (m i p : ℕ))) l (𝓝 (X p)))
    (hbs : ∀ p, Tendsto (fun i => δ i * (t i / 2 - 2 * (m i p : ℕ)
      - (y i (Fin.last (n i)) - c i)) - δ i * a i p) l (𝓝 (s p)))
    (hbt : ∀ p, Tendsto (fun i => δ i * (t i / 2 - 2 * (m i p : ℕ)
      - (y i (Fin.last (n i)) - c i))) l atTop)
    {h : ℝ → ℝ} (hh : Continuous h)
    (hy : ∀ b : ℝ, ∀ e > 0, ∀ᶠ i in l, ∀ j : ℕ, δ i ^ 2 * j ≤ b →
      |δ i * (yNat (y i) j + 2 * j - c i) - h (δ i ^ 2 * j)| < e)
    (hyb : ∀ᶠ i in l, ∀ j ≤ n i, |δ i * (yNat (y i) j + 2 * j - c i)| ≤ C * (1 + δ i ^ 2 * j))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : StandardBM P W) :
    Tendsto (fun i => (1 - Matrix.of fun x x' : Σ p : Fin k, Fin (a i p) =>
        Kent (y i) (t i) (m i x.1) (x.2 : ℕ) (m i x'.1) (x'.2 : ℕ)).det) l
      (𝓝 (fredholmDet ((Measure.count : Measure (Fin k)).prod volume)
        (Fredholm.cut {x : Fin k × ℝ | s x.1 < x.2} (limitKernel P W T h X)))) := by
  classical
  set μ := (Measure.count : Measure (Fin k)).prod (volume : Measure ℝ) with hμ
  set b : α → Fin k → ℝ := fun i p => δ i * (t i / 2 - 2 * (m i p : ℕ)
    - (y i (Fin.last (n i)) - c i)) with hb
  set base : α → Fin k → ℤ := fun i p => y i (Fin.last (n i)) + ⌊b i p / δ i⌋ with hbase
  set Z : α → Fin k × ℝ → ℤ := fun i x => ⌊(b i x.1 - x.2) / δ i⌋ with hZ
  set kk : α → Fin k × ℝ → ℤ := fun i x => ⌊b i x.1 / δ i⌋ - Z i x with hkk
  -- the weights of the conjugation
  set θ : Fin k → ℝ := fun p => (p : ℕ) / (8 * (k + 1)) with hθ
  set γ : ℝ := 1 / (16 * (k + 1)) with hγ
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hγ1 : γ ≤ 1 / 16 := by
    rw [hγ]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  have hθ0 : ∀ p, 0 ≤ θ p := fun p => by rw [hθ]; positivity
  have hθ1 : ∀ p, θ p ≤ 1 / 8 := by
    intro p
    have : ((p : ℕ) : ℝ) ≤ k + 1 := by
      have : (p : ℕ) ≤ k + 1 := by have := p.isLt; omega
      exact_mod_cast this
    simp only [hθ]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hθγ : ∀ p q : Fin k, p < q → γ ≤ (θ q - θ p) / 2 := by
    intro p q hpq
    have : ((p : ℕ) : ℝ) + 1 ≤ (q : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hpq
    have e : (θ q - θ p) / 2 = ((q : ℕ) - (p : ℕ) : ℝ) * γ := by
      simp only [hθ, hγ]
      field_simp
      ring
    rw [e]
    exact le_mul_of_one_le_left hγ0.le (by linarith)
  set w : Fin k × ℝ → ℝ := fun x => Real.exp (θ x.1 * x.2) with hw
  have hw0 : ∀ x, w x ≠ 0 := fun x => (Real.exp_pos _).ne'
  have hwm : Measurable w := by
    refine Real.measurable_exp.comp (Measurable.mul ?_ measurable_snd)
    exact (measurable_of_countable θ).comp measurable_fst
  -- the kernels
  set K : α → Fin k → ℤ → Fin k → ℤ → ℝ := fun i p z q z' =>
    Kent (y i) (t i) (m i p) z (m i q) z' with hK
  set S : α → Set (Fin k × ℝ) := fun i => {x | 0 ≤ Z i x ∧ Z i x < a i x.1} with hS
  set K' : α → Fin k × ℝ → Fin k × ℝ → ℝ := fun i x x' =>
    (δ i)⁻¹ * K i x.1 (Z i x) x'.1 (Z i x') with hK'
  set J : α → Fin k × ℝ → Fin k × ℝ → ℝ := fun i x x' => w x * K' i x x' / w x' with hJ
  set U : Set (Fin k × ℝ) := {x | x.2 ≠ s x.1} with hU
  set V : Set (Fin k × ℝ) := {x | s x.1 < x.2} with hV
  set L : Fin k × ℝ → Fin k × ℝ → ℝ := limitKernel P W T h X with hL
  have hsm : Measurable fun x : Fin k × ℝ => s x.1 := (measurable_of_countable s).comp measurable_fst
  have hUm : MeasurableSet U := (measurableSet_eq_fun measurable_snd hsm).compl
  have hVm : MeasurableSet V := measurableSet_lt hsm measurable_snd
  have hZm : ∀ i, Measurable (Z i) := fun i => by
    refine measurable_from_prod_countable_right fun p => ?_
    exact Int.measurable_floor.comp (by fun_prop : Measurable fun y : ℝ => (b i p - y) / δ i)
  have hSm : ∀ i, MeasurableSet (S i) := fun i => by
    have ha : Measurable fun x : Fin k × ℝ => (a i x.1 : ℤ) :=
      (measurable_of_countable fun p : Fin k => (a i p : ℤ)).comp measurable_fst
    exact (measurableSet_le measurable_const (hZm i)).inter (measurableSet_lt (hZm i) ha)
  have hK'm : ∀ i, Measurable (Function.uncurry (K' i)) := by
    intro i
    have h1 : Measurable fun q : (Fin k × ℤ) × (Fin k × ℤ) =>
        (δ i)⁻¹ * K i q.1.1 q.1.2 q.2.1 q.2.2 := measurable_of_countable _
    have h2 : Measurable fun x : (Fin k × ℝ) × (Fin k × ℝ) =>
        ((x.1.1, Z i x.1), (x.2.1, Z i x.2)) :=
      ((measurable_fst.comp measurable_fst).prodMk ((hZm i).comp measurable_fst)).prodMk
        ((measurable_fst.comp measurable_snd).prodMk ((hZm i).comp measurable_snd))
    have e : Function.uncurry (K' i)
        = (fun q : (Fin k × ℤ) × (Fin k × ℤ) => (δ i)⁻¹ * K i q.1.1 q.1.2 q.2.1 q.2.2)
          ∘ fun x : (Fin k × ℝ) × (Fin k × ℝ) =>
            ((x.1.1, Z i x.1), (x.2.1, Z i x.2)) := rfl
    rw [e]
    exact h1.comp h2
  have hJm : ∀ i, Measurable (Function.uncurry (J i)) := fun i =>
    ((hwm.comp measurable_fst).mul (hK'm i)).div (hwm.comp measurable_snd)
  -- both sides after conjugation
  have hUae : μ.restrict U = μ := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]
    have e : {x : Fin k × ℝ | x ∉ U} = ⋃ p : Fin k, ({p} : Set (Fin k)) ×ˢ {s p} := by
      ext ⟨p, u⟩
      simp only [hU, mem_ofPred_eq, not_not, mem_iUnion, mem_prod, mem_singleton_iff]
      exact ⟨fun h => ⟨p, rfl, h⟩, fun ⟨q, h1, h2⟩ => by rw [h1]; exact h2⟩
    rw [e]
    refine measure_iUnion_null fun p => ?_
    rw [hμ, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hdet : ∀ i, (1 - Matrix.of fun x x' : Σ p : Fin k, Fin (a i p) =>
        Kent (y i) (t i) (m i x.1) (x.2 : ℕ) (m i x'.1) (x'.2 : ℕ)).det
      = fredholmDet μ (Fredholm.cut U (Fredholm.cut (S i) (J i))) := by
    intro i
    have h1 := fredholmDet_cells (a i) (b i) (hδ i) (K i)
    rw [← fredholmDet_restrict μ hUm, hUae]
    have e : Fredholm.cut (S i) (J i)
        = fun x x' => w x * Fredholm.cut (S i) (K' i) x x' / w x' := by
      funext x x'
      unfold Fredholm.cut
      split_ifs
      · rfl
      · rw [mul_zero, zero_div]
    rw [e, fredholmDet_conj μ _ w hw0]
    exact h1.symm
  have hlimdet : fredholmDet μ (Fredholm.cut V L)
      = fredholmDet μ (Fredholm.cut V fun x x' => w x * L x x' / w x') := by
    have e : (Fredholm.cut V fun x x' => w x * L x x' / w x')
        = fun x x' => w x * Fredholm.cut V L x x' / w x' := by
      funext x x'
      unfold Fredholm.cut
      split_ifs
      · rfl
      · rw [mul_zero, zero_div]
    rw [e, fredholmDet_conj μ _ w hw0]
  rw [hlimdet]
  simp only [hdet]
  -- the walk data
  have hyn : ∀ p, ∀ᶠ i in l, ∀ j ≤ (m i p : ℕ),
      |δ i * (yNat (y i) j + 2 * j - c i)| ≤ C * (1 + δ i ^ 2 * j) := by
    intro p
    filter_upwards [hyb] with i hi j hj
    exact hi j (hj.trans (Nat.lt_succ_iff.1 (m i p).isLt))
  have hfr : ∀ (f : α → ℝ), Tendsto (fun i => f i - δ i * ⌊f i / δ i⌋) l (𝓝 0) := by
    intro f
    refine squeeze_zero (fun i => ?_) (fun i => ?_) h0
    · have e : f i - δ i * ⌊f i / δ i⌋ = δ i * Int.fract (f i / δ i) := by
        rw [Int.fract, mul_sub, mul_div_cancel₀ _ (hδ i).ne']
      rw [e]
      exact mul_nonneg (hδ i).le (Int.fract_nonneg _)
    · have e : f i - δ i * ⌊f i / δ i⌋ = δ i * Int.fract (f i / δ i) := by
        rw [Int.fract, mul_sub, mul_div_cancel₀ _ (hδ i).ne']
      rw [e]
      exact mul_le_of_le_one_right (hδ i).le (Int.fract_lt_one _).le
  have hfl : ∀ (i : α) (z : ℝ), 0 ≤ z - δ i * ⌊z / δ i⌋ ∧ z - δ i * ⌊z / δ i⌋ ≤ δ i := by
    intro i z
    have e : z - δ i * ⌊z / δ i⌋ = δ i * Int.fract (z / δ i) := by
      rw [Int.fract, mul_sub, mul_div_cancel₀ _ (hδ i).ne']
    rw [e]
    exact ⟨mul_nonneg (hδ i).le (Int.fract_nonneg _),
      mul_le_of_le_one_right (hδ i).le (Int.fract_lt_one _).le⟩
  have hUb : ∀ p (e : α → ℤ) (u : ℝ), Tendsto (fun i => δ i * e i) l (𝓝 u) →
      Tendsto (fun i => δ i * (t i / 2 - (((base i p - e i : ℤ) : ℝ) - c i) - 2 * (m i p : ℕ)))
        l (𝓝 u) := by
    intro p e u he
    have h1 := (hfr fun i => b i p).add he
    rw [zero_add] at h1
    refine h1.congr fun i => ?_
    simp only [hbase, hb]
    push_cast
    ring
  have hbase0 : ∀ p, Tendsto (fun i => δ i * (t i / 2 - ((base i p : ℝ) - c i)
      - 2 * (m i p : ℕ))) l (𝓝 0) := by
    intro p
    have := hUb p (fun _ => 0) 0 (by simpa using tendsto_const_nhds)
    simpa using this
  have hmain : ∀ p q, _ := fun p q =>
    tendsto_kernel_main (l := l) (δ := δ) (t := t) (m := fun i => (m i p : ℕ))
      (m' := fun i => (m i q : ℕ)) (v := fun i => base i p) (v' := fun i => base i q) (c := c)
      (y := fun i => yNat (y i)) (h := h) (Xp := X p) (U := 0) (Xq := X q) (U' := 0)
      hT hC hδ h0 htime (hX p) (hbase0 p) (hX q) (hbase0 q) hh hy (hyn q)
  -- the constants
  set Lb : ℝ := (∑ p, |s p|) + 2 with hLb
  have hLb0 : 0 ≤ Lb := by
    have : 0 ≤ ∑ p, |s p| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hsL : ∀ p, |s p| + 2 ≤ Lb := fun p => by
    have := Finset.single_le_sum (f := fun p => |s p|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ p)
    linarith
  choose Km hKm0 hKmb using fun p q => (hmain p q).1 Lb hLb0
  set Hc : Fin k → Fin k → ℝ := fun p q =>
    5 / Real.sqrt ((X p - X q) / 2) * Real.exp (6 * (X p - X q) + 1) with hHc
  have hHc0 : ∀ p q, 0 ≤ Hc p q := fun p q => by
    simp only [hHc]
    positivity
  set B : ℝ := (∑ p, ∑ q, Km p q) * Real.exp 2 * Real.exp (2 * Lb)
    + (∑ p, ∑ q, Hc p q) * Real.exp (2 * Lb) with hB
  have hsum2 : ∀ (F : Fin k → Fin k → ℝ), (∀ p q, 0 ≤ F p q) → ∀ p q, F p q ≤ ∑ p, ∑ q, F p q := by
    intro F hF p q
    refine (Finset.single_le_sum (f := F p) (fun q _ => hF p q) (Finset.mem_univ q)).trans ?_
    exact Finset.single_le_sum (f := fun p => ∑ q, F p q)
      (fun p _ => Finset.sum_nonneg fun q _ => hF p q) (Finset.mem_univ p)
  have hB0 : 0 ≤ B := by
    have h1 : 0 ≤ ∑ p, ∑ q, Km p q :=
      Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => hKm0 p q
    have h2 : 0 ≤ ∑ p, ∑ q, Hc p q :=
      Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => hHc0 p q
    positivity
  set g : Fin k × ℝ → ℝ := fun x => if s x.1 - 1 < x.2 then Real.exp (-(γ * x.2)) else 0 with hg
  set f : Fin k × ℝ → ℝ := fun x => B * g x with hf
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    simp only [hg]
    split_ifs
    · exact Real.exp_nonneg _
    · exact le_rfl
  have hfg : Integrable (fun x => f x * g x) μ := by
    set F : Fin k → ℝ → ℝ := fun q =>
      (Ioi (s q - 1)).indicator fun u => B * Real.exp (-(2 * γ) * u) with hF
    have hFi : ∀ q, Integrable (F q) := fun q =>
      IntegrableOn.integrable_indicator (show IntegrableOn
          (fun u => B * Real.exp (-(2 * γ) * u)) (Ioi (s q - 1)) from
        (exp_neg_integrableOn_Ioi (s q - 1) (by linarith : 0 < 2 * γ)).const_mul B)
        measurableSet_Ioi
    have h1 : Integrable (fun x : Fin k × ℝ => ∑ q, (if x.1 = q then (1 : ℝ) else 0) * F q x.2) μ :=
      integrable_finsetSum _ fun q _ =>
        Integrable.mul_prod (f := fun p : Fin k => if p = q then (1 : ℝ) else 0) (g := F q)
          Integrable.of_finite (hFi q)
    refine h1.congr (ae_of_all _ fun x => ?_)
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hF, hf, hg,
      indicator_apply, mem_Ioi]
    split_ifs
    · rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · rw [mul_zero]
  -- domination
  have hcell : ∀ᶠ i in l, ∀ x ∈ S i, s x.1 - 1 < x.2 ∧ |δ i * kk i x - x.2| ≤ δ i := by
    have h1 : ∀ᶠ i in l, ∀ p, s p - 1 ≤ b i p - δ i * a i p :=
      eventually_all.2 fun p => (hbs p).eventually_const_le (by linarith)
    filter_upwards [h1] with i hi x hx
    have hd := hδ i
    constructor
    · have h2 : Z i x + 1 ≤ a i x.1 := hx.2
      have h3 : (b i x.1 - x.2) / δ i < a i x.1 := by
        refine (Int.lt_floor_add_one _).trans_le ?_
        exact_mod_cast h2
      rw [div_lt_iff₀ hd] at h3
      have := hi x.1
      linarith
    · have h2 := hfl i (b i x.1)
      have h3 := hfl i (b i x.1 - x.2)
      have e : δ i * kk i x - x.2 = δ i * ⌊b i x.1 / δ i⌋ - δ i * Z i x - x.2 := by
        simp only [hkk]
        push_cast
        ring
      rw [e, abs_le]
      simp only [hZ]
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  have hsplit : ∀ i x x', K i x.1 (Z i x) x'.1 (Z i x')
      = (∑' v : ℤ, Afun (t i) (m i x.1) (base i x.1 - kk i x - v)
          * walkSum (yNat (y i)) (Bfun (t i) (m i x'.1) (base i x'.1 - kk i x'))
              ((m i x'.1 : ℕ) + 1) 0 v)
        - (if x.1 < x'.1 ∧ Z i x' < Z i x then
            (((Z i x - Z i x').toNat - 1).choose ((m i x'.1 : ℕ) - (m i x.1 : ℕ) - 1) : ℝ)
              * (1 / 2) ^ (Z i x - Z i x').toNat
          else 0) := by
    intro i x x'
    have e : ∀ x : Fin k × ℝ, base i x.1 - kk i x = y i (Fin.last (n i)) + Z i x := by
      intro x
      simp only [hbase, hkk]
      ring
    rw [e x, e x']
    simp only [hK, Kent]
    congr 1
    exact if_congr (and_congr_left fun _ => (hm i).lt_iff_lt) rfl rfl
  have hmp : ∀ p q : Fin k, p < q → Tendsto (fun i => δ i ^ 2
      * ((((m i q : ℕ) - (m i p : ℕ) - 1 : ℕ) : ℝ) + 1)) l (𝓝 (X p - X q))
      ∧ ∀ i, ((((m i q : ℕ) - (m i p : ℕ) - 1 : ℕ) : ℝ) + 1) = (m i q : ℕ) - (m i p : ℕ) := by
    intro p q hpq
    have e : ∀ i, ((((m i q : ℕ) - (m i p : ℕ) - 1 : ℕ) : ℝ) + 1)
        = (m i q : ℕ) - (m i p : ℕ) := by
      intro i
      have h1 : (m i p : ℕ) < (m i q : ℕ) := hm i hpq
      rw [Nat.cast_sub (by omega), Nat.cast_sub h1.le]
      ring
    refine ⟨?_, e⟩
    refine ((hX p).sub (hX q)).congr fun i => ?_
    rw [e i]
    ring
  have hbb : ∀ i p q, b i p - b i q = 2 * δ i * ((m i q : ℕ) - (m i p : ℕ)) := by
    intro i p q
    simp only [hb]
    ring
  have hdom : ∀ᶠ i in l, Dominated μ (Fredholm.cut U (Fredholm.cut (S i) (J i))) f g := by
    have h1 : ∀ᶠ i in l, ∀ p q, ∀ k₁ k₂ : ℤ, -Lb ≤ δ i * k₁ → -Lb ≤ δ i * k₂ →
        |(δ i)⁻¹ * ∑' v : ℤ, Afun (t i) (m i p) (base i p - k₁ - v)
            * walkSum (yNat (y i)) (Bfun (t i) (m i q) (base i q - k₂)) ((m i q : ℕ) + 1) 0 v|
          ≤ Km p q * Real.exp (-(δ i * k₁)) * Real.exp (-(δ i * k₂) / 2) :=
      eventually_all.2 fun p => eventually_all.2 fun q => hKmb p q
    have h2 : ∀ᶠ i in l, ∀ p q : Fin k, p < q →
        (X p - X q) / 2 ≤ δ i ^ 2 * ((((m i q : ℕ) - (m i p : ℕ) - 1 : ℕ) : ℝ) + 1) ∧
        δ i ^ 2 * ((((m i q : ℕ) - (m i p : ℕ) - 1 : ℕ) : ℝ) + 1) ≤ 2 * (X p - X q) := by
      refine eventually_all.2 fun p => eventually_all.2 fun q => ?_
      by_cases hpq : p < q
      swap
      · exact .of_forall fun i h => absurd h hpq
      have hpos : 0 < X p - X q := sub_pos.2 (hXa p q hpq)
      filter_upwards [(hmp p q hpq).1.eventually_const_le (show (X p - X q) / 2 < X p - X q by
          linarith),
        (hmp p q hpq).1.eventually_le_const (show X p - X q < 2 * (X p - X q) by linarith)]
        with i a1 a2 _
      exact ⟨a1, a2⟩
    filter_upwards [h1, h2, hcell, h0.eventually_le_const one_pos] with i a1 a2 a3 hd1
    have hd := hδ i
    refine ⟨measurable_cut hUm (measurable_cut (hSm i) (hJm i)), fun x => ?_, hg0, hfg,
      fun x x' => ?_⟩
    · exact mul_nonneg hB0 (hg0 x)
    have hfg0 : 0 ≤ f x * g x' := mul_nonneg (mul_nonneg hB0 (hg0 x)) (hg0 x')
    unfold Fredholm.cut
    split_ifs with hu hs
    swap
    · rwa [abs_zero]
    swap
    · rwa [abs_zero]
    obtain ⟨c1, c2⟩ := a3 x hs.1
    obtain ⟨c3, c4⟩ := a3 x' hs.2
    set p := x.1 with hp
    set q := x'.1 with hq
    set u := x.2 with hux
    set u' := x'.2 with hux'
    have c5 := abs_le.1 c2
    have c6 := abs_le.1 c4
    have hu1 : -Lb + 1 ≤ u := by
      have := neg_abs_le (s p)
      have := hsL p
      linarith
    have hu2 : -Lb + 1 ≤ u' := by
      have := neg_abs_le (s q)
      have := hsL q
      linarith
    have hM := a1 p q (kk i x) (kk i x') (by linarith) (by linarith)
    have hg1 : g x = Real.exp (-(γ * u)) := if_pos c1
    have hg2 : g x' = Real.exp (-(γ * u')) := if_pos c3
    set M := (δ i)⁻¹ * ∑' v : ℤ, Afun (t i) (m i p) (base i p - kk i x - v)
      * walkSum (yNat (y i)) (Bfun (t i) (m i q) (base i q - kk i x')) ((m i q : ℕ) + 1) 0 v with hMd
    set H := if p < q ∧ Z i x' < Z i x then
      (((Z i x - Z i x').toNat - 1).choose ((m i q : ℕ) - (m i p : ℕ) - 1) : ℝ)
        * (1 / 2) ^ (Z i x - Z i x').toNat else 0 with hHd
    have hJ' : J i x x' = Real.exp (θ p * u) * M / Real.exp (θ q * u')
        - Real.exp (θ p * u) * ((δ i)⁻¹ * H) / Real.exp (θ q * u') := by
      simp only [hJ, hK', hw]
      rw [hsplit i x x']
      rw [← hp, ← hq, ← hux, ← hux', ← hHd, mul_sub, ← hMd]
      ring
    have hkey : ∀ α β' : ℝ, γ ≤ α → α ≤ 1 → γ ≤ β' → β' ≤ 1 →
        Real.exp (-(α * u)) * Real.exp (-(β' * u'))
          ≤ Real.exp (2 * Lb) * (Real.exp (-(γ * u)) * Real.exp (-(γ * u'))) := by
      intro α β' h1 h2 h3 h4
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have e1 : -(α - γ) * u ≤ Lb := by
        have h5 : (α - γ) * -u ≤ (α - γ) * Lb :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h6 : (α - γ) * Lb ≤ 1 * Lb := mul_le_mul_of_nonneg_right (by linarith) hLb0
        linarith
      have e2 : -(β' - γ) * u' ≤ Lb := by
        have h5 : (β' - γ) * -u' ≤ (β' - γ) * Lb :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h6 : (β' - γ) * Lb ≤ 1 * Lb := mul_le_mul_of_nonneg_right (by linarith) hLb0
        linarith
      linarith
    have hp1 : |Real.exp (θ p * u) * M / Real.exp (θ q * u')|
        ≤ (∑ p, ∑ q, Km p q) * Real.exp 2 * Real.exp (2 * Lb)
          * (Real.exp (-(γ * u)) * Real.exp (-(γ * u'))) := by
      rw [abs_div, abs_mul, Real.abs_exp, Real.abs_exp, div_le_iff₀ (Real.exp_pos _)]
      have h5 : |M| ≤ Km p q * Real.exp 2 * (Real.exp (-u) * Real.exp (-u' / 2)) := by
        refine hM.trans ?_
        rw [mul_assoc, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (hKm0 p q)
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      refine (mul_le_mul_of_nonneg_left h5 (Real.exp_nonneg _)).trans ?_
      have h6 := hkey (1 - θ p) (1 / 2 + θ q) (by linarith [hθ1 p])
        (by linarith [hθ0 p]) (by linarith [hθ0 q]) (by linarith [hθ1 q])
      have e : Real.exp (θ p * u) * (Km p q * Real.exp 2 * (Real.exp (-u) * Real.exp (-u' / 2)))
          = Km p q * Real.exp 2 * (Real.exp (-((1 - θ p) * u))
            * Real.exp (-((1 / 2 + θ q) * u'))) * Real.exp (θ q * u') := by
        have : Real.exp (θ p * u) * (Real.exp (-u) * Real.exp (-u' / 2))
            = Real.exp (-((1 - θ p) * u)) * Real.exp (-((1 / 2 + θ q) * u'))
              * Real.exp (θ q * u') := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        linear_combination (Km p q * Real.exp 2) * this
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      refine (mul_le_mul (mul_le_mul_of_nonneg_right (hsum2 Km hKm0 p q) (Real.exp_nonneg _)) h6
        (by positivity) (mul_nonneg (Finset.sum_nonneg fun p _ =>
          Finset.sum_nonneg fun q _ => hKm0 p q) (Real.exp_nonneg _))).trans_eq ?_
      ring
    have hp2 : |Real.exp (θ p * u) * ((δ i)⁻¹ * H) / Real.exp (θ q * u')|
        ≤ (∑ p, ∑ q, Hc p q) * Real.exp (2 * Lb)
          * (Real.exp (-(γ * u)) * Real.exp (-(γ * u'))) := by
      have hnn : 0 ≤ (∑ p, ∑ q, Hc p q) * Real.exp (2 * Lb)
          * (Real.exp (-(γ * u)) * Real.exp (-(γ * u'))) := by
        have : 0 ≤ ∑ p, ∑ q, Hc p q :=
          Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => hHc0 p q
        positivity
      simp only [hHd]
      split_ifs with hc
      swap
      · rw [mul_zero, mul_zero, zero_div, abs_zero]
        exact hnn
      obtain ⟨hpq, hzz⟩ := hc
      set j : ℕ := (m i q : ℕ) - (m i p : ℕ) - 1 with hj
      set d : ℕ := (Z i x - Z i x').toNat with hdd
      have hd1' : 1 ≤ d := by omega
      set β : ℝ := -(θ p + θ q) / 2 with hβ
      have hβ1 : |β| ≤ 1 / 8 := by
        rw [abs_le, hβ]
        have := hθ0 p
        have := hθ0 q
        have := hθ1 p
        have := hθ1 q
        constructor <;> linarith
      have hlam : |β * δ i| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_pos hd]
        exact (mul_le_of_le_one_right (abs_nonneg _) hd1).trans hβ1
      have hch := choose_half_le_exp hlam j d hd1'
      obtain ⟨b1, b2⟩ := a2 p q hpq
      rw [← hj] at b1 b2
      have hpos : 0 < X p - X q := sub_pos.2 (hXa p q hpq)
      have hsq : 5 / Real.sqrt (j + 1) * (δ i)⁻¹ ≤ 5 / Real.sqrt ((X p - X q) / 2) := by
        have e : 5 / Real.sqrt (j + 1) * (δ i)⁻¹ = 5 / Real.sqrt (δ i ^ 2 * (j + 1)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd.le]
          field_simp
        rw [e]
        exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 (by linarith))
          (Real.sqrt_le_sqrt b1)
      have hdR : (d : ℝ) = (Z i x : ℝ) - Z i x' := by
        have : (d : ℤ) = Z i x - Z i x' := Int.toNat_of_nonneg (by omega)
        rw [← Int.cast_natCast d, this, Int.cast_sub]
      have he : |δ i * (2 * (j + 1) - d) - (u - u')| ≤ δ i := by
        have h3 := hfl i (b i p - u)
        have h4 := hfl i (b i q - u')
        have h5 := hbb i p q
        have h6 := (hmp p q hpq).2 i
        rw [← hj] at h6
        have e : δ i * (2 * (j + 1) - d) - (u - u')
            = (b i p - u - δ i * ⌊(b i p - u) / δ i⌋)
              - (b i q - u' - δ i * ⌊(b i q - u') / δ i⌋) := by
          rw [hdR, h6]
          change δ i * (2 * (((m i q : ℕ) : ℝ) - (m i p : ℕ))
              - ((⌊(b i p - u) / δ i⌋ : ℝ) - ⌊(b i q - u') / δ i⌋)) - (u - u') = _
          linear_combination -h5
        rw [e, abs_le]
        constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
      have hex : 3 * (β * δ i) ^ 2 * (j + 1) + β * δ i * (2 * (j + 1) - d)
          ≤ (6 * (X p - X q) + 1) + β * (u - u') := by
        have h3 : 3 * (β * δ i) ^ 2 * (j + 1) ≤ 6 * (X p - X q) := by
          have h4 : β ^ 2 ≤ 1 := by
            have := abs_le.1 hβ1
            nlinarith
          have h5 : 0 ≤ δ i ^ 2 * ((j : ℝ) + 1) := by positivity
          have h6 := mul_le_mul h4 b2 h5 zero_le_one
          have e : 3 * (β * δ i) ^ 2 * (j + 1) = 3 * (β ^ 2 * (δ i ^ 2 * (j + 1))) := by ring
          linarith
        have h7 : β * (δ i * (2 * (j + 1) - d) - (u - u')) ≤ 1 := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact (mul_le_mul hβ1 (he.trans hd1) (abs_nonneg _) (by norm_num)).trans (by norm_num)
        have e : β * δ i * (2 * (j + 1) - d)
            = β * (δ i * (2 * (j + 1) - d) - (u - u')) + β * (u - u') := by ring
        linarith
      have hH : (δ i)⁻¹ * ((((d - 1).choose j : ℕ) : ℝ) * (1 / 2) ^ d)
          ≤ Hc p q * Real.exp (β * (u - u')) := by
        refine (mul_le_mul_of_nonneg_left hch (inv_nonneg.2 hd.le)).trans ?_
        rw [← mul_assoc, mul_comm (δ i)⁻¹]
        refine (mul_le_mul hsq (Real.exp_le_exp.2 hex) (Real.exp_nonneg _)
          (by positivity)).trans_eq ?_
        rw [Real.exp_add, hHc]
        ring
      rw [abs_div, abs_mul, Real.abs_exp, Real.abs_exp, abs_of_nonneg (by positivity),
        div_le_iff₀ (Real.exp_pos _)]
      refine (mul_le_mul_of_nonneg_left hH (Real.exp_nonneg _)).trans ?_
      have hγpq := hθγ p q hpq
      have h6 := hkey ((θ q - θ p) / 2) ((θ q - θ p) / 2) hγpq
        (by linarith [hθ1 q, hθ0 p]) hγpq (by linarith [hθ1 q, hθ0 p])
      have e : Real.exp (θ p * u) * (Hc p q * Real.exp (β * (u - u')))
          = Hc p q * (Real.exp (-((θ q - θ p) / 2 * u)) * Real.exp (-((θ q - θ p) / 2 * u')))
            * Real.exp (θ q * u') := by
        have : Real.exp (θ p * u) * Real.exp (β * (u - u'))
            = Real.exp (-((θ q - θ p) / 2 * u)) * Real.exp (-((θ q - θ p) / 2 * u'))
              * Real.exp (θ q * u') := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hβ]
          congr 1
          ring
        linear_combination (Hc p q) * this
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      refine (mul_le_mul (hsum2 Hc hHc0 p q) h6 (by positivity) (Finset.sum_nonneg fun p _ =>
        Finset.sum_nonneg fun q _ => hHc0 p q)).trans_eq ?_
      ring
    rw [hJ']
    refine (abs_sub _ _).trans ((add_le_add hp1 hp2).trans_eq ?_)
    rw [hf]
    dsimp only
    rw [hg1, hg2, hB]
    ring
  -- pointwise limit
  have hlim : ∀ x x', Tendsto (fun i => Fredholm.cut U (Fredholm.cut (S i) (J i)) x x') l
      (𝓝 (Fredholm.cut V (fun x x' => w x * L x x' / w x') x x')) := by
    intro x x'
    have hin : ∀ x : Fin k × ℝ, x ∈ V → ∀ᶠ i in l, x ∈ S i := by
      intro x hx
      have hx' : s x.1 < x.2 := hx
      filter_upwards [(hbs x.1).eventually_lt_const hx', (hbt x.1).eventually_ge_atTop x.2]
        with i a1 a2
      have hd := hδ i
      refine ⟨Int.floor_nonneg.2 (div_nonneg (by simp only [hb]; linarith) hd.le), ?_⟩
      refine Int.floor_lt.2 ?_
      rw [div_lt_iff₀ hd]
      simp only [hb, Int.cast_natCast]
      linarith
    have hout : ∀ x : Fin k × ℝ, x ∈ U → x ∉ V → ∀ᶠ i in l, x ∉ S i := by
      intro x hx hxV
      have hx' : x.2 < s x.1 := lt_of_le_of_ne (not_lt.1 hxV) hx
      filter_upwards [(hbs x.1).eventually_const_lt hx'] with i a1 hxS
      have hd := hδ i
      have h2 : Z i x + 1 ≤ a i x.1 := hxS.2
      have h3 : (b i x.1 - x.2) / δ i < a i x.1 := by
        refine (Int.lt_floor_add_one _).trans_le ?_
        exact_mod_cast h2
      rw [div_lt_iff₀ hd] at h3
      simp only [hb] at h3
      linarith
    by_cases hU2 : x ∈ U ∧ x' ∈ U
    swap
    · have hV2 : ¬ (x ∈ V ∧ x' ∈ V) := fun hv =>
        hU2 ⟨(ne_of_lt (show s x.1 < x.2 from hv.1)).symm,
          (ne_of_lt (show s x'.1 < x'.2 from hv.2)).symm⟩
      simp only [Fredholm.cut, if_neg hU2, if_neg hV2]
      exact tendsto_const_nhds
    by_cases hV2 : x ∈ V ∧ x' ∈ V
    swap
    · have h1 : ∀ᶠ i in l, ¬ (x ∈ S i ∧ x' ∈ S i) := by
        rcases not_and_or.1 hV2 with h | h
        · exact (hout x hU2.1 h).mono fun i hi hc => hi hc.1
        · exact (hout x' hU2.2 h).mono fun i hi hc => hi hc.2
      have e : Fredholm.cut V (fun x x' => w x * L x x' / w x') x x' = 0 := if_neg hV2
      rw [e]
      refine tendsto_const_nhds.congr' (h1.mono fun i hi => ?_)
      simp only [Fredholm.cut, if_pos hU2, if_neg hi]
    have e : Fredholm.cut V (fun x x' => w x * L x x' / w x') x x' = w x * L x x' / w x' :=
      if_pos hV2
    rw [e]
    have h2 : Tendsto (fun i => J i x x') l (𝓝 (w x * L x x' / w x')) := by
      refine (Tendsto.const_mul (w x) ?_).div_const (w x')
      set p := x.1 with hp
      set q := x'.1 with hq
      set u := x.2 with hux
      set u' := x'.2 with hux'
      have hkt : ∀ x : Fin k × ℝ, Tendsto (fun i => δ i * kk i x) l (𝓝 x.2) := by
        intro x
        have h1 := (hfr fun i => b i x.1 - x.2).sub (hfr fun i => b i x.1)
        have h2 := h1.add_const x.2
        rw [sub_zero, zero_add] at h2
        refine h2.congr fun i => ?_
        simp only [hkk, hZ]
        push_cast
        ring
      have hA := (tendsto_kernel_main (l := l) (δ := δ) (t := t) (m := fun i => (m i p : ℕ))
        (m' := fun i => (m i q : ℕ)) (v := fun i => base i p - kk i x)
        (v' := fun i => base i q - kk i x') (c := c) (y := fun i => yNat (y i)) (h := h)
        (Xp := X p) (U := u) (Xq := X q) (U' := u') hT hC hδ h0 htime (hX p)
        (hUb p (fun i => kk i x) u (hkt x)) (hX q) (hUb q (fun i => kk i x') u' (hkt x'))
        hh hy (hyn q)).2 hW
      have hH : Tendsto (fun i => (δ i)⁻¹ * (if p < q ∧ Z i x' < Z i x then
            (((Z i x - Z i x').toNat - 1).choose ((m i q : ℕ) - (m i p : ℕ) - 1) : ℝ)
              * (1 / 2) ^ (Z i x - Z i x').toNat else 0)) l
          (𝓝 (if p < q then Real.exp (-(u - u') ^ 2 / (4 * (X p - X q)))
            / Real.sqrt (4 * Real.pi * (X p - X q)) else 0)) := by
        by_cases hpq : p < q
        swap
        · rw [if_neg hpq]
          refine tendsto_const_nhds.congr fun i => ?_
          rw [if_neg fun h => hpq h.1, mul_zero]
        rw [if_pos hpq]
        have hpos : 0 < X p - X q := sub_pos.2 (hXa p q hpq)
        have hdt : Tendsto (fun i => δ i * (((Z i x - Z i x' : ℤ) : ℝ)
            - 2 * ((((m i q : ℕ) - (m i p : ℕ) - 1 : ℕ) : ℝ) + 1))) l (𝓝 (u' - u)) := by
          have h1 := ((hfr fun i => b i q - u').sub (hfr fun i => b i p - u)).add_const (u' - u)
          rw [sub_zero, zero_add] at h1
          refine h1.congr fun i => ?_
          rw [(hmp p q hpq).2 i]
          have h5 := hbb i p q
          change b i q - u' - δ i * ⌊(b i q - u') / δ i⌋
              - (b i p - u - δ i * ⌊(b i p - u) / δ i⌋) + (u' - u)
            = δ i * (((⌊(b i p - u) / δ i⌋ - ⌊(b i q - u') / δ i⌋ : ℤ) : ℝ)
                - 2 * (((m i q : ℕ) : ℝ) - (m i p : ℕ)))
          push_cast
          linear_combination -h5
        have hzpos : ∀ᶠ i in l, Z i x' < Z i x := by
          have h1 : Tendsto (fun i => δ i * (δ i * (((Z i x - Z i x' : ℤ) : ℝ)
              - 2 * ((((m i q : ℕ) - (m i p : ℕ) - 1 : ℕ) : ℝ) + 1)))
              + 2 * (δ i ^ 2 * ((((m i q : ℕ) - (m i p : ℕ) - 1 : ℕ) : ℝ) + 1))) l
              (𝓝 (0 * (u' - u) + 2 * (X p - X q))) :=
            (h0.mul hdt).add ((hmp p q hpq).1.const_mul 2)
          rw [zero_mul, zero_add] at h1
          filter_upwards [h1.eventually_const_lt (show (0 : ℝ) < 2 * (X p - X q) by linarith)]
            with i hi
          have e : δ i * (δ i * (((Z i x - Z i x' : ℤ) : ℝ)
              - 2 * ((((m i q : ℕ) - (m i p : ℕ) - 1 : ℕ) : ℝ) + 1)))
              + 2 * (δ i ^ 2 * ((((m i q : ℕ) - (m i p : ℕ) - 1 : ℕ) : ℝ) + 1))
              = δ i ^ 2 * ((Z i x - Z i x' : ℤ) : ℝ) := by ring
          rw [e] at hi
          have h2 : (0 : ℝ) < ((Z i x - Z i x' : ℤ) : ℝ) :=
            pos_of_mul_pos_right hi (sq_nonneg _)
          have h3 : 0 < Z i x - Z i x' := by exact_mod_cast h2
          omega
        have hloc := tendsto_choose_heat (l := l) (δ := δ)
          (j := fun i => (m i q : ℕ) - (m i p : ℕ) - 1)
          (d := fun i => (Z i x - Z i x').toNat) (σ := X p - X q) (u := u' - u) hpos
          (.of_forall hδ) h0 (hmp p q hpq).1 (by
            refine hdt.congr' (hzpos.mono fun i hi => ?_)
            have : (((Z i x - Z i x').toNat : ℕ) : ℤ) = Z i x - Z i x' :=
              Int.toNat_of_nonneg (by omega)
            dsimp only
            rw [← Int.cast_natCast (R := ℝ) (Z i x - Z i x').toNat, this])
        have e : Real.exp (-(u' - u) ^ 2 / (4 * (X p - X q)))
            = Real.exp (-(u - u') ^ 2 / (4 * (X p - X q))) := by
          congr 2
          ring
        rw [e] at hloc
        refine hloc.congr' (hzpos.mono fun i hi => ?_)
        dsimp only
        rw [if_pos ⟨hpq, hi⟩]
      have hAH := hA.sub hH
      refine hAH.congr fun i => ?_
      simp only [hK']
      rw [hsplit i x x', mul_sub]
    refine h2.congr' ?_
    filter_upwards [hin x hV2.1, hin x' hV2.2] with i a1 a2
    simp only [Fredholm.cut, if_pos hU2, if_pos (And.intro a1 a2)]
  -- conclusion
  rcases eq_or_neBot l with hl | hl
  · rw [hl]
    exact tendsto_bot
  have hLm : Measurable (Function.uncurry (Fredholm.cut V fun x x' => w x * L x x' / w x')) :=
    measurable_of_tendsto_metrizable' l
      (f := fun i => Function.uncurry (Fredholm.cut U (Fredholm.cut (S i) (J i))))
      (fun i => measurable_cut hUm (measurable_cut (hSm i) (hJm i)))
      (tendsto_pi_nhds.2 fun q => hlim q.1 q.2)
  have hLd : Dominated μ (Fredholm.cut V fun x x' => w x * L x x' / w x') f g := by
    refine ⟨hLm, fun x => mul_nonneg hB0 (hg0 x), hg0, hfg, fun x x' => ?_⟩
    exact le_of_tendsto (hlim x x').abs (hdom.mono fun i hi => hi.bound x x')
  exact tendsto_fredholmDet hdom hLd hlim

end FiniteRangeExclusion.Tasep
