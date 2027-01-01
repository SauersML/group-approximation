/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Donsker.Weighted
public import FiniteRangeExclusion.Donsker.Maximal
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Donsker's invariance principle for two-sided walks in the weighted norm

For independent, identically distributed, centred steps `ξ y`, `y ∈ ℤ`, with a fourth moment, the
rescaled walk `x ↦ n^(-1/2) H(c n x)` converges in law, in the norm `sup |f x| / (1 + |x|)`, to any
random path whose increments over grids are Gaussian with variance `c v` per unit of `x`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Complex
open scoped BoundedContinuousFunction RealInnerProductSpace

namespace FiniteRangeExclusion.Donsker

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'} {ι : Type*} {l : Filter ι}

/-! ## The two-sided walk and its linear interpolation -/

/-- The walk with steps `ξ`, with value `0` at `0`. -/
def walk (ξ : ℤ → ℝ) (m : ℤ) : ℝ :=
  if 0 ≤ m then ∑ y ∈ Finset.Ico 0 m, ξ y else -∑ y ∈ Finset.Ico m 0, ξ y

@[simp] theorem walk_zero (ξ : ℤ → ℝ) : walk ξ 0 = 0 := by simp [walk]

theorem walk_add_one (ξ : ℤ → ℝ) (m : ℤ) : walk ξ (m + 1) = walk ξ m + ξ m := by
  unfold walk
  rcases lt_trichotomy m (-1) with h | h | h
  · rw [if_neg (by omega), if_neg (by omega), ← Finset.insert_Ico_add_one_left_eq_Ico
      (show m < 0 by omega), Finset.sum_insert (by simp)]
    ring
  · subst h
    have : Finset.Ico (-1 : ℤ) 0 = {-1} := by decide
    simp [this]
  · rw [if_pos (by omega), if_pos (by omega), ← Finset.insert_Ico_right_eq_Ico_add_one
      (show 0 ≤ m by omega), Finset.sum_insert (by simp)]
    ring

theorem walk_sub (ξ : ℤ → ℝ) {a b : ℤ} (h : a ≤ b) :
    walk ξ b - walk ξ a = ∑ y ∈ Finset.Ico a b, ξ y := by
  induction b, h using Int.leInduction with
  | base => simp
  | succ b hab ih =>
    rw [walk_add_one, ← Finset.insert_Ico_right_eq_Ico_add_one hab, Finset.sum_insert (by simp),
      ← ih]
    ring

/-- Linear interpolation of a function on `ℤ`. -/
noncomputable def linear (f : ℤ → ℝ) (z : ℝ) : ℝ :=
  f ⌊z⌋ + (z - ⌊z⌋) * (f (⌊z⌋ + 1) - f ⌊z⌋)

theorem continuous_linear (f : ℤ → ℝ) : Continuous (linear f) := by
  refine LocallyFinite.continuous (f := fun n : ℤ => Icc (n : ℝ) (n + 1)) ?_ ?_
    (fun _ => isClosed_Icc) (fun n => ?_)
  · intro x
    refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
      (finite_Icc (⌊x⌋ - 3) (⌊x⌋ + 3)).subset ?_⟩
    rintro n ⟨z, ⟨h1, h2⟩, h3, h4⟩
    have h5 := Int.floor_le x
    have h6 := Int.lt_floor_add_one x
    constructor
    · have : ((⌊x⌋ - 3 : ℤ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : (n : ℝ) ≤ ((⌊x⌋ + 3 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  · refine eq_univ_of_forall fun z => mem_iUnion.2 ⟨⌊z⌋, Int.floor_le z, ?_⟩
    exact (Int.lt_floor_add_one z).le
  · have hc : Continuous fun z : ℝ => f n + (z - n) * (f (n + 1) - f n) := by fun_prop
    refine hc.continuousOn.congr fun z hz => ?_
    rcases eq_or_lt_of_le hz.2 with h | h
    · have h1 : ⌊z⌋ = n + 1 := by
        rw [h, Int.floor_add_one, Int.floor_intCast]
      unfold linear
      rw [h1, h]
      push_cast
      ring
    · have h1 : ⌊z⌋ = n := Int.floor_eq_iff.2 ⟨hz.1, h⟩
      simp only [linear, h1]

@[simp] theorem linear_zero (f : ℤ → ℝ) : linear f 0 = f 0 := by simp [linear]

theorem abs_linear_sub_le (f : ℤ → ℝ) (z c M : ℝ) (h1 : |f ⌊z⌋ - c| ≤ M)
    (h2 : |f (⌊z⌋ + 1) - c| ≤ M) : |linear f z - c| ≤ M := by
  set θ := z - ⌊z⌋ with hθ
  have t0 : 0 ≤ θ := sub_nonneg.2 (Int.floor_le z)
  have t1 : θ ≤ 1 := by linarith [Int.lt_floor_add_one z]
  have e : linear f z - c = (1 - θ) * (f ⌊z⌋ - c) + θ * (f (⌊z⌋ + 1) - c) := by
    unfold linear
    rw [← hθ]
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg t0, abs_of_nonneg (sub_nonneg.2 t1)]
  have a := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 t1)
  have b := mul_le_mul_of_nonneg_left h2 t0
  linarith

/-- The rescaled walk `x ↦ n^(-1/2) H(c n x)`. -/
noncomputable def scaledWalk (ξ : ℤ → Ω → ℝ) (c n : ℝ) (ω : Ω) (x : ℝ) : ℝ :=
  (√n)⁻¹ * linear (walk fun y => ξ y ω) (c * n * x)

/-- The steps of a walk: independent, identically distributed, centred, with variance `v` and a
fourth moment. -/
structure IsStep (P : Measure Ω) (ξ : ℤ → Ω → ℝ) (v : ℝ) : Prop where
  measurable : ∀ y, Measurable (ξ y)
  indep : iIndepFun ξ P
  ident : ∀ y, IdentDistrib (ξ y) (ξ 0) P P
  memLp : MemLp (ξ 0) 4 P
  mean : ∫ ω, ξ 0 ω ∂P = 0
  var : ∫ ω, ξ 0 ω ^ 2 ∂P = v

variable {ξ : ℤ → Ω → ℝ} {v c : ℝ}

theorem IsStep.memLp_all (h : IsStep P ξ v) (y : ℤ) : MemLp (ξ y) 4 P :=
  (h.ident y).symm.memLp_snd h.memLp

theorem IsStep.integral_all (h : IsStep P ξ v) (y : ℤ) : ∫ ω, ξ y ω ∂P = 0 := by
  rw [(h.ident y).integral_eq, h.mean]

theorem IsStep.integral_pow (h : IsStep P ξ v) (y : ℤ) (k : ℕ) :
    ∫ ω, ξ y ω ^ k ∂P = ∫ ω, ξ 0 ω ^ k ∂P :=
  ((h.ident y).comp (measurable_id.pow_const k)).integral_eq

theorem IsStep.var_nonneg (h : IsStep P ξ v) : 0 ≤ v :=
  h.var ▸ integral_nonneg fun _ => sq_nonneg _

theorem isRandomPath_scaledWalk (h : IsStep P ξ v) (c n : ℝ) :
    IsRandomPath (scaledWalk ξ c n) where
  continuous ω := continuous_const.mul
    ((continuous_linear _).comp (continuous_const.mul continuous_id))
  zero ω := by simp [scaledWalk]
  measurable x := by
    have mw : ∀ m, Measurable fun ω => walk (fun y => ξ y ω) m := by
      intro m
      unfold walk
      split
      · exact Finset.measurable_fun_sum _ fun y _ => h.measurable y
      · exact (Finset.measurable_fun_sum _ fun y _ => h.measurable y).neg
    exact ((mw _).add (((mw _).sub (mw _)).const_mul _)).const_mul _

/-- The constant in the fluctuation bound of the rescaled walk. -/
noncomputable def walkConst (P : Measure Ω) (ξ : ℤ → Ω → ℝ) (v c : ℝ) : ℝ :=
  16 * ((∫ ω, ξ 0 ω ^ 4 ∂P) + 3 * v ^ 2) * (3 * c) ^ 2

theorem walkConst_nonneg (P : Measure Ω) (ξ : ℤ → Ω → ℝ) (v c : ℝ) : 0 ≤ walkConst P ξ v c := by
  have : 0 ≤ ∫ ω, ξ 0 ω ^ 4 ∂P := integral_nonneg fun ω => by positivity
  unfold walkConst
  positivity

theorem fluct_scaledWalk [IsProbabilityMeasure P] (h : IsStep P ξ v) (hc : 0 < c) (n : ℝ) :
    Fluct P (scaledWalk ξ c n) (walkConst P ξ v c) (c⁻¹ * n⁻¹) := by
  intro a L b hL Lpos bpos
  have rhs : 0 ≤ walkConst P ξ v c * L ^ 2 / b ^ 4 :=
    div_nonneg (mul_nonneg (walkConst_nonneg _ _ _ _) (sq_nonneg _)) (by positivity)
  rcases le_or_gt n 0 with hn | hn
  · have e : {ω | ∃ y ∈ Icc a (a + L), b < |scaledWalk ξ c n ω y - scaledWalk ξ c n ω a|} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω ⟨y, _, hy⟩ => ?_
      simp [scaledWalk, Real.sqrt_eq_zero'.2 hn] at hy
      exact absurd hy (not_lt.2 bpos.le)
    rw [e, measureReal_empty]
    exact rhs
  have sn : 0 < √n := Real.sqrt_pos.2 hn
  have cnL : 1 ≤ c * n * L := by
    have := mul_le_mul_of_nonneg_left hL (mul_pos hc hn).le
    have e : c * n * (c⁻¹ * n⁻¹) = 1 := by
      have := hc.ne'
      have := hn.ne'
      field_simp
    rwa [e] at this
  set A : ℤ := ⌊c * n * a⌋ with hA
  set B : ℤ := ⌊c * n * (a + L)⌋ + 1 with hB
  have hAB : A ≤ B := by
    have : A ≤ ⌊c * n * (a + L)⌋ :=
      Int.floor_le_floor (mul_le_mul_of_nonneg_left (by linarith) (mul_pos hc hn).le)
    omega
  set M : ℕ := (B - A).toNat with hM
  have hMZ : (M : ℤ) = B - A := Int.toNat_of_nonneg (by omega)
  have hMR : (M : ℝ) ≤ c * n * L + 2 := by
    have e : (M : ℝ) = (B : ℝ) - A := by exact_mod_cast hMZ
    have h1 : ((⌊c * n * (a + L)⌋ : ℤ) : ℝ) ≤ c * n * (a + L) := Int.floor_le _
    have h2 := Int.lt_floor_add_one (c * n * a)
    rw [← hA] at h2
    rw [e, hB]
    push_cast
    linarith [mul_add (c * n) a L]
  set X : ℕ → Ω → ℝ := fun i => ξ (A + i) with hX
  have hind : iIndepFun X P :=
    h.indep.precomp (g := fun i : ℕ => A + (i : ℤ)) fun i j hij => by
      simpa using hij
  set t := b * √n / 2 with ht
  have tpos : 0 < t := by positivity
  have hsum : ∀ ω (k : ℕ), ∑ i ∈ Finset.range k, X i ω =
      walk (fun y => ξ y ω) (A + k) - walk (fun y => ξ y ω) A := by
    intro ω k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_add_one, ← add_assoc, walk_add_one]
      simp only [hX]
      ring
  have hsub : {ω | ∃ y ∈ Icc a (a + L), b < |scaledWalk ξ c n ω y - scaledWalk ξ c n ω a|} ⊆
      {ω | ∃ k ≤ M, t < |∑ i ∈ Finset.range k, X i ω|} := by
    rintro ω ⟨y, hy, hlt⟩
    by_contra hcon
    simp only [mem_setOf_eq, not_exists, not_and, not_lt] at hcon
    set H := walk fun y => ξ y ω with hH
    have bnd : ∀ m : ℤ, A ≤ m → m ≤ B → |H m - H A| ≤ t := by
      intro m h1 h2
      have := hcon (m - A).toNat (by omega)
      rw [hsum, show A + ((m - A).toNat : ℤ) = m by omega] at this
      exact this
    have near : ∀ z ∈ Icc a (a + L), |linear H (c * n * z) - H A| ≤ t := by
      intro z hz
      have cn0 := (mul_pos hc hn).le
      have f1 : A ≤ ⌊c * n * z⌋ :=
        Int.floor_le_floor (mul_le_mul_of_nonneg_left hz.1 cn0)
      have f2 : ⌊c * n * z⌋ ≤ ⌊c * n * (a + L)⌋ :=
        Int.floor_le_floor (mul_le_mul_of_nonneg_left hz.2 cn0)
      exact abs_linear_sub_le H _ _ _ (bnd _ f1 (by omega)) (bnd _ (by omega) (by omega))
    have h1 := near y hy
    have h2 := near a ⟨le_rfl, by linarith⟩
    have h3 : |linear H (c * n * y) - linear H (c * n * a)| ≤ 2 * t := by
      have := abs_sub_le (linear H (c * n * y)) (H A) (linear H (c * n * a))
      rw [abs_sub_comm (H A)] at this
      linarith
    have e : |scaledWalk ξ c n ω y - scaledWalk ξ c n ω a| =
        (√n)⁻¹ * |linear H (c * n * y) - linear H (c * n * a)| := by
      unfold scaledWalk
      rw [← hH, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.2 sn.le)]
    have h4 : (√n)⁻¹ * (2 * t) = b := by
      rw [ht]
      field_simp
    rw [e] at hlt
    exact absurd hlt (not_lt.2 ((mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 sn.le)).trans_eq h4))
  have hmax := maximal_fourth (P := P) (X := X) (fun i => h.measurable _) hind
    (fun i => h.memLp_all _) (fun i => h.integral_all _) M tpos.le
  have hmom := (moment_sum_le (P := P) (X := X) (fun i => h.measurable _) hind
    (fun i => h.memLp_all _) (fun i => h.integral_all _) (v := v)
    (m := ∫ ω, ξ 0 ω ^ 4 ∂P) (fun i => by rw [hX, h.integral_pow, h.var])
    (fun i => by rw [hX, h.integral_pow]) M).2
  set K := (∫ ω, ξ 0 ω ^ 4 ∂P) + 3 * v ^ 2 with hK
  have K0 : 0 ≤ K := by
    have : 0 ≤ ∫ ω, ξ 0 ω ^ 4 ∂P := integral_nonneg fun ω => by positivity
    positivity
  have hM2 : (M : ℝ) ≤ (3 * c) * (n * L) := by
    have e : (3 * c) * (n * L) = 3 * (c * n * L) := by ring
    linarith
  have hfin : t ^ 4 * P.real {ω | ∃ k ≤ M, t < |∑ i ∈ Finset.range k, X i ω|} ≤
      K * ((3 * c) * (n * L)) ^ 2 :=
    (hmax.trans hmom).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ M.cast_nonneg hM2 2) K0)
  refine (measureReal_mono hsub).trans ?_
  have t4 : t ^ 4 = b ^ 4 * n ^ 2 / 16 := by
    have : √n ^ 4 = n ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hn.le]
    rw [ht, div_pow, mul_pow, this]
    norm_num
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < b ^ 4)]
  rw [t4] at hfin
  have n2 : (0 : ℝ) < n ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ n2
  have e : walkConst P ξ v c * L ^ 2 * n ^ 2 = 16 * (K * ((3 * c) * (n * L)) ^ 2) := by
    rw [walkConst, ← hK]
    ring
  nlinarith

/-! ## Finite-dimensional convergence -/

theorem charFun_map_toLp {κ : Type*} [Fintype κ] {Ω'' : Type*} [MeasurableSpace Ω'']
    (Q : Measure Ω'') {W : Ω'' → κ → ℝ} (mW : Measurable W) (t : EuclideanSpace ℝ κ) :
    charFun (Q.map fun ω => WithLp.toLp 2 (W ω)) t =
      ∫ ω, exp ((∑ j, t j * W ω j : ℝ) * I) ∂Q := by
  have m : Measurable fun ω => WithLp.toLp 2 (W ω) :=
    (show Measurable (WithLp.toLp 2 : (κ → ℝ) → EuclideanSpace ℝ κ) by fun_prop).comp mW
  rw [charFun_apply, integral_map m.aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

theorem integral_map_toLp {κ : Type*} [Fintype κ] {Ω'' : Type*} [MeasurableSpace Ω'']
    (Q : Measure Ω'') {W : Ω'' → κ → ℝ} (mW : Measurable W)
    {G : EuclideanSpace ℝ κ → ℝ} (hG : Continuous G) :
    ∫ x, G x ∂(Q.map fun ω => WithLp.toLp 2 (W ω)) = ∫ ω, G (WithLp.toLp 2 (W ω)) ∂Q := by
  have m : Measurable fun ω => WithLp.toLp 2 (W ω) :=
    (show Measurable (WithLp.toLp 2 : (κ → ℝ) → EuclideanSpace ℝ κ) by fun_prop).comp mW
  exact integral_map m.aemeasurable hG.aestronglyMeasurable

/-- Convergence in law of random vectors from convergence of the characteristic functions. -/
theorem convLaw_of_integral_exp {κ : Type*} [Fintype κ] [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] [l.IsCountablyGenerated] {V : ι → Ω → κ → ℝ} {V₀ : Ω' → κ → ℝ}
    (hV : ∀ᶠ i in l, Measurable (V i)) (hV₀ : Measurable V₀)
    (h : ∀ t : κ → ℝ, Tendsto (fun i => ∫ ω, exp ((∑ j, t j * V i ω j : ℝ) * I) ∂P) l
      (𝓝 (∫ ω, exp ((∑ j, t j * V₀ ω j : ℝ) * I) ∂P'))) :
    ConvLaw l V P V₀ P' := by
  classical
  -- replace the maps that are not measurable
  set V' : ι → Ω → κ → ℝ := fun i => if Measurable (V i) then V i else 0 with hV'
  have mV' : ∀ i, Measurable (V' i) := by
    intro i
    simp only [hV']
    split
    · assumption
    · exact measurable_const
  have eV : ∀ᶠ i in l, V' i = V i := hV.mono fun i hi => if_pos hi
  have mL : Measurable (WithLp.toLp 2 : (κ → ℝ) → EuclideanSpace ℝ κ) := by fun_prop
  let μs : ι → ProbabilityMeasure (EuclideanSpace ℝ κ) := fun i =>
    ⟨P.map (fun ω => WithLp.toLp 2 (V' i ω)),
      (Measure.isProbabilityMeasure_map_iff (mL.comp (mV' i)).aemeasurable).2 inferInstance⟩
  let μ : ProbabilityMeasure (EuclideanSpace ℝ κ) :=
    ⟨P'.map (fun ω => WithLp.toLp 2 (V₀ ω)),
      (Measure.isProbabilityMeasure_map_iff (mL.comp hV₀).aemeasurable).2 inferInstance⟩
  have hμ : Tendsto μs l (𝓝 μ) := by
    have cf : ∀ t : EuclideanSpace ℝ κ,
        Tendsto (fun i => charFun (P.map fun ω => WithLp.toLp 2 (V' i ω)) t) l
          (𝓝 (charFun (P'.map fun ω => WithLp.toLp 2 (V₀ ω)) t)) := by
      intro t
      rw [charFun_map_toLp P' hV₀]
      refine (h fun j => t j).congr' (eV.mono fun i hi => ?_)
      change _ = charFun (P.map fun ω => WithLp.toLp 2 (V' i ω)) t
      rw [charFun_map_toLp P (mV' i), hi]
    rw [tendsto_iff_seq_tendsto]
    intro u hu
    exact (ProbabilityMeasure.tendsto_iff_tendsto_charFun
      (E := EuclideanSpace ℝ κ)).2 fun t => (cf t).comp hu
  intro F
  set G : EuclideanSpace ℝ κ →ᵇ ℝ := F.compContinuous ⟨WithLp.ofLp, by fun_prop⟩ with hG
  have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ G
  change Tendsto (fun i => ∫ x, G x ∂(P.map fun ω => WithLp.toLp 2 (V' i ω))) l
    (𝓝 (∫ x, G x ∂(P'.map fun ω => WithLp.toLp 2 (V₀ ω)))) at this
  rw [integral_map_toLp P' hV₀ G.continuous] at this
  refine this.congr' (eV.mono fun i hi => ?_)
  rw [integral_map_toLp P (mV' i) G.continuous, hi]
  rfl

theorem norm_pow_sub_pow_le {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (m : ℕ) :
    ‖a ^ m - b ^ m‖ ≤ m * ‖a - b‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : a ^ (m + 1) - b ^ (m + 1) = a ^ m * (a - b) + (a ^ m - b ^ m) * b := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖a‖ ^ m * ‖a - b‖ ≤ 1 * ‖a - b‖ :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) ha) (norm_nonneg _)
    have h2 : ‖a ^ m - b ^ m‖ * ‖b‖ ≤ (m * ‖a - b‖) * 1 :=
      mul_le_mul ih hb (norm_nonneg _) (by positivity)
    push_cast
    linarith

/-- The characteristic function of a centred variable with variance `v` near `0`. -/
theorem isLittleO_charFun [IsProbabilityMeasure P] {X : Ω → ℝ} (mX : AEMeasurable X P)
    (h0 : ∫ ω, X ω ∂P = 0) {v : ℝ} (hv : ∫ ω, X ω ^ 2 ∂P = v) (iX : MemLp X 2 P) :
    (fun u : ℝ => charFun (P.map X) u - (1 - v * u ^ 2 / 2)) =o[𝓝 0] fun u => u ^ 2 := by
  have v0 : 0 ≤ v := hv ▸ integral_nonneg fun _ => sq_nonneg _
  rcases v0.eq_or_lt with h | h
  · have hz : X =ᵐ[P] 0 := by
      have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (X ω)) iX.integrable_sq).1
        (hv.trans h.symm)
      filter_upwards [this] with ω hω using by simpa using hω
    have e : ∀ u, charFun (P.map X) u = 1 := by
      intro u
      rw [Measure.map_congr hz]
      simp [Pi.zero_def, Measure.map_const, charFun_dirac]
    refine (Asymptotics.isLittleO_zero (fun u : ℝ => u ^ 2) (𝓝 0)).congr_left fun u => ?_
    rw [e, ← h]
    simp
  have sv : 0 < √v := Real.sqrt_pos.2 h
  set Y : Ω → ℝ := fun ω => (√v)⁻¹ * X ω with hY
  have mY : AEMeasurable Y P := mX.const_mul _
  have Y0 : P[Y] = 0 := by
    rw [hY, integral_const_mul, h0, mul_zero]
  have Y1 : P[Y ^ 2] = 1 := by
    have : ∀ ω, (Y ^ 2) ω = v⁻¹ * X ω ^ 2 := by
      intro ω
      simp only [hY, Pi.pow_apply, mul_pow, inv_pow, Real.sq_sqrt v0]
    simp only [this]
    rw [integral_const_mul, hv, inv_mul_cancel₀ h.ne']
  have base := taylor_charFun_two mY Y0 Y1
  have t0 : Tendsto (fun u : ℝ => √v * u) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const.mul continuous_id).tendsto (0 : ℝ) (f := fun u : ℝ => √v * u)
  have := base.comp_tendsto t0
  have e1 : ∀ u, charFun (P.map Y) (√v * u) = charFun (P.map X) u := by
    intro u
    have : P.map Y = (P.map X).map ((√v)⁻¹ * ·) := by
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) mX]
      rfl
    rw [this, charFun_map_mul, ← mul_assoc, inv_mul_cancel₀ sv.ne', one_mul]
  have e2 : ∀ u : ℝ, (√v * u) ^ 2 = v * u ^ 2 := fun u => by
    rw [mul_pow, Real.sq_sqrt v0]
  have h2 : (fun u : ℝ => charFun (P.map X) u - (1 - v * u ^ 2 / 2)) =o[𝓝 0]
      fun u => v * u ^ 2 := by
    refine this.congr (fun u => ?_) (fun u => e2 u)
    simp only [Function.comp_apply, e1]
    have : ((√v : ℂ)) ^ 2 = v := by exact_mod_cast Real.sq_sqrt v0
    push_cast
    rw [mul_pow, this]
  exact h2.trans_isBigO (Asymptotics.isBigO_const_mul_self v _ _)

/-- `φ(t/√n)^m → exp(-v k t^2/2)` if `m/n → k`. -/
theorem tendsto_charFun_pow [IsProbabilityMeasure P] {X : Ω → ℝ} (mX : AEMeasurable X P)
    (h0 : ∫ ω, X ω ∂P = 0) {v : ℝ} (hv : ∫ ω, X ω ^ 2 ∂P = v) (iX : MemLp X 2 P)
    {n : ι → ℝ} (hn : Tendsto n l atTop) {m : ι → ℕ} {k : ℝ}
    (hm : Tendsto (fun i => (m i : ℝ) / n i) l (𝓝 k)) (t : ℝ) :
    Tendsto (fun i => charFun (P.map X) (t / √(n i)) ^ m i) l
      (𝓝 (exp (-(v * k * t ^ 2 / 2) : ℝ))) := by
  have v0 : 0 ≤ v := hv ▸ integral_nonneg fun _ => sq_nonneg _
  rcases eq_or_ne t 0 with rfl | ht
  · have : IsProbabilityMeasure (P.map X) :=
      (Measure.isProbabilityMeasure_map_iff mX).2 inferInstance
    simp
    exact tendsto_const_nhds
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff mX).2 inferInstance
  set x : ι → ℝ := fun i => v * t ^ 2 / (2 * n i) with hx
  set b : ι → ℂ := fun i => (Real.exp (-x i) : ℂ) with hb
  have hu : Tendsto (fun i => t / √(n i)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hn)
  have npos : ∀ᶠ i in l, 0 < n i := hn.eventually_gt_atTop 0
  have bpow : Tendsto (fun i => b i ^ m i) l (𝓝 (exp (-(v * k * t ^ 2 / 2) : ℝ))) := by
    have h1 : Tendsto (fun i => Real.exp (-(v * t ^ 2 / 2 * ((m i : ℝ) / n i)))) l
        (𝓝 (Real.exp (-(v * t ^ 2 / 2 * k)))) :=
      (Real.continuous_exp.tendsto _).comp (hm.const_mul _).neg
    have h2 := (continuous_ofReal.tendsto _).comp h1
    have e : exp ((-(v * k * t ^ 2 / 2) : ℝ) : ℂ) =
        ((Real.exp (-(v * t ^ 2 / 2 * k)) : ℝ) : ℂ) := by
      rw [ofReal_exp]
      congr 2
      ring
    rw [e]
    refine h2.congr fun i => ?_
    simp only [Function.comp_apply, hb, ← ofReal_pow, ← Real.exp_nat_mul]
    congr 2
    simp only [hx]
    ring
  -- the difference of the powers
  have nR : Tendsto (fun i => n i * ‖charFun (P.map X) (t / √(n i)) - b i‖) l (𝓝 0) := by
    have o1 := (isLittleO_charFun mX h0 hv iX).comp_tendsto hu
    have r1 := o1.norm_left.tendsto_div_nhds_zero
    have r1' : Tendsto (fun i => n i * ‖charFun (P.map X) (t / √(n i)) -
        (1 - v * (t / √(n i) : ℝ) ^ 2 / 2)‖) l (𝓝 0) := by
      have := r1.const_mul (t ^ 2)
      rw [mul_zero] at this
      refine this.congr' (npos.mono fun i hi => ?_)
      have : (t / √(n i)) ^ 2 = t ^ 2 / n i := by rw [div_pow, Real.sq_sqrt hi.le]
      simp only [Function.comp_apply, this]
      field_simp
    have xlim : Tendsto x l (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hn.const_mul_atTop two_pos)
    have r2 : Tendsto (fun i => n i * |Real.exp (-x i) - 1 - -x i|) l (𝓝 0) := by
      have bound : ∀ᶠ i in l, n i * |Real.exp (-x i) - 1 - -x i| ≤ v * t ^ 2 / 2 * x i := by
        filter_upwards [npos, xlim.eventually_le_const one_pos] with i hi h1
        have x0 : 0 ≤ x i := by
          simp only [hx]
          positivity
        have := Real.abs_exp_sub_one_sub_id_le (x := -x i) (by rwa [abs_neg, abs_of_nonneg x0])
        rw [neg_sq] at this
        refine (mul_le_mul_of_nonneg_left this hi.le).trans_eq ?_
        simp only [hx]
        field_simp
      refine squeeze_zero' (npos.mono fun i hi => mul_nonneg hi.le (abs_nonneg _)) bound ?_
      simpa using xlim.const_mul (v * t ^ 2 / 2)
    have := r1'.add r2
    rw [add_zero] at this
    refine squeeze_zero' (npos.mono fun i hi => mul_nonneg hi.le (norm_nonneg _))
      (npos.mono fun i hi => ?_) this
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hi.le
    have hsq : v * (t / √(n i)) ^ 2 / 2 = x i := by
      simp only [hx, div_pow, Real.sq_sqrt hi.le]
      field_simp
    have e : charFun (P.map X) (t / √(n i)) - b i =
        (charFun (P.map X) (t / √(n i)) - (1 - v * (t / √(n i) : ℝ) ^ 2 / 2)) -
          ((Real.exp (-x i) - 1 - -x i : ℝ) : ℂ) := by
      have : (1 - v * (t / √(n i) : ℝ) ^ 2 / 2 : ℂ) = ((1 - x i : ℝ) : ℂ) := by
        rw [← hsq]
        push_cast
        ring
      rw [this]
      simp only [hb]
      push_cast
      ring
    rw [e]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_real, Real.norm_eq_abs]
  have diff : Tendsto (fun i => charFun (P.map X) (t / √(n i)) ^ m i - b i ^ m i) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun i => (m i : ℝ) / n i *
      (n i * ‖charFun (P.map X) (t / √(n i)) - b i‖)) (npos.mono fun i hi => ?_) ?_
    · have hb1 : ‖b i‖ ≤ 1 := by
        rw [hb, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_one_iff.2 (neg_nonpos.2 ?_)
        simp only [hx]
        positivity
      refine (norm_pow_sub_pow_le (norm_charFun_le_one _) hb1 _).trans_eq ?_
      field_simp
    · simpa using hm.mul nR
  have := diff.add bpow
  rw [zero_add] at this
  refine this.congr fun i => ?_
  ring

/-- The increments of any random path over grids are those of Brownian motion with variance `s` per
unit of `x`. -/
def GridGaussian (P : Measure Ω) (g : Ω → ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ (N : ℕ) (t : Cells N → ℝ),
    ∫ ω, exp ((∑ j, t j * incr δ N (g ω) j : ℝ) * I) ∂P =
      ∏ j, exp (-(s * δ * t j ^ 2 / 2) : ℝ)

/-- The block of steps in the cell `j`. -/
noncomputable def block (c n δ : ℝ) (j : ℤ) : Finset ℤ :=
  Finset.Ico ⌊c * n * ((j : ℝ) * δ)⌋ ⌊c * n * (((j : ℝ) + 1) * δ)⌋

theorem disjoint_block {c n δ : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n) (hδ : 0 ≤ δ) {i j : ℤ}
    (h : i ≠ j) : Disjoint (block c n δ i) (block c n δ j) := by
  wlog hij : i < j generalizing i j
  · exact (this h.symm (by omega)).symm
  rw [Finset.disjoint_left]
  intro y hi hj
  rw [block, Finset.mem_Ico] at hi hj
  have h1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
  have h2 : ⌊c * n * (((i : ℝ) + 1) * δ)⌋ ≤ ⌊c * n * ((j : ℝ) * δ)⌋ :=
    Int.floor_le_floor (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hδ)
      (mul_nonneg hc hn))
  omega

theorem tendsto_card_block {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) (j : ℤ) {n : ι → ℝ}
    (hn : Tendsto n l atTop) :
    Tendsto (fun i => ((block c (n i) δ j).card : ℝ) / n i) l (𝓝 (c * δ)) := by
  have npos : ∀ᶠ i in l, 0 < n i := hn.eventually_gt_atTop 0
  have zero : Tendsto (fun i => 1 / n i) l (𝓝 0) := tendsto_const_nhds.div_atTop hn
  have hlo : Tendsto (fun i => c * δ - 1 / n i) l (𝓝 (c * δ)) := by
    simpa using tendsto_const_nhds.sub zero
  have hhi : Tendsto (fun i => c * δ + 1 / n i) l (𝓝 (c * δ)) := by
    simpa using tendsto_const_nhds.add zero
  have key : ∀ᶠ i in l, c * δ - 1 / n i ≤ ((block c (n i) δ j).card : ℝ) / n i ∧
      ((block c (n i) δ j).card : ℝ) / n i ≤ c * δ + 1 / n i := by
    filter_upwards [npos] with i hi
    set a := c * n i * ((j : ℝ) * δ) with ha
    set b := c * n i * (((j : ℝ) + 1) * δ) with hb
    have hab : b = a + c * δ * n i := by
      rw [ha, hb]
      ring
    have cd : 0 ≤ c * δ * n i := mul_nonneg (mul_nonneg hc hδ) hi.le
    have le : ⌊a⌋ ≤ ⌊b⌋ := Int.floor_le_floor (by linarith)
    have e : ((block c (n i) δ j).card : ℝ) = (⌊b⌋ : ℝ) - ⌊a⌋ := by
      have : ((block c (n i) δ j).card : ℤ) = ⌊b⌋ - ⌊a⌋ := by
        rw [block, Int.card_Ico, ← ha, ← hb]
        exact Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have f1 := Int.floor_le a
    have f2 := Int.floor_le b
    have f3 := Int.lt_floor_add_one a
    have f4 := Int.lt_floor_add_one b
    have e1 : c * δ - 1 / n i = (c * δ * n i - 1) / n i := by
      field_simp
    have e2 : c * δ + 1 / n i = (c * δ * n i + 1) / n i := by
      field_simp
    rw [e, e1, e2]
    constructor <;> refine div_le_div_of_nonneg_right ?_ hi.le <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi (key.mono fun _ h => h.1)
    (key.mono fun _ h => h.2)

/-- The block sums, rescaled. -/
noncomputable def blockSum (ξ : ℤ → Ω → ℝ) (c n δ : ℝ) (N : ℕ) (ω : Ω) : Cells N → ℝ :=
  fun j => (√n)⁻¹ * ∑ y ∈ block c n δ j.1, ξ y ω

theorem integral_exp_blockSum [IsProbabilityMeasure P] (h : IsStep P ξ v) {c n δ : ℝ}
    (hc : 0 ≤ c) (hn : 0 ≤ n) (hδ : 0 ≤ δ) (N : ℕ) (t : Cells N → ℝ) :
    ∫ ω, exp ((∑ j, t j * blockSum ξ c n δ N ω j : ℝ) * I) ∂P =
      ∏ j, charFun (P.map (ξ 0)) (t j / √n) ^ (block c n δ j.1).card := by
  classical
  set U : Finset ℤ := Finset.univ.biUnion fun j : Cells N => block c n δ j.1 with hU
  set s : ℤ → ℝ := fun y => ∑ j : Cells N, if y ∈ block c n δ j.1 then t j / √n else 0 with hs
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Cells N)) : Set (Cells N))
      fun j => block c n δ j.1 := fun i _ j _ hij =>
    disjoint_block hc hn hδ fun e => hij (Subtype.ext e)
  have sval : ∀ j : Cells N, ∀ y ∈ block c n δ j.1, s y = t j / √n := by
    intro j y hy
    simp only [hs]
    rw [Finset.sum_eq_single j, if_pos hy]
    · intro i _ hij
      rw [if_neg]
      exact Finset.disjoint_right.1 (disjoint_block hc hn hδ fun e => hij (Subtype.ext e)) hy
    · simp
  have hsum : ∀ ω, ∑ j, t j * blockSum ξ c n δ N ω j = ∑ y ∈ U, s y * ξ y ω := by
    intro ω
    rw [hU, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [blockSum, ← mul_assoc, ← div_eq_mul_inv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y hy => by rw [sval j y hy]
  set Y : ℤ → Ω → ℝ := fun y ω => s y * ξ y ω with hY
  have mY : ∀ y, Measurable (Y y) := fun y => (h.measurable y).const_mul _
  have iY : iIndepFun Y P := h.indep.comp (fun y x => s y * x) fun y => measurable_const_mul _
  have key := (iY.restrict U).charFun_map_fun_finsetSum_eq_prod
    (s := U) (X := Y) (fun y _ => (mY y).aemeasurable)
  have lhs : ∫ ω, exp ((∑ j, t j * blockSum ξ c n δ N ω j : ℝ) * I) ∂P =
      charFun (P.map fun ω => ∑ y ∈ U, Y y ω) 1 := by
    rw [charFun_apply_real, integral_map
      (Finset.measurable_fun_sum _ fun y _ => mY y).aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hsum, hY, ofReal_one, one_mul]
  have each : ∀ y, charFun (P.map (Y y)) 1 = charFun (P.map (ξ 0)) (s y) := by
    intro y
    have e : P.map (Y y) = (P.map (ξ 0)).map (s y * ·) := by
      rw [← (h.ident y).map_eq, Measure.map_map (measurable_const_mul _) (h.measurable y)]
      rfl
    rw [e, charFun_map_mul, mul_one]
  rw [lhs, key, Finset.prod_apply]
  simp only [each]
  rw [hU, Finset.prod_biUnion hdisj]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_congr rfl fun y hy => by rw [sval j y hy], Finset.prod_const]

theorem measurable_blockSum (h : IsStep P ξ v) (c n δ : ℝ) (N : ℕ) :
    Measurable (blockSum ξ c n δ N) :=
  measurable_pi_iff.2 fun _ =>
    (Finset.measurable_fun_sum _ fun y _ => h.measurable y).const_mul _

/-- The block sums converge in law to the increments of the Brownian path. -/
theorem convLaw_blockSum [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    [l.IsCountablyGenerated] (h : IsStep P ξ v) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    {n : ι → ℝ} (hn : Tendsto n l atTop) {g : Ω' → ℝ → ℝ} (hg : IsRandomPath g)
    (hgg : GridGaussian P' g (c * v)) (N : ℕ) :
    ConvLaw l (fun i => blockSum ξ c (n i) δ N) P (fun ω => incr δ N (g ω)) P' := by
  refine convLaw_of_integral_exp
    (Eventually.of_forall fun i => measurable_blockSum h _ _ _ _)
    (measurable_incr hg δ N) fun t => ?_
  rw [hgg δ hδ N t]
  have lim : Tendsto (fun i => ∏ j : Cells N, charFun (P.map (ξ 0)) (t j / √(n i)) ^
      (block c (n i) δ j.1).card) l (𝓝 (∏ j, exp (-(c * v * δ * t j ^ 2 / 2) : ℝ))) := by
    refine tendsto_finsetProd _ fun j _ => ?_
    have e : c * v * δ * t j ^ 2 / 2 = v * (c * δ) * t j ^ 2 / 2 := by ring
    rw [e]
    exact tendsto_charFun_pow (h.measurable 0).aemeasurable h.mean h.var
      (h.memLp.mono_exponent (by norm_num)) hn (tendsto_card_block hc.le hδ.le j.1 hn) (t j)
  exact lim.congr' ((hn.eventually_ge_atTop 0).mono fun i hi =>
    (integral_exp_blockSum h hc.le hi hδ.le N t).symm)

/-- The increments of the rescaled walk differ little from the block sums. -/
theorem abs_incr_sub_blockSum_le (ξ : ℤ → Ω → ℝ) {c n δ : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n)
    (hδ : 0 ≤ δ) (N : ℕ) (ω : Ω) (j : Cells N) :
    |incr δ N (scaledWalk ξ c n ω) j - blockSum ξ c n δ N ω j| ≤
      (√n)⁻¹ * (|ξ ⌊c * n * (((j.1 : ℝ) + 1) * δ)⌋ ω| + |ξ ⌊c * n * ((j.1 : ℝ) * δ)⌋ ω|) := by
  set H := walk fun y => ξ y ω with hH
  have near : ∀ z : ℝ, |linear H z - H ⌊z⌋| ≤ |ξ ⌊z⌋ ω| := by
    intro z
    refine abs_linear_sub_le H z _ _ (by simp) ?_
    rw [hH, walk_add_one, add_sub_cancel_left]
  set a := c * n * ((j.1 : ℝ) * δ) with ha
  set b := c * n * (((j.1 : ℝ) + 1) * δ) with hb
  have hab : ⌊a⌋ ≤ ⌊b⌋ := Int.floor_le_floor
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hδ) (mul_nonneg hc hn))
  have hbs : blockSum ξ c n δ N ω j = (√n)⁻¹ * (H ⌊b⌋ - H ⌊a⌋) := by
    rw [hH, walk_sub _ hab]
    rfl
  have hin : incr δ N (scaledWalk ξ c n ω) j = (√n)⁻¹ * (linear H b - linear H a) := by
    rw [mul_sub]
    rfl
  rw [hin, hbs, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg n))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Real.sqrt_nonneg n))
  have e : linear H b - linear H a - (H ⌊b⌋ - H ⌊a⌋) =
      (linear H b - H ⌊b⌋) - (linear H a - H ⌊a⌋) := by ring
  rw [e]
  exact (abs_sub _ _).trans (add_le_add (near b) (near a))

theorem IsStep.measureReal_abs_gt [IsProbabilityMeasure P] (h : IsStep P ξ v) (y : ℤ) {a : ℝ}
    (ha : 0 < a) : P.real {ω | a < |ξ y ω|} ≤ v / a ^ 2 := by
  have i2 : Integrable (fun ω => ξ y ω ^ 2) P :=
    integrable_pow_of_memLp_four (h.memLp_all y) (by norm_num)
  have m := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => sq_nonneg (ξ y ω)) i2 (a ^ 2)
  rw [h.integral_pow, h.var] at m
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω => ?_) (sq_nonneg a)) m
  change a ^ 2 ≤ ξ y ω ^ 2
  rw [← sq_abs (ξ y ω)]
  exact pow_le_pow_left₀ ha.le (le_of_lt hω) 2

theorem convLaw_incr_scaledWalk [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    [l.IsCountablyGenerated] (h : IsStep P ξ v) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    {n : ι → ℝ} (hn : Tendsto n l atTop) {g : Ω' → ℝ → ℝ} (hg : IsRandomPath g)
    (hgg : GridGaussian P' g (c * v)) (N : ℕ) :
    ConvLaw l (fun i ω => incr δ N (scaledWalk ξ c (n i) ω)) P (fun ω => incr δ N (g ω)) P' := by
  refine convLaw_of_approx
    (fun i => (measurable_incr (isRandomPath_scaledWalk h c (n i)) δ N).aestronglyMeasurable)
    (measurable_incr hg δ N).aestronglyMeasurable fun ε hε => ?_
  refine ⟨fun i => blockSum ξ c (n i) δ N, fun ω => incr δ N (g ω),
    fun i => (measurable_blockSum h _ _ _ _).aestronglyMeasurable,
    (measurable_incr hg δ N).aestronglyMeasurable,
    convLaw_blockSum h hc hδ hn hg hgg N, ?_, ?_⟩
  swap
  · have : {ω : Ω' | ε < dist (incr δ N (g ω)) (incr δ N (g ω))} = ∅ :=
      eq_empty_of_forall_notMem fun ω hω => by
        rw [mem_setOf_eq, dist_self] at hω
        linarith
    rw [this, measureReal_empty]
    exact hε.le
  set K : ℝ := (Fintype.card (Cells N) : ℝ) * (2 * (v / (ε / 2) ^ 2)) with hK
  have small : Tendsto (fun i => K / n i) l (𝓝 0) := tendsto_const_nhds.div_atTop hn
  filter_upwards [small.eventually_le_const hε, hn.eventually_gt_atTop 0] with i hi npos
  have sn : 0 < √(n i) := Real.sqrt_pos.2 npos
  set a := ε * √(n i) / 2 with ha
  have apos : 0 < a := by positivity
  set y1 : Cells N → ℤ := fun j => ⌊c * n i * (((j.1 : ℝ) + 1) * δ)⌋ with hy1
  set y0 : Cells N → ℤ := fun j => ⌊c * n i * ((j.1 : ℝ) * δ)⌋ with hy0
  have hsub : {ω | ε < dist (incr δ N (scaledWalk ξ c (n i) ω)) (blockSum ξ c (n i) δ N ω)} ⊆
      ⋃ j ∈ (Finset.univ : Finset (Cells N)),
        ({ω | a < |ξ (y1 j) ω|} ∪ {ω | a < |ξ (y0 j) ω|}) := by
    intro ω hω
    by_contra hcon
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_union, mem_setOf_eq, not_exists,
      not_or, not_lt] at hcon
    refine absurd hω (not_lt.2 ((dist_pi_le_iff hε.le).2 fun j => ?_))
    rw [Real.dist_eq]
    refine (abs_incr_sub_blockSum_le ξ hc.le npos.le hδ.le N ω j).trans ?_
    have := add_le_add (hcon j).1 (hcon j).2
    refine (mul_le_mul_of_nonneg_left this (inv_nonneg.2 sn.le)).trans_eq ?_
    rw [ha]
    field_simp
    ring
  refine (measureReal_mono hsub (measure_ne_top P _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  have each : ∀ j : Cells N, P.real ({ω | a < |ξ (y1 j) ω|} ∪ {ω | a < |ξ (y0 j) ω|}) ≤
      2 * (v / a ^ 2) := by
    intro j
    rw [two_mul]
    exact (measureReal_union_le _ _).trans
      (add_le_add (h.measureReal_abs_gt _ apos) (h.measureReal_abs_gt _ apos))
  refine (Finset.sum_le_sum fun j _ => each j).trans (le_trans (le_of_eq ?_) hi)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hK, ha]
  have : (ε * √(n i) / 2) ^ 2 = (ε / 2) ^ 2 * n i := by
    rw [div_pow, mul_pow, Real.sq_sqrt npos.le]
    ring
  rw [this]
  field_simp

/-! ## Donsker's theorem -/

theorem Fluct.mono {Ω'' : Type*} [MeasurableSpace Ω''] {Q : Measure Ω''} {f : Ω'' → ℝ → ℝ}
    {C₁ C₂ s : ℝ} (hF : Fluct Q f C₁ s) (hC : C₁ ≤ C₂) : Fluct Q f C₂ s := by
  intro a L b h1 h2 h3
  exact (hF a L b h1 h2 h3).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (sq_nonneg L)) (by positivity))

/-- **Donsker's invariance principle** for the two-sided walk, in the norm
`sup |f x| / (1 + |x|)`. -/
theorem donsker [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [l.IsCountablyGenerated]
    (h : IsStep P ξ v) {c : ℝ} (hc : 0 < c) {n : ι → ℝ} (hn : Tendsto n l atTop)
    {g : Ω' → ℝ → ℝ} (hg : IsRandomPath g) {C : ℝ} (hFg : Fluct P' g C 0)
    (hgg : GridGaussian P' g (c * v)) :
    ConvLaw l (fun i ω => wdiv (scaledWalk ξ c (n i) ω)) P (fun ω => wdiv (g ω)) P' := by
  have w0 := walkConst_nonneg P ξ v c
  refine convLaw_wdiv (C := max C (walkConst P ξ v c)) (h := fun i => c⁻¹ * (n i)⁻¹)
    (w0.trans (le_max_right _ _)) (fun i => isRandomPath_scaledWalk h c (n i)) hg
    (fun i => (fluct_scaledWalk h hc (n i)).mono (le_max_right _ _))
    (hFg.mono (le_max_left _ _)) ?_ fun δ hδ N =>
      convLaw_incr_scaledWalk h hc hδ hn hg hgg N
  simpa using (tendsto_inv_atTop_zero.comp hn).const_mul c⁻¹

end FiniteRangeExclusion.Donsker
