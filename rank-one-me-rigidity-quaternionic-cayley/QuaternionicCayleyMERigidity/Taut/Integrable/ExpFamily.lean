/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Integrable.Rounding

/-!
# The exponential kernels of a section

For a section `z` of a cocycle with values in a hyperbolic group and a number `lam > 0` let
`k x g h = exp (-d((g z) x, (h z) x) / lam)`. The file checks the conditions of `exists_limit_norm`
and `exists_rounding` for such kernels: `1 - k x` is a pseudometric (`isCloseFamily_expKernel`), its
size in the weighted `L ^ r` seminorm is controlled by the displacement of `z` (`lrNorm_generator`,
`exists_lrNorm_bound`), and `k x` is almost positive semidefinite (`exists_error`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open QuaternionicCayleyMERigidity.Lib.WordMetric QuaternionicCayleyMERigidity.Lib.Hyperbolic

namespace QuaternionicCayleyMERigidity.Lib.Taut.Integrable

variable {G X H : Type*} [Group G] [MulAction G X] [Group H]

/-- The number `exp (-1 / lam)`. -/
noncomputable def expBase (lam : ℝ) : ℝ := Real.exp (-lam⁻¹)

theorem expBase_pos (lam : ℝ) : 0 < expBase lam := Real.exp_pos _

theorem expBase_le_one {lam : ℝ} (hl : 0 < lam) : expBase lam ≤ 1 := by
  rw [expBase, Real.exp_le_one_iff, neg_nonpos]
  exact (inv_pos.2 hl).le

theorem expBase_pow (lam : ℝ) (n : ℕ) : expBase lam ^ n = Real.exp (-(n / lam)) := by
  rw [expBase, ← Real.exp_nat_mul]
  congr 1
  ring

/-- The exponential kernel of a section. -/
noncomputable def expKernel (T : Set H) (c : G → X → H) (z : X → H) (lam : ℝ) (x : X) (g h : G) :
    ℝ := expBase lam ^ orbitDist T c z x g h

variable {T : Set H} {c : G → X → H} {z : X → H} {lam : ℝ}

theorem isClose_expKernel (hT : IsSymmetricGeneratingSet T) (hl : 0 < lam) (x : X) :
    IsClose (expKernel T c z lam x) := by
  have h0 := expBase_pos lam
  have h1 := expBase_le_one hl
  refine ⟨fun g h => pow_nonneg h0.le _, fun g h => pow_le_one₀ h0.le h1, fun g h => ?_,
    fun g => ?_, fun g h l => ?_⟩
  · rw [expKernel, expKernel, orbitDist, orbitDist, wordDist_comm hT]
  · rw [expKernel, orbitDist, wordDist_self, pow_zero]
  · have h2 : orbitDist T c z x g l ≤ orbitDist T c z x g h + orbitDist T c z x h l :=
      wordDist_triangle hT _ _ _
    have h3 := pow_le_pow_of_le_one h0.le h1 h2
    rw [pow_add] at h3
    have h4 : expBase lam ^ orbitDist T c z x g h ≤ 1 := pow_le_one₀ h0.le h1
    have h5 : expBase lam ^ orbitDist T c z x h l ≤ 1 := pow_le_one₀ h0.le h1
    simp only [expKernel]
    nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h5)]

variable [MeasurableSpace X] [MeasurableConstSMul G X] [Countable H]

theorem isCloseFamily_expKernel (hc : IsStrict c) (hcm : ∀ g, HasLevels (c g))
    (hT : IsSymmetricGeneratingSet T) (hz : HasLevels z) (hl : 0 < lam) :
    IsCloseFamily (expKernel T c z lam) :=
  ⟨fun g h => (hasLevels_orbitDist T hcm hz g h).measurable fun n => expBase lam ^ n,
    isClose_expKernel hT hl, fun x s g h => by
      rw [expKernel, orbitDist_smul hc, expKernel]⟩

/-- `1 - exp (-n / lam)` is at most `min (n / lam) 1`. -/
theorem one_sub_expBase_pow_le (lam : ℝ) (n : ℕ) :
    1 - expBase lam ^ n ≤ min (n / lam) 1 := by
  refine le_min ?_ ?_
  · rw [expBase_pow]
    linarith [Real.one_sub_le_exp_neg (n / lam)]
  · linarith [pow_pos (expBase_pos lam) n]

variable {S : Finset G} {μ : Measure X} [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
  {r ε : ℝ}

omit [SMulInvariantMeasure G X μ] in
/-- The seminorm for a generator. -/
theorem lrNorm_generator (hc : IsStrict c) (hcm : ∀ g, HasLevels (c g))
    (hT : IsSymmetricGeneratingSet T) (hS : IsSymmetricGeneratingSet (S : Set G))
    (hz : HasLevels z) (hl : 0 < lam) (hr : 1 ≤ r) (hε : 0 < ε) {B : ℝ}
    (hB : ∫ x, min (disp S T c z x / lam) 1 ^ r ∂μ ≤ B * ε) {s : G} (hs : s ∈ S) :
    lrNorm μ r ε (fun x => expKernel T c z lam x 1 s - 1) ≤ max B 0 ^ r⁻¹ := by
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have hd : ∀ x, 0 ≤ min ((disp S T c z x : ℝ) / lam) 1 := fun x =>
    le_min (div_nonneg (Nat.cast_nonneg _) hl.le) zero_le_one
  have hm : IsBdd fun x => min ((disp S T c z x : ℝ) / lam) 1 :=
    ⟨((measurable_disp_real S T hcm hz).div_const lam).min measurable_const, 1, fun x => by
      rw [abs_of_nonneg (hd x)]
      exact min_le_right _ _⟩
  have h1 : lrNorm μ r ε (fun x => expKernel T c z lam x 1 s - 1) ≤
      lrNorm μ r ε fun x => min ((disp S T c z x : ℝ) / lam) 1 := by
    refine lrNorm_mono hr0 hε hm fun x => ?_
    have h2 := (isClose_expKernel (c := c) (z := z) hT hl x).le_one 1 s
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h2), abs_of_nonneg (hd x)]
    refine (one_sub_expBase_pow_le lam _).trans (min_le_min_right 1 ?_)
    have h3 : (orbitDist T c z x 1 s : ℝ) ≤ disp S T c z x :=
      Nat.cast_le.2 (orbitDist_one_le_disp hc hT hS z hs x)
    exact div_le_div_of_nonneg_right h3 hl.le
  refine h1.trans ?_
  rw [lrNorm]
  refine Real.rpow_le_rpow (weighted_integral_nonneg hε) ?_ (inv_nonneg.2 hr0.le)
  simp only [abs_of_nonneg (hd _)]
  rw [← div_eq_inv_mul, div_le_iff₀ hε]
  exact hB.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le)

/-- The seminorms for all pairs, with a bound that depends on the pair and on `B` only. -/
theorem exists_lrNorm_bound (hc : IsStrict c) (hcm : ∀ g, HasLevels (c g))
    (hT : IsSymmetricGeneratingSet T) (hS : IsSymmetricGeneratingSet (S : Set G))
    (hr : 1 ≤ r) (B : ℝ) (g h : G) :
    ∃ C, ∀ (z : X → H) (lam ε : ℝ), HasLevels z → 0 < lam → 0 < ε →
      ∫ x, min (disp S T c z x / lam) 1 ^ r ∂μ ≤ B * ε →
      lrNorm μ r ε (fun x => expKernel T c z lam x g h - 1) ≤ C := by
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have hinv : ∀ (z : X → H) (lam ε : ℝ) (s g h : G),
      lrNorm μ r ε (fun x => expKernel T c z lam x (s * g) (s * h) - 1) =
        lrNorm μ r ε fun x => expKernel T c z lam x g h - 1 := by
    intro z lam ε s g h
    have h1 := lrNorm_smul (μ := μ) (r := r) (ε := ε)
      (f := fun x => expKernel T c z lam x (s * g) (s * h) - 1) s
    simp only [expKernel, orbitDist_smul hc] at h1 ⊢
    exact h1.symm
  have key : ∀ g : G, g ∈ Subgroup.closure (S : Set G) →
      ∃ C, ∀ (z : X → H) (lam ε : ℝ), HasLevels z → 0 < lam → 0 < ε →
        ∫ x, min (disp S T c z x / lam) 1 ^ r ∂μ ≤ B * ε →
        lrNorm μ r ε (fun x => expKernel T c z lam x 1 g - 1) ≤ C := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem s hs =>
      exact ⟨_, fun z lam ε hz hl hε hB => lrNorm_generator hc hcm hT hS hz hl hr hε hB hs⟩
    | one =>
      refine ⟨0, fun z lam ε _ hl _ _ => le_of_eq ?_⟩
      have h1 : ∀ x, expKernel T c z lam x 1 1 = 1 := fun x => (isClose_expKernel hT hl x).self 1
      simp only [h1, sub_self, lrNorm, abs_zero, Real.zero_rpow hr0.ne', integral_zero, mul_zero]
      exact Real.zero_rpow (inv_ne_zero hr0.ne')
    | mul g h _ _ hg hh =>
      obtain ⟨C, hC⟩ := hg
      obtain ⟨D, hD⟩ := hh
      refine ⟨C + D, fun z lam ε hz hl hε hB => ?_⟩
      have hk := isCloseFamily_expKernel hc hcm hT hz hl
      have b1 : ∀ g h, IsBdd fun x => expKernel T c z lam x g h - 1 := fun g h =>
        (hk.isBdd g h).sub (IsBdd.const 1)
      have h1 : lrNorm μ r ε (fun x => expKernel T c z lam x 1 (g * h) - 1) ≤
          lrNorm μ r ε fun x => (expKernel T c z lam x 1 g - 1) +
            (expKernel T c z lam x (g * 1) (g * h) - 1) := by
        refine lrNorm_mono hr0 hε ((b1 _ _).add (b1 _ _)) fun x => ?_
        have hx := hk.isClose x
        have h2 := hx.triangle 1 g (g * h)
        have h3 := hx.le_one 1 (g * h)
        rw [mul_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h3)]
        refine le_trans ?_ (neg_le_abs _)
        linarith
      refine h1.trans ((lrNorm_add_le hr hε (b1 _ _) (b1 _ _)).trans ?_)
      rw [hinv]
      exact add_le_add (hC z lam ε hz hl hε hB) (hD z lam ε hz hl hε hB)
    | inv g _ hg =>
      obtain ⟨C, hC⟩ := hg
      refine ⟨C, fun z lam ε hz hl hε hB => le_trans (le_of_eq ?_) (hC z lam ε hz hl hε hB)⟩
      rw [← hinv z lam ε g 1 g⁻¹, mul_one, mul_inv_cancel]
      simp only [fun x => (isClose_expKernel (c := c) (z := z) hT hl x).symm g 1]
  obtain ⟨C, hC⟩ := key (g⁻¹ * h) (by rw [hS.closure_eq]; exact Subgroup.mem_top _)
  refine ⟨C, fun z lam ε hz hl hε hB => le_trans (le_of_eq ?_) (hC z lam ε hz hl hε hB)⟩
  rw [← hinv z lam ε g⁻¹ g h, inv_mul_cancel]

/-- The errors in the positive semidefiniteness on a finite set. -/
theorem exists_error (hc : IsStrict c) (hcm : ∀ g, HasLevels (c g))
    (hT : IsSymmetricGeneratingSet T) {δ : ℕ} (hδ : IsFourPointHyperbolic T δ)
    (hS : IsSymmetricGeneratingSet (S : Set G)) (hr : 1 ≤ r) (F : Finset G) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (z : X → H) (lam ε κ : ℝ), HasLevels z → 0 < lam → 0 < ε → lam⁻¹ ≤ 1 →
      (lam ^ r)⁻¹ * μ.real {x | 1 ≤ disp S T c z x} ≤ κ * ε →
      ∃ e : X → ℝ, IsBdd e ∧ (∀ x, 0 ≤ e x) ∧ (∀ x, NearPSD F (expKernel T c z lam x) (e x)) ∧
        lrNorm μ r ε e ≤ (A * κ) ^ r⁻¹ := by
  classical
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  choose D hD0 hD using exists_measureReal_orbitDist_le (T := T) hc hcm hT hS μ
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 * δ * F.card := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = m * Real.exp m := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  obtain ⟨D', hD'⟩ : ∃ D' : ℝ, D' = ∑ g ∈ F, ∑ h ∈ F, D g h := ⟨_, rfl⟩
  have hD'0 : 0 ≤ D' := by
    rw [hD']
    exact Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun h _ => hD0 g h
  refine ⟨E ^ r * D', mul_nonneg (Real.rpow_nonneg hE0 r) hD'0, ?_⟩
  intro z lam ε κ hz hl hε hl1 hμ
  have ht0 := expBase_pos lam
  have ht1 := expBase_le_one hl
  let a : ℝ := (expBase lam)⁻¹ ^ m - 1
  have ha0 : 0 ≤ a := sub_nonneg.2 (one_le_pow₀ ((one_le_inv₀ ht0).2 ht1))
  have haE : a ≤ E * lam⁻¹ := by
    have h1 : (expBase lam)⁻¹ ^ m = Real.exp (m * lam⁻¹) := by
      rw [expBase, ← Real.exp_neg, neg_neg, ← Real.exp_nat_mul]
    have h2 := Real.one_sub_le_exp_neg (m * lam⁻¹)
    have h3 : Real.exp (m * lam⁻¹) ≤ Real.exp m := by
      refine Real.exp_le_exp.2 ?_
      exact mul_le_of_le_one_right (Nat.cast_nonneg m) hl1
    have h4 : (1 - m * lam⁻¹) * Real.exp (m * lam⁻¹) ≤ 1 := by
      have h5 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (m * lam⁻¹)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h5
      exact h5
    have h6 : 0 ≤ (m : ℝ) * lam⁻¹ := mul_nonneg (Nat.cast_nonneg m) (inv_nonneg.2 hl.le)
    have h7 : m * lam⁻¹ * Real.exp (m * lam⁻¹) ≤ m * lam⁻¹ * Real.exp m :=
      mul_le_mul_of_nonneg_left h3 h6
    simp only [a, h1, hE]
    linarith
  -- the set where the pseudometric is not zero on `F`
  let U : Set X := ⋃ g ∈ F, ⋃ h ∈ F, {x | 1 ≤ orbitDist T c z x g h}
  have hU : MeasurableSet U :=
    MeasurableSet.biUnion F.countable_toSet fun g _ =>
      MeasurableSet.biUnion F.countable_toSet fun h _ =>
        (hasLevels_orbitDist T hcm hz g h).preimage {n | 1 ≤ n}
  have hUμ : μ.real U ≤ D' * μ.real {x | 1 ≤ disp S T c z x} := by
    refine (measureReal_biUnion_finset_le F _).trans ?_
    rw [hD', Finset.sum_mul]
    refine Finset.sum_le_sum fun g _ => ?_
    refine (measureReal_biUnion_finset_le F _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun h _ => hD g h z hz
  refine ⟨U.indicator fun _ => a, ⟨measurable_const.indicator hU, a, fun x => ?_⟩, fun x => ?_,
    fun x => ?_, ?_⟩
  · rw [abs_of_nonneg (Set.indicator_nonneg (fun _ _ => ha0) x)]
    exact Set.indicator_le_self' (fun _ _ => ha0) x
  · exact Set.indicator_nonneg (fun _ _ => ha0) x
  · by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      have h1 := nearPSD_exp (F := F) (isFourPointMetric_orbitDist (c := c) hT hδ z x) ht0 ht1
      rw [← hm] at h1
      exact h1
    · rw [Set.indicator_of_notMem hx]
      refine nearPSD_of_eq_one fun g hg h hh => ?_
      have h1 : ¬ 1 ≤ orbitDist T c z x g h := fun h2 =>
        hx (Set.mem_biUnion hg (Set.mem_biUnion hh h2))
      have h2 : orbitDist T c z x g h = 0 := by omega
      rw [expKernel, h2, pow_zero]
  · rw [lrNorm]
    refine Real.rpow_le_rpow (weighted_integral_nonneg hε) ?_ (inv_nonneg.2 hr0.le)
    have h1 : ∀ x, |U.indicator (fun _ => a) x| ^ r = U.indicator (fun _ => a ^ r) x := by
      intro x
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, abs_of_nonneg ha0]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, abs_zero,
          Real.zero_rpow hr0.ne']
    simp only [h1]
    rw [integral_indicator hU, setIntegral_const, smul_eq_mul, ← div_eq_inv_mul, div_le_iff₀ hε]
    have h2 : a ^ r ≤ E ^ r * (lam ^ r)⁻¹ := by
      rw [← Real.inv_rpow hl.le, ← Real.mul_rpow hE0 (inv_nonneg.2 hl.le)]
      exact Real.rpow_le_rpow ha0 haE hr0.le
    calc μ.real U * a ^ r
        ≤ (D' * μ.real {x | 1 ≤ disp S T c z x}) * (E ^ r * (lam ^ r)⁻¹) :=
          mul_le_mul hUμ h2 (Real.rpow_nonneg ha0 r) (mul_nonneg hD'0 measureReal_nonneg)
      _ = E ^ r * D' * ((lam ^ r)⁻¹ * μ.real {x | 1 ≤ disp S T c z x}) := by ring
      _ ≤ E ^ r * D' * (κ * ε) :=
          mul_le_mul_of_nonneg_left hμ (mul_nonneg (Real.rpow_nonneg hE0 r) hD'0)
      _ = E ^ r * D' * κ * ε := by ring

end QuaternionicCayleyMERigidity.Lib.Taut.Integrable
