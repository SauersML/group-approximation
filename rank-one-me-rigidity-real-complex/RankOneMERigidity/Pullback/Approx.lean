/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Pullback.Poincare
public import RankOneMERigidity.Pullback.MeasGlob
public import RankOneMERigidity.Whitney.Cutoff
public import RankOneMERigidity.Density.Decay

/-!
# Pullbacks and exact forms are dense

The cochain of the integrals of a closed decaying form is a limit of coboundaries and pulled back
cocycles. The global homotopy turns this into an approximation of the form itself.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

namespace RankOneMERigidity.Lib.Pull

open Finset Finsupp MeasureTheory Filter Lib.Chains Lib.Whitney Lib.Taut Lib.Forms
  ContinuousAlternatingMap Lib.Whitney.Cover Lib.Whitney.Frame
open scoped ContDiff ENNReal NNReal Pointwise Topology InnerProductSpace

section Alternating

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}

theorem continuous_smulRight_alt :
    Continuous fun q : (E →L[ℝ] ℝ) × (E [⋀^Fin j]→L[ℝ] ℂ) => q.1.smulRight q.2 :=
  isBoundedBilinearMap_smulRight.continuous

theorem measurable_nnnorm_alt {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (f : Ω × X → E [⋀^Fin j]→L[ℝ] ℂ) (hf : StronglyMeasurable f) (y : X) :
    Measurable fun om => ‖f (om, y)‖₊ :=
  (hf.comp_measurable (measurable_id.prodMk measurable_const)).nnnorm.measurable

theorem measurable_nnnorm_joint_alt {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → E [⋀^Fin j]→L[ℝ] ℂ) (hf : StronglyMeasurable f) : Measurable fun om => ‖f om‖₊ :=
  hf.nnnorm.measurable

theorem nnnorm_add_sum_alt {ι : Type*} [Fintype ι] (a : E [⋀^Fin j]→L[ℝ] ℂ)
    (f : ι → E [⋀^Fin j]→L[ℝ] ℂ) (c : ι → ℝ) (d : ι → ℝ≥0) (h : ∀ t, ‖c t‖₊ ≤ d t) :
    ‖a + ∑ t, c t • f t‖₊ ≤ ‖a‖₊ + ∑ t, d t * ‖f t‖₊ := by
  refine (nnnorm_add_le _ _).trans (add_le_add_right ((nnnorm_sum_le _ _).trans
    (Finset.sum_le_sum fun t _ => ?_)) _)
  rw [nnnorm_smul]
  exact mul_le_mul_left (h t) _

theorem norm_sub_smul_alt (a b : E [⋀^Fin j]→L[ℝ] ℂ) {κ : ℝ} (h : |κ| = 1) :
    ‖a - κ • b‖ ≤ ‖a‖ + ‖b‖ :=
  (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, h, one_mul])

theorem nnnorm_neg_smul_alt (a : E [⋀^Fin j]→L[ℝ] ℂ) {κ : ℝ} (h : |κ| = 1) :
    ‖-(κ • a)‖₊ = ‖a‖₊ := by
  rw [← NNReal.coe_inj, coe_nnnorm, coe_nnnorm, norm_neg, norm_smul, Real.norm_eq_abs, h, one_mul]

theorem norm_cut_alt (B W Z : E [⋀^Fin j]→L[ℝ] ℂ) {hn c H1 H2 β κ : ℝ} (b0 : 0 ≤ β)
    (b1 : β ≤ 1) (κ1 : |κ| = 1) (c0 : 0 ≤ c) (hZ : ‖Z‖ ≤ c * hn) (hh : hn ≤ H1 + H2) :
    ‖(1 - β) • B - (β * κ) • W - Z‖ ≤ ‖B‖ + ‖W‖ + c * H1 + c * H2 := by
  have t1 : ‖(1 - β) • B‖ ≤ ‖B‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have t2 : ‖(β * κ) • W‖ ≤ ‖W‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, κ1, mul_one, abs_of_nonneg b0]
    exact mul_le_of_le_one_left (norm_nonneg _) b1
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add t1 t2))
    (hZ.trans (mul_le_mul_of_nonneg_left hh c0))).trans_eq ?_
  ring

end Alternating

theorem abs_isgn (m : ℕ) : |isgn m| = 1 := by
  induction m with
  | zero => simp [isgn]
  | succ m ih =>
    change |(-1 : ℝ) ^ (m + 1) * isgn m| = 1
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ih]

theorem abs_sgn (m : ℕ) : |sgn m| = 1 := by
  induction m with
  | zero => simp [sgn]
  | succ m ih =>
    change |(-1 : ℝ) ^ m * sgn m| = 1
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ih]

theorem isgn_mul_self (m : ℕ) : ((isgn m : ℂ)) * (isgn m : ℂ) = 1 := by
  have h : isgn m * isgn m = 1 := by rw [← abs_mul_abs_self, abs_isgn, one_mul]
  exact_mod_cast h

theorem enorm_isgn (m : ℕ) : ‖(isgn m : ℂ)‖ₑ = 1 := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_isgn, ENNReal.ofReal_one]

/-- A square mean bound passes to sums. -/
theorem lint_sq_le {α ι κ : Type*} [MeasurableSpace α] [Countable ι] [Fintype κ] (ν : Measure α)
    (p : α → ι → ℝ≥0) (q : κ → α → ι → ℝ≥0) (hq : ∀ o i, Measurable fun a => q o a i)
    (h : ∀ᵐ a ∂ν, ∀ i, p a i ≤ ∑ o, q o a i) (C : κ → ℝ≥0∞)
    (hC : ∀ o, ∫⁻ a, ∑' i, (q o a i : ℝ≥0∞) ^ 2 ∂ν ≤ C o) :
    ∫⁻ a, ∑' i, (p a i : ℝ≥0∞) ^ 2 ∂ν ≤ Fintype.card κ * ∑ o, C o := by
  have m : ∀ o, Measurable fun a => ∑' i, (q o a i : ℝ≥0∞) ^ 2 := fun o =>
    measurable_tsum_ennreal fun i => (hq o i).coe_nnreal_ennreal.pow_const 2
  have pt : ∀ᵐ a ∂ν, ∑' i, (p a i : ℝ≥0∞) ^ 2 ≤
      Fintype.card κ * ∑ o, ∑' i, (q o a i : ℝ≥0∞) ^ 2 := by
    filter_upwards [h] with a ha
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => ?_
    have h1 : p a i ^ 2 ≤ Fintype.card κ * ∑ o, q o a i ^ 2 := by
      refine (pow_le_pow_left' (ha i) 2).trans ?_
      have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun o => q o a i)
      rwa [card_univ] at h
    exact_mod_cast h1
  refine (lintegral_mono_ae pt).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), lintegral_finsetSum _ fun o _ => m o]
  exact mul_le_mul_right (Finset.sum_le_sum fun o _ => hC o) _

theorem separable_L2 (I : Type*) [Countable I] [DecidableEq I] :
    TopologicalSpace.SeparableSpace (L2 I) := by
  have h : TopologicalSpace.IsSeparable
      (closure (Submodule.span ℂ (Set.range (e : I → L2 I)) : Set (L2 I))) :=
    ((Set.countable_range (e : I → L2 I)).isSeparable.span (R := ℂ)).closure
  refine TopologicalSpace.isSeparable_univ_iff.1 (h.mono fun v _ => ?_)
  refine mem_closure_of_tendsto (hasSum_e v) (Eventually.of_forall fun s => ?_)
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

open Deform
open scoped ChartAction

variable {K : Type} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
  [IsHypScalar K] [MeasurableSpace K] [BorelSpace K] {n : ℕ}

namespace Setting

variable {Ω : Type} [MeasurableSpace Ω] (S : Setting (K := K) (n := n) Ω)

theorem pulled_smul_I (om : Ω) (z : L2 (Tup (nerve S.c₂) (S.k + 2)))
    (x : Tup S.R (S.k + 2)) :
    S.geo.pulled om (Complex.I • z) x = Complex.I * S.geo.pulled om z x := by
  classical
  have h : ∀ t, ext0 (nerve S.c₂) (Complex.I • z) t = Complex.I * ext0 (nerve S.c₂) z t := by
    intro t
    unfold ext0
    split
    · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    · rw [mul_zero]
  unfold Geo.pulled ev
  rw [linearCombination_apply, linearCombination_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  exact sum_congr rfl fun t _ => by rw [h, mul_smul_comm]

theorem measurable_Θ (z : (Fin (S.k + 2) → Side S.Γ (!S.i)) → ℂ)
    (x : Fin (S.k + 2) → Side S.Γ S.i) : Measurable fun om => S.Θ om z x :=
  measurable_tmap S.c₁ S.c₂ S.F_smooth S.F_meas' (S.k + 1) z x

theorem Θ_eq (z : L2 (Tup (nerve S.c₂) (S.k + 2))) (om : Ω)
    (x : Fin (S.k + 2) → Side S.Γ S.i) :
    S.Θ om (ext0 (nerve S.c₂) z) x =
      (isgn (S.k + 1) : ℂ) * S.c₁.integrals (S.pw z om) (S.k + 1) x := rfl

theorem Θ_smul (z : (Fin (S.k + 2) → Side S.Γ (!S.i)) → ℂ) {om : Ω} (hω : om ∈ S.good)
    (g : Side S.Γ S.i) (x : Fin (S.k + 2) → Side S.Γ S.i) :
    S.Θ (g • om) z x = S.Θ om z fun i => g⁻¹ * x i := by
  have e : S.F (g • om) = S.F om ∘ fun w : V K n => g⁻¹ • w :=
    funext fun w => S.family.f_g g om hω w
  have h := tmap_left S.c₁ S.c₂ (S.F_smooth om) g (S.k + 1) z fun i => g⁻¹ * x i
  simp only [mul_inv_cancel_left] at h
  unfold Θ
  rw [e]
  exact h

/-- The pullback of a square summable cocycle is square summable. -/
theorem memL2_pulled (P : Domain S.c S.𝓗.vol) (z : L2 (Tup (nerve S.c₂) (S.k + 2))) :
    ∀ᵐ om ∂S.m, Memℓp (S.geo.pulled om z) 2 := by
  classical
  letI : Fintype (Base S.R (S.k + 1)) := Fintype.ofFinite _
  haveI : SigmaFinite S.m := S.hc.sigmaFinite
  obtain ⟨C, hC⟩ := S.pull_bound P z
  set a : (Fin (S.k + 2) → Side S.Γ (!S.i)) → ℂ := ext0 (nerve S.c₂) z with ha
  set T : Ω → ℝ≥0∞ := fun om => ∑' x : Tup S.R (S.k + 2), ‖S.Θ om a x.1‖ₑ ^ 2 with hT
  -- finite on the fundamental domain
  have base : ∀ b : Base S.R (S.k + 1), ∀ᵐ om ∂S.m.restrict (S.X (!S.i)),
      ∑' g : Side S.Γ S.i, ‖S.Θ om a fun i => g * b.1.1 i‖ₑ ^ 2 < ⊤ := by
    intro b
    obtain ⟨B, hB, C', h⟩ := S.Fr.exists_integrals_mean S.k b.1.1
    have h1 := h (S.m.restrict (S.X (!S.i))) (S.pw z) (S.smooth_pw z)
      (fun m y => (S.jMeas_pw z).at_point m y) C fun w _ => hC w
    have e : ∀ om (g : Side S.Γ S.i), ‖S.Θ om a fun i => g * b.1.1 i‖ₑ =
        ‖S.c₁.integrals (S.pw z om) (S.k + 1) fun i => g * b.1.1 i‖ₑ := by
      intro om g
      rw [ha, Θ_eq, enorm_mul, enorm_isgn, one_mul]
    refine ae_lt_top (measurable_tsum_ennreal fun g =>
      (S.measurable_Θ a _).enorm.pow_const 2) (ne_top_of_le_ne_top ?_ (le_trans ?_ h1))
    · exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
    · exact le_of_eq (lintegral_congr fun om => tsum_congr fun g => by rw [e])
  have onX : ∀ᵐ om ∂S.m.restrict (S.X (!S.i)), T om ≠ ⊤ := by
    filter_upwards [ae_all_iff.2 base] with om hω
    have e : T om = ∑ b : Base S.R (S.k + 1),
        ∑' g : Side S.Γ S.i, ‖S.Θ om a fun i => g * b.1.1 i‖ₑ ^ 2 := by
      rw [hT]
      change ∑' x : Tup S.R (S.k + 2), ‖S.Θ om a x.1‖ₑ ^ 2 = _
      rw [← (split S.R (S.k + 1)).tsum_eq fun x => ‖S.Θ om a x.1‖ₑ ^ 2,
        ENNReal.tsum_prod', ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      exact tsum_congr fun g => by
        rw [tsum_fintype]
        rfl
    rw [e]
    exact (ENNReal.sum_lt_top.2 fun b _ => hω b).ne
  -- invariance
  have inv : ∀ (g : Side S.Γ S.i), ∀ om ∈ S.good, T (g • om) = T om := by
    intro g om hω
    rw [hT]
    change ∑' x : Tup S.R (S.k + 2), ‖S.Θ (g • om) a x.1‖ₑ ^ 2 =
      ∑' x : Tup S.R (S.k + 2), ‖S.Θ om a x.1‖ₑ ^ 2
    rw [← (tact S.R g⁻¹ (S.k + 2)).tsum_eq fun x => ‖S.Θ om a x.1‖ₑ ^ 2]
    exact tsum_congr fun x => by
      rw [S.Θ_smul a hω]
      rfl
  have all : ∀ᵐ om ∂S.m, om ∈ S.good → T om ≠ ⊤ := by
    set Q : Set Ω := {om | om ∈ S.good ∧ T om = ⊤} with hQ
    have key : ∀ (g : Side S.Γ S.i) (om : Ω), om ∈ Q → g • om ∈ Q := fun g om h =>
      ⟨(S.good_g g om).2 h.1, (inv g om h.1).trans h.2⟩
    have h0 : S.m Q = 0 := by
      refine S.fdX.measure_zero_of_invariant _ (fun g => ?_) ?_
      · change (fun om : Ω => g • om) '' Q = Q
        refine Set.Subset.antisymm (Set.image_subset_iff.2 (key g)) fun om h => ?_
        exact ⟨g⁻¹ • om, key _ _ h, smul_inv_smul g om⟩
      · have h := ae_iff.1 onX
        rw [Measure.restrict_apply' (S.hX _).measurableSet] at h
        refine measure_mono_null (fun om hω => ?_) h
        exact ⟨fun hne => hne hω.1.2, hω.2⟩
    refine ae_iff.2 (measure_mono_null (fun om hω => ?_) h0)
    rw [Set.mem_setOf_eq, Classical.not_imp, not_not] at hω
    exact hω
  filter_upwards [all, S.ae_good] with om h hω
  have e : ∀ x : Tup S.R (S.k + 2), S.geo.pulled om z x = S.Θ om a x.1 := fun x =>
    S.pulled_eq om z x
  refine memL2_iff.2 ?_
  have h2 : ∑' x, ‖S.geo.pulled om z x‖ₑ ^ 2 ≠ ⊤ := by
    have e2 : ∑' x, ‖S.geo.pulled om z x‖ₑ ^ 2 = T om := tsum_congr fun x => by rw [e]
    rw [e2]
    exact h hω
  refine (ENNReal.summable_toReal h2).congr fun x => ?_
  rw [ENNReal.toReal_pow, toReal_enorm]

set_option maxHeartbeats 2000000 in
/-- **Step 4**: a closed decaying form is a limit of pullbacks and exact forms. -/
theorem approx (P : Domain S.c S.𝓗.vol) (a : V K n → Form (V K n) (S.k + 1))
    (ha : ContDiff ℝ ∞ a) (hcl : ∀ y, extDeriv a y = 0) (haD : Decaying S.𝓗 a) :
    Approx (Γ := S.Γ) S.𝓗 S.i (fun w₀ => S.F w₀)
      ((S.m.restrict (S.X (!S.i))).prod S.𝓗.vol) a := by
  classical
  intro ε hε
  haveI : SigmaFinite S.m := S.hc.sigmaFinite
  set ν := S.m.restrict (S.X (!S.i)) with hν
  haveI : IsFiniteMeasure ν := ⟨by
    rw [hν, Measure.restrict_apply_univ]
    exact (S.hX _).measure_ne_top.lt_top⟩
  letI : Fintype (Base S.R (S.k + 1)) := Fintype.ofFinite _
  set A : Graded (V K n) := Lib.Taut.single (S.k + 1) a with hA
  have As : Smooth A := smooth_single ha
  have AD : Whitney.D A = 0 := D_single hcl
  have Ak : A (S.k + 1) = a := Lib.Taut.single_self _ _
  have hdec : (latticeFrame S.h𝓗 S.c).Decays A (S.k + 1) := decays_of_decaying S.h𝓗 P haD
  -- the cocycle of the integrals
  have hξm : Memℓp (fun x : Tup S.R (S.k + 2) => S.c₁.J A (S.k + 1) x.1) 2 := by
    refine memL2_iff.2 ((split S.R (S.k + 1)).summable_iff.1 ?_)
    set S0 : Finset (Fin (S.k + 2) → Side S.Γ S.i) :=
      (univ : Finset (Base S.R (S.k + 1))).image fun b => b.1.1 with hS0
    obtain ⟨B, hB, C, hC, h⟩ := S.Fr.exists_integrals_bound S.k S0
    obtain ⟨s, hs, hsa⟩ := hdec B hB
    have hsum : Summable fun p : Side S.Γ S.i × Base S.R (S.k + 1) => (C * (s p.1 : ℝ)) ^ 2 := by
      have h1 : Summable fun g : Side S.Γ S.i => (C * (s g : ℝ)) ^ 2 := by
        refine (hs.mul_left (C ^ 2)).congr fun g => ?_
        rw [mul_pow]
      have h2 : Summable fun _ : Base S.R (S.k + 1) => (1 : ℝ) := Summable.of_finite
      refine (h1.mul_of_nonneg h2 (fun _ => sq_nonneg _) fun _ => zero_le_one).congr fun p => ?_
      rw [mul_one]
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_) hsum
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    change ‖(isgn (S.k + 1) : ℂ) * S.c₁.integrals A (S.k + 1) (fun i => p.1 * p.2.1.1 i)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_isgn, one_mul]
    exact h A As p.1 (s p.1) (s p.1).2 (fun w hw => hsa p.1 w hw) p.2.1.1
      (mem_image_of_mem _ (mem_univ p.2))
  set ξ : L2 (Tup S.R (S.k + 2)) := ⟨_, hξm⟩ with hξ
  have ξv : ∀ x : Tup S.R (S.k + 2), ξ x = S.c₁.J A (S.k + 1) x.1 := fun _ => rfl
  have ξc : dop S.R (S.k + 2) ξ = 0 := by
    refine lp.ext (funext fun t => ?_)
    rw [dop_cdelta S.R (S.k + 1) ξ t]
    have e : cdelta (ext0 S.R ξ) t.1 = cdelta (S.c₁.J A (S.k + 1)) t.1 := by
      unfold cdelta
      refine sum_congr rfl fun j _ => ?_
      have h := rips_comp S.R t.2 j.succAbove
      rw [ext0_val S.R ξ ⟨_, h⟩]
      rfl
    rw [e, S.c₁.delta_J As, AD]
    change (isgn (S.k + 1 + 1) : ℂ) * S.c₁.integrals 0 (S.k + 1 + 1) t.1 = 0
    rw [S.c₁.integrals_zero, mul_zero]
  -- the dense set of target cocycles
  haveI := separable_L2 (Tup (nerve S.c₂) (S.k + 2))
  set Z : Set (L2 (Tup (nerve S.c₂) (S.k + 2))) := {z | dop (nerve S.c₂) (S.k + 2) z = 0} with hZ
  have Zsep : TopologicalSpace.SeparableSpace Z :=
    (TopologicalSpace.IsSeparable.of_separableSpace Z).separableSpace
  obtain ⟨D0, hD0c, hD0d⟩ := TopologicalSpace.exists_countable_dense Z
  set D1 : Set (L2 (Tup (nerve S.c₂) (S.k + 2))) := Subtype.val '' D0 with hD1
  set D : Set (L2 (Tup (nerve S.c₂) (S.k + 2))) :=
    ⋃ t : Side S.Γ (!S.i), tr (nerve S.c₂) t (S.k + 2) '' D1 with hD
  have hDc : D.Countable := Set.countable_iUnion fun t => (hD0c.image _).image _
  have D1Z : ∀ z ∈ D1, dop (nerve S.c₂) (S.k + 2) z = 0 := by
    rintro z ⟨y, -, rfl⟩
    exact y.2
  have hDZ : ∀ z ∈ D, dop (nerve S.c₂) (S.k + 2) z = 0 := by
    intro z hz
    obtain ⟨t, y, hy, rfl⟩ := Set.mem_iUnion.1 hz
    rw [dop_tr (nerve S.c₂) t (S.k + 1), D1Z y hy, _root_.map_zero]
  have hDh : ∀ t : Side S.Γ (!S.i), ∀ z ∈ D, tr (nerve S.c₂) t (S.k + 2) z ∈ D := by
    intro t z hz
    obtain ⟨s, y, hy, rfl⟩ := Set.mem_iUnion.1 hz
    refine Set.mem_iUnion.2 ⟨t * s, y, hy, ?_⟩
    refine lp.ext (funext fun u => ?_)
    rw [tr_apply', tr_apply', tr_apply']
    exact congrArg _ (Subtype.ext (funext fun i => by
      change (t * s)⁻¹ * u.1 i = s⁻¹ * (t⁻¹ * u.1 i)
      rw [mul_inv_rev, mul_assoc]))
  have hDd : ∀ z, dop (nerve S.c₂) (S.k + 2) z = 0 → z ∈ closure D := by
    intro z hz
    have h1 : (⟨z, hz⟩ : Z) ∈ closure D0 := hD0d _
    have h2 := map_mem_closure (t := D1) continuous_subtype_val h1
      fun y hy => Set.mem_image_of_mem _ hy
    have sub : D1 ⊆ D := by
      intro y hy
      refine Set.mem_iUnion.2 ⟨1, y, hy, ?_⟩
      refine lp.ext (funext fun u => ?_)
      rw [tr_apply']
      exact congrArg _ (Subtype.ext (funext fun i => by
        change (1 : Side S.Γ (!S.i))⁻¹ * u.1 i = u.1 i
        rw [inv_one, one_mul]))
    exact closure_mono sub h2
  have hDm : ∀ z ∈ D, ∀ᵐ om ∂S.m, Memℓp (S.geo.pulled om z) 2 := fun z _ => S.memL2_pulled P z
  have dens := S.geo.density D S.fdX S.fdY (S.hX _).measure_ne_top (S.hX _).measure_ne_top hDc
    hDh hDZ hDd hDm
  -- the candidates
  haveI := separable_L2 (Tup S.R (S.k + 1))
  set U0 : ℕ → L2 (Tup S.R (S.k + 1)) := TopologicalSpace.denseSeq _ with hU0
  set U : ℕ → L2 (Tup S.R (S.k + 1)) := fun m => Nat.casesOn m 0 U0 with hU
  set Q : ℕ → ℂ := TopologicalSpace.denseSeq ℂ with hQ
  haveI : Countable D := hDc.to_subtype
  let Cand := ℕ × (Σ r : ℕ, Fin r → ℕ × D)
  haveI : Nonempty Cand := ⟨(0, ⟨0, Fin.elim0⟩)⟩
  obtain ⟨en, hen⟩ := exists_surjective_nat Cand
  set enm : ℕ → Cand := fun m => Nat.casesOn m (0, ⟨0, Fin.elim0⟩) en with henm
  set val : Ω → ℕ → L2 (Tup S.R (S.k + 2)) := fun om m =>
    ξ - (dop S.R (S.k + 1) (U (enm m).1) +
      ∑ j : Fin (enm m).2.1, Q ((enm m).2.2 j).1 • S.geo.Th om ((enm m).2.2 j).2.1) with hval
  have val0 : ∀ om, val om 0 = ξ := by
    intro om
    change ξ - (dop S.R (S.k + 1) 0 + ∑ j : Fin 0, _) = ξ
    rw [_root_.map_zero, Fin.sum_univ_zero, add_zero, sub_zero]
  have valm : ∀ m, StronglyMeasurable fun om => val om m := by
    intro m
    refine stronglyMeasurable_const.sub (stronglyMeasurable_const.add ?_)
    exact Finset.stronglyMeasurable_fun_sum _ fun j _ =>
      (S.geo.measurable_Th _).const_smul (Q ((enm m).2.2 j).1)
  have close : ∀ᵐ om ∂S.m, ∀ δ : ℝ, 0 < δ → ∃ m, ‖val om m‖ < δ := by
    filter_upwards [dens] with om hω δ hδ
    have h := hω ξ ξc
    obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.1 h (δ / 2) (half_pos hδ)
    rw [SetLike.mem_coe, Submodule.span_union, Submodule.mem_sup] at hy
    obtain ⟨v, hv, w, hw, rfl⟩ := hy
    rw [← ContinuousLinearMap.coe_coe, ← LinearMap.coe_range, Submodule.span_eq] at hv
    obtain ⟨u, rfl⟩ := hv
    have himg : S.geo.Th om '' D = (fun z : D => S.geo.Th om z.1) '' Set.univ := by
      rw [Set.image_univ, Set.image_eq_range]
    rw [himg, Finsupp.mem_span_image_iff_linearCombination] at hw
    obtain ⟨l, -, rfl⟩ := hw
    set r := l.support.card with hr
    set zs : Fin r → D := fun j => (l.support.equivFin.symm j).1 with hzs
    set f : L2 (Tup S.R (S.k + 1)) × (Fin r → ℂ) → L2 (Tup S.R (S.k + 2)) :=
      fun p => dop S.R (S.k + 1) p.1 + ∑ j, p.2 j • S.geo.Th om (zs j).1 with hf
    have fc : Continuous f := by
      refine ((dop S.R (S.k + 1)).continuous.comp continuous_fst).add
        (continuous_finsetSum _ fun j _ => ?_)
      exact ((continuous_apply j).comp continuous_snd).smul continuous_const
    have fy : f (u, fun j => l (zs j)) =
        (dop S.R (S.k + 1) u) + linearCombination ℂ (fun z : D => S.geo.Th om z.1) l := by
      rw [hf]
      change _ + ∑ j, l (zs j) • S.geo.Th om (zs j).1 = _
      congr 1
      rw [linearCombination_apply, Finsupp.sum, ← l.support.sum_coe_sort]
      exact (Equiv.sum_comp l.support.equivFin.symm
        fun z : l.support => l z.1 • S.geo.Th om z.1.1)
    have dr : DenseRange (Prod.map U0 (Pi.map fun _ : Fin r => Q)) :=
      (TopologicalSpace.denseRange_denseSeq _).prodMap
        (DenseRange.piMap fun _ => TopologicalSpace.denseRange_denseSeq ℂ)
    obtain ⟨q, hq⟩ := dr.exists_mem_open
      (s := {p | dist (f p) (f (u, fun j => l (zs j))) < δ / 2})
      (isOpen_lt (fc.dist continuous_const) continuous_const)
      ⟨(u, fun j => l (zs j)), by
        rw [Set.mem_setOf_eq, dist_self]
        exact half_pos hδ⟩
    obtain ⟨m, hm⟩ := hen (q.1 + 1, ⟨r, fun j => (q.2 j, zs j)⟩)
    refine ⟨m + 1, ?_⟩
    have e : val om (m + 1) = ξ - f (Prod.map U0 (Pi.map fun _ : Fin r => Q) q) := by
      have e1 : enm (m + 1) = (q.1 + 1, ⟨r, fun j => (q.2 j, zs j)⟩) := hm
      simp only [hval]
      rw [e1]
      rfl
    rw [e, ← dist_eq_norm]
    have h1 : dist (f (Prod.map U0 (Pi.map fun _ : Fin r => Q) q)) (f (u, fun j => l (zs j))) <
        δ / 2 := hq
    have hyd' : dist ξ (f (u, fun j => l (zs j))) < δ / 2 := by
      rw [fy]
      exact hyd
    rw [dist_comm] at h1
    exact (dist_triangle _ (f (u, fun j => l (zs j))) _).trans_lt
      ((add_lt_add hyd' h1).trans_eq (add_halves δ))
  -- the constants
  set D' := closure P.D with hD'
  have D'c : IsCompact D' := P.compact
  obtain ⟨CW, hCW⟩ := whit_sq_sum S.Fr S.R (S.k + 1) D'c
  set vD : ℝ≥0∞ := S.𝓗.vol D' with hvD
  haveI : IsLocallyFiniteMeasure S.𝓗.vol := IsLocallyFiniteMeasure.withDensity_ofReal
    (ContinuousLinearMap.continuous_det.comp S.𝓗.L_cont)
  have vDtop : vD ≠ ⊤ := D'c.measure_lt_top.ne
  set Kc : ℝ≥0∞ := vD * CW * (ν Set.univ + ENNReal.ofReal (‖ξ‖ ^ 2)) with hKc
  have Ktop : Kc ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top vDtop ENNReal.coe_ne_top)
    (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)
  obtain ⟨r', hr', hr'K⟩ := ENNReal.exists_nnreal_pos_mul_lt Ktop
    (show ε ^ 2 ≠ 0 from pow_ne_zero 2 hε.ne')
  set δ : ℝ := √(r' : ℝ) with hδ
  have δ0 : 0 < δ := Real.sqrt_pos.2 (NNReal.coe_pos.2 hr')
  have δsq : ENNReal.ofReal (δ ^ 2) = r' := by
    rw [hδ, Real.sq_sqrt r'.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  -- the first good candidate
  have ex : ∀ om, ∃ m, ‖val om m‖ < δ ∨ ∀ j, ¬‖val om j‖ < δ := by
    intro om
    by_cases h : ∃ m, ‖val om m‖ < δ
    · exact h.imp fun _ => Or.inl
    · exact ⟨0, Or.inr fun j hj => h ⟨j, hj⟩⟩
  set N : Ω → ℕ := fun om => Nat.find (ex om) with hN
  have mlt : ∀ m, MeasurableSet {om | ‖val om m‖ < δ} := fun m =>
    measurableSet_lt (valm m).norm.measurable measurable_const
  have Nm : Measurable N := by
    refine measurable_find ex fun m => ?_
    have e : {om | ‖val om m‖ < δ ∨ ∀ j, ¬‖val om j‖ < δ} =
        {om | ‖val om m‖ < δ} ∪ ⋂ j, {om | ‖val om j‖ < δ}ᶜ := by
      ext om
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_iInter, Set.mem_compl_iff]
    rw [e]
    exact (mlt m).union (MeasurableSet.iInter fun j => (mlt j).compl)
  obtain ⟨M, hM⟩ : ∃ M, ν {om | M < N om} < r' := by
    have h := tendsto_measure_iInter_atTop (μ := ν) (s := fun M => {om | M < N om})
      (fun M => (measurableSet_lt measurable_const Nm).nullMeasurableSet)
      (fun i j hij om (h : j < N om) => lt_of_le_of_lt hij h) ⟨0, measure_ne_top _ _⟩
    have e : (⋂ M, {om | M < N om}) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun om h => ?_
      exact lt_irrefl (N om) (show N om < N om from Set.mem_iInter.1 h (N om))
    rw [e, measure_empty] at h
    exact (h.eventually (gt_mem_nhds (ENNReal.coe_pos.2 hr'))).exists
  set sel : Ω → ℕ := fun om => if N om ≤ M then N om else 0 with hsel
  have selm : Measurable sel :=
    Measurable.ite (measurableSet_le Nm measurable_const) Nm measurable_const
  have selM : ∀ om, sel om ≤ M := by
    intro om
    simp only [hsel]
    split
    · assumption
    · exact Nat.zero_le _
  -- the invariant selection
  set Pr : Ω → ℕ → Prop := fun om m => ∃ g : Side S.Γ S.i, g • om ∈ S.X (!S.i) ∧ sel (g • om) = m
    with hPr
  have ex2 : ∀ om, ∃ m, Pr om m ∨ (m = 0 ∧ ∀ j, ¬Pr om j) := by
    intro om
    by_cases h : ∃ m, Pr om m
    · exact h.imp fun _ => Or.inl
    · exact ⟨0, Or.inr ⟨rfl, fun j hj => h ⟨j, hj⟩⟩⟩
  set σ : Ω → ℕ := fun om => Nat.find (ex2 om) with hσ
  have mPr : ∀ m, MeasurableSet {om | Pr om m} := by
    intro m
    have e : {om | Pr om m} = ⋃ g : Side S.Γ S.i,
        (fun om : Ω => g • om) ⁻¹' (S.X (!S.i) ∩ {om | sel om = m}) := by
      ext om
      simp only [hPr, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_inter_iff]
    rw [e]
    exact MeasurableSet.iUnion fun g => (((S.hX _).measurableSet.inter
      (selm (measurableSet_singleton m))).preimage (measurable_const_smul g))
  have σm : Measurable σ := by
    refine measurable_find ex2 fun m => ?_
    have e : {om | Pr om m ∨ (m = 0 ∧ ∀ j, ¬Pr om j)} =
        {om | Pr om m} ∪ ({_ω : Ω | m = 0} ∩ ⋂ j, {om | Pr om j}ᶜ) := by
      ext om
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff]
    rw [e]
    exact (mPr m).union ((MeasurableSet.const _).inter
      (MeasurableSet.iInter fun j => (mPr j).compl))
  have σM : ∀ om, σ om ≤ M := by
    intro om
    rcases Nat.find_spec (ex2 om) with ⟨g, -, h⟩ | ⟨h, -⟩
    · change Nat.find (ex2 om) ≤ M
      rw [← h]
      exact selM _
    · change Nat.find (ex2 om) ≤ M
      rw [h]
      exact Nat.zero_le _
  have σinv : ∀ (g : Side S.Γ S.i) (om : Ω), σ (g • om) = σ om := by
    intro g om
    have h : Pr (g • om) = Pr om := by
      funext m
      refine propext ⟨?_, ?_⟩
      · rintro ⟨h, h1, h2⟩
        rw [← mul_smul] at h1 h2
        exact ⟨h * g, h1, h2⟩
      · rintro ⟨h, h1, h2⟩
        refine ⟨h * g⁻¹, ?_, ?_⟩
        · rwa [mul_smul, inv_smul_smul]
        · rwa [mul_smul, inv_smul_smul]
    simp only [hσ]
    congr 1
    funext m
    rw [h]
  have σsel : ∀ᵐ om ∂ν, σ om = sel om := by
    have h1 : ∀ᵐ om ∂ν, om ∈ S.X (!S.i) := ae_restrict_mem (S.hX _).measurableSet
    filter_upwards [h1, ae_restrict_of_ae S.ae_X] with om hω hu
    have h1ω : (1 : Side S.Γ S.i) • om ∈ S.X (!S.i) := by rwa [one_smul]
    have key : ∀ m, Pr om m ↔ m = sel om := by
      intro m
      refine ⟨?_, fun h => ⟨1, h1ω, by rw [one_smul, h]⟩⟩
      rintro ⟨g, hg, h⟩
      rw [hu.unique hg h1ω, one_smul] at h
      exact h.symm
    rcases Nat.find_spec (ex2 om) with h | ⟨-, h⟩
    · exact (key _).1 h
    · exact absurd ((key _).2 rfl) (h _)
  -- the error cochain
  set er : Ω → L2 (Tup S.R (S.k + 2)) := fun om => val om (σ om) with her
  set uu : Ω → L2 (Tup S.R (S.k + 1)) := fun om => U (enm (σ om)).1 with huu
  have coefm : ∀ (m : ℕ) (x : Tup S.R (S.k + 2)), Measurable fun om => val om m x := fun m x =>
    measurable_coeff (valm m) x
  have erm : ∀ x : Fin (S.k + 2) → Side S.Γ S.i, Measurable fun om => ext0 S.R (er om) x := by
    intro x
    by_cases h : Rips S.R x
    · have e : (fun om => ext0 S.R (er om) x) = fun om => val om (σ om) ⟨x, h⟩ :=
        funext fun om => ext0_val S.R (er om) ⟨x, h⟩
      rw [e]
      exact (measurable_from_prod_countable_right (f := fun p : ℕ × Ω => val p.2 p.1 ⟨x, h⟩)
        fun m => coefm m _).comp (σm.prodMk measurable_id)
    · have e : (fun om => ext0 S.R (er om) x) = fun _ => 0 := funext fun om => by
        unfold ext0
        rw [dif_neg h]
      rw [e]
      exact measurable_const
  have uum : ∀ x : Fin (S.k + 1) → Side S.Γ S.i, Measurable fun om => ext0 S.R (uu om) x :=
    fun x => (measurable_from_nat (f := fun m => ext0 S.R (U (enm m).1) x)).comp σm
  -- the target forms and coefficients
  let T := Σ m : Fin (M + 1), Fin (enm m.1).2.1 × Bool
  set z' : T → L2 (Tup (nerve S.c₂) (S.k + 2)) := fun t =>
    cond t.2.2 (Complex.I • ((enm t.1.1).2.2 t.2.1).2.1) ((enm t.1.1).2.2 t.2.1).2.1 with hz'
  set co : T → ℝ := fun t =>
    cond t.2.2 (Q ((enm t.1.1).2.2 t.2.1).1).im (Q ((enm t.1.1).2.2 t.2.1).1).re with hco
  set fc : T → Ω → ℝ := fun t om => if σ om = t.1.1 then co t else 0 with hfc
  have z'c : ∀ t, dop (nerve S.c₂) (S.k + 2) (z' t) = 0 := by
    intro t
    have h := hDZ _ ((enm t.1.1).2.2 t.2.1).2.2
    simp only [hz']
    cases t.2.2
    · exact h
    · rw [cond_true, map_smul, h, smul_zero]
  have fcm : ∀ t, Measurable (fc t) := fun t =>
    Measurable.ite (σm (measurableSet_singleton _)) measurable_const measurable_const
  have fcb : ∀ t om, |fc t om| ≤ |co t| := by
    intro t om
    simp only [hfc]
    split
    · exact le_rfl
    · rw [abs_zero]
      exact abs_nonneg _
  have fcinv : ∀ t (g : Side S.Γ S.i) om, fc t (g • om) = fc t om := by
    intro t g om
    simp only [hfc, σinv]
  set b : Ω → Graded (V K n) := fun om => A + ∑ t : T, (-fc t om) • S.pw (z' t) om with hb
  have bs : ∀ om, Smooth (b om) := fun om =>
    As.add (Smooth.sum _ fun t _ => (S.smooth_pw _ _).smul _)
  have bD : ∀ om, Whitney.D (b om) = 0 := by
    intro om
    simp only [hb]
    rw [D_add As (Smooth.sum _ fun t _ => (S.smooth_pw _ _).smul _), AD, zero_add,
      D_sum _ fun t _ => (S.smooth_pw _ _).smul _]
    refine sum_eq_zero fun t _ => ?_
    have h : Whitney.D (S.pw (z' t) om) = 0 := by
      unfold pw
      rw [D_pullG (S.F_smooth om) (S.smooth_W _), S.D_W _ (z'c t)]
      funext m w
      ext v
      rfl
    rw [D_smul, h]
    funext m w
    ext v
    change (-fc t om) • (0 : ℂ) = 0
    exact smul_zero _
  have bm : ∀ (m : ℕ) (y : V K n), StronglyMeasurable fun om => b om m y := by
    intro m y
    have e : (fun om => b om m y) = fun om => A m y + ∑ t : T, (-fc t om) • S.pw (z' t) om m y := by
      funext om
      simp only [hb, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    rw [e]
    refine stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum _ fun t _ => ?_)
    exact (fcm t).neg.stronglyMeasurable.smul
      ((S.jMeas_pw (z' t)).at_point m y)
  have bj : JMeas b := by
    intro m
    have e : (fun p : Ω × V K n => b p.1 m p.2) = fun p =>
        A m p.2 + ∑ t : T, (-fc t p.1) • S.pw (z' t) p.1 m p.2 := by
      funext p
      simp only [hb, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    rw [e]
    refine (jMeas_const A As m).add (Finset.stronglyMeasurable_fun_sum _ fun t _ => ?_)
    exact ((fcm t).neg.comp measurable_fst).stronglyMeasurable.smul (S.jMeas_pw (z' t) m)
  have bk : ∀ om y, b om (S.k + 1) y =
      a y + ∑ t : T, (-fc t om) • S.pw (z' t) om (S.k + 1) y := by
    intro om y
    simp only [hb, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Ak]
  -- the integrals of the error form
  have pulled_sum : ∀ (om : Ω) (x : Tup S.R (S.k + 2)),
      (∑ t : T, (fc t om : ℂ) * S.geo.pulled om (z' t) x) =
        ∑ j : Fin (enm (σ om)).2.1, Q ((enm (σ om)).2.2 j).1 *
          S.geo.pulled om ((enm (σ om)).2.2 j).2.1 x := by
    intro om x
    set m0 : Fin (M + 1) := ⟨σ om, Nat.lt_succ_of_le (σM om)⟩ with hm0
    rw [Fintype.sum_sigma, Finset.sum_eq_single m0]
    · rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_bool]
      have e1 : fc ⟨m0, j, true⟩ om = (Q ((enm (σ om)).2.2 j).1).im := if_pos rfl
      have e2 : fc ⟨m0, j, false⟩ om = (Q ((enm (σ om)).2.2 j).1).re := if_pos rfl
      have e3 : z' ⟨m0, j, true⟩ = Complex.I • ((enm (σ om)).2.2 j).2.1 := rfl
      have e4 : z' ⟨m0, j, false⟩ = ((enm (σ om)).2.2 j).2.1 := rfl
      rw [e1, e2, e3, e4, S.pulled_smul_I]
      conv_rhs => rw [← Complex.re_add_im (Q ((enm (σ om)).2.2 j).1)]
      ring
    · intro m _ hm
      refine sum_eq_zero fun p _ => ?_
      have e : fc ⟨m, p⟩ om = 0 := if_neg fun h => hm (Fin.ext h.symm)
      rw [e, Complex.ofReal_zero, zero_mul]
    · exact fun h => absurd (mem_univ _) h
  have good : ∀ᵐ om ∂S.m, om ∈ S.good ∧ ∀ z ∈ D, Memℓp (S.geo.pulled om z) 2 :=
    S.ae_good.and ((ae_ball_iff hDc).2 hDm)
  have Jb : ∀ᵐ om ∂ν, ∀ x : Tup S.R (S.k + 2), S.c₁.J (b om) (S.k + 1) x.1 =
      er om x + cdelta (ext0 S.R (uu om)) x.1 := by
    filter_upwards [ae_restrict_of_ae good] with om hω x
    have e1 : S.c₁.integrals (b om) (S.k + 1) x.1 = S.c₁.integrals A (S.k + 1) x.1 +
        ∑ t : T, (-fc t om) • S.c₁.integrals (S.pw (z' t) om) (S.k + 1) x.1 := by
      simp only [hb]
      rw [S.c₁.integrals_add _ _ As (Smooth.sum _ fun t _ => (S.smooth_pw _ _).smul _),
        S.c₁.integrals_sum _ _ _ _ fun t => S.smooth_pw _ _]
    have e2 : S.c₁.J (b om) (S.k + 1) x.1 = ξ x - ∑ t : T, (fc t om : ℂ) *
        S.geo.pulled om (z' t) x := by
      unfold Cover.J
      rw [e1, mul_add, Finset.mul_sum, ξv]
      unfold Cover.J
      rw [sub_eq_add_neg, ← sum_neg_distrib]
      congr 1
      refine sum_congr rfl fun t _ => ?_
      rw [S.pulled_eq, Θ_eq, Complex.real_smul]
      push_cast
      ring
    have e3 : ∑ j : Fin (enm (σ om)).2.1, Q ((enm (σ om)).2.2 j).1 *
        S.geo.pulled om ((enm (σ om)).2.2 j).2.1 x =
        (∑ j : Fin (enm (σ om)).2.1,
          Q ((enm (σ om)).2.2 j).1 • S.geo.Th om ((enm (σ om)).2.2 j).2.1 :
            L2 (Tup S.R (S.k + 2))) x := by
      rw [lp.coeFn_sum, Finset.sum_apply]
      refine sum_congr rfl fun j _ => ?_
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        S.geo.Th_apply (hω.2 _ ((enm (σ om)).2.2 j).2.2)]
    have e4 : cdelta (ext0 S.R (uu om)) x.1 = dop S.R (S.k + 1) (uu om) x :=
      (dop_cdelta S.R S.k (uu om) x).symm
    rw [e2, pulled_sum, e3, e4]
    have e5 : er om = ξ - (dop S.R (S.k + 1) (uu om) + ∑ j : Fin (enm (σ om)).2.1,
        Q ((enm (σ om)).2.2 j).1 • S.geo.Th om ((enm (σ om)).2.2 j).2.1) := rfl
    rw [e5, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add, Pi.add_apply]
    ring
  -- the homotopy
  set κ : ℝ := sgn S.k * isgn (S.k + 1) with hκ
  have κ1 : |κ| = 1 := by rw [hκ, abs_mul, abs_sgn, abs_isgn, one_mul]
  set We : Ω → Field (V K n) (S.k + 1) := fun om =>
    S.c₁.whit (S.k + 1) (ext0 S.R (er om)) (S.k + 1) with hWe
  set W1' : Ω → Field (V K n) (S.k + 1) := fun om =>
    S.c₁.whit (S.k + 1) (S.c₁.integrals (b om) (S.k + 1)) (S.k + 1) with hW1
  set W2 : Ω → Field (V K n) (S.k + 1) := fun om =>
    S.c₁.whit (S.k + 1) (cdelta (ext0 S.R (uu om))) (S.k + 1) with hW2
  set h : Ω → Field (V K n) S.k := fun om y =>
    S.c₁.homo (S.k + 1) (b om) S.k y - κ • S.c₁.whit S.k (ext0 S.R (uu om)) S.k y with hh
  set dh : Ω → Field (V K n) (S.k + 1) := fun om y =>
    b om (S.k + 1) y + sgn S.k • W1' om y - κ • W2 om y with hdh
  have hs : ∀ om, ContDiff ℝ ∞ (h om) := fun om =>
    (S.c₁.contDiff_homo (S.k + 1) (bs om) S.k).sub
      ((S.c₁.smooth_whit S.k _ S.k).const_smul κ)
  have dhe : ∀ om y, extDeriv (h om) y = dh om y := by
    intro om y
    have h1 : extDeriv (S.c₁.homo (S.k + 1) (b om) S.k) y =
        b om (S.k + 1) y + sgn S.k • W1' om y := S.c₁.global_homotopy (bs om) (bD om) S.k y
    have h2 : extDeriv (S.c₁.whit S.k (ext0 S.R (uu om)) S.k) y = W2 om y :=
      congrFun (congrFun (S.c₁.D_whit S.k (ext0 S.R (uu om))) (S.k + 1)) y
    have d1 : DifferentiableAt ℝ (S.c₁.homo (S.k + 1) (b om) S.k) y :=
      (S.c₁.contDiff_homo (S.k + 1) (bs om) S.k).differentiable (by simp) y
    have d2 : DifferentiableAt ℝ (S.c₁.whit S.k (ext0 S.R (uu om)) S.k) y :=
      (S.c₁.smooth_whit S.k _ S.k).differentiable (by simp) y
    simp only [hdh]
    rw [← h1, ← h2]
    simp only [extDeriv, hh]
    rw [fderiv_fun_sub d1 (d2.fun_const_smul κ), fderiv_fun_const_smul d2]
    change alternatizeUncurryFinCLM ℝ (V K n) ℂ _ = _
    rw [map_sub, map_smul]
    rfl
  have dhW : ∀ᵐ om ∂ν, ∀ y, dh om y = b om (S.k + 1) y + κ • We om y := by
    filter_upwards [Jb] with om hω y
    have e : W1' om = fun w => isgn (S.k + 1) • (W2 om w + We om w) := by
      set d : (Fin (S.k + 2) → Side S.Γ S.i) → ℂ := fun x =>
        S.c₁.integrals (b om) (S.k + 1) x - (isgn (S.k + 1) : ℂ) *
          (cdelta (ext0 S.R (uu om)) x + ext0 S.R (er om) x) with hd
      have d0 : S.c₁.whit (S.k + 1) d = 0 := by
        refine whit_vanish S.c₁ _ _ fun x hx => ?_
        have hR := S.rips_nerve hx
        have h1 := hω ⟨x, hR⟩
        have h2 : ext0 S.R (er om) x = er om ⟨x, hR⟩ := ext0_val S.R (er om) ⟨x, hR⟩
        simp only [hd]
        rw [h2, add_comm (cdelta _ x), ← h1]
        unfold Cover.J
        rw [← mul_assoc, isgn_mul_self, one_mul, sub_self]
      have h3 := S.c₁.whit_sum (S.k + 1) (univ : Finset (Fin 3))
        ![isgn (S.k + 1), isgn (S.k + 1), 1]
        ![cdelta (ext0 S.R (uu om)), ext0 S.R (er om), d]
        (S.c₁.integrals (b om) (S.k + 1)) (fun x => by
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hd, Complex.ofReal_one]
          ring)
      funext w
      simp only [hW1, hW2, hWe]
      rw [h3]
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, d0, Pi.add_apply, Pi.smul_apply,
        Pi.zero_apply, smul_zero, add_zero, smul_add]
      try exact (congrArg _ (smul_zero _)).trans (add_zero _)
    simp only [hdh]
    rw [e]
    simp only [hκ]
    rw [smul_add, smul_add, ← mul_smul, ← mul_smul]
    abel
  -- the cut off forms
  have hrep : ∀ y : V K n, ∃ g : S.Γ, ∃ z ∈ D', y = g • z := fun y => by
    obtain ⟨g, z, hz, h⟩ := P.exists_rep y
    exact ⟨g, z, subset_closure hz, h⟩
  have hDA : IsCompact (Metric.cthickening 1 D') := D'c.cthickening
  obtain ⟨C4, hC4, h4⟩ := (latticeFrame S.h𝓗 S.c).exists_dbump_bound D' hDA hrep
  obtain ⟨Tn, hTn⟩ : ∃ Tn : ℕ → Finset S.Γ, ∀ g : S.Γ, ∀ᶠ m in atTop, g ∈ Tn m := by
    haveI : Nonempty S.Γ := ⟨1⟩
    obtain ⟨en', he'⟩ := exists_surjective_nat S.Γ
    refine ⟨fun m => (range m).image en', fun g => ?_⟩
    obtain ⟨j, hj⟩ := he' g
    filter_upwards [eventually_gt_atTop j] with m hm
    exact mem_image.2 ⟨j, mem_range.2 hm, hj⟩
  set η : ℕ → Ω → Field (V K n) S.k := fun m om y => bump S.c (Tn m) y • h om y with hη
  have ηs : ∀ m om, ContDiff ℝ ∞ (η m om) := fun m om => (contDiff_bump (Tn m)).smul (hs om)
  let comp : ∀ {j : ℕ}, Field (V K n) j → V K n → (V K n [⋀^Fin j]→L[ℝ] ℂ) := fun {j} w y =>
    (w y).compContinuousLinearMap ((S.𝓗.L y).symm : V K n →L[ℝ] V K n)
  have hcomp : ∀ {j : ℕ} (w : Field (V K n) j) (y : V K n), comp w y =
      (w y).compContinuousLinearMap ((S.𝓗.L y).symm : V K n →L[ℝ] V K n) := fun _ _ => rfl
  set Zf : ℕ → Ω → Field (V K n) (S.k + 1) := fun m om y =>
    alternatizeUncurryFin ((fderiv ℝ (bump S.c (Tn m)) y).smulRight (h om y)) with hZf
  have dη : ∀ m om y, extDeriv (η m om) y = Zf m om y + bump S.c (Tn m) y • dh om y := by
    intro m om y
    have d1 : DifferentiableAt ℝ (bump S.c (Tn m)) y :=
      (contDiff_bump (Tn m)).differentiable (by simp) y
    have d2 : DifferentiableAt ℝ (h om) y := (hs om).differentiable (by simp) y
    have e : fderiv ℝ (η m om) y = bump S.c (Tn m) y • fderiv ℝ (h om) y +
        (fderiv ℝ (bump S.c (Tn m)) y).smulRight (h om y) := fderiv_fun_smul d1 d2
    refine Eq.trans ?_ (congrArg (fun x => Zf m om y + bump S.c (Tn m) y • x) (dhe om y))
    change alternatizeUncurryFinCLM ℝ (V K n) ℂ (fderiv ℝ (η m om) y) = _
    rw [e, map_add, map_smul]
    exact add_comm _ _
  set r : ℕ → Ω → V K n → (V K n [⋀^Fin (S.k + 1)]→L[ℝ] ℂ) := fun m om y =>
    comp (b om (S.k + 1)) y - comp (extDeriv (η m om)) y with hr
  -- joint measurability
  have sm : ∀ {j : ℕ} (w : Ω → Field (V K n) j),
      (StronglyMeasurable fun p : Ω × V K n => w p.1 p.2) →
      StronglyMeasurable fun p : Ω × V K n => comp (w p.1) p.2 := by
    intro j w hw
    exact (continuous_formComp j).comp_stronglyMeasurable
      (hw.prodMk ((continuous_symm S.𝓗.L_cont).comp_stronglyMeasurable
        measurable_snd.stronglyMeasurable))
  have homoj : JMeas fun om => S.c₁.homo (S.k + 1) (b om) := jMeas_homo S.c₁ _ bs bj
  have wuj : JMeas fun om => S.c₁.whit S.k (ext0 S.R (uu om)) := jMeas_whit S.c₁ _ uum
  have wej : JMeas fun om => S.c₁.whit (S.k + 1) (ext0 S.R (er om)) := jMeas_whit S.c₁ _ erm
  have w1j : JMeas fun om => S.c₁.whit (S.k + 1) (S.c₁.integrals (b om) (S.k + 1)) := by
    refine jMeas_whit S.c₁ _ fun x => ?_
    have e : (fun om => S.c₁.integrals (b om) (S.k + 1) x) = fun om =>
        S.c₁.integrals A (S.k + 1) x +
          ∑ t : T, (-fc t om) • S.c₁.integrals (S.pw (z' t) om) (S.k + 1) x := by
      funext om
      simp only [hb]
      rw [S.c₁.integrals_add _ _ As (Smooth.sum _ fun t _ => (S.smooth_pw _ _).smul _),
        S.c₁.integrals_sum _ _ _ _ fun t => S.smooth_pw _ _]
    rw [e]
    refine measurable_const.add (Finset.measurable_fun_sum _ fun t _ => (fcm t).neg.smul ?_)
    have e2 : (fun om => S.c₁.integrals (S.pw (z' t) om) (S.k + 1) x) = fun om =>
        (isgn (S.k + 1) : ℂ) * S.Θ om (ext0 (nerve S.c₂) (z' t)) x := by
      funext om
      rw [Θ_eq, ← mul_assoc, isgn_mul_self, one_mul]
    rw [e2]
    exact measurable_const.mul (S.measurable_Θ _ _)
  have w2j : JMeas fun om => S.c₁.whit (S.k + 1) (cdelta (ext0 S.R (uu om))) := by
    refine jMeas_whit S.c₁ _ fun x => ?_
    exact Finset.measurable_fun_sum _ fun j _ => measurable_const.mul (uum _)
  have hj : StronglyMeasurable fun p : Ω × V K n => h p.1 p.2 :=
    (homoj S.k).sub ((wuj S.k).const_smul κ)
  have dhj : StronglyMeasurable fun p : Ω × V K n => dh p.1 p.2 :=
    ((bj (S.k + 1)).add ((w1j (S.k + 1)).const_smul (sgn S.k))).sub
      ((w2j (S.k + 1)).const_smul κ)
  have Zj : ∀ m, StronglyMeasurable fun p : Ω × V K n => Zf m p.1 p.2 := by
    intro m
    have h1 : StronglyMeasurable fun p : Ω × V K n => fderiv ℝ (bump S.c (Tn m)) p.2 :=
      ((contDiff_bump (c := S.c) (Tn m)).continuous_fderiv (by simp)).comp_stronglyMeasurable
        measurable_snd.stronglyMeasurable
    have h3 : Continuous fun q : (V K n →L[ℝ] ℝ) × (V K n [⋀^Fin S.k]→L[ℝ] ℂ) =>
        q.1.smulRight q.2 := continuous_smulRight_alt
    exact ((alternatizeUncurryFinCLM ℝ (V K n) ℂ (n := S.k)).continuous.comp
      h3).comp_stronglyMeasurable (h1.prodMk hj)
  have dηj : ∀ m, StronglyMeasurable fun p : Ω × V K n => extDeriv (η m p.1) p.2 := by
    intro m
    have e : (fun p : Ω × V K n => extDeriv (η m p.1) p.2) = fun p =>
        Zf m p.1 p.2 + bump S.c (Tn m) p.2 • dh p.1 p.2 := funext fun p => dη m p.1 p.2
    rw [e]
    exact (Zj m).add (((contDiff_bump (c := S.c) (Tn m)).continuous.comp_stronglyMeasurable
      measurable_snd.stronglyMeasurable).smul dhj)
  have rj : ∀ m, StronglyMeasurable fun p : Ω × V K n => r m p.1 p.2 := fun m =>
    (sm (fun om => b om (S.k + 1)) (bj _)).sub (sm (fun om => extDeriv (η m om)) (dηj m))
  -- the dominating function
  set G : Ω → V K n → ℝ≥0 := fun om y =>
    ‖comp (b om (S.k + 1)) y‖₊ + ‖comp (We om) y‖₊ +
      Real.toNNReal ((S.k + 1) * C4) * ‖comp (S.c₁.homo (S.k + 1) (b om) S.k) y‖₊ +
      Real.toNNReal ((S.k + 1) * C4) *
        ‖comp (S.c₁.whit S.k (ext0 S.R (uu om)) S.k) y‖₊ with hG
  have bound : ∀ m, ∀ᵐ om ∂ν, ∀ y, ‖r m om y‖₊ ≤ G om y := by
    intro m
    filter_upwards [dhW] with om hω y
    set Z := (Zf m om y).compContinuousLinearMap
      ((S.𝓗.L y).symm : V K n →L[ℝ] V K n) with hZ
    have e : r m om y = (1 - bump S.c (Tn m) y) • comp (b om (S.k + 1)) y -
        (bump S.c (Tn m) y * κ) • comp (We om) y - Z := by
      simp only [hr, hcomp, hZ]
      rw [dη, hω]
      ext v
      simp only [compContinuousLinearMap_apply, ContinuousAlternatingMap.sub_apply,
        ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, sub_smul,
        one_smul, smul_add, mul_smul]
      abel
    have hh1 : ‖comp (h om) y‖ ≤ ‖comp (S.c₁.homo (S.k + 1) (b om) S.k) y‖ +
        ‖comp (S.c₁.whit S.k (ext0 S.R (uu om)) S.k) y‖ := by
      have e : comp (h om) y = comp (S.c₁.homo (S.k + 1) (b om) S.k) y -
          κ • comp (S.c₁.whit S.k (ext0 S.R (uu om)) S.k) y := by
        ext v
        rfl
      rw [e]
      exact norm_sub_smul_alt _ _ κ1
    have hZle : ‖Z‖ ≤ (S.k + 1) * C4 * ‖comp (h om) y‖ := by
      have e : Z = alternatizeUncurryFin (((fderiv ℝ (bump S.c (Tn m)) y).comp
          ((S.𝓗.L y).symm : V K n →L[ℝ] V K n)).smulRight (comp (h om) y)) := by
        ext v
        change alternatizeUncurryFin ((fderiv ℝ (bump S.c (Tn m)) y).smulRight (h om y))
          (fun j => (S.𝓗.L y).symm (v j)) = _
        rw [alternatizeUncurryFin_apply, alternatizeUncurryFin_apply]
        rfl
      rw [e, mul_assoc]
      refine (norm_alternatizeUncurryFin_smulRight_le _ _).trans ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h4 (Tn m) y)
        (norm_nonneg _)) (by positivity)
    have b0 := bump_nonneg (c := S.c) (Tn m) y
    have b1 := bump_le_one (c := S.c) (Tn m) y
    have c0 : (0 : ℝ) ≤ (S.k + 1) * C4 := mul_nonneg (by positivity) hC4
    rw [← NNReal.coe_le_coe]
    simp only [hG, NNReal.coe_add, NNReal.coe_mul, coe_nnnorm, Real.coe_toNNReal _ c0]
    rw [e]
    exact norm_cut_alt _ _ _ b0 b1 κ1 c0 hZle hh1
  -- square means of the four terms
  let μV : Measure (V K n) := S.𝓗.vol
  letI : MeasurableSpace S.Γ := ⊤
  haveI : MeasurableConstSMul S.Γ (V K n) := ⟨fun g => (S.c.smooth g).continuous.measurable⟩
  haveI : SMulInvariantMeasure S.Γ (V K n) μV :=
    ⟨fun g _ hs => (P.invariant g).measure_preimage hs.nullMeasurableSet⟩
  have fdV : IsFundamentalDomain S.Γ P.D μV :=
    Dim.isFundamentalDomain_of_ae μV P.measurable (ae_of_all _ P.unique)
  have prod_le : ∀ (f : Ω × V K n → ℝ≥0∞), Measurable f → ∀ Cf : ℝ≥0∞,
      (∀ y ∈ D', ∫⁻ om, ∑' g : S.Γ, f (om, g • y) ∂ν ≤ Cf) →
      ∫⁻ p, f p ∂(ν.prod μV) ≤ Cf * vD := by
    intro f hf Cf hb
    rw [lintegral_prod_symm f hf.aemeasurable,
      fdV.lintegral_eq_tsum'' fun y => ∫⁻ om, f (om, y) ∂ν]
    have mg : ∀ g : S.Γ, Measurable fun y => ∫⁻ om, f (om, g • y) ∂ν := fun g =>
      (hf.lintegral_prod_left').comp (measurable_const_smul g)
    rw [← lintegral_tsum fun g => (mg g).aemeasurable]
    have h1 : ∀ y ∈ P.D, ∑' g : S.Γ, ∫⁻ om, f (om, g • y) ∂ν ≤ Cf := by
      intro y hy
      have mf : ∀ g : S.Γ, Measurable fun om => f (om, g • y) := fun g =>
        hf.comp (measurable_id.prodMk measurable_const)
      rw [← lintegral_tsum fun g => (mf g).aemeasurable]
      exact hb y (subset_closure hy)
    refine (setLIntegral_mono' P.measurable h1).trans ?_
    rw [setLIntegral_const]
    exact mul_le_mul_right (measure_mono subset_closure) _
  -- the four bounds
  have compm : ∀ {j : ℕ} (w : Ω → Field (V K n) j),
      (StronglyMeasurable fun p : Ω × V K n => w p.1 p.2) →
      ∀ y : V K n, Measurable fun om => ‖comp (w om) y‖₊ := by
    intro j w hw y
    exact measurable_nnnorm_alt (fun p : Ω × V K n => comp (w p.1) p.2) (sm w hw) y
  have bbound : ∀ B : Set (V K n), IsCompact B → ∃ C : ℝ≥0, ∀ w ∈ B,
      ∫⁻ om, ∑' g : S.Γ, (‖comp (b om (S.k + 1)) (g • w)‖₊ : ℝ≥0∞) ^ 2 ∂ν ≤ C := by
    intro B hB
    obtain ⟨s, hs, hsa⟩ := hdec B hB
    choose Cp hCp using fun t : T => S.pull_bound P (z' t)
    set SA : ℝ≥0∞ := ∑' g : S.Γ, (s g : ℝ≥0∞) ^ 2 with hSA
    have SAtop : SA ≠ ⊤ := by
      have e : SA = ∑' g : S.Γ, ENNReal.ofReal ((s g : ℝ) ^ 2) := tsum_congr fun g => by
        rw [ENNReal.ofReal_pow (s g).coe_nonneg, ENNReal.ofReal_coe_nnreal]
      rw [e]
      exact hs.tsum_ofReal_ne_top
    set Cq : Option T → ℝ≥0∞ := fun o => Option.elim o (SA * ν Set.univ)
      (fun t => (‖co t‖₊ : ℝ≥0∞) ^ 2 * Cp t) with hCq
    set tot : ℝ≥0∞ := Fintype.card (Option T) * ∑ o, Cq o with htot
    have tottop : tot ≠ ⊤ := by
      refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.sum_ne_top.2 fun o _ => ?_)
      cases o with
      | none => exact ENNReal.mul_ne_top SAtop (measure_ne_top _ _)
      | some t =>
        exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) ENNReal.coe_ne_top
    refine ⟨tot.toNNReal, fun w hw => ?_⟩
    rw [ENNReal.coe_toNNReal tottop]
    set q : Option T → Ω → S.Γ → ℝ≥0 := fun o om g => Option.elim o ‖comp a (g • w)‖₊
      (fun t => ‖co t‖₊ * ‖comp (S.pw (z' t) om (S.k + 1)) (g • w)‖₊) with hq
    refine lint_sq_le ν _ q (fun o g => ?_) (ae_of_all _ fun om g => ?_) Cq fun o => ?_
    · cases o with
      | none => exact measurable_const
      | some t =>
        exact measurable_const.mul (compm (fun om => S.pw (z' t) om (S.k + 1))
          (S.jMeas_pw _ _) _)
    · rw [Fintype.sum_option]
      have e : comp (b om (S.k + 1)) (g • w) = comp a (g • w) +
          ∑ t : T, (-fc t om) • comp (S.pw (z' t) om (S.k + 1)) (g • w) := by
        ext v
        simp only [hcomp, compContinuousLinearMap_apply, ContinuousAlternatingMap.add_apply,
          ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, bk]
      rw [e]
      refine nnnorm_add_sum_alt _ _ (fun t => -fc t om) (fun t => ‖co t‖₊) fun t => ?_
      rw [nnnorm_neg, ← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm, Real.norm_eq_abs,
        Real.norm_eq_abs]
      exact fcb t om
    · cases o with
      | none =>
        have h1 : ∑' g : S.Γ, (‖comp a (g • w)‖₊ : ℝ≥0∞) ^ 2 ≤ SA := by
          refine ENNReal.tsum_le_tsum fun g => pow_le_pow_left' (ENNReal.coe_le_coe.2 ?_) 2
          have h := hsa g w hw
          have e : (latticeFrame S.h𝓗 S.c).nz A (S.k + 1) (g • w) = comp a (g • w) := by
            unfold Frame.nz
            rw [Ak]
            rfl
          rw [e] at h
          exact h
        refine (lintegral_mono fun _ => h1).trans ?_
        rw [lintegral_const]
        exact le_rfl
      | some t =>
        have e : ∀ om, ∑' g : S.Γ, (q (some t) om g : ℝ≥0∞) ^ 2 = (‖co t‖₊ : ℝ≥0∞) ^ 2 *
            ∑' g : Side S.Γ S.i,
              ‖(latticeFrame S.h𝓗 S.c).nz (S.pw (z' t) om) (S.k + 1) (g • w)‖ₑ ^ 2 := by
          intro om
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun g => by
            rw [show q (some t) om g = ‖co t‖₊ *
              ‖comp (S.pw (z' t) om (S.k + 1)) (g • w)‖₊ from rfl, ENNReal.coe_mul, mul_pow]
            rfl
        rw [lintegral_congr e, lintegral_const_mul' _ _
          (ENNReal.pow_ne_top ENNReal.coe_ne_top)]
        exact mul_le_mul_right (hCp t w) _
  obtain ⟨Bh, hBh, Ch, hCh⟩ := S.Fr.exists_homo_mean S.k D'c
  obtain ⟨Cb, hCb⟩ := bbound Bh hBh
  obtain ⟨Cb', hCb'⟩ := bbound D' D'c
  obtain ⟨Cu, hCu⟩ := whit_sq_sum S.Fr S.R S.k D'c
  set Um : ℝ := ∑ j ∈ range (M + 1), ‖U (enm j).1‖ with hUm
  have uub : ∀ om, ‖uu om‖ ≤ Um := fun om =>
    Finset.single_le_sum (f := fun j => ‖U (enm j).1‖) (fun _ _ => norm_nonneg _)
      (mem_range.2 (Nat.lt_succ_of_le (σM om)))
  have homob : ∀ y ∈ D', ∫⁻ om, ∑' g : S.Γ,
      (‖comp (S.c₁.homo (S.k + 1) (b om) S.k) (g • y)‖₊ : ℝ≥0∞) ^ 2 ∂ν ≤ Ch * Cb := by
    intro y hy
    exact hCh ν b bs bm Cb (fun w hw => hCb w hw) y hy
  have wub : ∀ y ∈ D', ∫⁻ om, ∑' g : S.Γ,
      (‖comp (S.c₁.whit S.k (ext0 S.R (uu om)) S.k) (g • y)‖₊ : ℝ≥0∞) ^ 2 ∂ν ≤
      Cu * ENNReal.ofReal (Um ^ 2) * ν Set.univ := by
    intro y hy
    refine (lintegral_mono (g := fun _ => (Cu : ℝ≥0∞) * ENNReal.ofReal (Um ^ 2))
      fun om => ?_).trans_eq (lintegral_const _)
    exact (hCu (uu om) y hy).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg _) (uub om) 2)) _)
  -- the error term
  have erb : ∀ᵐ om ∂ν, ENNReal.ofReal (‖er om‖ ^ 2) ≤ ENNReal.ofReal (δ ^ 2) +
      {om | M < N om}.indicator (fun _ => ENNReal.ofReal (‖ξ‖ ^ 2)) om := by
    filter_upwards [σsel, ae_restrict_of_ae close] with om h1 h2
    have e : er om = val om (sel om) := by
      simp only [her, h1]
    by_cases h : N om ≤ M
    · have e2 : sel om = N om := if_pos h
      have h3 : ‖val om (N om)‖ < δ := by
        rcases Nat.find_spec (ex om) with h4 | h4
        · exact h4
        · obtain ⟨j, hj⟩ := h2 δ δ0
          exact absurd hj (h4 j)
      rw [e, e2]
      exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h3.le 2)).trans
        (self_le_add_right _ _)
    · have e2 : sel om = 0 := if_neg h
      have h3 : om ∈ {om | M < N om} := not_le.1 h
      rw [e, e2, val0, Set.indicator_of_mem h3]
      exact self_le_add_left _ _
  have eri : ∫⁻ om, ENNReal.ofReal (‖er om‖ ^ 2) ∂ν ≤
      ENNReal.ofReal (δ ^ 2) * (ν Set.univ + ENNReal.ofReal (‖ξ‖ ^ 2)) := by
    refine (lintegral_mono_ae erb).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const,
      lintegral_indicator_const (measurableSet_lt measurable_const Nm), mul_add]
    refine add_le_add le_rfl ?_
    rw [mul_comm]
    refine mul_le_mul_left ?_ _
    rw [δsq]
    exact hM.le
  have web : ∀ y ∈ D', ∫⁻ om, ∑' g : S.Γ, (‖comp (We om) (g • y)‖₊ : ℝ≥0∞) ^ 2 ∂ν ≤
      CW * (ENNReal.ofReal (δ ^ 2) * (ν Set.univ + ENNReal.ofReal (‖ξ‖ ^ 2))) := by
    intro y hy
    refine (lintegral_mono (g := fun om => (CW : ℝ≥0∞) * ENNReal.ofReal (‖er om‖ ^ 2))
      fun om => hCW (er om) y hy).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact mul_le_mul_right eri _
  -- measurability on the product
  have pm : ∀ {j : ℕ} (w : Ω → Field (V K n) j),
      (StronglyMeasurable fun p : Ω × V K n => w p.1 p.2) →
      Measurable fun p : Ω × V K n => ‖comp (w p.1) p.2‖₊ := fun w hw =>
    measurable_nnnorm_joint_alt (fun p : Ω × V K n => comp (w p.1) p.2) (sm w hw)
  have Gm : Measurable fun p : Ω × V K n => G p.1 p.2 := by
    refine (((pm (fun om => b om (S.k + 1)) (bj _)).add (pm We (wej _))).add
      (measurable_const.mul (pm (fun om => S.c₁.homo (S.k + 1) (b om) S.k) (homoj _)))).add
      (measurable_const.mul
        (pm (fun om => S.c₁.whit S.k (ext0 S.R (uu om)) S.k) (wuj _)))
  have Gfin : ∫⁻ p, (G p.1 p.2 : ℝ≥0∞) ^ 2 ∂(ν.prod μV) ≠ ⊤ := by
    set c5 : ℝ≥0 := Real.toNNReal ((S.k + 1) * C4) with hc5
    set Cq : Fin 4 → ℝ≥0∞ := ![(Cb' : ℝ≥0∞),
      CW * (ENNReal.ofReal (δ ^ 2) * (ν Set.univ + ENNReal.ofReal (‖ξ‖ ^ 2))),
      (c5 : ℝ≥0∞) ^ 2 * (Ch * Cb),
      (c5 : ℝ≥0∞) ^ 2 * (Cu * ENNReal.ofReal (Um ^ 2) * ν Set.univ)] with hCq
    have Cqtop : ∀ o, Cq o ≠ ⊤ := by
      intro o
      fin_cases o
      · exact ENNReal.coe_ne_top
      · exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩))
      · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
          (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
      · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
          (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
            (measure_ne_top _ _))
    set tot : ℝ≥0∞ := Fintype.card (Fin 4) * ∑ o, Cq o with htot
    have tottop : tot ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.sum_ne_top.2 fun o _ => Cqtop o)
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top tottop vDtop)
      (prod_le _ (Gm.coe_nnreal_ennreal.pow_const 2) tot fun y hy => ?_)
    set q : Fin 4 → Ω → S.Γ → ℝ≥0 := fun o om g =>
      ![‖comp (b om (S.k + 1)) (g • y)‖₊, ‖comp (We om) (g • y)‖₊,
        c5 * ‖comp (S.c₁.homo (S.k + 1) (b om) S.k) (g • y)‖₊,
        c5 * ‖comp (S.c₁.whit S.k (ext0 S.R (uu om)) S.k) (g • y)‖₊] o with hq
    have scale : ∀ (w : Ω → S.Γ → ℝ≥0) (C : ℝ≥0∞),
        ∫⁻ om, ∑' g, (w om g : ℝ≥0∞) ^ 2 ∂ν ≤ C →
        ∫⁻ om, ∑' g, ((c5 * w om g : ℝ≥0) : ℝ≥0∞) ^ 2 ∂ν ≤ (c5 : ℝ≥0∞) ^ 2 * C := by
      intro w C hw
      have e : ∀ om, ∑' g, ((c5 * w om g : ℝ≥0) : ℝ≥0∞) ^ 2 =
          (c5 : ℝ≥0∞) ^ 2 * ∑' g, (w om g : ℝ≥0∞) ^ 2 := by
        intro om
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun g => by rw [ENNReal.coe_mul, mul_pow]
      rw [lintegral_congr e, lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top)]
      exact mul_le_mul_right hw _
    refine lint_sq_le ν _ q (fun o g => ?_) (ae_of_all _ fun om g => ?_) Cq fun o => ?_
    · fin_cases o
      · exact compm (fun om => b om (S.k + 1)) (bj _) _
      · exact compm We (wej _) _
      · exact measurable_const.mul
          (compm (fun om => S.c₁.homo (S.k + 1) (b om) S.k) (homoj _) _)
      · exact measurable_const.mul
          (compm (fun om => S.c₁.whit S.k (ext0 S.R (uu om)) S.k) (wuj _) _)
    · rw [Fin.sum_univ_four]
      exact le_rfl
    · fin_cases o
      · exact hCb' y hy
      · exact web y hy
      · exact scale _ _ (homob y hy)
      · exact scale _ _ (wub y hy)
  -- the limit
  have Wefin : ∫⁻ p, (‖comp (We p.1) p.2‖₊ : ℝ≥0∞) ^ 2 ∂(ν.prod μV) < ε ^ 2 := by
    refine (prod_le _ ((pm We (wej _)).coe_nnreal_ennreal.pow_const 2) _ web).trans_lt ?_
    have e : (CW : ℝ≥0∞) * (ENNReal.ofReal (δ ^ 2) *
        (ν Set.univ + ENNReal.ofReal (‖ξ‖ ^ 2))) * vD = r' * Kc := by
      rw [δsq, hKc]
      ring
    rw [e]
    exact hr'K
  have lim : ∀ᵐ p ∂(ν.prod μV), Tendsto (fun m => (‖r m p.1 p.2‖₊ : ℝ≥0∞) ^ 2) atTop
      (𝓝 ((‖comp (We p.1) p.2‖₊ : ℝ≥0∞) ^ 2)) := by
    have h1 : ∀ᵐ p ∂(ν.prod μV), ∀ y, dh p.1 y = b p.1 (S.k + 1) y + κ • We p.1 y :=
      Measure.quasiMeasurePreserving_fst.ae dhW
    filter_upwards [h1] with p hp
    refine tendsto_const_nhds.congr' ?_
    have hy : IsCompact (Metric.closedBall p.2 1) := isCompact_closedBall p.2 1
    have h2 : ∀ᶠ m in atTop, S.c.near _ hy ⊆ Tn m := by
      have := (Finset.eventually_all (S.c.near _ hy)).2 fun g _ => hTn g
      filter_upwards [this] with m hm g hg using hm g hg
    filter_upwards [h2] with m hm
    have h3 : bump S.c (Tn m) =ᶠ[𝓝 p.2] fun _ => (1 : ℝ) := by
      filter_upwards [Metric.closedBall_mem_nhds p.2 one_pos] with v hv
      exact S.c.sum_φ hy hm hv
    have h5 : bump S.c (Tn m) p.2 = 1 := h3.self_of_nhds
    have h6 : fderiv ℝ (bump S.c (Tn m)) p.2 = 0 := by rw [h3.fderiv_eq, fderiv_fun_const]
    have h7 : Zf m p.1 p.2 = 0 := by
      have e : (0 : V K n →L[ℝ] ℝ).smulRight (h p.1 p.2) = 0 := by
        ext u v
        simp
      simp only [hZf]
      rw [h6, e]
      exact _root_.map_zero (alternatizeUncurryFinCLM ℝ (V K n) ℂ)
    have e : r m p.1 p.2 = -(κ • comp (We p.1) p.2) := by
      simp only [hr, hcomp]
      rw [dη, h5, h7, zero_add, one_smul, hp]
      ext v
      simp only [compContinuousLinearMap_apply, ContinuousAlternatingMap.sub_apply,
        ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.neg_apply]
      abel
    rw [e]
    exact congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞) ^ 2) (nnnorm_neg_smul_alt _ κ1).symm
  have dct := tendsto_lintegral_of_dominated_convergence (μ := ν.prod μV)
    (F := fun m p => (‖r m p.1 p.2‖₊ : ℝ≥0∞) ^ 2)
    (f := fun p => (‖comp (We p.1) p.2‖₊ : ℝ≥0∞) ^ 2) (fun p => (G p.1 p.2 : ℝ≥0∞) ^ 2)
    (fun m => (measurable_nnnorm_joint_alt (fun p : Ω × V K n => r m p.1 p.2)
      (rj m)).coe_nnreal_ennreal.pow_const 2)
    (fun m => by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (bound m)] with p hp
      exact pow_le_pow_left' (ENNReal.coe_le_coe.2 (hp p.2)) 2)
    Gfin lim
  obtain ⟨m, hm⟩ := (dct.eventually (gt_mem_nhds Wefin)).exists
  have final : eLpNorm (fun p : Ω × V K n => r m p.1 p.2) 2 (ν.prod μV) < ε := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (rj m).aestronglyMeasurable]
    have e : (∫⁻ p, ‖r m p.1 p.2‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(ν.prod μV)) <
        ε ^ (2 : ℝ) := by
      rw [ENNReal.toReal_ofNat]
      simp only [ENNReal.rpow_two]
      exact hm
    have h := ENNReal.rpow_lt_rpow e (z := 1 / 2) (by norm_num)
    rw [← ENNReal.rpow_mul] at h
    norm_num at h ⊢
    exact h
  -- assembly
  set te := (Fintype.equivFin T).symm with hte
  refine ⟨Fintype.card T, fun t => fc (te t), fun t => S.form (z' (te t)), η m,
    fun t => fcm _, fun t => ⟨_, fcb (te t)⟩, fun t γ hγ om => ?_, fun t => ?_,
    fun om => ηs m om, fun om => ?_, ?_, ?_⟩
  · have e : γ = inSide S.i (side S.i γ) := inSide_of_side S.i hγ
    rw [e]
    exact fcinv (te t) (side S.i γ) om
  · obtain ⟨B, hB⟩ := S.poincare P (z' (te t))
    exact ⟨S.smooth_W _ _, S.form_closed _ (z'c _), B, hB⟩
  · refine HasCompactSupport.intro (hasCompactSupport_bump (c := S.c) (Tn m)) fun y hy => ?_
    change bump S.c (Tn m) y • h om y = 0
    rw [image_eq_zero_of_notMem_tsupport hy]
    ext v
    simp
  · exact (sm (fun om => extDeriv (η m om)) (dηj m)).aestronglyMeasurable
  · have e : (fun p : Ω × V K n => normz S.𝓗 a p.2 -
        ∑ t, fc (te t) p.1 • normz S.𝓗 (pull (S.F p.1) (S.form (z' (te t)))) p.2 -
        normz S.𝓗 (extDeriv (η m p.1)) p.2) = fun p => r m p.1 p.2 := by
      funext p
      rw [Equiv.sum_comp te fun t => fc t p.1 •
        normz S.𝓗 (pull (S.F p.1) (S.form (z' t))) p.2]
      have e1 : comp (b p.1 (S.k + 1)) p.2 = normz S.𝓗 a p.2 -
          ∑ t : T, fc t p.1 • normz S.𝓗 (pull (S.F p.1) (S.form (z' t))) p.2 := by
        ext v
        simp only [hcomp, normz, compContinuousLinearMap_apply,
          ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.sum_apply,
          ContinuousAlternatingMap.smul_apply, bk, ContinuousAlternatingMap.add_apply,
          sub_eq_add_neg, ← sum_neg_distrib, neg_smul]
        rfl
      simp only [hr]
      rw [e1]
      rfl
    rw [e]
    exact final

end Setting

end RankOneMERigidity.Lib.Pull
