/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Pullback.Lattice

/-!
# The target forms of nerve cochains and their pullbacks

The Whitney form of a square summable cocycle of the nerve is closed with bounded Poincaré series,
and its pullbacks by the natural maps are square integrable in mean.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

namespace RankOneMERigidity.Lib.Whitney

open Finset MeasureTheory Lib.Pull
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [Group H] [MulAction H E] (c' : Cover H E)

theorem term_const0_zero {m : ℕ} (x : Fin (m + 1) → H) : c'.term x (Cover.const0 (E := E) 0) = 0 := by
  have e : Cover.const0 (E := E) 0 = 0 := by
    funext n w
    cases n with
    | zero =>
      ext v
      rfl
    | succ n => rfl
  have hE : ∀ l : List H, EW c'.φ l (0 : Graded E) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      change W1 c'.φ a (EW c'.φ l 0) = 0
      rw [ih]
      exact W1_zero _ a
  rw [e]
  unfold Cover.term
  rw [hE]
  exact M_zero _ _

/-- A Whitney form of a cochain which vanishes on the nerve is zero. -/
theorem whit_vanish (m : ℕ) (a : (Fin (m + 1) → H) → ℂ)
    (ha : ∀ x, Rips (nerve c') x → a x = 0) : c'.whit m a = 0 := by
  funext n w
  change ∑ᶠ x : Fin (m + 1) → H, c'.term x (Cover.const0 (a x)) n w = 0
  refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
  by_cases hx : Rips (nerve c') x
  · rw [ha x hx, term_const0_zero]
    rfl
  have hex : ∃ i, w ∉ x i • tsupport c'.χ := by
    by_contra h
    push Not at h
    exact hx fun i j => ⟨w, h i, h j⟩
  obtain ⟨i, hi⟩ := hex
  have hcl : IsClosed (x i • tsupport c'.χ) := by
    have e : x i • tsupport c'.χ = (fun z : E => (x i)⁻¹ • z) ⁻¹' tsupport c'.χ := by
      ext z
      exact Set.mem_smul_set_iff_inv_smul_mem
    rw [e]
    exact (isClosed_tsupport _).preimage (c'.smooth _).continuous
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hcl.isOpen_compl.mem_nhds hi)
  have hA : IsCompact (Metric.closedBall w r) := isCompact_closedBall w r
  have hn : x i ∉ c'.near _ hA := by
    rw [c'.mem_near]
    rintro ⟨z, hz, h0⟩
    exact hrU hz (Set.mem_smul_set_iff_inv_smul_mem.2 h0)
  exact (c'.term_eventually_zero (Cover.smooth_const0 _) hA hn
    (Metric.closedBall_mem_nhds w hr) n).self_of_nhds

end RankOneMERigidity.Lib.Whitney

namespace RankOneMERigidity.Lib.Pull

open Finset Finsupp MeasureTheory Filter Lib.Chains Lib.Whitney Lib.Taut Lib.Forms
open scoped ContDiff ENNReal NNReal Pointwise Topology

theorem dop_cdelta {G : Type} [Group G] (R : Sc G) (n : ℕ) (v : L2 (Tup R (n + 1)))
    (t : Tup R (n + 2)) : dop R (n + 1) v t = cdelta (ext0 R v) t.1 := by
  rw [dop_apply, bd_single, map_sum]
  unfold cdelta
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, ev_single, Complex.real_smul]
  push_cast
  rfl

/-- The square norm of a cochain bounds the sum over any injective family of tuples. -/
theorem tsum_ext0_le {G : Type} [Group G] (R : Sc G) {n : ℕ} (v : L2 (Tup R n)) {ι : Type*}
    (f : ι → Fin n → G) (hf : Function.Injective f) :
    ∑' i, ‖ext0 R v (f i)‖ₑ ^ 2 ≤ ENNReal.ofReal (‖v‖ ^ 2) := by
  refine (ENNReal.tsum_comp_le_tsum_of_injective hf
    (fun t => ‖ext0 R v t‖ₑ ^ 2)).trans (le_of_eq ?_)
  have hs : Function.support (fun t : Fin n → G => ‖ext0 R v t‖ₑ ^ 2) ⊆ {t | Rips R t} := by
    intro t ht
    by_contra h
    refine ht ?_
    have h0 : ext0 R v t = 0 := by
      exact dif_neg fun hh => h hh
    change ‖ext0 R v t‖ₑ ^ 2 = 0
    rw [h0, enorm_zero, zero_pow two_ne_zero]
  rw [← tsum_subtype_eq_of_support_subset hs, norm_sq_L2,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (summable_L2 v)]
  refine tsum_congr fun t => ?_
  change ‖ext0 R v (t : Tup R n).1‖ₑ ^ 2 = _
  rw [ext0_val, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- The square sum of a Whitney form along an orbit is bounded by the cochain. -/
theorem whit_sq_sum {G : Type} [Group G] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MulAction G V] {c : Cover G V} (F : Frame c) (R : Sc G) (m : ℕ)
    {D : Set V} (hD : IsCompact D) :
    ∃ C : ℝ≥0, ∀ v : L2 (Tup R (m + 1)), ∀ y ∈ D,
      ∑' g : G, ‖F.nz (c.whit m (ext0 R v)) m (g • y)‖ₑ ^ 2 ≤ C * ENNReal.ofReal (‖v‖ ^ 2) := by
  classical
  have hA : IsCompact (Metric.cthickening 1 D) := hD.cthickening
  obtain ⟨C, hC, h⟩ := F.exists_whit_bound m hA
  set N := Fintype.card (Fin (m + 1) → c.near _ hA) with hN
  set M : ℝ≥0∞ := ENNReal.ofReal C ^ 2 * (N * N) with hM
  have Mtop : M ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))
  refine ⟨M.toNNReal, fun v y hy => ?_⟩
  rw [ENNReal.coe_toNNReal Mtop]
  set a : (Fin (m + 1) → G) → ℂ := ext0 R v with ha
  have one : ∀ g : G, ‖F.nz (c.whit m a) m (g • y)‖ₑ ^ 2 ≤
      ENNReal.ofReal C ^ 2 * (N * ∑ x : Fin (m + 1) → c.near _ hA,
        ‖a fun i => g * (x i).1‖ₑ ^ 2) := by
    intro g
    have h1 : ‖F.nz (c.whit m a) m (g • y)‖ ≤
        C * ∑ x : Fin (m + 1) → c.near _ hA, ‖a fun i => g * (x i).1‖ := h a g y hy
    have h2 := (pow_le_pow_left₀ (norm_nonneg _) h1 2)
    rw [mul_pow] at h2
    have h3 := h2.trans (mul_le_mul_of_nonneg_left
      (sq_sum_le_card_mul_sum_sq (s := univ)
        (f := fun x : Fin (m + 1) → c.near _ hA => ‖a fun i => g * (x i).1‖)) (sq_nonneg C))
    rw [card_univ, ← hN] at h3
    have h4 := ENNReal.ofReal_le_ofReal h3
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_pow hC, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] at h4
    refine h4.trans_eq ?_
    congr 2
    refine sum_congr rfl fun x _ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine (ENNReal.tsum_le_tsum one).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hM, mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine (Finset.sum_le_sum fun x _ => ?_).trans_eq (by rw [sum_const, card_univ, ← hN, nsmul_eq_mul])
  refine tsum_ext0_le R v (fun g : G => fun i => g * (x i).1) fun g g' hg => ?_
  exact mul_right_cancel (congrFun hg 0)

open Deform
open scoped ChartAction

variable {K : Type} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
  [IsHypScalar K] [MeasurableSpace K] [BorelSpace K] {n : ℕ}

namespace Setting

variable {Ω : Type} [MeasurableSpace Ω] (S : Setting (K := K) (n := n) Ω)

/-- The Whitney forms of a cochain of the nerve of the target. -/
def W (z : L2 (Tup (nerve S.c₂) (S.k + 2))) : Graded (V K n) :=
  S.c₂.whit (S.k + 1) (ext0 (nerve S.c₂) z)

theorem smooth_W (z : L2 (Tup (nerve S.c₂) (S.k + 2))) : Smooth (S.W z) :=
  S.c₂.smooth_whit _ _

theorem D_W (z : L2 (Tup (nerve S.c₂) (S.k + 2))) (hz : dop (nerve S.c₂) (S.k + 2) z = 0) :
    Whitney.D (S.W z) = 0 := by
  unfold W
  rw [S.c₂.D_whit]
  refine whit_vanish S.c₂ _ _ fun x hx => ?_
  have h := dop_cdelta (nerve S.c₂) (S.k + 1) z ⟨x, hx⟩
  rw [hz] at h
  exact h.symm

/-- The target form. -/
def form (z : L2 (Tup (nerve S.c₂) (S.k + 2))) : V K n → Form (V K n) (S.k + 1) :=
  S.W z (S.k + 1)

theorem form_closed (z : L2 (Tup (nerve S.c₂) (S.k + 2)))
    (hz : dop (nerve S.c₂) (S.k + 2) z = 0) (y : V K n) : extDeriv (S.form z) y = 0 := by
  have h := congrFun (congrFun (S.D_W z hz) (S.k + 2)) y
  exact h

theorem poincare (P : Domain S.c S.𝓗.vol) (z : L2 (Tup (nerve S.c₂) (S.k + 2))) :
    ∃ B : ℝ≥0, ∀ y, ∑' t : S.Γ, ‖normz S.𝓗 (S.form z) (t • y)‖ₑ ^ 2 ≤ B := by
  obtain ⟨C, hC⟩ := whit_sq_sum (latticeFrame S.h𝓗 S.c) (nerve (sideCover S.c (!S.i)) :
    Sc S.Γ) (S.k + 1) P.compact
  set M : ℝ≥0∞ := C * ENNReal.ofReal (‖(show L2 (Tup (nerve (sideCover S.c (!S.i)) : Sc S.Γ)
    (S.k + 2)) from z)‖ ^ 2) with hM
  have Mtop : M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  refine ⟨M.toNNReal, fun y => ?_⟩
  rw [ENNReal.coe_toNNReal Mtop]
  obtain ⟨g₀, y₀, hy₀, rfl⟩ := P.exists_rep y
  have e : ∑' t : S.Γ, ‖normz S.𝓗 (S.form z) (t • g₀ • y₀)‖ₑ ^ 2 =
      ∑' g : S.Γ, ‖normz S.𝓗 (S.form z) (g • y₀)‖ₑ ^ 2 := by
    have h := (Equiv.mulRight g₀).tsum_eq
      (fun g : S.Γ => ‖normz S.𝓗 (S.form z) (g • y₀)‖ₑ ^ 2)
    rw [← h]
    exact tsum_congr fun t => by rw [Equiv.coe_mulRight, mul_smul]
  rw [e]
  exact hC z y₀ (subset_closure hy₀)

/-- The pulled back Whitney forms. -/
def pw (z : L2 (Tup (nerve S.c₂) (S.k + 2))) (om : Ω) : Graded (V K n) :=
  pullG (S.F om) (S.W z)

theorem smooth_pw (z : L2 (Tup (nerve S.c₂) (S.k + 2))) (om : Ω) : Smooth (S.pw z om) :=
  smooth_pullG (S.F_smooth om) (S.smooth_W z)

theorem jMeas_pw (z : L2 (Tup (nerve S.c₂) (S.k + 2))) : JMeas (S.pw z) :=
  jMeas_family S.F_smooth S.F_meas' (S.smooth_W z)

theorem sm_nz_pw (z : L2 (Tup (nerve S.c₂) (S.k + 2))) (m : ℕ) (w : V K n) :
    StronglyMeasurable fun om => (latticeFrame S.h𝓗 S.c).nz (S.pw z om) m w :=
  by
  have h : StronglyMeasurable fun om => S.pw z om m w :=
    (S.jMeas_pw z m).comp_measurable (measurable_id.prodMk measurable_const)
  unfold Frame.nz
  exact (continuous_compCLM
    (((latticeFrame S.h𝓗 S.c).L w).symm : V K n →L[ℝ] V K n)).comp_stronglyMeasurable h

theorem pw_smul (z : L2 (Tup (nerve S.c₂) (S.k + 2))) {om : Ω} (hω : om ∈ S.good)
    (g : Side S.Γ S.i) :
    S.pw z (g⁻¹ • om) = pullG (fun w : V K n => g • w) (S.pw z om) := by
  have e : S.F (g⁻¹ • om) = S.F om ∘ fun w : V K n => g • w := by
    funext w
    have h := S.family.f_g g⁻¹ om hω w
    rw [inv_inv] at h
    exact h
  unfold pw
  rw [e, pullG_pullG (S.F_smooth om) (S.c₁.smooth g)]

/-- The pullbacks are square summable along orbits, in mean over the fundamental domain. -/
theorem pull_bound (P : Domain S.c S.𝓗.vol) (z : L2 (Tup (nerve S.c₂) (S.k + 2))) :
    ∃ C : ℝ≥0, ∀ w : V K n, ∫⁻ om in S.X (!S.i), ∑' g : Side S.Γ S.i,
      ‖(latticeFrame S.h𝓗 S.c).nz (S.pw z om) (S.k + 1) (g • w)‖ₑ ^ 2 ∂S.m ≤ C := by
  classical
  obtain ⟨B, hB⟩ := S.poincare P z
  have hk : 3 ≤ S.k + 1 := Nat.succ_le_succ S.hk
  set K0 : ℝ := 2 * ((2 * S.𝓗.h) ^ (S.k + 1) * 2 ^ (S.k + 1 - 1) *
    ∑ j ∈ Finset.range (S.k + 1 + 1), ((S.k + 1).choose j : ℝ) *
      minorNorm j (ContinuousLinearMap.id ℝ (V K n))) with hK0
  set M : ℝ≥0∞ := ENNReal.ofReal K0 ^ 2 * (B * S.m (S.X S.i)) with hM
  have Mtop : M ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (S.hX _).measure_ne_top)
  refine ⟨M.toNNReal, fun w => ?_⟩
  rw [ENNReal.coe_toNNReal Mtop]
  set f : Ω → ℝ≥0∞ := fun om =>
    ‖(latticeFrame S.h𝓗 S.c).nz (S.pw z om) (S.k + 1) w‖ₑ ^ 2 with hf
  have fm : Measurable f := (S.sm_nz_pw z _ w).enorm.pow_const 2
  have step1 : ∫⁻ om in S.X (!S.i), ∑' g : Side S.Γ S.i,
      ‖(latticeFrame S.h𝓗 S.c).nz (S.pw z om) (S.k + 1) (g • w)‖ₑ ^ 2 ∂S.m ≤
      ∫⁻ om, f om ∂S.m := by
    rw [S.fdX.lintegral_eq_tsum' f,
      ← lintegral_tsum (f := fun (g : Side S.Γ S.i) om => f (g⁻¹ • om))
        fun g => (fm.comp (measurable_const_smul g⁻¹)).aemeasurable]
    refine lintegral_mono_ae (ae_restrict_of_ae ?_)
    filter_upwards [S.ae_good] with om hω
    refine ENNReal.tsum_le_tsum fun g => pow_le_pow_left' ?_ 2
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := S.Fr.norm_nz_pull_le g⁻¹ (S.pw z (g⁻¹ • om)) (S.k + 1) (g • w)
    rw [inv_smul_smul] at h
    have e : pullG (fun w : V K n => g⁻¹ • w) (S.pw z (g⁻¹ • om)) = S.pw z om := by
      rw [S.pw_smul z hω g, pullG_pullG (S.c₁.smooth g) (S.c₁.smooth g⁻¹)]
      have e' : ((fun w : V K n => g • w) ∘ fun w : V K n => g⁻¹ • w) = id := by
        funext w
        exact smul_inv_smul g w
      rw [e']
      funext m y
      change (S.pw z om m y).compContinuousLinearMap (fderiv ℝ id y) = S.pw z om m y
      rw [fderiv_id]
      ext v
      rfl
    rw [e] at h
    exact h
  refine step1.trans ?_
  -- the pointwise bound by the target form
  set e : Ω → ℝ≥0∞ := fun om => ‖normz S.𝓗 (S.form z) (S.F om w)‖ₑ ^ 2 with he
  have em : Measurable e := by
    have h : Measurable fun om => ‖normz S.𝓗 (S.form z) (S.F om w)‖ :=
      ((continuous_normz S.𝓗 (S.smooth_W z (S.k + 1)).continuous).norm).measurable.comp
        (S.F_meas' w)
    simp only [he, ← ofReal_norm]
    exact h.ennreal_ofReal.pow_const 2
  have pt : ∀ om, f om ≤ ENNReal.ofReal K0 ^ 2 * e om := by
    intro om
    rw [hf, he, ← mul_pow]
    refine pow_le_pow_left' ?_ 2
    have e1 : (latticeFrame S.h𝓗 S.c).nz (S.pw z om) (S.k + 1) w =
        normz S.𝓗 (pull (S.F om) (S.form z)) w := rfl
    have h1 : ‖normz S.𝓗 (pull (S.F om) (S.form z)) w‖ ≤
        K0 * ‖normz S.𝓗 (S.form z) (S.F om w)‖ := by
      rw [normz_pull]
      refine (norm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact mul_le_mul_of_nonneg_left
        (minorNorm_natural_le S.𝓑 (S.ha S.i om) hk w) zero_le_two
    have K0nn : 0 ≤ K0 := by
      have hh : (0 : ℝ) ≤ S.𝓗.h := S.𝓗.h_pos.le
      refine mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _)
        (by positivity)) (Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _)
          (minorNorm_nonneg _ _)))
    rw [e1, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul K0nn]
    exact ENNReal.ofReal_le_ofReal h1
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_const_mul _ em, hM]
  refine mul_le_mul_right ?_ _
  rw [S.fdY.lintegral_eq_tsum' e,
    ← lintegral_tsum (f := fun (t : Side S.Γ (!S.i)) om => e (t⁻¹ • om))
      fun t => (em.comp (measurable_const_smul t⁻¹)).aemeasurable]
  refine (lintegral_mono_ae (g := fun _ => (B : ℝ≥0∞)) (ae_restrict_of_ae ?_)).trans_eq
    (by rw [setLIntegral_const])
  filter_upwards [S.ae_good] with om hω
  have e2 : ∀ t : Side S.Γ (!S.i), e (t⁻¹ • om) =
      ‖normz S.𝓗 (S.form z) ((show S.Γ from t)⁻¹ • S.F om w)‖ₑ ^ 2 := by
    intro t
    have h := S.family.f_h t⁻¹ om hω w
    change S.F (t⁻¹ • om) w = t⁻¹ • S.F om w at h
    rw [he]
    change ‖normz S.𝓗 (S.form z) (S.F (t⁻¹ • om) w)‖ₑ ^ 2 = _
    rw [h]
    rfl
  rw [tsum_congr e2]
  have h := (Equiv.inv S.Γ).tsum_eq
    (fun t : S.Γ => ‖normz S.𝓗 (S.form z) (t • S.F om w)‖ₑ ^ 2)
  exact h.trans_le (hB _)

end Setting

end RankOneMERigidity.Lib.Pull
