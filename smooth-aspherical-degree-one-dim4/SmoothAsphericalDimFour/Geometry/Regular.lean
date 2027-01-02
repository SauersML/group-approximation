/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.Level

/-!
# `Θ` is a regular level set, transverse to the mirrors

At a point of `Θ` there are a direction along which the sum of the `τ` moves and no `g` of a mirror at
the point does, and directions that give the `g` of the mirrors any values and keep the sum.  So the
sum of the `τ` and these `g` have independent differentials.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped BigOperators ContDiff

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

/-- The derivative of the transition function is positive inside. -/
theorem exists_deriv_smoothTransition {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ∃ d > 0, HasDerivAt Real.smoothTransition d x := by
  have key : ∀ y : ℝ, 0 < y → ∃ d > 0, HasDerivAt expNegInvGlue d y := by
    intro y hy
    refine ⟨Real.exp (-y⁻¹) * (y ^ 2)⁻¹, mul_pos (Real.exp_pos _) (by positivity), ?_⟩
    have h : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-y⁻¹) * (y ^ 2)⁻¹) y := by
      have := ((hasDerivAt_inv hy.ne').neg).exp
      simpa using this
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hy] with z hz
    simp [expNegInvGlue, not_le.2 hz]
  obtain ⟨a, ha, Ha⟩ := key x h0
  obtain ⟨b, hb, Hb⟩ := key (1 - x) (by linarith)
  have Hb' : HasDerivAt (fun y => expNegInvGlue (1 - y)) (-b) x := by
    exact HasDerivAt.comp_const_sub 1 x Hb
  have fx := expNegInvGlue.pos_of_pos h0
  have fy := expNegInvGlue.pos_of_pos (show 0 < 1 - x by linarith)
  have hden : expNegInvGlue x + expNegInvGlue (1 - x) ≠ 0 := (add_pos fx fy).ne'
  have H : HasDerivAt (fun y => expNegInvGlue y / (expNegInvGlue y + expNegInvGlue (1 - y)))
      ((a * (expNegInvGlue x + expNegInvGlue (1 - x)) - expNegInvGlue x * (a + -b)) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2) x := Ha.div (Ha.add Hb') hden
  refine ⟨_, div_pos ?_ (pow_pos (add_pos fx fy) 2), H⟩
  have := mul_pos ha fy
  have := mul_pos fx hb
  nlinarith

theorem exists_deriv_bump {ρ q : ℝ} (hρ : 0 < ρ) (h0 : 0 < q) (h1 : q < ρ ^ 2) :
    ∃ d < 0, HasDerivAt (bump ρ) d q := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hq : q / ρ ^ 2 < 1 := (div_lt_one hρ2).2 h1
  have hq0 : 0 < q / ρ ^ 2 := div_pos h0 hρ2
  obtain ⟨d, hd, H⟩ := exists_deriv_smoothTransition (x := 1 - q / ρ ^ 2) (by linarith)
    (by linarith)
  refine ⟨d * -(1 / ρ ^ 2), mul_neg_of_pos_of_neg hd (neg_neg_of_pos (by positivity)), ?_⟩
  exact H.comp q (((hasDerivAt_id q).div_const (ρ ^ 2)).const_sub 1)

namespace PlaneData

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fintype X] [DecidableEq X] (D : PlaneData E X)
variable {ε R ν t δ : ℝ}

/-- The sum of the `τ v`. -/
def tauSum (r : ℝ) (p : E) : ℝ := ∑ v, D.tau r v p

theorem contDiff_tauSum (r : ℝ) : ContDiff ℝ ∞ (D.tauSum r) :=
  ContDiff.sum fun v _ => D.contDiff_tau r v

/-- The derivative of the sum along a curve. -/
theorem fderiv_tauSum_eq {r : ℝ} {c : ℝ → E} {c' : E} (hc : HasDerivAt c c' 0) {d : ℝ}
    (h : HasDerivAt (fun s => D.tauSum r (c s)) d 0) : fderiv ℝ (D.tauSum r) (c 0) c' = d :=
  ((((D.contDiff_tauSum r).differentiable (by simp)) (c 0)).hasFDerivAt.comp_hasDerivAt
    0 hc).unique h

namespace TubeSystem

variable {D} (T : D.TubeSystem ε R ν t δ) {r : ℝ}

/-- The data of a point of `Θ ∩ P` in the tube of the simplex of its near vertices. -/
theorem exists_chart (hδ : 0 ≤ δ) {p : E} (hp : p ∈ D.PP ε R ν t 0) :
    ∃ (U : Finset X) (e : E) (z : U → ℂ), D.Simp U ∧ e ∈ D.KS ε R ν t δ U ∧ ‖z‖ ≤ T.ρ ∧
      T.H U e z = p ∧ (∀ v, v ∈ U ↔ ‖D.w v p‖ ≤ T.ρ) ∧ (∀ q : Face (D.P1 ε R ν),
        0 ≤ D.gfun t q e) ∧ (∀ q : Face (D.P1 ε R ν), D.gfun t q p = 0 → D.gfun t q e = 0) := by
  classical
  set U : Finset X := Finset.univ.filter fun v => ‖D.w v p‖ ≤ T.ρ with hU
  have hmem : ∀ v, v ∈ U ↔ ‖D.w v p‖ ≤ T.ρ := fun v => by simp [hU]
  have hP : p ∈ D.PP ε R ν t δ := ⟨hp.1, fun q => le_trans (by linarith) (hp.2 q)⟩
  have hv : ‖D.val U p‖ ≤ T.ρ := (D.norm_val_le T.ρ_pos.le).2 fun v h => (hmem v).1 h
  obtain ⟨hS, heK, heq⟩ := T.of_near hP hv
  set e := T.π U p with he
  have hg : ∀ q : Face (D.P1 ε R ν), D.gfun t q p < T.ρ → D.gfun t q p = D.gfun t q e := by
    intro q hq
    have h := T.keep U hS e (T.near_of_mem heK) (wS_eq_of_mem heK) _ hv q (Or.inr (by
      rw [show e + T.σ U e (D.val U p) = p from heq]
      exact hq))
    rwa [show e + T.σ U e (D.val U p) = p from heq] at h
  refine ⟨U, e, D.val U p, hS, heK, hv, heq, hmem, fun q => ?_, fun q hq => ?_⟩
  · by_cases h : D.gfun t q e < T.ρ
    · have h1 := T.keep U hS e (T.near_of_mem heK) (wS_eq_of_mem heK) _ hv q (Or.inl h)
      rw [show e + T.σ U e (D.val U p) = p from heq] at h1
      rw [← h1]
      have := hp.2 q
      rwa [neg_zero] at this
    · exact T.ρ_pos.le.trans (not_lt.1 h)
  · rw [← hg q (hq ▸ T.ρ_pos), hq]

/-- **Directions that move the mirrors and keep the sum of the `τ`.** -/
theorem exists_direction_g (hδ : 0 < δ) (hr0 : 0 < r) (hr : r < T.ρ) (ht : 0 < t) (ht1 : t ≤ 1)
    (hδt : δ < t ^ (Module.finrank ℝ E + 1)) (hc : IsCompact (poly (D.P1 ε R ν)))
    (hpt : ∀ S, D.Simp S → ∀ c, D.P1 ε R ν c (D.pt S) < 1)
    (hch : ∀ S, D.Simp S → ∀ x ∈ poly (D.cons ε R ν S),
      (∀ q : Face (D.P1 ε R ν), 0 ≤ D.gfun t q x) →
      (∀ q : Face (D.P1 ε R ν), D.gfun t q x = 0 → ∀ v ∈ S, D.OnPlane v q.1) ∧
        ∀ q q' : Face (D.P1 ε R ν), D.gfun t q x = 0 → D.gfun t q' x = 0 →
          q.1 ⊆ q'.1 ∨ q'.1 ⊆ q.1)
    {p : E} (hp : p ∈ D.PP ε R ν t 0) (b : Face (D.P1 ε R ν) → ℝ) :
    ∃ u : E, (∀ q, D.gfun t q p = 0 → D.dm q u = b q) ∧ fderiv ℝ (D.tauSum r) p u = 0 := by
  classical
  obtain ⟨U, e, z, hU, heK, hz, heq, hmem, hg0, hge⟩ := T.exists_chart hδ.le hp
  have heP : e ∈ poly (D.cons ε R ν U) := D.mem_poly_cons.2 (D.mem_KS.1 heK).1
  obtain ⟨hon, hchain⟩ := hch U hU e heP hg0
  have := Fintype.ofFinite (Face (D.P1 ε R ν))
  set A : Finset (Face (D.P1 ε R ν)) := Finset.univ.filter fun q => D.gfun t q p = 0 with hA
  have hAm : ∀ q, q ∈ A ↔ D.gfun t q p = 0 := fun q => by simp [hA]
  -- a direction in the plane
  obtain ⟨v, hv1, hv2⟩ : ∃ v : E, (∀ q, D.gfun t q p = 0 → D.dm q v = b q) ∧ D.wS U v = 0 := by
    rcases A.eq_empty_or_nonempty with h0 | hne
    · refine ⟨0, fun q hq => ?_, map_zero _⟩
      have := (hAm q).2 hq
      rw [h0] at this
      exact absurd this (Finset.notMem_empty q)
    obtain ⟨j, s, hs, hsA, hsur⟩ := exists_chain_enum (α := Face (D.P1 ε R ν))
      (fun q => q.1) (fun _ _ h => Subtype.ext h) A
      (fun a ha b hb => hchain a b (hge a ((hAm a).1 ha)) (hge b ((hAm b).1 hb))) hne
    obtain ⟨x, h1, h2⟩ := D.surjective_chain_planes hc U hU (hpt U hU) s hs
      (fun a => hon _ (hge _ ((hAm _).1 (hsA a)))) (fun a => b (s a)) 0
    refine ⟨x, fun q hq => ?_, funext fun v => h2 v.1 v.2⟩
    obtain ⟨a, ha⟩ := hsur q ((hAm q).2 hq)
    rw [← ha]
    exact h1 a
  set c : ℝ → E := fun s => T.H U (e + s • v) z with hcdef
  have hline : HasDerivAt (fun s : ℝ => e + s • v) v 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add e
    rwa [one_smul] at this
  have hσ : HasDerivAt (fun s : ℝ => T.σ U (e + s • v)) (fderiv ℝ (T.σ U) e v) 0 := by
    have h := (((T.smooth U hU).differentiable (by simp)) (e + (0 : ℝ) • v)).hasFDerivAt
    have h2 := h.comp_hasDerivAt (0 : ℝ) hline
    rwa [zero_smul, add_zero] at h2
  set u : E := v + (fderiv ℝ (T.σ U) e v) z with hu
  have hcd : HasDerivAt c u 0 := by
    have h2 := hline.add (hσ.clm_apply (hasDerivAt_const (0 : ℝ) z))
    simp only [map_zero, add_zero] at h2
    exact h2
  have hc0 : c 0 = p := by rw [hcdef]; simp only [zero_smul, add_zero]; exact heq
  -- the curve stays on the plane and in `P`
  have hstay : ∀ᶠ s in 𝓝 (0 : ℝ), e + s • v ∈ D.KS ε R ν t δ U := by
    have hcont : Continuous fun s : ℝ => e + s • v := by fun_prop
    have h0 : e + (0 : ℝ) • v = e := by rw [zero_smul, add_zero]
    have heP0 : e ∈ D.PP ε R ν t δ := (D.mem_KS_iff_PP.1 heK).1
    have := Fintype.ofFinite (D.Index × (X → Bool × Bool))
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ c, D.P1 ε R ν c (e + s • v) < 1 := by
      refine eventually_all.2 fun k => ?_
      have hk := D.lt_one_of_mem_PP ht ht1 hδt hc (hpt ∅ D.empty) heP0 k
      have hck : Continuous fun s : ℝ => D.P1 ε R ν k (e + s • v) :=
        (D.P1 ε R ν k).continuous_of_finiteDimensional.comp hcont
      refine (hck.tendsto 0).eventually_lt_const ?_
      rwa [h0]
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ q : Face (D.P1 ε R ν), -δ < D.gfun t q (e + s • v) := by
      refine eventually_all.2 fun q => ?_
      have hck : Continuous fun s : ℝ => D.gfun t q (e + s • v) :=
        (D.continuous_gfun q).comp hcont
      refine (hck.tendsto 0).eventually_const_lt ?_
      rw [h0]
      linarith [hg0 q]
    filter_upwards [h1, h2] with s h1 h2
    refine D.mem_KS.2 ⟨⟨fun k => (h1 k).le, fun w hw => ?_⟩, fun q => (h2 q).le⟩
    have h3 := (D.wS_eq_aS U (e + s • v)).1 (by
      rw [map_add, map_smul, hv2, smul_zero, add_zero]
      exact wS_eq_of_mem heK)
    exact h3 w hw
  refine ⟨u, fun q hq => ?_, ?_⟩
  · have hv := hv1 q hq
    have e1 : (fun s => D.gfun t q (c s)) =ᶠ[𝓝 0] fun s => D.gfun t q (e + s • v) := by
      have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), D.gfun t q (e + s • v) < T.ρ := by
        have hck : Continuous fun s : ℝ => D.gfun t q (e + s • v) :=
          (D.continuous_gfun q).comp (by fun_prop)
        refine (hck.tendsto 0).eventually_lt_const ?_
        rw [zero_smul, add_zero, hge q hq]
        exact T.ρ_pos
      filter_upwards [hstay, hsmall] with s h1 h2
      exact T.keep U hU _ (T.near_of_mem h1) (wS_eq_of_mem h1) z hz q (Or.inl h2)
    have e2 : (fun s => D.gfun t q (e + s • v)) = fun s => D.gfun t q e - s * D.dm q v := by
      funext s
      rw [D.gfun_add, map_smul, smul_eq_mul]
    have d1 : HasDerivAt (fun s => D.gfun t q (c s)) (-D.dm q v) 0 := by
      refine HasDerivAt.congr_of_eventuallyEq ?_ e1
      rw [e2]
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (D.dm q v)).const_sub (D.gfun t q e)
      rwa [one_mul] at this
    have d2 : HasDerivAt (fun s => D.gfun t q (c s)) (-D.dm q u) 0 := by
      have e3 : (fun s => D.gfun t q (c s)) = fun s => D.gfun t q p - D.dm q (c s - p) := by
        funext s
        rw [← D.gfun_add, add_sub_cancel]
      rw [e3]
      exact ((D.dm q).hasFDerivAt.comp_hasDerivAt 0 (hcd.sub_const p)).const_sub _
    rw [← hv]
    exact neg_injective (d2.unique d1)
  · have hconst : (fun s => D.tauSum r (c s)) =ᶠ[𝓝 0] fun _ => D.tauSum r p := by
      have hfar : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w, w ∉ U → T.ρ < ‖D.w w (c s)‖ := by
        refine eventually_all.2 fun w => ?_
        by_cases hw : w ∈ U
        · exact Eventually.of_forall fun _ h => absurd hw h
        have hcw : ContinuousAt (fun s => ‖D.w w (c s)‖) 0 :=
          ((D.w w).continuous_of_finiteDimensional.continuousAt.comp hcd.continuousAt).norm
        have h0 : T.ρ < ‖D.w w (c 0)‖ := by
          rw [hc0]
          exact not_le.1 fun h => hw ((hmem w).2 h)
        exact (hcw.tendsto.eventually_const_lt h0).mono fun _ h _ => h
      filter_upwards [hstay, hfar] with s h1 h2
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : w ∈ U
      · refine D.tau_congr r (congrArg norm ?_)
        have h3 := congrFun (T.val_H hU (e + s • v) z) ⟨w, hw⟩
        rw [D.val_eq_zero.2 (D.mem_KS.1 h1).1.2, zero_add] at h3
        have h4 := congrFun (T.val_H hU e z) ⟨w, hw⟩
        rw [D.val_eq_zero.2 (D.mem_KS.1 heK).1.2, zero_add, heq] at h4
        exact h3.trans h4.symm
      · have h3 : T.ρ < ‖D.w w p‖ := not_le.1 fun h => hw ((hmem w).2 h)
        rw [D.tau_eq_zero hr0 (hr.trans (h2 w hw)).le, D.tau_eq_zero hr0 (hr.trans h3).le]
    have h := D.fderiv_tauSum_eq hcd ((hasDerivAt_const (0 : ℝ) (D.tauSum r p)).congr_of_eventuallyEq
      hconst)
    rwa [hc0] at h

/-- **A direction that moves the sum of the `τ` and keeps the mirrors at the point.** -/
theorem exists_direction_tau (hδ : 0 ≤ δ) (hr0 : 0 < r) (hr : r < T.ρ) {p : E}
    (hp : p ∈ D.PP ε R ν t 0) (hsum : D.tauSum r p = 1) :
    ∃ u : E, (∀ q : Face (D.P1 ε R ν), D.gfun t q p = 0 → D.dm q u = 0) ∧ fderiv ℝ (D.tauSum r) p u ≠ 0 := by
  classical
  have hpT : p ∈ D.Theta ε R ν t 0 r := ⟨hp, hsum⟩
  obtain ⟨U, e, z, hU, heK, hz, heq, hmem, -, hge⟩ := T.exists_chart hδ hp
  obtain ⟨v, hv⟩ := D.supp_nonempty hr0 hpT
  have hvr : ‖D.w v p‖ < r := D.mem_supp.1 hv
  have hvU : v ∈ U := (hmem v).2 (hvr.trans hr).le
  have hw0 : D.w v p ≠ 0 := D.w_ne_zero_of_mem hpT v
  have hz_eq : ∀ (z' : U → ℂ) (w : X) (hw : w ∈ U), D.w w (T.H U e z') = z' ⟨w, hw⟩ := by
    intro z' w hw
    have h3 := congrFun (T.val_H hU e z') ⟨w, hw⟩
    rw [D.val_eq_zero.2 (D.mem_KS.1 heK).1.2, zero_add] at h3
    exact h3
  have hzv : z ⟨v, hvU⟩ = D.w v p := by rw [← hz_eq z v hvU, heq]
  set y : U → ℂ := Pi.single ⟨v, hvU⟩ (z ⟨v, hvU⟩) with hy
  set c : ℝ → E := fun s => T.H U e (z + s • y) with hcdef
  set u : E := T.σ U e y with hu
  have hcd : HasDerivAt c u 0 := by
    have e1 : c = fun s : ℝ => (e + T.σ U e z) + s • u := by
      funext s
      simp only [hcdef, H, map_add, map_smul, hu, add_assoc]
    rw [e1]
    have := ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (e + T.σ U e z)
    rwa [one_smul] at this
  have hc0 : c 0 = p := by rw [hcdef]; simp only [zero_smul, add_zero]; exact heq
  have hnorm : ∀ᶠ s in 𝓝 (0 : ℝ), ‖z + s • y‖ ≤ T.ρ := by
    have hv1 : ∀ᶠ s in 𝓝 (0 : ℝ), ‖z ⟨v, hvU⟩ + s • z ⟨v, hvU⟩‖ < T.ρ := by
      have hcn : Continuous fun s : ℝ => ‖z ⟨v, hvU⟩ + s • z ⟨v, hvU⟩‖ := by fun_prop
      refine (hcn.tendsto 0).eventually_lt_const ?_
      rw [zero_smul, add_zero, hzv]
      exact hvr.trans hr
    filter_upwards [hv1] with s hs
    refine (pi_norm_le_iff_of_nonneg T.ρ_pos.le).2 fun k => ?_
    by_cases hk : k = ⟨v, hvU⟩
    · subst hk
      rw [Pi.add_apply, Pi.smul_apply, hy, Pi.single_eq_same]
      exact hs.le
    · rw [Pi.add_apply, Pi.smul_apply, hy, Pi.single_eq_of_ne hk, smul_zero, add_zero]
      exact (norm_le_pi_norm z k).trans hz
  refine ⟨u, fun q hq => ?_, ?_⟩
  · have e1 : (fun s => D.gfun t q (c s)) =ᶠ[𝓝 0] fun _ => D.gfun t q e := by
      filter_upwards [hnorm] with s hs
      exact T.keep U hU e (T.near_of_mem heK) (wS_eq_of_mem heK) _ hs q
        (Or.inl (hge q hq ▸ T.ρ_pos))
    have d1 : HasDerivAt (fun s => D.gfun t q (c s)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (D.gfun t q e)).congr_of_eventuallyEq e1
    have d2 : HasDerivAt (fun s => D.gfun t q (c s)) (-D.dm q u) 0 := by
      have e3 : (fun s => D.gfun t q (c s)) = fun s => D.gfun t q p - D.dm q (c s - p) := by
        funext s
        rw [← D.gfun_add, add_sub_cancel]
      rw [e3]
      exact ((D.dm q).hasFDerivAt.comp_hasDerivAt 0 (hcd.sub_const p)).const_sub _
    exact neg_eq_zero.1 (d2.unique d1)
  · set a : ℝ := Complex.normSq (D.w v p) with ha
    have ha0 : 0 < a := Complex.normSq_pos.2 hw0
    have har : a < r ^ 2 := by
      rw [ha, Complex.normSq_eq_norm_sq]
      exact pow_lt_pow_left₀ hvr (norm_nonneg _) two_ne_zero
    obtain ⟨d, hd, Hd⟩ := exists_deriv_bump hr0 ha0 har
    have heq1 : (fun s => D.tauSum r (c s)) =ᶠ[𝓝 0]
        fun s => D.tauSum r p - D.tau r v p + 2 * bump r ((1 + s) ^ 2 * a) := by
      have hfar : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w, w ∉ U → T.ρ < ‖D.w w (c s)‖ := by
        refine eventually_all.2 fun w => ?_
        by_cases hw : w ∈ U
        · exact Eventually.of_forall fun _ h => absurd hw h
        have hcw : ContinuousAt (fun s => ‖D.w w (c s)‖) 0 :=
          ((D.w w).continuous_of_finiteDimensional.continuousAt.comp hcd.continuousAt).norm
        have h0 : T.ρ < ‖D.w w (c 0)‖ := by
          rw [hc0]
          exact not_le.1 fun h => hw ((hmem w).2 h)
        exact (hcw.tendsto.eventually_const_lt h0).mono fun _ h _ => h
      filter_upwards [hfar] with s hs
      have hother : ∀ w, w ≠ v → D.tau r w (c s) = D.tau r w p := by
        intro w hwv
        by_cases hw : w ∈ U
        · refine D.tau_congr r (congrArg norm ?_)
          have hk : (⟨w, hw⟩ : U) ≠ ⟨v, hvU⟩ := fun h => hwv (congrArg Subtype.val h)
          have h4 := hz_eq z w hw
          rw [heq] at h4
          rw [hcdef, h4]
          change D.w w (T.H U e (z + s • y)) = z ⟨w, hw⟩
          rw [hz_eq _ w hw, Pi.add_apply, Pi.smul_apply, hy, Pi.single_eq_of_ne hk, smul_zero,
            add_zero]
        · have h3 : T.ρ < ‖D.w w p‖ := not_le.1 fun h => hw ((hmem w).2 h)
          rw [D.tau_eq_zero hr0 (hr.trans (hs w hw)).le, D.tau_eq_zero hr0 (hr.trans h3).le]
      have hv' : D.tau r v (c s) = 2 * bump r ((1 + s) ^ 2 * a) := by
        have h1 : D.w v (c s) = ((1 + s : ℝ) : ℂ) * D.w v p := by
          rw [hcdef]
          change D.w v (T.H U e (z + s • y)) = _
          rw [hz_eq _ v hvU, Pi.add_apply, Pi.smul_apply, hy, Pi.single_eq_same, hzv,
            Complex.real_smul]
          push_cast
          ring
        rw [tau, h1, map_mul, Complex.normSq_ofReal, ha, ← pow_two]
      unfold tauSum
      rw [← Finset.add_sum_erase _ (fun w => D.tau r w (c s)) (Finset.mem_univ v),
        ← Finset.add_sum_erase _ (fun w => D.tau r w p) (Finset.mem_univ v), hv',
        Finset.sum_congr rfl fun w hw => hother w (Finset.ne_of_mem_erase hw)]
      ring
    have hinner : HasDerivAt (fun s : ℝ => (1 + s) ^ 2 * a) (2 * a) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const a
      simpa using this
    have hb : HasDerivAt (fun s : ℝ => bump r ((1 + s) ^ 2 * a)) (d * (2 * a)) 0 := by
      have h1 : (1 + (0 : ℝ)) ^ 2 * a = a := by ring
      have h2 : HasDerivAt (bump r) d ((1 + (0 : ℝ)) ^ 2 * a) := by
        rw [h1]
        exact Hd
      have h3 := h2.comp (0 : ℝ) hinner
      exact h3
    have htot : HasDerivAt (fun s => D.tauSum r (c s)) (2 * (d * (2 * a))) 0 :=
      ((hb.const_mul 2).const_add (D.tauSum r p - D.tau r v p)).congr_of_eventuallyEq heq1
    have h := D.fderiv_tauSum_eq hcd htot
    rw [hc0] at h
    rw [h]
    have : d * (2 * a) < 0 := mul_neg_of_neg_of_pos hd (by positivity)
    exact (by linarith : 2 * (d * (2 * a)) < 0).ne

end TubeSystem

end PlaneData

end SmoothAsphericalDimFour.Geometry
