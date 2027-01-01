/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Construction.SubspaceHomology

/-!
# Crossing with a circle keeps a nonzero class

`not_isZero_homology_prod_circle`: if `H_n(M; ℤ) ≠ 0` and `n ≥ 1`, then `H_{n+1}(M × S¹; ℤ) ≠ 0`.

The circle is covered by the complements of `1` and of `-1`.  A class `z ≠ 0` of `M`, put at the angle
`i` minus the same class at `-i`, dies in both open sets, so it is a Mayer-Vietoris boundary.
-/

@[expose] public section

open Set Topology CategoryTheory CategoryTheory.Limits

noncomputable section

namespace SmoothAsphericalDimFour

open SmoothAsphericalDimFour.Construction

variable {M : Type} [TopologicalSpace M]

/-- The point of the circle at the angle `a`. -/
private theorem exp_ne_one {a : ℝ} (h0 : 0 < a) (h1 : a < 2 * Real.pi) : Circle.exp a ≠ 1 := by
  intro h
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
  have hpi := Real.pi_pos
  rcases le_or_gt m 0 with hm0 | hm0
  · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
    nlinarith
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    nlinarith

theorem not_isZero_homology_prod_circle {n : ℕ} (hn : 1 ≤ n)
    (h : ¬ IsZero (Homology n M)) : ¬ IsZero (Homology (n + 1) (M × Circle)) := by
  intro htop
  have hz : ∃ z : Homology n M, z ≠ 0 := by
    by_contra hc
    haveI : Subsingleton (Homology n M) :=
      ⟨fun a b => (by_contra fun ha => hc ⟨a, ha⟩ : a = 0).trans
        (by_contra fun hb => hc ⟨b, hb⟩ : b = 0).symm⟩
    exact h (ModuleCat.isZero_of_subsingleton _)
  obtain ⟨z, hz⟩ := hz
  obtain ⟨x₀⟩ : Nonempty M := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    exact h (isZero_homology_of_isEmpty hn)
  have hpi := Real.pi_pos
  set U : Set (M × Circle) := {p | p.2 ≠ 1} with hUdef
  set V : Set (M × Circle) := {p | p.2 ≠ -1} with hVdef
  have hU : IsOpen U := isOpen_ne_fun continuous_snd continuous_const
  have hV : IsOpen V := isOpen_ne_fun continuous_snd continuous_const
  have hUV : U ∪ V = univ := by
    refine eq_univ_of_forall fun p => ?_
    by_cases hp : p.2 = 1
    · refine Or.inr fun hm => ?_
      have h1 := congrArg (fun z : Circle => (z : ℂ).re) (hp.symm.trans hm)
      norm_num at h1
    · exact Or.inl hp
  -- the two points `i` and `-i` of the circle
  set P : Circle := Circle.exp (Real.pi / 2) with hP
  set Q : Circle := Circle.exp (3 * Real.pi / 2) with hQ
  have hPim : (P : ℂ).im = 1 := by
    rw [hP, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two]
  have hQim : (Q : ℂ).im = -1 := by
    rw [hQ, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have him : ∀ s : Circle, s ≠ 1 → s ≠ -1 → (s : ℂ).im ≠ 0 := by
    intro s h1 h2 h0
    have h3 := Circle.normSq_coe s
    rw [Complex.normSq_apply, h0, mul_zero, add_zero] at h3
    rcases mul_self_eq_one_iff.1 h3 with h4 | h4
    · exact h1 (Circle.ext (Complex.ext h4 h0))
    · exact h2 (Circle.ext (Complex.ext (by simpa using h4) (by simpa using h0)))
  have hmem : ∀ (s : Circle), (s : ℂ).im ≠ 0 → ∀ x : M, (x, s) ∈ U ∩ V := by
    intro s hs x
    refine ⟨fun e => hs ?_, fun e => hs ?_⟩
    · change s = 1 at e
      rw [e]
      simp
    · change s = -1 at e
      rw [e]
      simp
  have hPm := hmem P (by rw [hPim]; exact one_ne_zero)
  have hQm := hmem Q (by rw [hQim]; norm_num)
  let iP : C(M, ↥(U ∩ V)) := ⟨fun x => ⟨(x, P), hPm x⟩, by fun_prop⟩
  let iQ : C(M, ↥(U ∩ V)) := ⟨fun x => ⟨(x, Q), hQm x⟩, by fun_prop⟩
  set w : Homology n ↥(U ∩ V) := (homologyMap n iP).hom z - (homologyMap n iQ).hom z with hw
  -- `w` dies in a set `T` in which the two inclusions of `M` are homotopic
  have dies : ∀ (T : Set (M × Circle)) (hT : U ∩ V ⊆ T) (γ : ℝ → ℝ), Continuous γ →
      γ 0 = Real.pi / 2 → γ 1 = 3 * Real.pi / 2 ∨ Circle.exp (γ 1) = Q →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : M, (x, Circle.exp (γ t)) ∈ T) →
      (setIncl n hT).hom w = 0 := by
    intro T hT γ hγ h0 h1 hmemT
    have h1' : Circle.exp (γ 1) = Q := h1.elim (fun e => by rw [e]) id
    set j : C(↥(U ∩ V), ↥T) :=
      restrictMap (ContinuousMap.id _) (mapsTo_id_of_subset hT) with hj
    have hH : (j.comp iP).Homotopic (j.comp iQ) := by
      refine ⟨{ toFun := fun q => ⟨(q.2, Circle.exp (γ q.1)), hmemT q.1 q.1.2 q.2⟩
                continuous_toFun := ?_
                map_zero_left := fun x => ?_
                map_one_left := fun x => ?_ }⟩
      · exact (continuous_snd.prodMk (Circle.exp.continuous.comp
          (hγ.comp (continuous_subtype_val.comp continuous_fst)))).subtype_mk _
      · refine Subtype.ext (Prod.ext rfl ?_)
        change Circle.exp (γ 0) = P
        rw [h0]
      · refine Subtype.ext (Prod.ext rfl ?_)
        exact h1'
    have h2 := homologyMap_eq_of_homotopic n hH
    rw [homologyMap_comp, homologyMap_comp] at h2
    have h3 := congrArg (fun φ => φ.hom z) h2
    change (homologyMap n j).hom ((homologyMap n iP).hom z) =
      (homologyMap n j).hom ((homologyMap n iQ).hom z) at h3
    change (homologyMap n j).hom w = 0
    rw [hw, map_sub, h3, sub_self]
  have dU : (setIncl n (inter_subset_left : U ∩ V ⊆ U)).hom w = 0 := by
    refine dies U inter_subset_left (fun t => Real.pi / 2 + Real.pi * t) (by fun_prop) (by simp)
      (Or.inl (by ring)) fun t ht x => ?_
    refine exp_ne_one ?_ ?_
    · have := mul_nonneg hpi.le ht.1
      linarith
    · have := mul_le_mul_of_nonneg_left ht.2 hpi.le
      linarith
  have dV : (setIncl n (inter_subset_right : U ∩ V ⊆ V)).hom w = 0 := by
    refine dies V inter_subset_right (fun t => Real.pi / 2 - Real.pi * t) (by fun_prop) (by simp)
      (Or.inr ?_) fun t ht x => ?_
    · change Circle.exp (Real.pi / 2 - Real.pi * 1) = Q
      rw [hQ, show Real.pi / 2 - Real.pi * 1 = 3 * Real.pi / 2 - 2 * Real.pi by ring]
      exact Circle.periodic_exp.sub_eq _
    · intro e
      change Circle.exp (Real.pi / 2 - Real.pi * t) = -1 at e
      have h1 : Circle.exp (Real.pi / 2 - Real.pi * t + Real.pi) = 1 := by
        rw [Circle.exp_add, e]
        refine Circle.ext ?_
        simp [Circle.coe_exp, Complex.exp_pi_mul_I]
      refine exp_ne_one ?_ ?_ h1
      · have := mul_le_mul_of_nonneg_left ht.2 hpi.le
        linarith
      · have := mul_nonneg hpi.le ht.1
        linarith
  obtain ⟨a, ha⟩ := exists_mvδ_eq n hU hV w dU dV
  -- `w` is not zero
  have hw0 : w ≠ 0 := by
    have hcl : IsClopen {p : ↥(U ∩ V) | 0 < (p.1.2 : ℂ).im} := by
      have hc : Continuous fun p : ↥(U ∩ V) => (p.1.2 : ℂ).im :=
        Complex.continuous_im.comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val))
      refine ⟨?_, isOpen_lt continuous_const hc⟩
      have e : {p : ↥(U ∩ V) | 0 < (p.1.2 : ℂ).im} = {p | 0 ≤ (p.1.2 : ℂ).im} := by
        ext p
        exact ⟨fun (hp : 0 < (p.1.2 : ℂ).im) => le_of_lt hp,
          fun (hp : 0 ≤ (p.1.2 : ℂ).im) => lt_of_le_of_ne hp (him _ p.2.1 p.2.2).symm⟩
      rw [e]
      exact isClosed_le continuous_const hc
    classical
    let q : C(↥(U ∩ V), M) :=
      ⟨fun p => if 0 < (p.1.2 : ℂ).im then p.1.1 else x₀,
        continuous_if (fun p hp => by
          rw [hcl.frontier_eq] at hp
          exact absurd hp (notMem_empty _))
          (continuous_fst.comp continuous_subtype_val).continuousOn continuousOn_const⟩
    have qP : q.comp iP = ContinuousMap.id M := by
      ext x
      change (if 0 < (P : ℂ).im then x else x₀) = x
      rw [if_pos (by rw [hPim]; exact one_pos)]
    have qQ : q.comp iQ = (ContinuousMap.const PUnit x₀).comp (ContinuousMap.const M PUnit.unit) := by
      ext x
      change (if 0 < (Q : ℂ).im then x else x₀) = x₀
      rw [if_neg (by rw [hQim]; norm_num)]
    have e1 : (homologyMap n q).hom ((homologyMap n iP).hom z) = z := by
      have h1 : homologyMap n iP ≫ homologyMap n q = 𝟙 (Homology n M) := by
        rw [← homologyMap_comp, qP, homologyMap_id]
      exact congrArg (fun φ => φ.hom z) h1
    have e2 : (homologyMap n q).hom ((homologyMap n iQ).hom z) = 0 := by
      have h1 : homologyMap n iQ ≫ homologyMap n q = 0 := by
        rw [← homologyMap_comp, qQ, homologyMap_comp]
        have h2 : homologyMap n (ContinuousMap.const M PUnit.unit) = 0 :=
          (isZero_homology_of_contractible (X := PUnit) hn).eq_of_tgt _ _
        rw [h2, zero_comp]
      exact congrArg (fun φ => φ.hom z) h1
    intro h0
    apply hz
    have h1 := congrArg (homologyMap n q).hom h0
    rwa [hw, map_sub, e1, e2, sub_zero, map_zero] at h1
  apply hw0
  have hzero : IsZero (Homology (n + 1) ↥(U ∪ V)) := isZero_homology_of_eq_univ htop hUV
  haveI := ModuleCat.subsingleton_of_isZero hzero
  rw [← ha, Subsingleton.elim a 0, map_zero]

end SmoothAsphericalDimFour
