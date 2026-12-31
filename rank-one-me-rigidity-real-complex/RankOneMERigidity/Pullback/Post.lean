/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Pullback.Theta

/-!
# Real linear maps of the values

Every operation which builds the cochain map commutes with real linear maps of the complex values.
So the cochain map is complex linear and takes real cochains to real cochains.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open ContinuousAlternatingMap Finset MeasureTheory
open scoped ContDiff Topology

namespace RankOneMERigidity.Lib.Whitney

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (L : ℂ →L[ℝ] ℂ)

/-- Compose the values of a form with `L`. -/
def postG (b : Graded E) : Graded E := fun n z => L.compContinuousAlternatingMap (b n z)

theorem contDiff_postG {b : Graded E} (hb : Smooth b) : Smooth (postG L b) := fun n =>
  (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ ℂ (ι := Fin n) L).contDiff.comp (hb n)

theorem postG_D {b : Graded E} (hb : Smooth b) : postG L (D b) = D (postG L b) := by
  funext n
  cases n with
  | zero =>
    funext z
    ext v
    exact map_zero L
  | succ n =>
    funext z
    set T := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ ℂ (ι := Fin n) L with hT
    have h : fderiv ℝ (fun y => T (b n y)) z = T.comp (fderiv ℝ (b n) z) :=
      (T.hasFDerivAt.comp z ((hb n).differentiable (by simp) z).hasFDerivAt).fderiv
    change L.compContinuousAlternatingMap (alternatizeUncurryFin (fderiv ℝ (b n) z)) =
      alternatizeUncurryFin (fderiv ℝ (fun y => T (b n y)) z)
    rw [h]
    ext v
    change L (alternatizeUncurryFin (fderiv ℝ (b n) z) v) =
      alternatizeUncurryFin (T.comp (fderiv ℝ (b n) z)) v
    rw [alternatizeUncurryFin_apply, alternatizeUncurryFin_apply, _root_.map_sum]
    exact sum_congr rfl fun i _ => map_zsmul L _ _

theorem postG_pullG (f : E → E) (b : Graded E) : postG L (pullG f b) = pullG f (postG L b) := rfl

theorem postG_cone0 {q : ℕ} {a : Field E (q + 1)} (ha : ContDiff ℝ ∞ a) (z : E) :
    L.compContinuousAlternatingMap (cone0 a z) =
      cone0 (fun y => L.compContinuousAlternatingMap (a y)) z := by
  set T := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ ℂ (ι := Fin q) L with hT
  have hi : IntervalIntegrable (fun t : ℝ => t ^ q • (a (t • z)).curryLeft z) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact (contDiff_integrand ha).continuous.comp (continuous_const.prodMk continuous_id)
  have h := T.intervalIntegral_comp_comm hi
  refine h.symm.trans ?_
  unfold cone0
  refine intervalIntegral.integral_congr fun t _ => ?_
  change T (t ^ q • (a (t • z)).curryLeft z) = _
  rw [map_smul]
  rfl

theorem postG_K (g : Diffeo E) {b : Graded E} (hb : Smooth b) :
    postG L (K g b) = K g (postG L b) := by
  funext n z
  have ha : ContDiff ℝ ∞ (pullF g.toFun (b (n + 1))) := contDiff_pullF g.smooth (hb _)
  change L.compContinuousAlternatingMap
      ((cone0 (pullF g.toFun (b (n + 1))) (g.inv z)).compContinuousLinearMap
        (fderiv ℝ g.inv z)) =
    (cone0 (fun y => L.compContinuousAlternatingMap (pullF g.toFun (b (n + 1)) y))
      (g.inv z)).compContinuousLinearMap (fderiv ℝ g.inv z)
  rw [← postG_cone0 L ha]
  rfl

theorem postG_P {ι : Type*} (g : ι → Diffeo E) (l : List ι) {b : Graded E} (hb : Smooth b) :
    postG L (P g l b) = P g l (postG L b) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change postG L (K (g i) (P g l b)) = K (g i) (P g l (postG L b))
    rw [postG_K L (g i) (hb.P g l), ih]

theorem postG_const0 (z : ℂ) : postG L (Cover.const0 (E := E) z) = Cover.const0 (L z) := by
  funext n w
  ext v
  cases n with
  | zero => rfl
  | succ n => exact map_zero L

theorem postG_M {ι : Type*} (φ : ι → E → ℝ) (i : ι) (b : Graded E) :
    postG L (M φ i b) = M φ i (postG L b) := by
  funext n z
  ext v
  change L (φ i z • b n z v) = φ i z • L (b n z v)
  rw [map_smul]

theorem postG_W1 {ι : Type*} {φ : ι → E → ℝ} (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (i : ι)
    {b : Graded E} (hb : Smooth b) : postG L (W1 φ i b) = W1 φ i (postG L b) := by
  have h1 : W1 φ i b = D (M φ i b) - M φ i (D b) := by
    rw [D_M hφ i hb, add_sub_cancel_right]
  have h2 : W1 φ i (postG L b) = D (M φ i (postG L b)) - M φ i (D (postG L b)) := by
    rw [D_M hφ i (contDiff_postG L hb), add_sub_cancel_right]
  have hsub : ∀ a a' : Graded E, postG L (a - a') = postG L a - postG L a' := by
    intro a a'
    funext n z
    ext v
    exact map_sub L _ _
  rw [h1, h2, hsub, postG_D L (hb.M hφ i), postG_M, postG_M, postG_D L hb]

theorem postG_EW {ι : Type*} {φ : ι → E → ℝ} (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (l : List ι)
    {b : Graded E} (hb : Smooth b) : postG L (EW φ l b) = EW φ l (postG L b) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change postG L (W1 φ i (EW φ l b)) = W1 φ i (EW φ l (postG L b))
    rw [postG_W1 L hφ i (hb.EW hφ l), ih]

namespace Cover

variable {Γ : Type*} [Group Γ] [MulAction Γ E] (c : Cover Γ E)

theorem postG_whit (m : ℕ) (a : (Fin (m + 1) → Γ) → ℂ) :
    postG L (c.whit m a) = c.whit m fun x => L (a x) := by
  funext n z
  have hA : IsCompact (Metric.closedBall z 1) := isCompact_closedBall z 1
  have hz : Metric.closedBall z 1 ∈ 𝓝 z := Metric.closedBall_mem_nhds z one_pos
  change L.compContinuousAlternatingMap (c.whit m a n z) = _
  rw [(c.whit_eventually m a hA n hz).self_of_nhds,
    (c.whit_eventually m (fun x => L (a x)) hA n hz).self_of_nhds]
  unfold WW
  simp only [Finset.sum_apply]
  change ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ ℂ (ι := Fin n) L _ = _
  rw [_root_.map_sum]
  refine sum_congr rfl fun x _ => ?_
  change postG L (M _ (x 0) (EW _ (List.ofFn (Fin.tail x)) (Cover.const0 (a fun j => (x j).1)))) n z = _
  rw [postG_M, postG_EW L (φ := fun i : c.near _ hA => c.φ i.1) (fun i => c.contDiff_φ i.1) _ (Cover.smooth_const0 _), postG_const0]

theorem integrals_postG (k : ℕ) (x : Fin (k + 1) → Γ) {b : Graded E} (hb : Smooth b) :
    c.integrals (postG L b) k x = L (c.integrals b k x) := by
  unfold integrals cones
  rw [← postG_P L c.diffeo _ hb]
  rfl

end Cover

variable {G H : Type*} [Group G] [Group H] [MulAction G E] [MulAction H E]
  (c : Cover G E) (c' : Cover H E)

theorem tmap_comp {f : E → E} (hf : ContDiff ℝ ∞ f) (m : ℕ) (a : (Fin (m + 1) → H) → ℂ)
    (x : Fin (m + 1) → G) :
    tmap c c' f m (fun y => L (a y)) x = L (tmap c c' f m a x) := by
  unfold tmap Cover.J
  rw [← c'.postG_whit, ← postG_pullG, c.integrals_postG L m x
    (smooth_pullG hf (c'.smooth_whit m a)), ← Complex.real_smul, ← Complex.real_smul, map_smul]

/-- The cochain map is complex linear. -/
theorem tmap_cmul {f : E → E} (hf : ContDiff ℝ ∞ f) (m : ℕ) (ζ : ℂ)
    (a : (Fin (m + 1) → H) → ℂ) (x : Fin (m + 1) → G) :
    tmap c c' f m (fun y => ζ * a y) x = ζ * tmap c c' f m a x :=
  tmap_comp ((ContinuousLinearMap.mul ℝ ℂ) ζ) c c' hf m a x

/-- Real cochains go to real cochains. -/
theorem tmap_im {f : E → E} (hf : ContDiff ℝ ∞ f) (m : ℕ) (a : (Fin (m + 1) → H) → ℂ)
    (ha : ∀ y, (starRingEnd ℂ) (a y) = a y) (x : Fin (m + 1) → G) :
    ((tmap c c' f m a x).re : ℂ) = tmap c c' f m a x := by
  have h := tmap_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) c c' hf m a x
  have e : (fun y => (Complex.conjCLE : ℂ →L[ℝ] ℂ) (a y)) = a := funext ha
  rw [e] at h
  exact Complex.conj_eq_iff_re.1 h.symm

end RankOneMERigidity.Lib.Whitney
