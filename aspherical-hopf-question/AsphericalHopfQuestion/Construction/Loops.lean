/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Construction.Basic

/-!
# Maps of the circle and the fundamental group

A map `g` of the circle gives a loop at `g 1`, once around.  The map is nullhomotopic if and only if
this loop is homotopic to the constant loop, with fixed ends (`homotopic_refl_of_nullhomotopic`,
`nullhomotopic_of_homotopic_refl`).

* `KillsLoop.exists_not_injective`: a map that kills a loop is not injective on the fundamental
  group at some point.
* `killsLoop_of_path`: a map that kills a based loop kills a loop.
-/

@[expose] public section

namespace AsphericalHopfQuestion.Construction

open Topology ContinuousMap

open scoped unitInterval Real

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Once around the circle, from `1` to `1`. -/
noncomputable def around : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2 * π * t)
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_subtypeVal)
  source' := by
    change Circle.exp (2 * π * 0) = 1
    rw [mul_zero, Circle.exp_zero]
  target' := by
    change Circle.exp (2 * π * 1) = 1
    rw [mul_one, Circle.exp_two_pi]

theorem around_surjective : Function.Surjective around := by
  intro z
  obtain ⟨x, rfl⟩ := Circle.exp_surjective z
  refine ⟨⟨Int.fract (x / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  change Circle.exp (2 * π * Int.fract (x / (2 * π))) = Circle.exp x
  refine Circle.exp_eq_exp.mpr ⟨-⌊x / (2 * π)⌋, ?_⟩
  have h : 2 * π * (x / (2 * π)) = x := by
    rw [← mul_div_assoc]
    exact mul_div_cancel_left₀ x Real.two_pi_pos.ne'
  have h' : Int.fract (x / (2 * π)) = x / (2 * π) - ⌊x / (2 * π)⌋ := rfl
  rw [h', mul_sub, h]
  push_cast
  ring

/-- A map of the interval with equal values at the ends factors through the circle. -/
theorem factorsThrough_around {Z : Type*} {g : I → Z} (h : g 0 = g 1) :
    Function.FactorsThrough g around := by
  intro s t hst
  have hst' : Circle.exp (2 * π * s) = Circle.exp (2 * π * t) := hst
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hst'
  have h1 : (s : ℝ) = t + m :=
    mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination hm)
  have h2 : -1 ≤ m := by
    have h3 : (-1 : ℝ) ≤ m := by linarith [s.2.1, t.2.2]
    exact_mod_cast h3
  have h3 : m ≤ 1 := by
    have h4 : (m : ℝ) ≤ 1 := by linarith [s.2.2, t.2.1]
    exact_mod_cast h4
  obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  · push_cast at h1
    have hs : s = 0 := Subtype.ext (by
      change (s : ℝ) = 0
      linarith [s.2.1, t.2.2])
    have ht : t = 1 := Subtype.ext (by
      change (t : ℝ) = 1
      linarith [s.2.1, t.2.2])
    rw [hs, ht]
    exact h
  · push_cast at h1
    rw [add_zero] at h1
    rw [Subtype.ext h1]
  · push_cast at h1
    have hs : s = 1 := Subtype.ext (by
      change (s : ℝ) = 1
      linarith [s.2.2, t.2.1])
    have ht : t = 0 := Subtype.ext (by
      change (t : ℝ) = 0
      linarith [s.2.2, t.2.1])
    rw [hs, ht]
    exact h.symm

theorem isQuotientMap_around : IsQuotientMap around.toContinuousMap :=
  around.continuous.isClosedMap.isQuotientMap around.continuous around_surjective

/-- A map of the interval with equal values at the ends is a map of the circle. -/
theorem exists_circle_map (g : C(I, X)) (h : g 0 = g 1) :
    ∃ G : C(Circle, X), ∀ t, G (around t) = g t :=
  ⟨isQuotientMap_around.lift g (factorsThrough_around h),
    fun t ↦ DFunLike.congr_fun (isQuotientMap_around.lift_comp g (factorsThrough_around h)) t⟩

/-- The loop of a nullhomotopic map of the circle is homotopic to the constant loop. -/
theorem homotopic_refl_of_nullhomotopic {g : C(Circle, X)} (h : g.Nullhomotopic) :
    (around.map g.continuous).Homotopic (Path.refl (g 1)) := by
  obtain ⟨y, ⟨F⟩⟩ := h
  let p : Path (g 1) (g 1) := around.map g.continuous
  let q : Path (g 1) y := F.evalAt 1
  have h1 : (p.trans q).Homotopic (q.trans (Path.refl y)) :=
    Path.Homotopic.map_trans_evalAt F around
  have h2 : (p.trans (q.trans q.symm)).Homotopic (Path.refl (g 1)) :=
    (((Path.Homotopic.trans_assoc p q q.symm).symm.trans
      ((h1.trans (Path.Homotopic.trans_refl q)).hcomp (Path.Homotopic.refl q.symm)))).trans
        (Path.Homotopic.trans_symm q)
  have h3 : p.Homotopic (p.trans (q.trans q.symm)) :=
    (Path.Homotopic.trans_refl p).symm.trans
      ((Path.Homotopic.refl p).hcomp (Path.Homotopic.trans_symm q).symm)
  exact h3.trans h2

/-- If the loop of a map of the circle is homotopic to the constant loop, the map is
nullhomotopic. -/
theorem nullhomotopic_of_homotopic_refl {g : C(Circle, X)}
    (h : (around.map g.continuous).Homotopic (Path.refl (g 1))) : g.Nullhomotopic := by
  obtain ⟨P⟩ := h
  let K : C(I, C(I, X)) := ContinuousMap.curry
    ⟨fun x : I × I ↦ P (x.2, x.1), (map_continuous P).comp (continuous_snd.prodMk continuous_fst)⟩
  have hK : K 0 = K 1 := by
    ext s
    exact (Path.Homotopy.source P s).trans (Path.Homotopy.target P s).symm
  obtain ⟨L, hL⟩ := exists_circle_map K hK
  have hc : Continuous fun x : I × Circle ↦ L x.2 x.1 :=
    (continuous_uncurry_of_continuous L).comp continuous_swap
  refine ⟨g 1, ⟨⟨⟨fun x ↦ L x.2 x.1, hc⟩, fun z ↦ ?_, fun z ↦ ?_⟩⟩⟩
  · obtain ⟨t, rfl⟩ := around_surjective z
    change L (around t) 0 = g (around t)
    rw [hL t]
    exact ContinuousMap.HomotopyWith.apply_zero P t
  · obtain ⟨t, rfl⟩ := around_surjective z
    change L (around t) 1 = g 1
    rw [hL t]
    exact ContinuousMap.HomotopyWith.apply_one P t

/-- A map that kills a loop is not injective on the fundamental group at some point. -/
theorem KillsLoop.exists_not_injective {f : C(X, Y)} (h : KillsLoop f) :
    ∃ x : X, ¬ Function.Injective (FundamentalGroup.map f x) := by
  obtain ⟨g, hg, hfg⟩ := h
  refine ⟨g 1, fun hinj ↦ hg (nullhomotopic_of_homotopic_refl ?_)⟩
  let p : FundamentalGroup X (g 1) :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (around.map g.continuous))
  have h1 : ((around.map g.continuous).map f.continuous).Homotopic (Path.refl (f (g 1))) :=
    homotopic_refl_of_nullhomotopic hfg
  have h2 : FundamentalGroup.map f (g 1) p = 1 := by
    have h : Path.Homotopic.Quotient.mk ((around.map g.continuous).map f.continuous) =
        Path.Homotopic.Quotient.mk (Path.refl (f (g 1))) := Path.Homotopic.Quotient.eq.mpr h1
    exact congrArg FundamentalGroup.fromPath h
  have h3 : p = 1 := hinj (h2.trans (map_one _).symm)
  have h4 : Path.Homotopic.Quotient.mk (around.map g.continuous) =
      Path.Homotopic.Quotient.mk (Path.refl (g 1)) := congrArg FundamentalGroup.toPath h3
  exact Path.Homotopic.Quotient.eq.mp h4

/-- A map that kills a based loop kills a loop. -/
theorem killsLoop_of_path {f : C(X, Y)} {x : X} (p : Path x x) (hp : ¬ p.Homotopic (Path.refl x))
    (hf : (p.map f.continuous).Homotopic (Path.refl (f x))) : KillsLoop f := by
  obtain ⟨g, hg⟩ := exists_circle_map p.toContinuousMap (p.source.trans p.target.symm)
  have hx : g 1 = x := by
    have h0 : g (around 0) = x := (hg 0).trans p.source
    rwa [around.source] at h0
  subst hx
  have hpg : p = around.map g.continuous := Path.ext (funext fun t ↦ (hg t).symm)
  rw [hpg] at hp hf
  exact ⟨g, fun h ↦ hp (homotopic_refl_of_nullhomotopic h), nullhomotopic_of_homotopic_refl hf⟩

end AsphericalHopfQuestion.Construction
