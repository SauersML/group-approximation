/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Covering.Classes
public import LochNessFiniteQuotients.SurfaceGroup.Malnormal
public import LochNessFiniteQuotients.SurfaceGroup.SurfaceLines
public import LochNessFiniteQuotients.Twist.LineTwist

/-!
# The twist about the bridge moves the circle

* `Line.not_crosses_conj`: a line does not cross its own translates.
* `HalfPlane.pow_smul_baseClass_ne`: let `T` be a twist about the circle below `l`, let the group of
  `l` be malnormal, and let the line `x` cross `l`. For `2 ≤ n` the power `T ^ n` moves the class of
  the circle below `x`.
* `PingPong.bridge_malnormal`: the group of a bridge is malnormal.
* `HalfPlane.bridge_moves`: for `2 ≤ n` the `n`-th power of the twist about the bridge moves the
  class of the circle of the same level.

The proof of `pow_smul_baseClass_ne`: the lift of `T ^ n` carries the generator of `x` to an element
that crosses a translate of `x` (`IsTwistLift.crosses_translate`). If the class were fixed, then
this element would be a conjugate of a power of the generator of `x`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LochNessFiniteQuotients

open Set Topology Filter

/-- **A line does not cross its translates.** -/
theorem Line.not_crosses_conj {F P : Type*} [TopologicalSpace P] [Group F] [MulAction F P]
    [ContinuousConstSMul F P] (x : Line F P) (g : F) (j : ℤ) :
    ¬ x.Crosses (g * x.gen ^ j * g⁻¹) := by
  obtain ⟨y, hy⟩ := x.exists_height 0
  have key : ∀ i : ℤ, (g * x.gen ^ j * g⁻¹) ^ i • g • y = g • x.gen ^ (j * i) • y := fun i => by
    rw [conj_zpow, mul_smul, mul_smul, inv_smul_smul, zpow_mul]
  have p : ∀ i : ℕ, (g * x.gen ^ j * g⁻¹) ^ i • g • y = g • x.gen ^ (j * (i : ℤ)) • y := fun i => by
    rw [← key, zpow_natCast]
  have q : ∀ i : ℕ, (g * x.gen ^ j * g⁻¹)⁻¹ ^ i • g • y = g • x.gen ^ (j * -(i : ℤ)) • y :=
    fun i => by rw [← key, zpow_neg, zpow_natCast, inv_pow]
  have h0 : ∀ m : ℤ, x.height (x.gen ^ m • y) = 0 := fun m => by rw [x.height_zpow, hy]
  -- the whole translate lies on one side of `x`
  have s : (∀ m : ℤ, 0 ≤ x.height (g • x.gen ^ m • y)) ∨
      ∀ m : ℤ, x.height (g • x.gen ^ m • y) ≤ 0 := by
    by_cases hg : g ∈ Subgroup.zpowers x.gen
    · exact Or.inl fun m => ((x.height_of_mem hg _).trans (h0 m)).ge
    · have h1 : ∀ z, (x.translate g⁻¹).height z = x.height (g • z) := fun z => by
        rw [Line.height_translate, inv_inv]
      have h2 : ∀ z, x.height z = 0 → (x.translate g⁻¹).height z ≠ 0 := fun z hz => by
        rw [h1]
        exact x.disjoint g hg z hz
      rcases Line.side_of_line h2 with h | h
      · refine Or.inl fun m => ?_
        rw [← h1]
        exact (h _ (h0 m)).le
      · refine Or.inr fun m => ?_
        rw [← h1]
        exact (h _ (h0 m)).le
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · obtain ⟨i, hi⟩ := (h1 (g • y)).exists
    obtain ⟨i', hi'⟩ := (h2 (g • y)).exists
    rw [p] at hi
    rw [q] at hi'
    rcases s with s | s
    · exact absurd hi' (not_lt.2 (s _))
    · exact absurd hi (not_lt.2 (s _))
  · obtain ⟨i, hi⟩ := (h1 (g • y)).exists
    obtain ⟨i', hi'⟩ := (h2 (g • y)).exists
    rw [p] at hi
    rw [q] at hi'
    rcases s with s | s
    · exact absurd hi (not_lt.2 (s _))
    · exact absurd hi' (not_lt.2 (s _))

theorem coe_restrictPunctured_pow (T : Surface ≃ₜ Surface) (h : T basePoint = basePoint) (n : ℕ)
    (x : {x : Surface // x ≠ basePoint}) :
    ((restrictPunctured T h ^ n) x : Surface) = (T ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact congrArg T ih

/-! ### The bridge and the circle of the same level -/

namespace PingPong

/-- The bridge as a Moebius map with the two ends of the half circle as fixed points. -/
theorem moves_bridge {m : ℕ} (hm : 1 ≤ m) : Moves (bridge m hm).1 (brL m) (brR m) (brL m) (brR m)
    ((1 + 2 * rad) ^ 2) ((1 - 2 * rad) ^ 2) := by
  have h := (moves_first m).comp (moves_second m)
  rw [← bridge_val hm] at h
  have a : (1 + 2 * rad) * (-1 - 2 * rad) = -(1 + 2 * rad) ^ 2 := by ring
  have b : (1 - 2 * rad) * (-1 + 2 * rad) = -(1 - 2 * rad) ^ 2 := by ring
  rw [a, b] at h
  exact ⟨fun z => by rw [← h.first z, neg_mul_neg], fun z => by rw [← h.second z, neg_mul_neg],
    fun z => by rw [← h.mixed z, neg_mul_neg]⟩

/-- **The group of a bridge is malnormal.** -/
theorem bridge_malnormal {m : ℕ} (hm : 1 ≤ m) {g : surfaceGroup} {i j : ℤ} (hi : i ≠ 0)
    (h : g⁻¹ * bridge m hm ^ i * g = bridge m hm ^ j) : g ∈ Subgroup.zpowers (bridge m hm) := by
  obtain ⟨r0, r1⟩ := rad_bounds
  have e : (bridge m hm).1 ^ i * g.1 = g.1 * (bridge m hm).1 ^ j := by
    have e1 : bridge m hm ^ i * g = g * bridge m hm ^ j := by
      rw [← h]
      group
    exact congrArg Subtype.val e1
  obtain ⟨a, b, c, d, hg⟩ := isIntegral_of_mem g.2
  obtain ⟨z, hz⟩ := (bridgeLine m hm).exists_height 0
  have hz' : z ∈ bridgeArc m := (bridgeLine_zero hm z).1 hz
  have h1 : 1 - 2 * rad < 0 := by linarith
  have h2 := side_eq_zero_of_conj (moves_bridge hm)
    (by linear_combination (16 * (rad * rad)) * rad_sq)
    (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 h1.ne).symm)
    (one_lt_pow₀ (by linarith : 1 < 1 + 2 * rad) two_ne_zero) (brL_lt_brR m).ne hg hi e hz'
  exact bridge_stabilizer hm g hz' h2

theorem indep_bridge_circle {m : ℕ} (hm : 1 ≤ m) :
    Indep (bridgeLine m hm).gen (circleLine m hm).gen := fun i j e => by
  have h1 : i = 0 := bridge_zpow_ne hm i j e
  rw [h1, zpow_zero] at e
  exact ⟨h1, (circleLine m hm).gen_zpow_eq_one e.symm⟩

theorem bridge_crosses_circle {m : ℕ} (hm : 1 ≤ m) :
    (bridgeLine m hm).Crosses (circleLine m hm).gen :=
  Line.Crosses.symm (l := circleLine m hm) (m := bridgeLine m hm) (indep_bridge_circle hm).symm
    (circle_crosses_bridge hm)

end PingPong

namespace HalfPlane

open PingPong

variable {Γ : Subgroup (Surface ≃ₜ Surface)} {T : Surface ≃ₜ Surface} {h : T basePoint = basePoint}
  {ε c : ℝ} {θ : ℝ → ℝ} {k : Plane ≃ₜ Plane}

/-- **A power `T ^ n` of a twist, with `2 ≤ n`, moves the circles that cross.** The hypothesis `hm`
says that the group of `l` is malnormal: only its own elements conjugate a nonzero power of its
generator into it. -/
theorem pow_smul_baseClass_ne {l x : Line surfaceGroup Plane} (hx : l.Crosses x.gen)
    (hlx : Indep l.gen x.gen) (hm : ∀ g : surfaceGroup, g ∉ Subgroup.zpowers l.gen → ∀ j : ℤ,
      j ≠ 0 → g⁻¹ * l.gen ^ j * g ∉ Subgroup.zpowers l.gen)
    (H : IsTwistLift puncturedCover l ε c θ (restrictPunctured T h) k 0 1) {n : ℕ} (hn : 2 ≤ n)
    {t : fixing Γ basePoint} (ht : toHomeo t = T ^ n) :
    t • baseClass Γ x.gen ≠ baseClass Γ x.gen := by
  intro e
  have cov := isQuotientCoveringMap_punctured
  have Hn := H.pow n
  obtain ⟨φ, hφ⟩ := exists_mulEquiv_of_lifts cov (k := k ^ n) (h := restrictPunctured T h ^ n)
    Hn.lift
  have L : IsLift (toHomeo t) (k ^ n) φ := ⟨fun z => by
    rw [ht]
    exact (congrArg Subtype.val (Hn.lift z)).trans
      (coe_restrictPunctured_pow T h n (puncturedCover z)), hφ⟩
  obtain ⟨a, ha⟩ := exists_zpowers_eq ((smul_baseClass_eq_base_iff t).1 e) L
  have h1 : a * φ x.gen * a⁻¹ ∈ Subgroup.zpowers x.gen := by
    rw [← ha]
    exact Subgroup.mem_zpowers _
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 h1
  have h2 : (n : ℤ) * 0 < 1 ∧ 1 < (n : ℤ) * 1 := by omega
  have h3 := Hn.crosses_translate cov hx hlx hm (Or.inl h2) (hφ x.gen)
  have h4 : (l.gen ^ (1 : ℤ))⁻¹ * φ x.gen * l.gen ^ (1 : ℤ) =
      (l.gen ^ (1 : ℤ))⁻¹ * a⁻¹ * x.gen ^ j * ((l.gen ^ (1 : ℤ))⁻¹ * a⁻¹)⁻¹ := by
    rw [hj]
    group
  rw [Line.crosses_translate, h4] at h3
  exact x.not_crosses_conj _ j h3

/-- **The twist about the bridge moves the circle.** -/
theorem bridge_moves {m : ℕ} (hm : 1 ≤ m)
    (H : IsTwistLift puncturedCover (bridgeLine m hm) ε c θ (restrictPunctured T h) k 0 1) {n : ℕ}
    (hn : 2 ≤ n) {t : fixing Γ basePoint} (ht : toHomeo t = T ^ n) :
    t • baseClass Γ (circleGen m) ≠ baseClass Γ (circleGen m) := by
  refine pow_smul_baseClass_ne (x := circleLine m hm) (bridge_crosses_circle hm)
    (indep_bridge_circle hm) (fun g hg j hj h1 => ?_) H hn ht
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 h1
  exact hg (bridge_malnormal hm hj hi.symm)

end HalfPlane

end LochNessFiniteQuotients

end
