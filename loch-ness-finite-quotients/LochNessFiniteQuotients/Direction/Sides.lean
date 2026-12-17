/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Circles
public import LochNessFiniteQuotients.Direction.LoopWinding

/-!
# A homeomorphism that preserves the orientation keeps the sides of the circles

The line `circleLine n` has the inside of the `n`-th circle above it, and this part of the surface
is compact, up to the point `p`. A homeomorphism carries it to a compact part again. So a lift that
keeps `circleGen n` cannot exchange the two sides of the line.

* `PingPong.above_iff_of_fix`: let `k` be a homeomorphism of the plane that carries the action of
  the group to itself, by an automorphism `φ` with `φ (circleGen n) = circleGen n`, and let no
  `v ^ i` with `i ≠ 0` be a power of `circleGen n` (`NoPower`). Then the ends of `φ v` and `v` lie
  on the same side of the line of the `n`-th circle. For if `k` exchanges the
  sides, then `φ` maps all bridges of higher level, which lie outside, into the group of the inside.
  This group is finitely generated, but the bridges do not lie in a finitely generated subgroup.
* `HalfPlane.above_iff_of_lifts`: two lifts that carry the circle to lines over the same curve on
  the surface give the same direction and the same sides, up to an element of the group. This needs
  that the homeomorphisms preserve the orientation (`Direction/LoopWinding.lean`).
-/

@[expose] public section

set_option autoImplicit false

open Set Filter

namespace LochNessFiniteQuotients

namespace PingPong

/-! ### Sides of conjugates -/

/-- A conjugate of the circle has no power in common with the circle, except by powers of it. -/
theorem circle_noPower {n : ℕ} (hn : 1 ≤ n) {g : surfaceGroup}
    (hg : g ∉ Subgroup.zpowers (circleGen n)) :
    NoPower (g * circleGen n * g⁻¹) (circleGen n) := by
  intro i j e
  by_contra hi
  have h1 := circle_malnormal hn (g := g⁻¹) (j := j) hi (by rw [inv_inv, ← conj_zpow]; exact e)
  have h2 := Subgroup.inv_mem _ h1
  rw [inv_inv] at h2
  exact hg h2

/-- The side of a conjugate of an element of the inner group is the side of a translate of
`mid 0`. -/
theorem above_conj_inner {n : ℕ} (hn : 1 ≤ n) {g v : surfaceGroup} (hv : v ∈ innerGroup n)
    (hf : NoPower (g * v * g⁻¹) (circleGen n)) :
    (circleLine n hn).Above (g * v * g⁻¹) ↔ axisSide n (g • mid 0) < 0 :=
  Line.above_conj_iff (l := circleLine n hn) (y := mid 0) hf fun i =>
    (circleLine_pos hn _).trans ((mem_innerGroup_iff hn).1 (Subgroup.pow_mem _ hv i) g).symm

/-- The loop around the point lies inside the circle. -/
theorem above_loop {n : ℕ} (hn : 1 ≤ n) : (circleLine n hn).Above loop := by
  have h1 := above_conj_inner hn (g := 1) (loop_mem_innerGroup n) (loop_noPower hn 1)
  rw [one_mul, inv_one, mul_one, one_smul] at h1
  exact h1.2 (axisSide_mid_neg hn (neg_nonpos.2 (Nat.cast_nonneg n)) (Nat.cast_nonneg n))

/-! ### A lift that keeps the circle keeps its sides -/

/-- An automorphism that keeps the circle keeps the elements without a common power. -/
theorem noPower_map {n : ℕ} {φ : surfaceGroup ≃* surfaceGroup} (hc : φ (circleGen n) = circleGen n)
    {v : surfaceGroup} (hv : NoPower v (circleGen n)) : NoPower (φ v) (circleGen n) := by
  intro i j e
  refine hv i j (φ.injective ?_)
  rw [map_zpow, map_zpow, hc]
  exact e

/-- No automorphism maps all bridges of higher level into the inner group. -/
theorem not_all_bridges {n : ℕ} (φ : surfaceGroup ≃* surfaceGroup)
    (h : ∀ m (hm : 1 ≤ m), n < m → φ (bridge m hm) ∈ innerGroup n) : False := by
  obtain ⟨T, hT, eT⟩ := fg_innerGroup n
  let ψ : surfaceGroup →* surfaceGroup := φ.symm.toMonoidHom
  have hψ : ∀ x, ψ (φ x) = x := φ.symm_apply_apply
  obtain ⟨N, hN⟩ := exists_le_innerGroup (hT.image ψ)
  have hm : 1 ≤ max n N + 1 := Nat.le_add_left _ _
  have h2 := h (max n N + 1) hm (Nat.lt_succ_of_le (le_max_left _ _))
  rw [eT] at h2
  have h3 : ψ (φ (bridge (max n N + 1) hm)) ∈ Subgroup.closure (ψ '' T) := by
    rw [← MonoidHom.map_closure]
    exact Subgroup.mem_map_of_mem ψ h2
  have h4 : ψ (φ (bridge (max n N + 1) hm)) = 1 * bridge (max n N + 1) hm * 1⁻¹ := by
    rw [hψ, one_mul, inv_one, mul_one]
  rw [h4] at h3
  exact bridge_conj_not_mem hm (Nat.lt_succ_of_le (le_max_right _ _)) 1 (hN h3)

/-- If `φ` exchanges the sides of the circle, it maps the bridges of higher level into the inner
group. -/
theorem bridge_mem_of_swap {n : ℕ} (hn : 1 ≤ n) {φ : surfaceGroup ≃* surfaceGroup}
    (hc : φ (circleGen n) = circleGen n)
    (sw : ∀ w, NoPower w (circleGen n) →
      ((circleLine n hn).Above (φ w) ↔ ¬ (circleLine n hn).Above w))
    {m : ℕ} (hm : 1 ≤ m) (hnm : n < m) : φ (bridge m hm) ∈ innerGroup n := by
  have D := domain_innerGroup hn (loop_mem_innerGroup n) (loop_noPower hn)
  refine D.mem_of_same _ fun g' => ?_
  obtain ⟨g, rfl⟩ := φ.surjective g'
  have hcE := circleGen_mem_innerGroup n
  have fb : NoPower (g * bridge m hm * g⁻¹) (circleGen n) :=
    bridge_noPower hm hnm (w := circleGen n) (g₁ := 1)
      (by rw [one_mul, inv_one, mul_one]; exact hcE) g
  have e : ∀ v, φ g * φ v * (φ g)⁻¹ = φ (g * v * g⁻¹) := fun v => by
    rw [map_mul, map_mul, map_inv]
  by_cases hg : g ∈ Subgroup.zpowers (circleGen n)
  · -- both elements lie above the line
    have hg' : φ g ∈ Subgroup.zpowers (circleGen n) := by
      obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.1 hg
      refine Subgroup.mem_zpowers_iff.2 ⟨t, ?_⟩
      rw [← ht, map_zpow, hc]
    have h1 : ¬ (circleLine n hn).Above (g * bridge m hm * g⁻¹) := fun h =>
      Line.not_above_and_below
        ((Line.above_conj_of_mem (l := circleLine n hn) (v := bridge m hm) hg).1 h)
        (below_bridge hn hm hnm)
    refine iff_of_true ?_ ((Line.above_conj_of_mem (l := circleLine n hn) hg').2 (above_loop hn))
    rw [e]
    exact (sw _ fb).2 h1
  · have i1 : (circleLine n hn).Above (φ g * φ (bridge m hm) * (φ g)⁻¹) ↔
        ¬ (circleLine n hn).Above (g * circleGen n * g⁻¹) := by
      rw [e]
      exact (sw _ fb).trans (not_congr (above_bridge_iff hn hm hnm hg))
    have e2 : φ g * circleGen n * (φ g)⁻¹ = φ (g * circleGen n * g⁻¹) := by
      rw [← e, hc]
    have i2 : (circleLine n hn).Above (φ g * circleGen n * (φ g)⁻¹) ↔
        ¬ (circleLine n hn).Above (g * circleGen n * g⁻¹) := by
      rw [e2]
      exact sw _ (circle_noPower hn hg)
    have f2 : NoPower (φ g * circleGen n * (φ g)⁻¹) (circleGen n) := by
      rw [e2]
      exact noPower_map hc (circle_noPower hn hg)
    exact i1.trans (i2.symm.trans ((above_conj_inner hn hcE f2).trans
      (above_conj_inner hn (loop_mem_innerGroup n) (loop_noPower hn (φ g))).symm))

/-- **A lift that keeps the circle keeps its sides.** -/
theorem above_iff_of_fix {n : ℕ} (hn : 1 ≤ n) {k : Plane ≃ₜ Plane}
    {φ : surfaceGroup ≃* surfaceGroup}
    (hk : ∀ (g : surfaceGroup) (x : Plane), k (g • x) = φ g • k x)
    (hc : φ (circleGen n) = circleGen n) {v : surfaceGroup} (hv : NoPower v (circleGen n)) :
    (circleLine n hn).Above (φ v) ↔ (circleLine n hn).Above v := by
  have hW : ∀ {w : surfaceGroup}, NoPower w (circleGen n) →
      ∀ i j : ℤ, φ w ^ i = ((circleLine n hn).map k φ hk).gen ^ j → i = 0 := by
    intro w hw i j e
    refine hw i j (φ.injective ?_)
    rw [map_zpow, map_zpow]
    exact e
  obtain ⟨d, h | h⟩ := Line.exists_far_sign (l := (circleLine n hn).map k φ hk)
    (m := circleLine n hn) (congrArg Subgroup.zpowers hc)
  · have h1 : ((circleLine n hn).map k φ hk).Above (φ v) ↔ (circleLine n hn).Above (φ v) :=
      (Line.above_iff_of_sign ((circleLine n hn).map k φ hk) h.1 h.2 (hW hv)).1
    exact h1.symm.trans Line.above_map
  · refine (not_all_bridges (n := n) φ fun m hm hnm =>
      bridge_mem_of_swap hn hc (fun w hw => ?_) hm hnm).elim
    have h1 : ((circleLine n hn).map k φ hk).Above (φ w) ↔ (circleLine n hn).flip.Above (φ w) :=
      (Line.above_iff_of_sign (f := (circleLine n hn).flip.height) ((circleLine n hn).map k φ hk)
        (fun x hx => Line.height_flip_pos.2 (h.1 x hx))
        (fun x hx => Line.height_flip_neg.2 (h.2 x hx)) (hW hw)).1
    have h2 : (circleLine n hn).Below (φ w) ↔ (circleLine n hn).Above w :=
      (h1.trans (circleLine n hn).above_flip).symm.trans Line.above_map
    exact ⟨fun h3 h4 => Line.not_above_and_below h3 (h2.2 h4), fun h3 =>
      ((circleLine n hn).above_or_below (noPower_map hc hw)).resolve_right fun h4 => h3 (h2.1 h4)⟩

end PingPong

/-! ### Two lifts to lines over the same curve -/

namespace HalfPlane

open PingPong

/-- **Direction and sides belong to the curve.** Two homeomorphisms that preserve the orientation
and carry the `n`-th circle to the same class give the same line, with the same direction and the
same sides, up to an element of the group. -/
theorem above_iff_of_lifts {n : ℕ} (hn : 1 ≤ n) {h h' : fixing orientationPreserving basePoint}
    {k k' : Plane ≃ₜ Plane} {φ φ' : MulAut surfaceGroup} (H : IsLift (toHomeo h) k φ)
    (H' : IsLift (toHomeo h') k' φ')
    (e : h • baseClass orientationPreserving (circleGen n) =
      h' • baseClass orientationPreserving (circleGen n)) :
    ∃ a : surfaceGroup, φ (circleGen n) = a * φ' (circleGen n) * a⁻¹ ∧
      ∀ v, NoPower v (φ' (circleGen n)) →
        (((circleLine n hn).map k φ H.map_smul).Above (a * v * a⁻¹) ↔
          ((circleLine n hn).map k' φ' H'.map_smul).Above v) := by
  have h1 : h⁻¹ * h' ∈ classGroup orientationPreserving (circleGen n) :=
    (smul_baseClass_eq_iff h h').1 e
  have L : IsLift (toHomeo (h⁻¹ * h')) (k⁻¹ * k') (φ⁻¹ * φ') := H.inv.mul H'
  obtain ⟨g, hg⟩ := exists_zpowers_eq h1 L
  have hw : ∀ x, KeepsWinding (toHomeo (h⁻¹ * h')) x :=
    mem_orientationPreserving.1 (h⁻¹ * h').1.2
  have hc : g * (φ⁻¹ * φ') (circleGen n) * g⁻¹ = circleGen n :=
    conj_eq_of_conj_eq_or_inv (hw basePoint) (toHomeo_fix _) L
      (eq_or_eq_inv_of_zpowers (b := circleGen n)
        (fun j hj => (circleLine n hn).gen_zpow_eq_one hj) hg)
  have hφ : ∀ x, (MulAut.conj g * (φ⁻¹ * φ')) x = g * (φ⁻¹ * φ') x * g⁻¹ := fun _ => rfl
  refine ⟨φ g, ?_, fun v hv => ?_⟩
  · rw [← map_conj_eq φ φ' g, hc]
  · obtain ⟨u, rfl⟩ := φ'.surjective v
    have hu : NoPower u (circleGen n) := fun i j e =>
      hv i j (by rw [← map_zpow, ← map_zpow, e])
    have h2 := above_iff_of_fix hn (φ := MulAut.conj g * (φ⁻¹ * φ')) (L.conj g).map_smul
      ((hφ _).trans hc) hu
    rw [hφ] at h2
    rw [← map_conj_eq φ φ' g]
    exact Line.above_map.trans (h2.trans Line.above_map.symm)

end HalfPlane

end LochNessFiniteQuotients
