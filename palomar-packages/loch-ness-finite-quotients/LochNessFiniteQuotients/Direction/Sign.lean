/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Direction.Sides
public import LochNessFiniteQuotients.Direction.Turning

/-!
# The twist around a circle has a sign that the mapping class group keeps

Let `w`, `u` and `v` be images of the `n`-th circle under homeomorphisms that fix the point `p` and
preserve the orientation. If the distance of `u` and `v`, seen from `w`, is large, then one has to
turn far around `w` to come from `u` to `v`, and this has a direction.

* `Pos hn w u v` describes one of the two directions by lines, without coordinates. So it is clear
  that homeomorphisms keep it (`Pos.smul`).
* `exists_turning_curve` compares it with a real number that is additive.
* `exists_signs`: the sign is invariant, it changes if `u` and `v` are exchanged, and it stays the
  same if `v` is replaced by a circle that is much closer to `v` than `u` is.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter

namespace LochNessFiniteQuotients.HalfPlane

open PingPong Interlace

/-- The matrices of the group see which lines cross. -/
theorem comparison_mat : Comparison mat := fun l _ hg => crosses_iff_cr l hg

variable {n : ℕ}

/-- The inverse of a generator is a generator. -/
theorem inv_mem_circleRep {Γ : Subgroup (Surface ≃ₜ Surface)} {w : Classes Γ (circleGen n)}
    {x : surfaceGroup} (hx : x ∈ circleRep Γ n w) : x⁻¹ ∈ circleRep Γ n w := by
  obtain ⟨h, k, φ, H, e, hx⟩ := hx
  refine ⟨h, k, φ, H, e, ?_⟩
  rcases hx with hx | hx
  · exact Or.inr (by rw [hx])
  · exact Or.inl (by rw [hx, inv_inv])

/-- The line over a curve that belongs to a lift. -/
def liftLine (hn : 1 ≤ n) {h : Surface ≃ₜ Surface} {k : Plane ≃ₜ Plane} {φ : MulAut surfaceGroup}
    (H : IsLift h k φ) : Line surfaceGroup Plane :=
  (circleLine n hn).map k φ H.map_smul

theorem above_liftLine (hn : 1 ≤ n) {h : Surface ≃ₜ Surface} {k : Plane ≃ₜ Plane}
    {φ : MulAut surfaceGroup} (H : IsLift h k φ) (t : surfaceGroup) :
    (liftLine hn H).Above (φ t) ↔ (circleLine n hn).Above t := Line.above_map

/-- **One of the two directions.** There are lines over `w`, `u` and `v` that cross each other, and
the end of the line over `u` that lies on the inner side of `w` is on the same side of the line over
`v` as the end `x⁺`, where `x` is the generator of the line over `w`. -/
def Pos (hn : 1 ≤ n) (w u v : Classes orientationPreserving (circleGen n)) : Prop :=
  ∃ (h : fixing orientationPreserving basePoint) (k : Plane ≃ₜ Plane) (φ : MulAut surfaceGroup)
    (H : IsLift (toHomeo h) k φ), h • baseClass orientationPreserving (circleGen n) = w ∧
      ∃ y ∈ circleRep orientationPreserving n u, ∃ m : Line surfaceGroup Plane,
        m.gen ∈ circleRep orientationPreserving n v ∧ Cr mat (φ (circleGen n)) y ∧
          Cr mat (φ (circleGen n)) m.gen ∧ Cr mat m.gen y ∧ (liftLine hn H).Above y ∧
            (m.Above y ↔ m.Above (φ (circleGen n)))

/-- Homeomorphisms that preserve the orientation keep the direction. -/
theorem Pos.smul {hn : 1 ≤ n} {w u v : Classes orientationPreserving (circleGen n)}
    (hP : Pos hn w u v) (g : fixing orientationPreserving basePoint) :
    Pos hn (g • w) (g • u) (g • v) := by
  obtain ⟨h, k, φ, H, e, y, hy, m, hm, c1, c2, c3, ha, hs⟩ := hP
  obtain ⟨k₀, φ₀, H₀, -⟩ := exists_isLift (toHomeo_fix g)
  have hx : φ (circleGen n) ∈ circleRep orientationPreserving n w :=
    ⟨h, k, φ, H, e, Or.inl rfl⟩
  have e' : (g * h) • baseClass orientationPreserving (circleGen n) = g • w := by
    rw [← e]
    exact mul_smul g h _
  have ha' : (liftLine hn (H₀.mul H)).Above (φ₀ y) := by
    obtain ⟨t, rfl⟩ := φ.surjective y
    exact (above_liftLine hn (H₀.mul H) t).2 ((above_liftLine hn H t).1 ha)
  have hs' : (m.map k₀ φ₀ H₀.map_smul).Above (φ₀ y) ↔
      (m.map k₀ φ₀ H₀.map_smul).Above (φ₀ (φ (circleGen n))) :=
    Line.above_map.trans (hs.trans Line.above_map.symm)
  exact ⟨g * h, k₀ * k, φ₀ * φ, H₀.mul H, e', φ₀ y, lift_mem_circleRep H₀ hy,
    m.map k₀ φ₀ H₀.map_smul, lift_mem_circleRep H₀ hm,
    (cr_lift hn isRep_mat comparison_mat H₀.map_smul hx hy).2 c1,
    (cr_lift hn isRep_mat comparison_mat H₀.map_smul hx hm).2 c2,
    (cr_lift hn isRep_mat comparison_mat H₀.map_smul hm hy).2 c3, ha', hs'⟩

theorem pos_smul_iff (hn : 1 ≤ n) (g : fixing orientationPreserving basePoint)
    (w u v : Classes orientationPreserving (circleGen n)) :
    Pos hn (g • w) (g • u) (g • v) ↔ Pos hn w u v := by
  refine ⟨fun h => ?_, fun h => h.smul g⟩
  have h1 := h.smul g⁻¹
  have e : ∀ t : Classes orientationPreserving (circleGen n), g⁻¹ • g • t = t := fun t =>
    inv_smul_smul g t
  rwa [e, e, e] at h1

/-! ### Comparison with a real number -/

/-- The three elements `y`, `z` and `x` of `Pos`, for a line over `w` that is given. -/
theorem Pos.exists_of_lift {hn : 1 ≤ n} {h : fixing orientationPreserving basePoint}
    {k : Plane ≃ₜ Plane} {φ : MulAut surfaceGroup} (H : IsLift (toHomeo h) k φ)
    {u v : Classes orientationPreserving (circleGen n)}
    (hP : Pos hn (h • baseClass orientationPreserving (circleGen n)) u v) :
    ∃ y ∈ circleRep orientationPreserving n u, ∃ m : Line surfaceGroup Plane,
      m.gen ∈ circleRep orientationPreserving n v ∧ Cr mat (φ (circleGen n)) y ∧
        Cr mat (φ (circleGen n)) m.gen ∧ Cr mat m.gen y ∧ (liftLine hn H).Above y ∧
          (m.Above y ↔ m.Above (φ (circleGen n))) := by
  obtain ⟨h', k', φ', H', e, y, hy, m, hm, c1, c2, c3, ha, hs⟩ := hP
  obtain ⟨a, ea, hA⟩ := above_iff_of_lifts hn H H' e.symm
  have hx : φ' (circleGen n) ∈ circleRep orientationPreserving n
      (h' • baseClass orientationPreserving (circleGen n)) := ⟨h', k', φ', H', rfl, Or.inl rfl⟩
  have hi : NoPower y (φ' (circleGen n)) :=
    (Cr.indep isRep_mat (zpow_eq_one_of_mem hn hx) (zpow_eq_one_of_mem hn hy) c1).symm.noPower
  have back : ∀ t : surfaceGroup, a⁻¹ * (a * t * a⁻¹) * a = t := fun t => by group
  refine ⟨a * y * a⁻¹, conj_mem_circleRep a hy, m.translate a, conj_mem_circleRep a hm, ?_, ?_,
    (isRep_mat.cr_conj a).2 c3, (hA y hi).2 ha, ?_⟩
  · rw [ea]
    exact (isRep_mat.cr_conj a).2 c1
  · rw [ea]
    exact (isRep_mat.cr_conj a).2 c2
  · rw [Line.above_translate, Line.above_translate, ea, back, back]
    exact hs

/-- **The direction is the sign of a real number.** For a line over `w` with the generator `x` there
is a function `S`, so that `S z - S y` is the twist number of `y` and `z` at `x` up to an error of
1 and up to the sign, and if it is not small, its sign is the direction from `u` to `v`. Here `y`
and `z` belong to `u` and `v`. -/
theorem exists_turning_curve (hn : 1 ≤ n) {h : fixing orientationPreserving basePoint}
    {k : Plane ≃ₜ Plane} {φ : MulAut surfaceGroup} (H : IsLift (toHomeo h) k φ)
    (hφ : 4 < tr (toReal (mat (φ (circleGen n)))) ^ 2) :
    ∃ S : surfaceGroup → ℝ,
      (∀ y z, Cr mat (φ (circleGen n)) y → Cr mat (φ (circleGen n)) z →
        (∀ N : ℕ, N + 1 ≤ tw mat (φ (circleGen n)) y z → (N : ℝ) < |S z - S y|) ∧
          |S z - S y| ≤ tw mat (φ (circleGen n)) y z + 1) ∧
      ∀ u v, ∀ y ∈ circleRep orientationPreserving n u, ∀ z ∈ circleRep orientationPreserving n v,
        Cr mat (φ (circleGen n)) y → Cr mat (φ (circleGen n)) z → 2 < |S z - S y| →
          (Pos hn (h • baseClass orientationPreserving (circleGen n)) u v ↔ 0 < S z - S y) := by
  obtain ⟨S, h1, h2⟩ : ∃ S : surfaceGroup → ℝ,
      (∀ y z, Cr mat (φ (circleGen n)) y → Cr mat (φ (circleGen n)) z →
        (∀ N : ℕ, N + 1 ≤ tw mat (φ (circleGen n)) y z → (N : ℝ) < |S z - S y|) ∧
          |S z - S y| ≤ tw mat (φ (circleGen n)) y z + 1) ∧
      ∀ (y : surfaceGroup) (m : Line surfaceGroup Plane), (∀ j : ℤ, y ^ j = 1 → j = 0) →
        Cr mat (φ (circleGen n)) y → Cr mat (φ (circleGen n)) m.gen → Cr mat m.gen y →
          (liftLine hn H).Above y →
            ((m.Above y ↔ m.Above (φ (circleGen n))) ↔ 0 < S m.gen - S y) :=
    exists_turning (liftLine hn H) hφ
  refine ⟨S, h1, fun u v y hy z hz c1 c2 hd => ?_⟩
  have hx : φ (circleGen n) ∈ circleRep orientationPreserving n
      (h • baseClass orientationPreserving (circleGen n)) := ⟨h, k, φ, H, rfl, Or.inl rfl⟩
  have tx := zpow_eq_one_of_mem hn hx
  -- two elements of the same curve have almost the same value
  have same : ∀ {w} {a b : surfaceGroup}, a ∈ circleRep orientationPreserving n w →
      b ∈ circleRep orientationPreserving n w → Cr mat (φ (circleGen n)) a →
        Cr mat (φ (circleGen n)) b → |S b - S a| ≤ 1 := by
    intro w a b ha hb d1 d2
    have h3 := (h1 a b d1 d2).2
    have h4 : tw mat (φ (circleGen n)) a b = 0 :=
      (circleFamily orientationPreserving hn isRep_mat comparison_mat).tw_self ha hb
    rw [h4, Nat.cast_zero, zero_add] at h3
    exact h3
  constructor
  · intro hP
    obtain ⟨y', hy', m, hm, d1, d2, d3, ha, hs⟩ := hP.exists_of_lift H
    have h3 := (h2 y' m (zpow_eq_one_of_mem hn hy') d1 d2 d3 ha).1 hs
    have h4 := abs_le.1 (same hy hy' c1 d1)
    have h5 := abs_le.1 (same hz hm c2 d2)
    rcases lt_abs.1 hd with h6 | h6
    · linarith
    · linarith
  · intro hp
    have hd' : 2 < S z - S y := by rwa [abs_of_pos hp] at hd
    -- a translate of `y` crosses `z`
    obtain ⟨i, hi⟩ : ∃ i : ℤ, Cr mat (φ (circleGen n) ^ i * y * (φ (circleGen n) ^ i)⁻¹) z := by
      by_contra hne
      have h3 : tw mat (φ (circleGen n)) y z = 0 := by
        have h4 : {i : ℤ | Cr mat (φ (circleGen n) ^ i * y * (φ (circleGen n) ^ i)⁻¹) z} = ∅ :=
          Set.eq_empty_of_forall_notMem fun i h5 => hne ⟨i, h5⟩
        unfold tw
        rw [h4, Set.ncard_empty]
      have h6 := (h1 y z c1 c2).2
      rw [h3, Nat.cast_zero, zero_add] at h6
      linarith
    have hy₁ := conj_mem_circleRep (φ (circleGen n) ^ i) hy
    have d1 : Cr mat (φ (circleGen n)) (φ (circleGen n) ^ i * y * (φ (circleGen n) ^ i)⁻¹) := by
      have h4 : φ (circleGen n) ^ i * φ (circleGen n) * (φ (circleGen n) ^ i)⁻¹ =
          φ (circleGen n) := by group
      have h5 := (isRep_mat.cr_conj (φ (circleGen n) ^ i)).2 c1
      rwa [h4] at h5
    generalize φ (circleGen n) ^ i * y * (φ (circleGen n) ^ i)⁻¹ = y₁ at hi hy₁ d1
    -- one of its two ends lies above the line
    obtain ⟨y₂, hy₂, e1, e2, ha⟩ : ∃ y₂ ∈ circleRep orientationPreserving n u,
        Cr mat (φ (circleGen n)) y₂ ∧ Cr mat z y₂ ∧ (liftLine hn H).Above y₂ := by
      have h3 : (liftLine hn H).Crosses y₁ := (crosses_iff_cr (liftLine hn H)
        (Cr.indep isRep_mat tx (zpow_eq_one_of_mem hn hy₁) d1).symm).2 d1
      rcases h3 with h3 | h3
      · exact ⟨y₁, hy₁, d1, hi.symm, h3.1⟩
      · exact ⟨y₁⁻¹, inv_mem_circleRep hy₁, isRep_mat.cr_inv_right.2 d1,
          isRep_mat.cr_inv_right.2 hi.symm, h3.2⟩
    obtain ⟨m, rfl⟩ := exists_line_of_mem hn hz
    have h3 := abs_le.1 (same hy hy₂ c1 e1)
    refine ⟨h, k, φ, H, rfl, y₂, hy₂, m, hz, e1, c2, e2, ha, ?_⟩
    exact (h2 y₂ m (zpow_eq_one_of_mem hn hy₂) e1 c2 e2 ha).2 (by linarith)

/-! ### The sign -/

/-- A line over `w` and elements over other curves that cross it. -/
theorem exists_lift_crossing (hn : 1 ≤ n) (w : Classes orientationPreserving (circleGen n)) :
    ∃ (h : fixing orientationPreserving basePoint) (k : Plane ≃ₜ Plane) (φ : MulAut surfaceGroup),
      IsLift (toHomeo h) k φ ∧ h • baseClass orientationPreserving (circleGen n) = w ∧
        ∀ u, w ≠ u → ∃ y ∈ circleRep orientationPreserving n u, Cr mat (φ (circleGen n)) y := by
  obtain ⟨h, rfl⟩ := exists_smul_baseClass w
  obtain ⟨k, φ, H, -⟩ := exists_isLift (toHomeo_fix h)
  have hx : φ (circleGen n) ∈ circleRep orientationPreserving n
      (h • baseClass orientationPreserving (circleGen n)) := ⟨h, k, φ, H, rfl, Or.inl rfl⟩
  exact ⟨h, k, φ, H, rfl, fun u hu =>
    (circleFamily orientationPreserving hn isRep_mat comparison_mat).exists_crossing isRep_mat
      hu.symm hx⟩

open Classical in
/-- **The twist around a circle has a sign.** For the images `w`, `u` and `v` of the `n`-th circle
let the sign be `1` in the direction `Pos` and `-1` otherwise. Homeomorphisms that preserve the
orientation keep it. If the distance of `u` and `v`, seen from `w`, is large, then the sign from `v`
to `u` is the opposite one, and it is the same for `v` and for a curve that is much closer to
`v`. -/
theorem exists_signs (hn : 1 ≤ n) :
    ∃ e : Classes orientationPreserving (circleGen n) →
        Classes orientationPreserving (circleGen n) →
          Classes orientationPreserving (circleGen n) → ℤˣ,
      (∀ (g : fixing orientationPreserving basePoint)
        (w u v : Classes orientationPreserving (circleGen n)),
          e (g • w) (g • u) (g • v) = e w u v) ∧
      (∀ w u v, w ≠ u → w ≠ v →
        5 + 10 < (circleFamily orientationPreserving hn isRep_mat comparison_mat).dist w u v →
          e w v u = -e w u v) ∧
      ∀ w u v t, w ≠ u → w ≠ v → w ≠ t →
        (circleFamily orientationPreserving hn isRep_mat comparison_mat).dist w v t + (5 + 10) <
          (circleFamily orientationPreserving hn isRep_mat comparison_mat).dist w u v →
            e w u t = e w u v := by
  refine ⟨fun w u v => if Pos hn w u v then 1 else -1, fun g w u v => ?_, ?_, ?_⟩
  · exact if_congr (pos_smul_iff hn g w u v) rfl rfl
  · intro w u v hu hv hd
    obtain ⟨h, k, φ, H, rfl, hc⟩ := exists_lift_crossing hn w
    obtain ⟨y, hy, c1⟩ := hc u hu
    obtain ⟨z, hz, c2⟩ := hc v hv
    obtain ⟨S, h1, h2⟩ := exists_turning_curve hn H (Cross.four_lt c1)
    have hx : φ (circleGen n) ∈ circleRep orientationPreserving n
        (h • baseClass orientationPreserving (circleGen n)) := ⟨h, k, φ, H, rfl, Or.inl rfl⟩
    have d1 := (circleFamily orientationPreserving hn isRep_mat comparison_mat).dist_le isRep_mat
      hx hy hz c1 c2
    have d2 : (2 : ℝ) < |S z - S y| := by exact_mod_cast (h1 y z c1 c2).1 2 (by omega)
    have p1 := h2 u v y hy z hz c1 c2 d2
    have p2 := h2 v u z hz y hy c2 c1 (by rwa [abs_sub_comm])
    change (if Pos hn _ v u then (1 : ℤˣ) else -1) = -(if Pos hn _ u v then (1 : ℤˣ) else -1)
    rcases lt_abs.1 d2 with h3 | h3
    · have h4 : ¬ Pos hn (h • baseClass orientationPreserving (circleGen n)) v u := fun h5 => by
        linarith [p2.1 h5]
      rw [ite_eq_left (p1.2 (by linarith)), ite_eq_right h4]
    · have h4 : ¬ Pos hn (h • baseClass orientationPreserving (circleGen n)) u v := fun h5 => by
        linarith [p1.1 h5]
      rw [ite_eq_right h4, ite_eq_left (p2.2 (by linarith)), neg_neg]
  · intro w u v t hu hv ht hd
    obtain ⟨h, k, φ, H, rfl, hc⟩ := exists_lift_crossing hn w
    obtain ⟨y, hy, c1⟩ := hc u hu
    obtain ⟨z, hz, c2⟩ := hc v hv
    obtain ⟨r, hr, c3⟩ := hc t ht
    obtain ⟨S, h1, h2⟩ := exists_turning_curve hn H (Cross.four_lt c1)
    have hx : φ (circleGen n) ∈ circleRep orientationPreserving n
        (h • baseClass orientationPreserving (circleGen n)) := ⟨h, k, φ, H, rfl, Or.inl rfl⟩
    have d1 := (circleFamily orientationPreserving hn isRep_mat comparison_mat).dist_le isRep_mat
      hx hy hz c1 c2
    have d2 := (circleFamily orientationPreserving hn isRep_mat comparison_mat).le_dist isRep_mat
      hx hz hr c2 c3
    have d3 : (tw mat (φ (circleGen n)) z r : ℝ) + 3 < |S z - S y| := by
      exact_mod_cast (h1 y z c1 c2).1 (tw mat (φ (circleGen n)) z r + 3) (by omega)
    have d4 := abs_le.1 (h1 z r c2 c3).2
    have h0 : (0 : ℝ) ≤ tw mat (φ (circleGen n)) z r := Nat.cast_nonneg _
    have key : 2 < |S z - S y| ∧ 2 < |S r - S y| ∧ (0 < S r - S y ↔ 0 < S z - S y) := by
      rcases lt_abs.1 d3 with h3 | h3
      · exact ⟨lt_abs.2 (Or.inl (by linarith)), lt_abs.2 (Or.inl (by linarith)),
          iff_of_true (by linarith) (by linarith)⟩
      · exact ⟨lt_abs.2 (Or.inr (by linarith)), lt_abs.2 (Or.inr (by linarith)),
          iff_of_false (fun h4 => by linarith) (fun h4 => by linarith)⟩
    exact if_congr ((h2 u t y hy r hr c1 c3 key.2.1).trans
      (key.2.2.trans (h2 u v y hy z hz c1 c2 key.1).symm)) rfl rfl

end LochNessFiniteQuotients.HalfPlane

end
