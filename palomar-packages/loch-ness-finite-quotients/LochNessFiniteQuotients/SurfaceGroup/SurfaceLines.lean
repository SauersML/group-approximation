/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.SurfaceGroup.InnerGroup
public import LochNessFiniteQuotients.Twist.Ends

/-!
# Two kinds of lines for the surface group

* `circleLine n`: the axis of the `n`-th circle. The points inside the circle lie above it.
* `bridgeLine m`: the axis of `bridge m`, the product of the letters `m` and `m + 1`. It is the half
  circle with centre `m + 1 / 2` through the fixed points of the two half-turns, so both letters
  keep it.
* `circle_crosses_bridge`: the circle of level `m` crosses `bridge m`.
-/

@[expose] public section

set_option autoImplicit false

namespace LochNessFiniteQuotients.PingPong

open Set Filter

noncomputable section

/-! ### The circle -/

/-- The axis of the `n`-th circle as a line. -/
def circleLine (n : ℕ) (hn : 1 ≤ n) : Line surfaceGroup Plane where
  chart := (exists_line hn).choose
  gen := circleGen n
  chart_gen := (exists_line hn).choose_spec.1
  disjoint := (exists_line hn).choose_spec.2.1

theorem circleLine_pos {n : ℕ} (hn : 1 ≤ n) (z : Plane) :
    0 < (circleLine n hn).height z ↔ axisSide n z < 0 := ((exists_line hn).choose_spec.2.2 z).1

theorem circleLine_neg {n : ℕ} (hn : 1 ≤ n) (z : Plane) :
    (circleLine n hn).height z < 0 ↔ 0 < axisSide n z := ((exists_line hn).choose_spec.2.2 z).2.1

theorem circleLine_zero {n : ℕ} (hn : 1 ≤ n) (z : Plane) :
    (circleLine n hn).height z = 0 ↔ z ∈ arc n 0 := ((exists_line hn).choose_spec.2.2 z).2.2

/-! ### The half circle of the bridge -/

/-- The radius of the half circle. -/
def rad : ℝ := √(1 / 2)

theorem rad_sq : rad * rad = 1 / 2 := Real.mul_self_sqrt (by norm_num)

theorem rad_bounds : 7 / 10 < rad ∧ rad < 71 / 100 :=
  ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

/-- The left end. -/
def brL (m : ℕ) : ℝ := m + 1 / 2 - rad

/-- The right end. -/
def brR (m : ℕ) : ℝ := m + 1 / 2 + rad

/-- The half circle. -/
def bridgeArc (m : ℕ) : Set Plane := {z | side (brL m) (brR m) z = 0}

theorem brL_lt_brR (m : ℕ) : brL m < brR m := by
  have h := rad_bounds.1
  unfold brL brR
  linarith

theorem moves_first (m : ℕ) :
    Moves (halfTurn m) (brR m) (brL m) (brL m) (brR m) (1 + 2 * rad) (1 - 2 * rad) := by
  have h := Moves.of_mob (a := 2 * m) (b := -2 * m ^ 2 - 1 / 2) (c := 2) (d := -2 * m) (by ring)
    (x := brR m) (y := brL m) (x' := brL m) (y' := brR m)
    (by unfold brL brR; linear_combination (-2 : ℝ) * rad_sq)
    (by unfold brL brR; linear_combination (-2 : ℝ) * rad_sq)
  have e1 : 2 * brR m + -2 * m = 1 + 2 * rad := by
    unfold brR
    ring
  have e2 : 2 * brL m + -2 * m = 1 - 2 * rad := by
    unfold brL
    ring
  rw [e1, e2] at h
  exact h

theorem moves_second (m : ℕ) : Moves (halfTurn ((m : ℝ) + 1)) (brL m) (brR m) (brR m) (brL m)
    (-1 - 2 * rad) (-1 + 2 * rad) := by
  have h := Moves.of_mob (a := 2 * ((m : ℝ) + 1)) (b := -2 * ((m : ℝ) + 1) ^ 2 - 1 / 2) (c := 2)
    (d := -2 * ((m : ℝ) + 1)) (by ring) (x := brL m) (y := brR m) (x' := brR m) (y' := brL m)
    (by unfold brL brR; linear_combination (-2 : ℝ) * rad_sq)
    (by unfold brL brR; linear_combination (-2 : ℝ) * rad_sq)
  have e1 : 2 * brL m + -2 * ((m : ℝ) + 1) = -1 - 2 * rad := by
    unfold brL
    ring
  have e2 : 2 * brR m + -2 * ((m : ℝ) + 1) = -1 + 2 * rad := by
    unfold brR
    ring
  rw [e1, e2] at h
  exact h

theorem first_mem_iff (m : ℕ) (z : Plane) : halfTurn m z ∈ bridgeArc m ↔ z ∈ bridgeArc m := by
  have h := (moves_first m).zero_iff (by
    have e : (1 + 2 * rad) * (1 - 2 * rad) = -1 := by linear_combination (-4 : ℝ) * rad_sq
    rw [e]
    norm_num) z
  rw [side_comm (brR m)] at h
  exact h

theorem second_mem_iff (m : ℕ) (z : Plane) :
    halfTurn ((m : ℝ) + 1) z ∈ bridgeArc m ↔ z ∈ bridgeArc m := by
  have h := (moves_second m).zero_iff (by
    have e : (-1 - 2 * rad) * (-1 + 2 * rad) = -1 := by linear_combination (-4 : ℝ) * rad_sq
    rw [e]
    norm_num) z
  rw [side_comm (brR m)] at h
  exact h

/-! ### The track of the bridge -/

theorem ne_first {m : ℕ} (hm : 1 ≤ m) : (m : ℤ) ≠ 0 := by omega

theorem ne_second (m : ℕ) : (m : ℤ) + 1 ≠ 0 := by omega

/-- The letters along the bridge. -/
def bridgeLetter (m : ℕ) (hm : 1 ≤ m) (k : ℤ) : Letter :=
  if k % 2 = 0 then .turn m (ne_first hm) else .turn (m + 1) (ne_second m)

theorem bridgeLetter_even {m : ℕ} (hm : 1 ≤ m) {k : ℤ} (h : k % 2 = 0) :
    bridgeLetter m hm k = .turn m (ne_first hm) := ite_eq_left h

theorem bridgeLetter_odd {m : ℕ} (hm : 1 ≤ m) {k : ℤ} (h : k % 2 ≠ 0) :
    bridgeLetter m hm k = .turn (m + 1) (ne_second m) := ite_eq_right h

theorem letterMap_first {m : ℕ} (hm : 1 ≤ m) :
    letterMap (.turn m (ne_first hm)) = halfTurn m := by
  change halfTurn ((m : ℤ) : ℝ) = halfTurn m
  rw [Int.cast_natCast]

theorem letterMap_second (m : ℕ) :
    letterMap (.turn (m + 1) (ne_second m)) = halfTurn ((m : ℝ) + 1) := by
  change halfTurn (((m : ℤ) + 1 : ℤ) : ℝ) = halfTurn ((m : ℝ) + 1)
  rw [Int.cast_add, Int.cast_natCast, Int.cast_one]

theorem bridgeLetter_mem_iff {m : ℕ} (hm : 1 ≤ m) (k : ℤ) (z : Plane) :
    letterMap (bridgeLetter m hm k) z ∈ bridgeArc m ↔ z ∈ bridgeArc m := by
  by_cases h : k % 2 = 0
  · rw [bridgeLetter_even hm h, letterMap_first hm]
    exact first_mem_iff m z
  · rw [bridgeLetter_odd hm h, letterMap_second]
    exact second_mem_iff m z

/-- The products of the letters. -/
def bridgeProd (m : ℕ) (hm : 1 ≤ m) : ℤ → (Plane ≃ₜ Plane) :=
  intProd fun k => letterMap (bridgeLetter m hm k)

theorem bridgeProd_smul_mem {m : ℕ} (hm : 1 ≤ m) {z : Plane} (hz : z ∈ bridgeArc m) (k : ℤ) :
    (bridgeProd m hm k)⁻¹ • z ∈ bridgeArc m := by
  have key : ∀ k : ℤ, (bridgeProd m hm k)⁻¹ • z ∈ bridgeArc m ↔
      (bridgeProd m hm (k + 1))⁻¹ • z ∈ bridgeArc m := by
    intro k
    have e : (bridgeProd m hm k)⁻¹ • z =
        letterMap (bridgeLetter m hm k) ((bridgeProd m hm (k + 1))⁻¹ • z) := by
      have h := intProd_inv (fun k => letterMap (bridgeLetter m hm k)) k
      change (bridgeProd m hm k)⁻¹ =
        letterMap (bridgeLetter m hm k) * (bridgeProd m hm (k + 1))⁻¹ at h
      rw [h, mul_smul]
      rfl
    rw [e]
    exact bridgeLetter_mem_iff hm k _
  induction k using Int.induction_on with
  | zero =>
    have h : bridgeProd m hm 0 = 1 := intProd_zero _
    rw [h, inv_one, one_smul]
    exact hz
  | succ k ih => exact (key k).1 ih
  | pred k ih =>
    refine (key (-(k : ℤ) - 1)).2 ?_
    rw [sub_add_cancel]
    exact ih

/-- Only the regions of the two letters meet the half circle. -/
theorem letter_of_mem_bridge {m : ℕ} (hm : 1 ≤ m) {z : Plane} (hz : z ∈ bridgeArc m) {i : Letter}
    (hi : z ∈ letters.H i) : i = .turn m (ne_first hm) ∨ i = .turn (m + 1) (ne_second m) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨r0, r1⟩ := rad_bounds
  have hz' : side (brL m) (brR m) z = 0 := hz
  obtain ⟨u1, u2⟩ := side_bounds (brL_lt_brR m).le hz'.le
  have hi' : side i.lo i.hi z ≤ 0 := hi
  obtain ⟨v1, v2⟩ := side_bounds i.lo_le_hi hi'
  unfold brL at u1
  unfold brR at u2
  cases i with
  | turn j hj =>
    simp only [Letter.lo, Letter.hi] at v1 v2
    have h1 : (j : ℝ) < m + 2 := by linarith
    have h2 : (m : ℝ) - 1 < j := by linarith
    have h3 : j < m + 2 := by exact_mod_cast h1
    have h4 : (m : ℤ) - 1 < j := by exact_mod_cast h2
    by_cases h5 : j = m
    · left
      subst h5
      rfl
    · right
      have h6 : j = m + 1 := by omega
      subst h6
      rfl
  | par =>
    simp only [Letter.lo, Letter.hi] at v1 v2
    linarith
  | parInv =>
    simp only [Letter.lo, Letter.hi] at v1 v2
    linarith

/-- The half circle as a track. -/
def bridgeTrack (m : ℕ) (hm : 1 ≤ m) : Track letters where
  A := bridgeArc m
  e := bridgeLetter m hm
  c := bridgeProd m hm
  zero := intProd_zero _
  succ k := intProd_succ _ k
  away k i h1 h2 x hx hmem := by
    have h3 := letter_of_mem_bridge hm (bridgeProd_smul_mem hm hx k) hmem
    by_cases h : k % 2 = 0
    · rw [bridgeLetter_even hm h] at h1
      rw [bridgeLetter_odd hm (by omega : (k - 1) % 2 ≠ 0)] at h2
      exact h3.elim h1 h2
    · rw [bridgeLetter_odd hm h] at h1
      rw [bridgeLetter_even hm (by omega : (k - 1) % 2 = 0)] at h2
      exact h3.elim h2 h1

theorem bridge_val {m : ℕ} (hm : 1 ≤ m) :
    (bridge m hm).1 = halfTurn m * halfTurn ((m : ℝ) + 1) := by
  rw [← letterMap_first hm, ← letterMap_second]
  change letterMap (.turn m (ne_first hm)) * (letterMap (.turn (m + 1) (ne_second m)) * 1) = _
  rw [mul_one]

/-- Only the powers of the bridge carry a point of the half circle to a point of it. -/
theorem bridge_stabilizer {m : ℕ} (hm : 1 ≤ m) (γ : surfaceGroup) {z : Plane}
    (hz : z ∈ bridgeArc m) (hz' : γ • z ∈ bridgeArc m) : γ ∈ Subgroup.zpowers (bridge m hm) := by
  let T := bridgeTrack m hm
  obtain ⟨k, l, -, e⟩ := T.exists_piece_eq T (evenGroup_le (L := letters) γ.2) hz hz' rfl
  have he : ∀ k, T.e (k + 2) = T.e k := by
    intro k
    by_cases h : k % 2 = 0
    · exact (bridgeLetter_even hm (by omega : (k + 2) % 2 = 0)).trans (bridgeLetter_even hm h).symm
    · exact (bridgeLetter_odd hm (by omega : (k + 2) % 2 ≠ 0)).trans (bridgeLetter_odd hm h).symm
  have c1 : T.c 1 = halfTurn m := by
    have h := T.succ 0
    rw [zero_add, T.zero, one_mul] at h
    rw [h, ← letterMap_first hm]
    exact congrArg letterMap (bridgeLetter_even hm (by decide : (0 : ℤ) % 2 = 0))
  have c2 : T.c 2 = (bridge m hm).1 := by
    have h := T.succ 1
    have e1 : (1 : ℤ) + 1 = 2 := rfl
    rw [e1, c1] at h
    rw [h, bridge_val, ← letterMap_second]
    exact congrArg (fun i => halfTurn m * letterMap i)
      (bridgeLetter_odd hm (by decide : (1 : ℤ) % 2 ≠ 0))
  have hc : ∀ t : ℤ, T.c (0 + 2 * t) = (bridge m hm).1 ^ t := by
    intro t
    rw [T.c_add_mul_period he, c2, T.zero, mul_one]
  have hc' : ∀ t : ℤ, T.c (1 + 2 * t) = (bridge m hm).1 ^ t * halfTurn m := by
    intro t
    rw [T.c_add_mul_period he, c2, c1]
  have hodd : halfTurn m ∉ evenGroup letters := by
    have h := (word_letter letters (.turn m (ne_first hm))).not_mem_evenGroup outerPoint_not_mem
      (by decide)
    have e1 : letters.g (.turn m (ne_first hm)) = halfTurn m := letterMap_first hm
    rwa [e1] at h
  have hb : ∀ t : ℤ, (bridge m hm).1 ^ t ∈ evenGroup letters := fun t =>
    Subgroup.zpow_mem _ (bridge m hm).2 t
  have e' : γ.1 = T.c l * (T.c k)⁻¹ := e
  have hγ : γ.1 ∈ evenGroup letters := γ.2
  rcases Int.emod_two_eq_zero_or_one k with hk | hk <;>
    rcases Int.emod_two_eq_zero_or_one l with hl | hl
  · have k1 : k = 0 + 2 * (k / 2) := by omega
    have l1 : l = 0 + 2 * (l / 2) := by omega
    rw [k1, l1, hc, hc] at e'
    have e3 : γ.1 = (bridge m hm).1 ^ (l / 2 - k / 2) := by
      rw [e', ← zpow_neg, ← zpow_add, ← sub_eq_add_neg]
    exact Subgroup.mem_zpowers_iff.2 ⟨l / 2 - k / 2, Subtype.ext e3.symm⟩
  · exfalso
    have k1 : k = 0 + 2 * (k / 2) := by omega
    have l1 : l = 1 + 2 * (l / 2) := by omega
    rw [k1, l1, hc, hc'] at e'
    apply hodd
    have e2 : halfTurn m = ((bridge m hm).1 ^ (l / 2))⁻¹ * γ.1 * (bridge m hm).1 ^ (k / 2) := by
      rw [e']
      group
    rw [e2]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (hb _)) hγ) (hb _)
  · exfalso
    have k1 : k = 1 + 2 * (k / 2) := by omega
    have l1 : l = 0 + 2 * (l / 2) := by omega
    rw [k1, l1, hc, hc'] at e'
    apply hodd
    have e2 : halfTurn m = (((bridge m hm).1 ^ (l / 2))⁻¹ * γ.1 * (bridge m hm).1 ^ (k / 2))⁻¹ := by
      rw [e']
      group
    rw [e2]
    exact Subgroup.inv_mem _
      (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (hb _)) hγ) (hb _))
  · have k1 : k = 1 + 2 * (k / 2) := by omega
    have l1 : l = 1 + 2 * (l / 2) := by omega
    rw [k1, l1, hc', hc'] at e'
    have e3 : γ.1 = (bridge m hm).1 ^ (l / 2 - k / 2) := by
      rw [e', mul_inv_rev, mul_assoc, mul_inv_cancel_left, ← zpow_neg, ← zpow_add,
        ← sub_eq_add_neg]
    exact Subgroup.mem_zpowers_iff.2 ⟨l / 2 - k / 2, Subtype.ext e3.symm⟩

/-! ### The bridge as a line -/

theorem exists_bridge_chart {m : ℕ} (hm : 1 ≤ m) : ∃ (χ : Plane ≃ₜ ℝ × ℝ) (k : ℝ), k < 0 ∧
    (∀ z, χ (bridge m hm • z) = ((χ z).1 + 1, (χ z).2)) ∧
      ∀ z, (χ z).2 = k * (side (brL m) (brR m) z / z.1.2) := by
  obtain ⟨r0, r1⟩ := rad_bounds
  have h := (moves_first m).comp (moves_second m)
  rw [← bridge_val hm] at h
  refine h.exists_chart ?_ ?_ (brL_lt_brR m)
  · linear_combination (16 * (rad * rad)) * rad_sq
  · have h1 : (1 + 2 * rad) * (-1 - 2 * rad) ≤ -5 := by nlinarith
    have h2 : -1 ≤ (1 - 2 * rad) * (-1 + 2 * rad) := by nlinarith
    have h3 : (1 - 2 * rad) * (-1 + 2 * rad) ≤ 0 := by nlinarith
    generalize (1 + 2 * rad) * (-1 - 2 * rad) = a at h1 ⊢
    generalize (1 - 2 * rad) * (-1 + 2 * rad) = b at h2 h3 ⊢
    intro h4
    nlinarith

/-- The axis of the bridge as a line. -/
def bridgeLine (m : ℕ) (hm : 1 ≤ m) : Line surfaceGroup Plane where
  chart := (exists_bridge_chart hm).choose
  gen := bridge m hm
  chart_gen := (exists_bridge_chart hm).choose_spec.choose_spec.2.1
  disjoint g hg z hz hz' := by
    obtain ⟨hk, -, h⟩ := (exists_bridge_chart hm).choose_spec.choose_spec
    have h1 : z ∈ bridgeArc m := (sign_height hk z.2 (h z)).2.2.1 hz
    have h2 : g • z ∈ bridgeArc m := (sign_height hk (g • z).2 (h (g • z))).2.2.1 hz'
    exact hg (bridge_stabilizer hm g h1 h2)

theorem bridgeLine_zero {m : ℕ} (hm : 1 ≤ m) (z : Plane) :
    (bridgeLine m hm).height z = 0 ↔ z ∈ bridgeArc m := by
  obtain ⟨hk, -, h⟩ := (exists_bridge_chart hm).choose_spec.choose_spec
  exact (sign_height hk z.2 (h z)).2.2

/-! ### The circle of level `m` crosses the bridge -/

theorem halfTurn_halfTurn (j : ℝ) (z : Plane) : halfTurn j (halfTurn j z) = z :=
  DFunLike.congr_fun (halfTurn_mul_self j) z

/-- The first letter carries the region of the second letter inside the circle. -/
theorem axisSide_first_neg {m : ℕ} (hm : 1 ≤ m) {w : Plane}
    (hw : w ∈ letters.H (.turn (m + 1) (ne_second m))) : axisSide m (halfTurn m w) < 0 := by
  obtain ⟨q0, q1, -⟩ := shift_spec hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h := (letter_moves hm (i := 2 * m) (by omega) le_rfl).mixed (halfTurn m w)
  have e1 : (2 * (m : ℤ) - m) = m := by ring
  have e2 : sgn m (2 * m) = 1 := ite_eq_right (by omega)
  rw [e1, lett_of_ne (ne_first hm), letterMap_first hm, halfTurn_halfTurn, e2, one_mul, one_mul,
    lft_last hm, rgt_last hm, side_comm (lft m 0)] at h
  have l0 : lev m (2 * m) = 4 * m + 2 := by
    rw [lev_high (by omega)]
    push_cast
    ring
  have w0 : wl m (2 * m) < 0 := by
    unfold wl
    rw [l0]
    linarith
  have w1 : wl m (2 * m + 1) < 0 := by
    unfold wl
    rw [lev_last]
    linarith
  have v0 : 0 < wr m (2 * m) := by
    unfold wr
    rw [l0]
    linarith
  have v1 : wr m (2 * m + 1) < 0 := by
    unfold wr
    rw [lev_last]
    linarith
  have h1 : wl m (2 * m) / wl m (2 * m + 1) * (wr m (2 * m) / wr m (2 * m + 1)) < 0 :=
    mul_neg_of_pos_of_neg (div_pos_of_neg_of_neg w0 w1) (div_neg_of_pos_of_neg v0 v1)
  have h2 : 0 < side (lft m (2 * m)) (rgt m (2 * m)) w := by
    obtain ⟨-, b2, -, b4⟩ := piece_bounds hm (i := 2 * m) (by omega) le_rfl
    push_cast at b2 b4
    have hw' : side (Letter.turn (m + 1) (ne_second m)).lo (Letter.turn (m + 1) (ne_second m)).hi w
      ≤ 0 := hw
    have u1 := (side_bounds (Letter.lo_le_hi _) hw').1
    simp only [Letter.lo] at u1
    push_cast at u1
    have hv := pow_pos w.2 2
    have h3 := mul_pos (by linarith : 0 < w.1.1 - lft m (2 * m))
      (by linarith : 0 < w.1.1 - rgt m (2 * m))
    unfold side
    linarith
  have r : 0 < (halfTurn m w).1.2 / w.1.2 := div_pos (halfTurn m w).2 w.2
  unfold axisSide
  rw [← h]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h2 h1) r

theorem bridge_smul {m : ℕ} (hm : 1 ≤ m) (z : Plane) :
    bridge m hm • z = halfTurn m (halfTurn ((m : ℝ) + 1) z) := by
  change (bridge m hm).1 z = _
  rw [bridge_val]
  rfl

theorem bridge_inv_smul {m : ℕ} (hm : 1 ≤ m) (z : Plane) :
    (bridge m hm)⁻¹ • z = halfTurn ((m : ℝ) + 1) (halfTurn m z) := by
  rw [inv_smul_eq_iff, bridge_smul, halfTurn_halfTurn, halfTurn_halfTurn]

theorem first_maps {m : ℕ} (hm : 1 ≤ m) {z : Plane} (h : z ∉ letters.H (.turn m (ne_first hm))) :
    halfTurn m z ∈ letters.H (.turn m (ne_first hm)) := by
  rw [← letterMap_first hm]
  exact letters.maps (.turn m (ne_first hm)) z h

theorem second_maps {m : ℕ} {z : Plane} (h : z ∉ letters.H (.turn (m + 1) (ne_second m))) :
    halfTurn ((m : ℝ) + 1) z ∈ letters.H (.turn (m + 1) (ne_second m)) := by
  rw [← letterMap_second]
  exact letters.maps (.turn (m + 1) (ne_second m)) z h

theorem not_both {m : ℕ} (hm : 1 ≤ m) {z : Plane} (h : z ∈ letters.H (.turn m (ne_first hm)))
    (h' : z ∈ letters.H (.turn (m + 1) (ne_second m))) : False := by
  have e := Letter.turn.inj (letters.disj _ _ _ h h')
  omega

/-- The positive powers of the bridge carry `outerPoint` inside the circle. -/
theorem bridge_pow_inside {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    axisSide m (bridge m hm ^ (i + 1) • outerPoint) < 0 := by
  have key : ∀ i : ℕ, bridge m hm ^ i • outerPoint ∉
      letters.H (.turn (m + 1) (ne_second m)) := by
    intro i
    induction i with
    | zero =>
      rw [pow_zero, one_smul]
      exact outerPoint_not_mem _
    | succ i ih =>
      rw [pow_succ', mul_smul, bridge_smul]
      exact fun h => not_both hm (first_maps hm fun h1 => not_both hm h1 (second_maps ih)) h
  rw [pow_succ', mul_smul, bridge_smul]
  exact axisSide_first_neg hm (second_maps (key i))

/-- The negative powers of the bridge carry `outerPoint` outside the circle. -/
theorem bridge_pow_outside {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    0 < axisSide m ((bridge m hm)⁻¹ ^ (i + 1) • outerPoint) := by
  have key : ∀ i : ℕ, (bridge m hm)⁻¹ ^ i • outerPoint ∉ letters.H (.turn m (ne_first hm)) := by
    intro i
    induction i with
    | zero =>
      rw [pow_zero, one_smul]
      exact outerPoint_not_mem _
    | succ i ih =>
      rw [pow_succ', mul_smul, bridge_inv_smul]
      exact fun h => not_both hm h (second_maps fun h1 => not_both hm (first_maps hm ih) h1)
  rw [pow_succ', mul_smul, bridge_inv_smul]
  refine axisSide_pos_of_mem hm (i := .turn (m + 1) (ne_second m)) (fun h => ?_)
    (second_maps fun h1 => not_both hm (first_maps hm (key i)) h1)
  have h1 : -(m : ℤ) ≤ (m : ℤ) + 1 ∧ (m : ℤ) + 1 ≤ m := h
  omega

theorem axisSide_outerPoint {n : ℕ} (hn : 1 ≤ n) : axisSide n outerPoint < 0 := by
  obtain ⟨-, b2, b3, -⟩ := axis_bounds hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  change (0 - rgt n 0) * (0 - lft n 0) + 1 ^ 2 < 0
  have h1 : 19 / 14 ≤ -rgt n 0 := by linarith
  have h2 : 19 / 14 ≤ lft n 0 := by linarith
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

/-- A power of the bridge that is a power of the circle is trivial. -/
theorem bridge_zpow_ne {m : ℕ} (hm : 1 ≤ m) (i j : ℤ) (h : bridge m hm ^ i = circleGen m ^ j) :
    i = 0 := by
  have h0 := axisSide_outerPoint hm
  have key : ∀ (k : ℕ) (j : ℤ), (bridge m hm)⁻¹ ^ (k + 1) ≠ circleGen m ^ j := by
    intro k j e
    have h1 := bridge_pow_outside hm k
    rw [e] at h1
    have h2 := (circleLine m hm).height_zpow j outerPoint
    have h3 := (circleLine_neg hm _).2 h1
    have h4 := (circleLine_pos hm _).2 h0
    have h5 : (circleLine m hm).height (circleGen m ^ j • outerPoint) =
      (circleLine m hm).height outerPoint := h2
    rw [h5] at h3
    exact lt_asymm h3 h4
  rcases i.eq_nat_or_neg with ⟨k, rfl | rfl⟩
  · cases k with
    | zero => rfl
    | succ k =>
      refine absurd ?_ (key k (-j))
      rw [zpow_neg, ← h, inv_pow, zpow_natCast]
  · cases k with
    | zero => rfl
    | succ k =>
      refine absurd ?_ (key k j)
      rw [← h, zpow_neg, inv_pow, zpow_natCast]

/-- **The circle of level `m` crosses the bridge.** -/
theorem circle_crosses_bridge {m : ℕ} (hm : 1 ≤ m) :
    (circleLine m hm).Crosses (bridge m hm) := by
  have h1 : ∀ i j : ℤ, bridge m hm ^ i = (circleLine m hm).gen ^ j → i = 0 := bridge_zpow_ne hm
  have h2 : ∀ i j : ℤ, (bridge m hm)⁻¹ ^ i = (circleLine m hm).gen ^ j → i = 0 := by
    intro i j e
    have h3 := h1 (-i) j (by rw [zpow_neg, ← inv_zpow]; exact e)
    exact neg_eq_zero.1 h3
  refine Or.inl ⟨?_, ?_⟩
  · refine (circleLine m hm).above_of_frequently h1 (x := outerPoint) ?_
    refine frequently_atTop.2 fun a => ⟨a + 1, Nat.le_succ a, ?_⟩
    exact (circleLine_pos hm _).2 (bridge_pow_inside hm a)
  · refine (circleLine m hm).above_flip.1 ?_
    refine (circleLine m hm).flip.above_of_frequently h2 (x := outerPoint) ?_
    refine frequently_atTop.2 fun a => ⟨a + 1, Nat.le_succ a, ?_⟩
    rw [Line.height_flip]
    exact neg_pos.2 ((circleLine_neg hm _).2 (bridge_pow_outside hm a))

end

end LochNessFiniteQuotients.PingPong
