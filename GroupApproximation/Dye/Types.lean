import GroupApproximation.Dye.Equidistribution

/-!
# All types, computed from the type of one later level

If the type of level `i + s` is `k`, then the type of level `i` is `down R x k s i`: in every step
from a level to the level before one reads a window of the digits of `x`.  This number depends only
on `k` and on the position of `x` in the tile of size `2 ^ R (2 ^ (i + s + 1))` (`down_congr`), and
it does not change along the tile of size `2 ^ R (2 ^ (i + 1))` (`down_add`).
-/

namespace NoQuantitativeDye

/-! ## Two facts on positions -/

theorem pos_natCast_pos (n : ℕ) (x : ℤ_[2]) : pos n ((pos n x : ℕ) : ℤ_[2]) = pos n x := by
  have h := pos_add_natCast n 0 (pos n x)
  rwa [zero_add, (pos_eq_zero_iff n 0).2 (map_zero _), zero_add,
    Nat.mod_eq_of_lt (pos_lt n x)] at h

theorem pos_add_congr {n : ℕ} {x x' : ℤ_[2]} (h : pos n x = pos n x') (z : ℤ_[2]) :
    pos n (x + z) = pos n (x' + z) := by
  have h' : PadicInt.toZModPow n x = PadicInt.toZModPow n x' := ZMod.val_injective _ h
  unfold pos
  rw [map_add, map_add, h']

/-- A window is determined by the position in a tile that is large enough. -/
theorem win_congr {r i n : ℕ} (h : r + i ≤ n) {x x' : ℤ_[2]} (hx : pos n x = pos n x') :
    win r i x = win r i x' := by
  unfold win
  rw [← pos_mod h x, ← pos_mod h x', hx]

/-! ## Going down -/

/-- The type of level `i` at the point `x`, computed from the type `k` of level `i + s`. -/
noncomputable def down (R : ℕ → ℕ) (x : ℤ_[2]) (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => k
  | s + 1, i => win (R (2 ^ (i + 1) + down R x k s (i + 1))) i x

theorem down_succ (R : ℕ → ℕ) (x : ℤ_[2]) (k s i : ℕ) :
    down R x k (s + 1) i = win (R (2 ^ (i + 1) + down R x k s (i + 1))) i x := rfl

theorem down_lt {R : ℕ → ℕ} {x : ℤ_[2]} {k s i : ℕ} (hk : k < 2 ^ (i + s)) :
    down R x k s i < 2 ^ i := by
  cases s with
  | zero => exact hk
  | succ s => exact win_lt _ _ _

/-- The types depend continuously on the point. -/
theorem continuous_down (R : ℕ → ℕ) (k s i : ℕ) : Continuous fun x ↦ down R x k s i := by
  induction s generalizing i with
  | zero => exact continuous_const
  | succ s ih =>
    have h : Continuous fun p : ℕ × ℤ_[2] ↦ win (R (2 ^ (i + 1) + p.1)) i p.2 :=
      continuous_prod_of_discrete_left.2 fun m ↦ continuous_win (R (2 ^ (i + 1) + m)) i
    exact h.comp ((ih (i + 1)).prodMk continuous_id)

section Gap

variable {R : ℕ → ℕ} (hR : ∀ t, R t + t < R (t + 1))

include hR

theorem place_mono {i j : ℕ} (h : i ≤ j) : R (2 ^ i) ≤ R (2 ^ j) :=
  (strictMono_of_gap hR).monotone (Nat.pow_le_pow_right Nat.zero_lt_two h)

theorem le_place (j : ℕ) : j ≤ R (2 ^ (j + 1)) :=
  ((Nat.le_succ j).trans Nat.lt_two_pow_self.le).trans (strictMono_of_gap hR).le_apply

/-- The types of the levels before level `i + s` depend only on the type of level `i + s` and on the
position in the tile of size `2 ^ R (2 ^ (i + s + 1))`. -/
theorem down_congr {k s i : ℕ} (hk : k < 2 ^ (i + s)) {x x' : ℤ_[2]}
    (hx : pos (R (2 ^ (i + s + 1))) x = pos (R (2 ^ (i + s + 1))) x') :
    down R x k s i = down R x' k s i := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih =>
    have e : i + (s + 1) = i + 1 + s := by omega
    rw [e] at hk hx
    rw [down_succ, down_succ, ih hk hx]
    have h1 : down R x' k s (i + 1) < 2 ^ (i + 1) := down_lt hk
    exact win_congr ((place_add_le hR h1).trans (place_mono hR (by omega))) hx

/-- The types do not change along a tile. -/
theorem down_add {x : ℤ_[2]} {q k s i : ℕ}
    (h : pos (R (2 ^ (i + 1))) x + q < 2 ^ R (2 ^ (i + 1))) :
    down R (x + q) k s i = down R x k s i := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih =>
    have h' : pos (R (2 ^ (i + 1 + 1))) x + q < 2 ^ R (2 ^ (i + 1 + 1)) :=
      pos_add_lt_of_le (place_mono hR (Nat.le_succ _)) h
    rw [down_succ, down_succ, ih h']
    exact win_add (pos_add_lt_of_le ((strictMono_of_gap hR).monotone (Nat.le_add_right _ _)) h)

end Gap

namespace TypeModel

variable {R : ℕ → ℕ} {M : TypeModel R}

/-- In a transformation with types, the type of a level is computed from each later one. -/
theorem Good.typ_eq_down {y : M.Y} (hy : M.Good y) (s i : ℕ) :
    M.typ i y = down R (M.π y) (M.typ (i + s) y) s i := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih =>
    have e : i + (s + 1) = i + 1 + s := by omega
    rw [down_succ, e, ← ih (i + 1)]
    exact hy.typ_eq i

/-- If `y` is not within `|a|` steps of an end of its tile of size `2 ^ R (2 ^ (i + 1))`, then
`T ^ a y` has the same type of level `i`. -/
theorem Good.typ_zpow_block {y : M.Y} (hy : M.Good y) {i : ℕ} {a : ℤ}
    (h1 : a.natAbs ≤ pos (R (2 ^ (i + 1))) (M.π y))
    (h2 : pos (R (2 ^ (i + 1))) (M.π y) + a.natAbs < 2 ^ R (2 ^ (i + 1))) :
    M.typ i ((M.T.toEquiv ^ a) y) = M.typ i y := by
  obtain ⟨n, rfl | rfl⟩ := a.eq_nat_or_neg
  · rw [Int.natAbs_natCast] at h2
    rw [coe_zpow_natCast]
    exact hy.typ_block h2
  · rw [Int.natAbs_neg, Int.natAbs_natCast] at h1 h2
    obtain ⟨y', hy'⟩ : ∃ y', y' = (M.T.toEquiv ^ (-(n : ℤ))) y := ⟨_, rfl⟩
    rw [← hy']
    have h3 : M.T^[n] y' = y := by
      rw [← coe_zpow_natCast, hy', ← zpow_add_apply, add_neg_cancel, zpow_zero_apply]
    have hg : M.Good y' := by
      rw [hy']
      exact hy.zpow _
    have h4 : pos (R (2 ^ (i + 1))) (M.π y) =
        (pos (R (2 ^ (i + 1))) (M.π y') + n) % 2 ^ R (2 ^ (i + 1)) := by
      rw [← pos_add_natCast, ← map_iterate M.T M.π_T, h3]
    have h5 := pos_lt (R (2 ^ (i + 1))) (M.π y')
    have h6 : pos (R (2 ^ (i + 1))) (M.π y') + n < 2 ^ R (2 ^ (i + 1)) := by
      by_contra h7
      rw [Nat.mod_eq_sub_mod (not_lt.1 h7), Nat.mod_eq_of_lt (by omega)] at h4
      omega
    have h9 := hg.typ_block h6
    rw [h3] at h9
    exact h9.symm

end TypeModel

end NoQuantitativeDye
