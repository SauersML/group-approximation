import GroupApproximation.Dye.Tower

/-!
# Transformations with types: what is needed of them

`T` is an extension of the odometer: there is a map `π` to the `2`-adic integers with
`π (T y) = π y + 1`.  At every level `i` a point `y` has a *type* `typ i y < 2 ^ i`.  The types of
level `i` are read off from the type `k` of level `i + 1` and from the binary digits of `π y`: the
type of level `i` is the number written in the `i` digits from the place `R (2 ^ (i + 1) + k)` on.
So in a block of level `i + 1` and type `k` the types of level `i` come in runs of length
`2 ^ R (2 ^ (i + 1) + k)`, and after `2 ^ i` runs all of them have occurred equally often.

The numbers `2 ^ (i + 1) + k` with `k < 2 ^ (i + 1)` run through all integers from `2` on, first
those of level `0`, then those of level `1` and so on.  Thus one increasing sequence `R` contains
the lengths of the runs of all levels and all types.
-/

open Finset MeasureTheory

namespace NoQuantitativeDye

/-- A measure-preserving extension `T` of the odometer with types, for the run lengths `2 ^ R t`. -/
structure TypeModel (R : ℕ → ℕ) where
  /-- the space -/
  Y : Type
  [meas : MeasurableSpace Y]
  [borel : StandardBorelSpace Y]
  /-- the measure -/
  ν : Measure Y
  [prob : IsProbabilityMeasure ν]
  /-- the transformation -/
  T : Y ≃ᵐ Y
  /-- the map to the odometer -/
  π : Y → ℤ_[2]
  /-- the type of a point at a level -/
  typ : ℕ → Y → ℕ
  mp : MeasurePreserving T ν ν
  measurable_π : Measurable π
  measurable_typ : ∀ i, Measurable (typ i)
  π_T : ∀ y, π (T y) = π y + 1
  typ_lt : ∀ i y, typ i y < 2 ^ i
  /-- the type of level `i` is a window of digits, whose place depends on the type of level
  `i + 1` -/
  typ_eq_win : ∀ᵐ y ∂ν, ∀ i, typ i y = win (R (2 ^ (i + 1) + typ (i + 1) y)) i (π y)
  /-- the type of level `i` changes only when there is a carry up to the first of these places -/
  typ_T : ∀ᵐ y ∂ν, ∀ i, pos (R (2 ^ (i + 1))) (π y) + 1 < 2 ^ R (2 ^ (i + 1)) →
    typ i (T y) = typ i y

namespace TypeModel

attribute [instance] meas borel prob

variable {R : ℕ → ℕ} (M : TypeModel R)

/-- The two rules hold at every point of the orbit of `y`. -/
def Good (y : M.Y) : Prop :=
  ∀ a : ℤ, (∀ i, M.typ i ((M.T.toEquiv ^ a) y) =
      win (R (2 ^ (i + 1) + M.typ (i + 1) ((M.T.toEquiv ^ a) y))) i (M.π ((M.T.toEquiv ^ a) y))) ∧
    ∀ i, pos (R (2 ^ (i + 1))) (M.π ((M.T.toEquiv ^ a) y)) + 1 < 2 ^ R (2 ^ (i + 1)) →
      M.typ i (M.T ((M.T.toEquiv ^ a) y)) = M.typ i ((M.T.toEquiv ^ a) y)

theorem ae_good : ∀ᵐ y ∂M.ν, M.Good y :=
  ae_all_iff.2 fun a ↦
    ((measurePreserving_zpow M.T M.mp a).quasiMeasurePreserving.ae M.typ_eq_win).and
      ((measurePreserving_zpow M.T M.mp a).quasiMeasurePreserving.ae M.typ_T)

variable {M}

theorem Good.zpow {y : M.Y} (hy : M.Good y) (b : ℤ) : M.Good ((M.T.toEquiv ^ b) y) := by
  intro a
  have h := hy (a + b)
  rwa [zpow_add_apply] at h

theorem Good.iterate {y : M.Y} (hy : M.Good y) (q : ℕ) : M.Good (M.T^[q] y) := by
  rw [← coe_zpow_natCast]
  exact hy.zpow q

theorem Good.typ_eq {y : M.Y} (hy : M.Good y) (i : ℕ) :
    M.typ i y = win (R (2 ^ (i + 1) + M.typ (i + 1) y)) i (M.π y) := by
  have h := (hy 0).1 i
  rwa [zpow_zero_apply] at h

theorem Good.typ_T_eq {y : M.Y} (hy : M.Good y) {i : ℕ}
    (h : pos (R (2 ^ (i + 1))) (M.π y) + 1 < 2 ^ R (2 ^ (i + 1))) :
    M.typ i (M.T y) = M.typ i y := by
  have h' := (hy 0).2 i
  rw [zpow_zero_apply] at h'
  exact h' h

/-- The type of level `i` is constant along the tiles of size `2 ^ R (2 ^ (i + 1))`. -/
theorem Good.typ_block {y : M.Y} (hy : M.Good y) {i q : ℕ}
    (h : pos (R (2 ^ (i + 1))) (M.π y) + q < 2 ^ R (2 ^ (i + 1))) :
    M.typ i (M.T^[q] y) = M.typ i y := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Function.iterate_succ_apply', (hy.iterate q).typ_T_eq, ih (by omega)]
    rw [map_iterate M.T M.π_T, pos_add_natCast, Nat.mod_eq_of_lt (by omega)]
    omega

section Mono

variable (hR : StrictMono R)

include hR

/-- The place of a window of level `i` lies below the first place for level `i + 1`. -/
theorem place_lt {i k : ℕ} (hk : k < 2 ^ (i + 1)) : R (2 ^ (i + 1) + k) < R (2 ^ (i + 1 + 1)) :=
  hR (by rw [pow_succ 2 (i + 1)]; omega)

/-- The type of level `i` is constant along the runs. -/
theorem Good.typ_run {y : M.Y} (hy : M.Good y) {i q : ℕ}
    (h : pos (R (2 ^ (i + 1) + M.typ (i + 1) y)) (M.π y) + q <
      2 ^ R (2 ^ (i + 1) + M.typ (i + 1) y)) :
    M.typ i (M.T^[q] y) = M.typ i y ∧ M.typ (i + 1) (M.T^[q] y) = M.typ (i + 1) y := by
  have h1 : M.typ (i + 1) (M.T^[q] y) = M.typ (i + 1) y :=
    hy.typ_block (pos_add_lt_of_le (place_lt hR (M.typ_lt _ y)).le h)
  refine ⟨?_, h1⟩
  rw [(hy.iterate q).typ_eq, h1, map_iterate M.T M.π_T, win_add h, ← hy.typ_eq]

/-- If `y` is not within `d` steps of an end of its run, its neighbours up to the distance `d` have
the same type. -/
theorem Good.typ_zpow_eq {y : M.Y} (hy : M.Good y) {i d : ℕ} {a : ℤ} (ha : a.natAbs ≤ d)
    (h1 : d ≤ pos (R (2 ^ (i + 1) + M.typ (i + 1) y)) (M.π y))
    (h2 : pos (R (2 ^ (i + 1) + M.typ (i + 1) y)) (M.π y) + d <
      2 ^ R (2 ^ (i + 1) + M.typ (i + 1) y)) :
    M.typ i ((M.T.toEquiv ^ a) y) = M.typ i y := by
  obtain ⟨n, rfl | rfl⟩ := a.eq_nat_or_neg
  · rw [coe_zpow_natCast]
    exact (hy.typ_run hR (by omega)).1
  · have hn : n ≤ d := by omega
    set k := M.typ (i + 1) y
    set y' := (M.T.toEquiv ^ (-(n : ℤ))) y with hy'
    have hyy : M.T^[n] y' = y := by
      rw [← coe_zpow_natCast, hy', ← zpow_add_apply, add_neg_cancel, zpow_zero_apply]
    have hπ : M.π y' + n = M.π y := by rw [← map_iterate M.T M.π_T, hyy]
    -- the position of `y'`
    have hp : ∀ r, n ≤ pos r (M.π y) → pos r (M.π y') + n = pos r (M.π y) := by
      intro r hr
      have h3 := pos_add_natCast r (M.π y') n
      rw [hπ] at h3
      have h4 := pos_lt r (M.π y')
      have h5 := pos_lt r (M.π y)
      rcases lt_or_ge (pos r (M.π y') + n) (2 ^ r) with h6 | h6
      · rw [h3, Nat.mod_eq_of_lt h6]
      · rw [Nat.mod_eq_sub_mod h6, Nat.mod_eq_of_lt (by omega)] at h3
        omega
    have hgood : M.Good y' := hy.zpow _
    have hlt : R (2 ^ (i + 1) + k) < R (2 ^ (i + 1 + 1)) := place_lt hR (M.typ_lt _ y)
    have h7 := hp (R (2 ^ (i + 1) + k)) (by omega)
    have h8 : pos (R (2 ^ (i + 1 + 1))) (M.π y') + n < 2 ^ R (2 ^ (i + 1 + 1)) :=
      pos_add_lt_of_le hlt.le (by omega)
    have h9 : M.typ (i + 1) y' = k := by
      have h := hgood.typ_block h8
      rw [hyy] at h
      exact h.symm
    have h10 := (hgood.typ_run hR (i := i) (q := n) (by rw [h9]; omega)).1
    rw [hyy] at h10
    exact h10.symm

omit hR in
/-- Along a full period inside a block every type of level `i` occurs equally often. -/
theorem Good.cnt_typ {y : M.Y} (hy : M.Good y) {i l : ℕ} (hl : l < 2 ^ i)
    (h : pos (R (2 ^ (i + 1 + 1))) (M.π y) + 2 ^ (R (2 ^ (i + 1) + M.typ (i + 1) y) + i) ≤
      2 ^ R (2 ^ (i + 1 + 1))) :
    cnt (2 ^ (R (2 ^ (i + 1) + M.typ (i + 1) y) + i)) (fun q ↦ M.typ i (M.T^[q] y) = l) =
      2 ^ R (2 ^ (i + 1) + M.typ (i + 1) y) := by
  have h0 := card_eq_cnt.symm.trans
    (card_filter_win_eq (r := R (2 ^ (i + 1) + M.typ (i + 1) y)) hl (M.π y))
  refine Eq.trans (cnt_congr fun q hq ↦ ?_) h0
  have h1 : M.typ (i + 1) (M.T^[q] y) = M.typ (i + 1) y := hy.typ_block (by omega)
  rw [(hy.iterate q).typ_eq, h1, map_iterate M.T M.π_T]

end Mono

end TypeModel

end NoQuantitativeDye
