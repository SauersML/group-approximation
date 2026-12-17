import GroupApproximation.Dye.WalkCost

/-!
# Walks that are given by orders of the blocks

A block of level `i + 1` consists of `2 ^ (h (i + 1) - h i)` blocks of level `i`, which have numbers
(`blockNo`).  Suppose that every block has a *type* (`Typing`), and that for every type `f` of level
`i + 1` there is an order of the blocks of level `i` (`BlockOrder`).  This defines a walk
(`BlockOrder.walk`).

If the orders `o` and `o'` differ only a little, in the sense that neighbours in the order `o'` are
seldom far apart in the order `o`, then the steps of the walk of `o'` are cheap along the walk of
`o` (`BlockOrder.cheap_of_jumps`).
-/

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace NoQuantitativeDye

/-- The number of the block of level `i` of `z` in its block of level `i + 1`. -/
noncomputable def blockNo (h : ℕ → ℕ) (i : ℕ) (z : ℤ_[2]) : ℕ :=
  pos (h (i + 1)) z / 2 ^ h i

/-- Types of the blocks of all levels. -/
structure Typing (h : ℕ → ℕ) where
  h_zero : h 0 = 0
  strictMono_h : StrictMono h
  /-- the type of the block of level `i` of `z` -/
  typ : ℕ → ℤ_[2] → ℕ
  measurable_typ : ∀ i, Measurable (typ i)
  typ_eq : ∀ i z z', AgreeFrom (h i) z z' → typ i z = typ i z'

/-- For every type `f` of level `i + 1` an order of the blocks of level `i`: the block with the
number `x` is the one with the place `ord i f x`. -/
structure BlockOrder {h : ℕ → ℕ} (t : Typing h) where
  /-- the place of a block -/
  ord : ℕ → ℕ → ℕ → ℕ
  ord_lt : ∀ i z x, x < 2 ^ (h (i + 1) - h i) →
    ord i (t.typ (i + 1) z) x < 2 ^ (h (i + 1) - h i)
  ord_inj : ∀ i z x x', x < 2 ^ (h (i + 1) - h i) → x' < 2 ^ (h (i + 1) - h i) →
    ord i (t.typ (i + 1) z) x = ord i (t.typ (i + 1) z) x' → x = x'

variable {h : ℕ → ℕ} {t : Typing h}

theorem two_pow_h (t : Typing h) (i : ℕ) : 2 ^ h i * 2 ^ (h (i + 1) - h i) = 2 ^ h (i + 1) := by
  rw [← pow_add, Nat.add_sub_cancel' (t.strictMono_h.monotone (Nat.le_succ i))]

theorem blockNo_lt (t : Typing h) (i : ℕ) (z : ℤ_[2]) :
    blockNo h i z < 2 ^ (h (i + 1) - h i) := by
  refine Nat.div_lt_of_lt_mul ?_
  rw [two_pow_h t]
  exact pos_lt _ z

theorem measurable_blockNo (h : ℕ → ℕ) (i : ℕ) : Measurable (blockNo h i) :=
  (Measurable.of_discrete (f := fun v : ℕ ↦ v / 2 ^ h i)).comp (measurable_pos _)

namespace BlockOrder

variable (o o' : BlockOrder t)

/-- The place of `z` in its block of level `i`. -/
noncomputable def place : ℕ → ℤ_[2] → ℕ
  | 0, _ => 0
  | i + 1, z => place i z + 2 ^ h i * o.ord i (t.typ (i + 1) z) (blockNo h i z)

theorem place_zero (z : ℤ_[2]) : o.place 0 z = 0 := rfl

theorem place_succ (i : ℕ) (z : ℤ_[2]) :
    o.place (i + 1) z = o.place i z + 2 ^ h i * o.ord i (t.typ (i + 1) z) (blockNo h i z) := rfl

theorem place_lt (i : ℕ) (z : ℤ_[2]) : o.place i z < 2 ^ h i := by
  induction i with
  | zero => exact Nat.two_pow_pos _
  | succ i ih =>
    have h1 := Nat.mul_le_mul_left (2 ^ h i) (o.ord_lt i z _ (blockNo_lt t i z))
    rw [two_pow_h t, Nat.mul_succ] at h1
    rw [place_succ]
    omega

theorem place_div (i : ℕ) (z : ℤ_[2]) :
    o.place (i + 1) z / 2 ^ h i = o.ord i (t.typ (i + 1) z) (blockNo h i z) := by
  rw [place_succ, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (o.place_lt i z), zero_add]

theorem measurable_place (i : ℕ) : Measurable (o.place i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    have h1 : Measurable fun z ↦ (o.place i z, t.typ (i + 1) z, blockNo h i z) :=
      ih.prodMk ((t.measurable_typ (i + 1)).prodMk (measurable_blockNo h i))
    exact (Measurable.of_discrete
      (f := fun v : ℕ × ℕ × ℕ ↦ v.1 + 2 ^ h i * o.ord i v.2.1 v.2.2)).comp h1

/-- The walk that visits the blocks in the given orders. -/
noncomputable def walk : Walk h where
  h_zero := t.h_zero
  strictMono_h := t.strictMono_h
  p := o.place
  measurable_p := o.measurable_place
  p_lt := o.place_lt
  p_mod i z := by
    rw [place_succ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (o.place_lt i z)]
  div_eq i z z' ha := by
    have h1 : blockNo h i z = blockNo h i z' := div_pos_eq _ ha
    rw [place_div, place_div, h1,
      t.typ_eq (i + 1) z z' (ha.mono (t.strictMono_h.monotone (Nat.le_succ i)))]
  agree i z z' ha hd := by
    rw [place_div, place_div, ← t.typ_eq (i + 1) z z' ha] at hd
    exact ha.of_div_eq (o.ord_inj i z _ _ (blockNo_lt t i z) (blockNo_lt t i z') hd)

theorem walk_p (i : ℕ) (z : ℤ_[2]) : o.walk.p i z = o.place i z := rfl

/-- A step of the walk to another block of level `i` goes to the next block. -/
theorem ord_succ {i : ℕ} {z z' : ℤ_[2]} (ha : AgreeFrom (h (i + 1)) z z')
    (hn : ¬ AgreeFrom (h i) z z') (hp : o.place (i + 1) z' = o.place (i + 1) z + 1) :
    o.ord i (t.typ (i + 1) z) (blockNo h i z') = o.ord i (t.typ (i + 1) z) (blockNo h i z) + 1 ∧
      o.place (i + 1) z + 1 =
        2 ^ h i * (o.ord i (t.typ (i + 1) z) (blockNo h i z) + 1) := by
  have h1 := o.place_div i z
  have h2 := o.place_div i z'
  rw [← t.typ_eq (i + 1) z z' ha, hp, Nat.succ_div] at h2
  by_cases hd : 2 ^ h i ∣ o.place (i + 1) z + 1
  · rw [if_pos hd, h1] at h2
    refine ⟨h2.symm, ?_⟩
    have h3 := Nat.mul_div_cancel' hd
    rw [Nat.succ_div, if_pos hd, h1] at h3
    exact h3.symm
  · rw [if_neg hd, h1, add_zero] at h2
    exact absurd (ha.of_div_eq
      (o.ord_inj i z _ _ (blockNo_lt t i z) (blockNo_lt t i z') h2)) hn

theorem natAbs_place_sub_le {i : ℕ} {z z' : ℤ_[2]} (ha : AgreeFrom (h (i + 1)) z z') :
    ((o.place (i + 1) z' : ℤ) - o.place (i + 1) z).natAbs ≤
      2 ^ h i * (((o.ord i (t.typ (i + 1) z) (blockNo h i z') : ℤ) -
        o.ord i (t.typ (i + 1) z) (blockNo h i z)).natAbs + 1) := by
  rw [place_succ, place_succ, ← t.typ_eq (i + 1) z z' ha]
  have h1 := o.place_lt i z
  have h2 := o.place_lt i z'
  generalize o.ord i (t.typ (i + 1) z) (blockNo h i z') = u'
  generalize o.ord i (t.typ (i + 1) z) (blockNo h i z) = u
  have h3 : (((o.place i z' + 2 ^ h i * u' : ℕ) : ℤ) - (o.place i z + 2 ^ h i * u : ℕ)) =
      ((o.place i z' : ℤ) - o.place i z) + (2 ^ h i : ℕ) * ((u' : ℤ) - u) := by
    push_cast
    ring
  rw [h3]
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_succ]
  omega

/-! ## The order of the odometer -/

/-- The blocks in the order of their numbers. -/
def idOrder (t : Typing h) : BlockOrder t where
  ord _ _ x := x
  ord_lt _ _ _ hx := hx
  ord_inj _ _ _ _ _ _ hx := hx

theorem place_idOrder (i : ℕ) (z : ℤ_[2]) : (idOrder t).place i z = pos (h i) z := by
  induction i with
  | zero =>
    have h1 := pos_lt (h 0) z
    rw [t.h_zero] at h1 ⊢
    rw [place_zero]
    omega
  | succ i ih =>
    rw [place_succ, ih, ← pos_mod (t.strictMono_h.monotone (Nat.le_succ i)) z]
    exact Nat.mod_add_div _ _

theorem follows_idOrder : (idOrder t).walk.Follows odometer := by
  have h1 := follows_odometer t.h_zero t.strictMono_h
  refine ⟨h1.measurePreserving, h1.rel.mono fun z hz ↦ ?_⟩
  obtain ⟨i, h2, h3⟩ := hz
  refine ⟨i, h2, ?_⟩
  rw [walk_p, walk_p, place_idOrder, place_idOrder]
  exact h3

/-! ## Orders that differ only a little -/

variable {φ : ℝ≥0 → ℝ≥0}

theorem mul_half_pow_le {a : ℝ≥0} {n e : ℕ} (h : a * 2 ^ n ≤ 2 ^ e) :
    a * (1 / 2) ^ e ≤ (1 / 2) ^ n := by
  rw [one_div, inv_pow, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
    ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact h

theorem cheap_of_jumps {o o' : BlockOrder t} (hφ : Monotone φ) (e₁ e₂ J₁ : ℕ → ℕ)
    (he₁ : ∀ i, h i ≤ e₁ i ∧ e₁ i ≤ h (i + 1)) (he₂ : ∀ i, h i ≤ e₂ i ∧ e₂ i ≤ h (i + 1))
    (hJ₁ : ∀ i, h i ≤ J₁ i) (h1 : ∀ i, φ (2 ^ J₁ i) * 2 ^ (i + 1) ≤ 2 ^ e₁ i)
    (h2 : ∀ i, φ (2 ^ (h (i + 1) + 1)) * 2 ^ (i + 1) ≤ 2 ^ e₂ i)
    (hj : ∀ i z x x', x < 2 ^ (h (i + 1) - h i) → x' < 2 ^ (h (i + 1) - h i) →
      o'.ord i (t.typ (i + 1) z) x' = o'.ord i (t.typ (i + 1) z) x + 1 →
      ((o.ord i (t.typ (i + 1) z) x' : ℤ) - o.ord i (t.typ (i + 1) z) x).natAbs = 1 ∨
      (2 ^ (e₁ i - h i) ∣ o'.ord i (t.typ (i + 1) z) x + 1 ∧
        ((o.ord i (t.typ (i + 1) z) x' : ℤ) - o.ord i (t.typ (i + 1) z) x).natAbs <
          2 ^ (J₁ i - h i)) ∨
      2 ^ (e₂ i - h i) ∣ o'.ord i (t.typ (i + 1) z) x + 1) :
    Walk.Cheap φ o.walk o'.walk := by
  let J : ℕ × Fin 3 → ℕ := fun n ↦ ![2 ^ (h n.1 + 1), 2 ^ J₁ n.1, 2 ^ (h (n.1 + 1) + 1)] n.2
  let e : ℕ × Fin 3 → ℕ := fun n ↦ ![h n.1, e₁ n.1, e₂ n.1] n.2
  refine ⟨ℕ × Fin 3, inferInstance, J, e, ?_, fun i z z' ha hn hp ↦ ?_⟩
  · have hb : ∀ n : ℕ × Fin 3, φ (J n) * (1 / 2) ^ e n ≤ (φ 2 + 1) * (1 / 2) ^ n.1 := by
      have h3 : ∀ {i : ℕ} {a : ℝ≥0}, a ≤ (1 / 2) ^ i → a ≤ (φ 2 + 1) * (1 / 2) ^ i :=
        fun ha ↦ ha.trans (le_mul_of_one_le_left (by positivity) le_add_self)
      have h4 : ∀ i : ℕ, ((1 / 2 : ℝ≥0)) ^ (i + 1) ≤ (1 / 2) ^ i := fun i ↦
        pow_le_pow_of_le_one (by positivity) (by
          rw [one_div]
          exact inv_le_one_of_one_le₀ one_le_two) (Nat.le_succ i)
      rintro ⟨i, c⟩
      fin_cases c
      · change φ ((2 ^ (h i + 1) : ℕ) : ℝ≥0) * (1 / 2) ^ h i ≤ _
        push_cast
        cases i with
        | zero =>
          rw [t.h_zero, zero_add, pow_one, pow_zero, pow_zero, mul_one, mul_one]
          exact le_self_add
        | succ i =>
          refine h3 (mul_half_pow_le ((h2 i).trans ?_))
          exact pow_le_pow_right₀ one_le_two (he₂ i).2
      · change φ ((2 ^ J₁ i : ℕ) : ℝ≥0) * (1 / 2) ^ e₁ i ≤ _
        push_cast
        exact h3 ((mul_half_pow_le (h1 i)).trans (h4 i))
      · change φ ((2 ^ (h (i + 1) + 1) : ℕ) : ℝ≥0) * (1 / 2) ^ e₂ i ≤ _
        push_cast
        exact h3 ((mul_half_pow_le (h2 i)).trans (h4 i))
    refine ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_of_le hb ?_)
    have h5 : Summable fun n : ℕ ↦ ((φ 2 + 1 : ℝ≥0) : ℝ) * (1 / 2) ^ n :=
      summable_geometric_two.mul_left _
    have h6 : Summable fun _ : Fin 3 ↦ (1 : ℝ) := (hasSum_fintype _).summable
    have h7 := h5.mul_of_nonneg h6
      (fun n ↦ (by positivity : (0 : ℝ) ≤ ((φ 2 + 1 : ℝ≥0) : ℝ) * (1 / 2) ^ n))
      fun _ ↦ zero_le_one
    refine NNReal.summable_coe.1 (h7.congr fun n ↦ ?_)
    push_cast
    ring
  · have hx := blockNo_lt t i z
    have hx' := blockNo_lt t i z'
    obtain ⟨h3, h4⟩ := o'.ord_succ ha hn hp
    have h5 := o.natAbs_place_sub_le ha
    have hdvd : ∀ a, h i ≤ a →
        2 ^ (a - h i) ∣ o'.ord i (t.typ (i + 1) z) (blockNo h i z) + 1 →
        2 ^ a ∣ o'.place (i + 1) z + 1 := by
      intro a hai hd
      rw [h4]
      have h6 := Nat.mul_dvd_mul_left (2 ^ h i) hd
      rwa [← pow_add, Nat.add_sub_cancel' hai] at h6
    have hle : h i ≤ h (i + 1) := t.strictMono_h.monotone (Nat.le_succ i)
    rcases hj i z _ _ hx hx' h3 with h6 | ⟨h6, h7⟩ | h6
    · refine ⟨(i, 0), hle, ?_, ?_⟩
      · change 2 ^ h i ∣ o'.place (i + 1) z + 1
        rw [h4]
        exact Nat.dvd_mul_right _ _
      · change _ ≤ 2 ^ (h i + 1)
        rw [h6] at h5
        rw [pow_succ]
        exact h5
    · refine ⟨(i, 1), (he₁ i).2, hdvd _ (he₁ i).1 h6, ?_⟩
      change _ ≤ 2 ^ J₁ i
      refine h5.trans ((Nat.mul_le_mul_left _ h7).trans_eq ?_)
      rw [← pow_add, Nat.add_sub_cancel' (hJ₁ i)]
    · refine ⟨(i, 2), (he₂ i).2, hdvd _ (he₂ i).1 h6, ?_⟩
      change ((o.place (i + 1) z' : ℤ) - o.place (i + 1) z).natAbs ≤ 2 ^ (h (i + 1) + 1)
      have h7 := o.place_lt (i + 1) z
      have h8 := o.place_lt (i + 1) z'
      rw [pow_succ]
      omega

end BlockOrder

end NoQuantitativeDye
