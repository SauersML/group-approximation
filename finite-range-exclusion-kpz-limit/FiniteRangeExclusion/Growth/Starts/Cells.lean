/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Starts.Hit

/-!
# A walk that is held close to a given function

The steps of a walk are cut into cells and a last piece.  A *tube* gives a walk a weight: the
product over the cells of a narrow tent function of the increment in the cell.  A walk *behaves* if
it moves little inside each cell and stays between two lines in the last piece.

Under the weight nearly every walk behaves (`tube_bad`), since the weight is a product and each way
to misbehave belongs to one cell, and the total weight is not zero (`tube_lower`).  With cells of
length `ρ ^ 2 / K` the bounds do not depend on `ρ` (`tube_ok`): for large `K` a walk moves far
inside a cell with a probability that is exponentially small in `K`, and it hits a tent with a
probability that is at least a power of `K`.
-/

@[expose] public section


set_option autoImplicit false

open Filter Finset

namespace FiniteRangeExclusion.Growth.Walk

/-! ### Several pieces of a walk -/

theorem mean_congr {q : ℝ} {n : ℕ} {F G : List Bool → ℝ} (h : ∀ l, l.length = n → F l = G l) :
    mean q n F = mean q n G :=
  le_antisymm (mean_mono fun l hl ↦ (h l hl).le) (mean_mono fun l hl ↦ (h l hl).ge)

theorem mean_nonneg {q : ℝ} {n : ℕ} {F : List Bool → ℝ} (h : ∀ l, l.length = n → 0 ≤ F l) :
    0 ≤ mean q n F := by
  have h1 : (mean q n fun _ ↦ 0) ≤ mean q n F := mean_mono h
  rwa [mean_const] at h1

/-- First `n` steps, then `r` further steps. -/
theorem mean_append (q : ℝ) (n r : ℕ) (F : List Bool → ℝ) :
    mean q (n + r) F = mean q n fun l ↦ mean q r fun l' ↦ F (l ++ l') := by
  induction n generalizing F with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ n ih =>
    rw [Nat.add_right_comm]
    change prob q * mean q (n + r) (fun l ↦ F (true :: l)) +
      prob (-q) * mean q (n + r) (fun l ↦ F (false :: l)) = _
    rw [ih, ih]
    rfl

/-- The first `n` steps and the `r` steps after them are independent. -/
theorem mean_split (q : ℝ) (n r : ℕ) (F G : List Bool → ℝ) :
    mean q (n + r) (fun l ↦ F (l.take n) * G (l.drop n)) = mean q n F * mean q r G := by
  have h : ∀ l : List Bool, l.length = n →
      (mean q r fun l' ↦ F ((l ++ l').take n) * G ((l ++ l').drop n)) = mean q r G * F l := by
    intro l hl
    have h1 : (mean q r fun l' ↦ F ((l ++ l').take n) * G ((l ++ l').drop n)) =
        mean q r fun l' ↦ F l * G l' := by
      refine mean_congr fun l' _ ↦ ?_
      rw [List.take_left' hl, List.drop_left' hl]
    rw [h1, mean_const_mul, mul_comm]
  rw [mean_append, mean_congr h, mean_const_mul, mul_comm]

theorem rise_append (l l' : List Bool) : rise (l ++ l') = rise l + rise l' := by
  induction l with
  | nil => rw [List.nil_append, rise_nil, zero_add]
  | cons s l ih =>
    rw [List.cons_append]
    cases s
    · rw [rise_false, rise_false, ih, add_assoc]
    · rw [rise_true, rise_true, ih, add_assoc]

theorem rise_take_add (l : List Bool) (a b : ℕ) :
    rise (l.take (a + b)) = rise (l.take a) + rise ((l.drop a).take b) := by
  rw [List.take_add, rise_append]

theorem rise_between (l : List Bool) {a b : ℕ} (h : a ≤ b) :
    rise ((l.drop a).take (b - a)) = rise (l.take b) - rise (l.take a) := by
  have e := rise_take_add l a (b - a)
  rw [Nat.add_sub_cancel' h] at e
  rw [e, add_sub_cancel_left]

theorem drop_between (l : List Bool) {a b : ℕ} (h : a ≤ b) :
    (l.drop a).drop (b - a) = l.drop b := by
  rw [List.drop_drop]
  congr 1
  omega

/-! ### Tents -/

/-- The function with a tent of height one over `[-1, 1]`. -/
noncomputable def tent (z : ℝ) : ℝ :=
  max 0 (1 - |z|)

theorem tent_nonneg (z : ℝ) : 0 ≤ tent z :=
  le_max_left _ _

theorem tent_le_one (z : ℝ) : tent z ≤ 1 :=
  max_le zero_le_one (by linarith [abs_nonneg z])

theorem abs_lt_of_tent_ne {z : ℝ} (h : tent z ≠ 0) : |z| < 1 := by
  by_contra h1
  exact h (max_eq_left (by linarith [not_lt.1 h1]))

theorem half_le_tent {z : ℝ} (h : |z| ≤ 1 / 2) : 1 / 2 ≤ tent z :=
  le_max_of_le_right (by linarith)

/-- The tent of width `η` around `δ`, seen by the walk at the end of its steps. -/
noncomputable def near (ρ η δ : ℝ) (l : List Bool) : ℝ :=
  tent (((rise l : ℝ) / ρ - δ) / η)

/-! ### Tubes -/

/-- The number of steps in the cells and in `r` further steps.  A cell is its number of steps
together with the increment that it should have. -/
def steps (r : ℕ) : List (ℕ × ℝ) → ℕ
  | [] => r
  | p :: c => p.1 + steps r c

/-- The product over the cells of the tents around the increments that they should have. -/
noncomputable def tube (ρ η : ℝ) : List (ℕ × ℝ) → List Bool → ℝ
  | [], _ => 1
  | p :: c, l => near ρ η p.2 (l.take p.1) * tube ρ η c (l.drop p.1)

/-- Inside each cell the walk moves by less than `D * ρ`, and what follows the cells is in `E`. -/
def Behaves (E : List Bool → Prop) (ρ D : ℝ) : List (ℕ × ℝ) → List Bool → Prop
  | [], l => E l
  | p :: c, l => (∀ x ≤ p.1, |(rise (l.take x) : ℝ)| < D * ρ) ∧ Behaves E ρ D c (l.drop p.1)

theorem tube_nonneg (ρ η : ℝ) (c : List (ℕ × ℝ)) (l : List Bool) : 0 ≤ tube ρ η c l := by
  induction c generalizing l with
  | nil => exact zero_le_one
  | cons p c ih => exact mul_nonneg (tent_nonneg _) (ih _)

theorem tube_lower {q ρ η κ : ℝ} (r : ℕ) (hκ : 0 ≤ κ) {c : List (ℕ × ℝ)}
    (hc : ∀ p ∈ c, κ ≤ mean q p.1 (near ρ η p.2)) :
    κ ^ c.length ≤ mean q (steps r c) (tube ρ η c) := by
  induction c with
  | nil =>
    rw [List.length_nil, pow_zero]
    exact (mean_const q r 1).ge
  | cons p c ih =>
    have hp := hc p List.mem_cons_self
    have ih' := ih fun p' hp' ↦ hc p' (List.mem_cons_of_mem _ hp')
    have e : mean q (steps r (p :: c)) (tube ρ η (p :: c)) =
        mean q p.1 (near ρ η p.2) * mean q (steps r c) (tube ρ η c) :=
      mean_split q p.1 (steps r c) (near ρ η p.2) (tube ρ η c)
    rw [List.length_cons, pow_succ', e]
    exact mul_le_mul hp ih' (pow_nonneg hκ _) (hκ.trans hp)

open Classical in
/-- **Under the weight of a tube nearly every walk behaves.** -/
theorem tube_bad {q ρ η D β β₀ : ℝ} {E : List Bool → Prop} {r : ℕ} {c : List (ℕ × ℝ)}
    (hE : chance q r {l | ¬ E l} ≤ β₀)
    (hc : ∀ p ∈ c, chance q p.1 {l | ∃ x ≤ p.1, D * ρ ≤ |(rise (l.take x) : ℝ)|} ≤
      β * mean q p.1 (near ρ η p.2)) :
    mean q (steps r c) (fun l ↦ tube ρ η c l * if Behaves E ρ D c l then 0 else 1) ≤
      (c.length * β + β₀) * mean q (steps r c) (tube ρ η c) := by
  induction c with
  | nil =>
    have h1 : mean q r (tube ρ η []) = 1 := mean_const q r 1
    have h2 : mean q r (fun l ↦ tube ρ η [] l * if Behaves E ρ D [] l then 0 else 1) ≤
        chance q r {l | ¬ E l} := by
      unfold chance
      refine mean_mono fun l _ ↦ ?_
      by_cases h : E l
      · rw [if_pos (show Behaves E ρ D [] l from h), mul_zero]
        split_ifs
        · exact zero_le_one
        · exact le_rfl
      · rw [if_neg (show ¬ Behaves E ρ D [] l from h), mul_one,
          if_pos (show l ∈ {l | ¬ E l} from h)]
        exact le_rfl
    have h3 : (([] : List (ℕ × ℝ)).length * β + β₀) * mean q r (tube ρ η []) = β₀ := by
      rw [h1, List.length_nil, Nat.cast_zero, zero_mul, zero_add, mul_one]
    exact (h2.trans hE).trans h3.ge
  | cons p c ih =>
    have hp := hc p List.mem_cons_self
    have ih' := ih fun p' hp' ↦ hc p' (List.mem_cons_of_mem _ hp')
    obtain ⟨A, hA⟩ : ∃ A : Set (List Bool),
        A = {l | ∃ x ≤ p.1, D * ρ ≤ |(rise (l.take x) : ℝ)|} := ⟨_, rfl⟩
    rw [← hA] at hp
    have s1 : mean q (p.1 + steps r c)
        (fun l ↦ (if l.take p.1 ∈ A then (1 : ℝ) else 0) * tube ρ η c (l.drop p.1)) =
          chance q p.1 A * mean q (steps r c) (tube ρ η c) :=
      mean_split q p.1 (steps r c) (fun l ↦ if l ∈ A then (1 : ℝ) else 0) (tube ρ η c)
    have s2 : mean q (p.1 + steps r c) (fun l ↦ near ρ η p.2 (l.take p.1) *
        (tube ρ η c (l.drop p.1) * if Behaves E ρ D c (l.drop p.1) then 0 else 1)) =
          mean q p.1 (near ρ η p.2) *
            mean q (steps r c) (fun l ↦ tube ρ η c l * if Behaves E ρ D c l then 0 else 1) :=
      mean_split q p.1 (steps r c) (near ρ η p.2)
        (fun l ↦ tube ρ η c l * if Behaves E ρ D c l then 0 else 1)
    have s3 : mean q (steps r (p :: c)) (tube ρ η (p :: c)) =
        mean q p.1 (near ρ η p.2) * mean q (steps r c) (tube ρ η c) :=
      mean_split q p.1 (steps r c) (near ρ η p.2) (tube ρ η c)
    have h1 : mean q (steps r (p :: c))
        (fun l ↦ tube ρ η (p :: c) l * if Behaves E ρ D (p :: c) l then 0 else 1) ≤
          chance q p.1 A * mean q (steps r c) (tube ρ η c) + mean q p.1 (near ρ η p.2) *
            mean q (steps r c) (fun l ↦ tube ρ η c l * if Behaves E ρ D c l then 0 else 1) := by
      rw [← s1, ← s2, ← mean_add]
      refine mean_mono fun l _ ↦ ?_
      have e : tube ρ η (p :: c) l = near ρ η p.2 (l.take p.1) * tube ρ η c (l.drop p.1) := rfl
      have n0 : 0 ≤ near ρ η p.2 (l.take p.1) := tent_nonneg _
      have n1 : near ρ η p.2 (l.take p.1) ≤ 1 := tent_le_one _
      have t0 : 0 ≤ tube ρ η c (l.drop p.1) := tube_nonneg _ _ _ _
      have b1 : (if Behaves E ρ D (p :: c) l then (0 : ℝ) else 1) ≤ 1 := by
        split_ifs
        · exact zero_le_one
        · exact le_rfl
      have b0 : (0 : ℝ) ≤ if Behaves E ρ D c (l.drop p.1) then 0 else 1 := by
        split_ifs
        · exact le_rfl
        · exact zero_le_one
      rw [e]
      by_cases h2 : l.take p.1 ∈ A
      · rw [if_pos h2, one_mul]
        refine (mul_le_of_le_one_right (mul_nonneg n0 t0) b1).trans ?_
        exact (mul_le_of_le_one_left t0 n1).trans
          (le_add_of_nonneg_right (mul_nonneg n0 (mul_nonneg t0 b0)))
      · rw [if_neg h2, zero_mul, zero_add]
        by_cases h3 : Behaves E ρ D c (l.drop p.1)
        · have h4 : Behaves E ρ D (p :: c) l := by
            change (∀ x ≤ p.1, |(rise (l.take x) : ℝ)| < D * ρ) ∧ Behaves E ρ D c (l.drop p.1)
            refine ⟨fun x hx ↦ ?_, h3⟩
            by_contra h5
            refine h2 ?_
            rw [hA]
            refine ⟨x, hx, ?_⟩
            rw [List.take_take, min_eq_left hx]
            exact not_lt.1 h5
          rw [if_pos h4, if_pos h3, mul_zero, mul_zero, mul_zero]
        · rw [if_neg h3, mul_one]
          exact mul_le_of_le_one_right (mul_nonneg n0 t0) b1
    have ha : 0 ≤ mean q p.1 (near ρ η p.2) := mean_nonneg fun l _ ↦ tent_nonneg _
    have hT : 0 ≤ mean q (steps r c) (tube ρ η c) := mean_nonneg fun l _ ↦ tube_nonneg _ _ _ _
    have h4 := mul_le_mul_of_nonneg_right hp hT
    have h5 := mul_le_mul_of_nonneg_left ih' ha
    refine h1.trans ?_
    rw [s3, List.length_cons, Nat.cast_add_one]
    linarith

/-! ### One cell -/

/-- In a cell of about `ρ ^ 2 / K` steps the tent has at least a power of `K` as its mean, and to
move by `D * ρ` has a probability that is exponentially small in `K`. -/
theorem cell_estimate : ∃ c : ℝ, 0 < c ∧ ∀ Q M : ℝ, 0 ≤ Q → 0 ≤ M → ∃ K₁ : ℝ, 0 < K₁ ∧
    ∀ K ≥ K₁, ∀ η D δ : ℝ, 0 < η → η ≤ 1 / K → 0 < D → |δ| ≤ M / K → ∀ᶠ ρ : ℝ in atTop,
      ∀ n : ℕ, |(n : ℝ) - ρ ^ 2 / K| ≤ 1 → ∀ q : ℝ, |q| ≤ Q →
        c * η * √K ≤ mean (q / ρ) n (near ρ η δ) ∧
          chance (q / ρ) n {l | ∃ x ≤ n, D * ρ ≤ |(rise (l.take x) : ℝ)|} ≤
            2 * Real.exp (Q * D + 1 - D ^ 2 * K / 2) := by
  obtain ⟨c, hc, hits⟩ := hits
  refine ⟨c / 4, by positivity, fun Q M hQ hM ↦ ?_⟩
  obtain ⟨K₁, hK₁, hits⟩ := hits Q M hQ hM
  refine ⟨K₁, hK₁, fun K hK η D δ hη hηK hD hδ ↦ ?_⟩
  have hK0 : 0 < K := hK₁.trans_le hK
  obtain ⟨ρ₀, hρ₀, hits⟩ := hits K hK (η / 2) δ (half_pos hη) (by linarith) hδ
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = Q * (D * K) + (D * K) ^ 2 / 2 := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by
    rw [hG]
    positivity
  filter_upwards [eventually_ge_atTop ρ₀, eventually_ge_atTop (G + 1)] with ρ h1 h2 n hn q hq
  have hρ : 0 < ρ := hρ₀.trans_le h1
  constructor
  · obtain ⟨S, hS⟩ : ∃ S : Set (List Bool), S = {l | |(rise l : ℝ) / ρ - δ| ≤ η / 2} := ⟨_, rfl⟩
    have h3 := hits ρ h1 n hn q hq
    rw [← hS] at h3
    have h0 : 1 / 2 * chance (q / ρ) n S ≤ mean (q / ρ) n (near ρ η δ) := by
      unfold chance
      rw [← mean_const_mul]
      refine mean_mono fun l _ ↦ ?_
      by_cases h4 : l ∈ S
      · rw [if_pos h4, mul_one]
        rw [hS] at h4
        have h5 : |(rise l : ℝ) / ρ - δ| ≤ η / 2 := h4
        refine half_le_tent ?_
        rw [abs_div, abs_of_pos hη, div_le_iff₀ hη]
        linarith
      · rw [if_neg h4, mul_zero]
        exact tent_nonneg _
    linarith
  · refine (movesLittle Q q ρ D (D * K) n hρ hq (by positivity)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
    rw [← hG]
    have hρ2 : ρ ^ 2 ≠ 0 := (pow_pos hρ 2).ne'
    have hρ1 : 1 ≤ ρ := by linarith
    have hGρ : G ≤ ρ ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_right hρ1 hρ.le
      rw [sq]
      linarith
    have h3 : (n : ℝ) ≤ ρ ^ 2 / K + 1 := by linarith [(abs_le.1 hn).2]
    have h4 : (n : ℝ) * (G / ρ ^ 2) ≤ (ρ ^ 2 / K + 1) * (G / ρ ^ 2) :=
      mul_le_mul_of_nonneg_right h3 (div_nonneg hG0 (sq_nonneg ρ))
    have h5 : (ρ ^ 2 / K + 1) * (G / ρ ^ 2) = G / K + G / ρ ^ 2 := by
      rw [add_mul, one_mul, div_mul_div_comm, mul_comm K, mul_div_mul_left _ _ hρ2]
    have h6 : G / ρ ^ 2 ≤ 1 := (div_le_one (pow_pos hρ 2)).2 hGρ
    have h7 : G / K = Q * D + D ^ 2 * K / 2 := by
      rw [div_eq_iff hK0.ne', hG]
      ring
    have h8 : D * K * D = D ^ 2 * K := by ring
    rw [h8]
    linarith

/-! ### Cells between given marks -/

/-- The `J` cells between the marks `X i, X (i + 1), ...`, with the increments `δ i, ...`. -/
def cells (X : ℕ → ℕ) (δ : ℕ → ℝ) : ℕ → ℕ → List (ℕ × ℝ)
  | _, 0 => []
  | i, J + 1 => (X (i + 1) - X i, δ i) :: cells X δ (i + 1) J

variable {X : ℕ → ℕ} {δ : ℕ → ℝ}

theorem length_cells (X : ℕ → ℕ) (δ : ℕ → ℝ) (i J : ℕ) : (cells X δ i J).length = J := by
  induction J generalizing i with
  | zero => rfl
  | succ J ih => exact congrArg (· + 1) (ih (i + 1))

theorem mem_cells {i J : ℕ} {p : ℕ × ℝ} (h : p ∈ cells X δ i J) :
    ∃ j, j < i + J ∧ p = (X (j + 1) - X j, δ j) := by
  induction J generalizing i with
  | zero => exact absurd h List.not_mem_nil
  | succ J ih =>
    rcases List.mem_cons.1 h with h | h
    · exact ⟨i, by omega, h⟩
    · obtain ⟨j, hj, e⟩ := ih h
      exact ⟨j, by omega, e⟩

theorem steps_cells (hX : Monotone X) (r i J : ℕ) :
    X i + steps r (cells X δ i J) = X (i + J) + r := by
  induction J generalizing i with
  | zero => rfl
  | succ J ih =>
    have h1 := ih (i + 1)
    have h2 := hX (Nat.le_add_right i 1)
    have h3 : steps r (cells X δ i (J + 1)) =
        (X (i + 1) - X i) + steps r (cells X δ (i + 1) J) := rfl
    have h4 : i + (J + 1) = i + 1 + J := by omega
    rw [h3, h4, ← h1]
    omega

/-- The weight of a tube in terms of the heights at the marks. -/
theorem tube_cells (hX : Monotone X) (ρ η : ℝ) (l : List Bool) (i J : ℕ) :
    tube ρ η (cells X δ i J) (l.drop (X i)) = ∏ j ∈ range J,
      tent ((((rise (l.take (X (i + j + 1))) : ℝ) - rise (l.take (X (i + j)))) / ρ - δ (i + j)) /
        η) := by
  induction J generalizing i with
  | zero => exact (prod_range_zero _).symm
  | succ J ih =>
    have h2 := hX (Nat.le_add_right i 1)
    have h3 : tube ρ η (cells X δ i (J + 1)) (l.drop (X i)) =
        near ρ η (δ i) ((l.drop (X i)).take (X (i + 1) - X i)) *
          tube ρ η (cells X δ (i + 1) J) ((l.drop (X i)).drop (X (i + 1) - X i)) := rfl
    rw [h3, drop_between l h2, ih, prod_range_succ', mul_comm]
    congr 1
    · refine prod_congr rfl fun j _ ↦ ?_
      have e : i + (j + 1) = i + 1 + j := by omega
      rw [e]
    · unfold near
      rw [rise_between l h2, Int.cast_sub]
      rfl

theorem behaves_cells (hX : Monotone X) {E : List Bool → Prop} {ρ D : ℝ} {l : List Bool} {i J : ℕ}
    (h : Behaves E ρ D (cells X δ i J) (l.drop (X i))) :
    (∀ j, i ≤ j → j < i + J → ∀ x, X j ≤ x → x ≤ X (j + 1) →
      |(rise (l.take x) : ℝ) - rise (l.take (X j))| < D * ρ) ∧ E (l.drop (X (i + J))) := by
  induction J generalizing i with
  | zero => exact ⟨fun j h1 h2 ↦ absurd h2 (by omega), h⟩
  | succ J ih =>
    obtain ⟨h1, h2⟩ := h
    have h1' : ∀ x ≤ X (i + 1) - X i, |(rise ((l.drop (X i)).take x) : ℝ)| < D * ρ := h1
    have h2' : Behaves E ρ D (cells X δ (i + 1) J) ((l.drop (X i)).drop (X (i + 1) - X i)) := h2
    rw [drop_between l (hX (Nat.le_add_right i 1))] at h2'
    obtain ⟨h3, h4⟩ := ih h2'
    have e : i + (J + 1) = i + 1 + J := by omega
    refine ⟨fun j hj hj' x hx hx' ↦ ?_, ?_⟩
    · rcases Nat.eq_or_lt_of_le hj with h5 | h5
      · subst h5
        have h6 := h1' (x - X i) (by omega)
        rw [rise_between l hx, Int.cast_sub] at h6
        exact h6
      · exact h3 j h5 (by omega) x hx hx'
    · rw [e]
      exact h4

/-! ### What the weight of a tube says about the walk -/

/-- If the weight is not zero, then the walk is close to `s` at all marks. -/
theorem marks {s : ℕ → ℝ} {ρ η : ℝ} (hX : Monotone X) (hX0 : X 0 = 0) (hη : 0 < η) {l : List Bool}
    {J : ℕ} (h : tube ρ η (cells X (fun j ↦ s (j + 1) - s j) 0 J) l ≠ 0) :
    ∀ j ≤ J, |(rise (l.take (X j)) : ℝ) / ρ - (s j - s 0)| ≤ j * η := by
  have h1 := tube_cells (δ := fun j ↦ s (j + 1) - s j) hX ρ η l 0 J
  rw [hX0, List.drop_zero] at h1
  rw [h1] at h
  have h2 := prod_ne_zero_iff.1 h
  intro j hj
  induction j with
  | zero => simp [hX0, rise_nil]
  | succ j ih =>
    have h3 := abs_lt_of_tent_ne (h2 j (mem_range.2 hj))
    simp only [Nat.zero_add] at h3
    rw [abs_div, abs_of_pos hη, div_lt_one hη, sub_div] at h3
    have h4 := abs_lt.1 h3
    have h5 := abs_le.1 (ih (Nat.le_of_succ_le hj))
    rw [Nat.cast_add_one, add_mul, one_mul]
    exact abs_le.2 ⟨by linarith [h4.1, h5.1], by linarith [h4.2, h5.2]⟩

/-- Every site before the last mark lies in a cell. -/
theorem exists_cell (hX0 : X 0 = 0) (x : ℕ) :
    ∀ J, x ≤ X (J + 1) → ∃ j ≤ J, X j ≤ x ∧ x ≤ X (j + 1) := by
  intro J
  induction J with
  | zero => exact fun h ↦ ⟨0, le_rfl, by omega, h⟩
  | succ J ih =>
    intro h
    by_cases h1 : x ≤ X (J + 1)
    · obtain ⟨j, hj, h2⟩ := ih h1
      exact ⟨j, by omega, h2⟩
    · exact ⟨J + 1, le_rfl, by omega, h⟩

/-! ### The last piece -/

/-- The walk stays between the line of slope `A` and the line of slope `A + 2`, up to `L`. -/
def Ends (A L ρ : ℝ) (l : List Bool) : Prop :=
  ∀ x ≤ l.length, A * (x : ℕ) / ρ - L * ρ < (rise (l.take x) : ℝ) ∧
    (rise (l.take x) : ℝ) < (A + 1 + 1) * (x : ℕ) / ρ + L * ρ

theorem chance_ends {A : ℝ} (hA : 0 ≤ A) : ∀ᶠ ρ : ℝ in atTop, ∀ (r : ℕ) (L : ℝ),
    chance ((A + 1) / ρ) r {l | ¬ Ends A L ρ l} ≤ 2 * Real.exp (-L) := by
  obtain ⟨ρ₀, hρ₀, h1⟩ := staysAbove A hA
  filter_upwards [eventually_ge_atTop ρ₀] with ρ hρ r L
  have h2 := h1 ρ hρ r L
  have h3 := staysBelow (A + 1) (A + 1) ρ L r (hρ₀.trans_le hρ) (abs_of_nonneg (by linarith)).le
  have h4 : chance ((A + 1) / ρ) r {l | ¬ Ends A L ρ l} ≤ chance ((A + 1) / ρ) r
      {l | ∃ x ≤ r, (rise (l.take x) : ℝ) ≤ A * (x : ℕ) / ρ - L * ρ ∨
        (A + 1 + 1) * (x : ℕ) / ρ + L * ρ ≤ (rise (l.take x) : ℝ)} := by
    refine chance_mono fun l hl h ↦ ?_
    by_contra h5
    refine h fun x hx ↦ ?_
    rw [hl] at hx
    constructor
    · by_contra h6
      exact h5 ⟨x, hx, Or.inl (not_lt.1 h6)⟩
    · by_contra h6
      exact h5 ⟨x, hx, Or.inr (not_lt.1 h6)⟩
  rw [two_mul]
  refine h4.trans ((chance_le_add fun l hl ↦ ?_).trans (add_le_add h2 h3))
  obtain ⟨x, hx, h5 | h5⟩ := hl
  · exact Or.inl ⟨x, hx, h5⟩
  · exact Or.inr ⟨x, hx, h5⟩

/-! ### All cells together -/

theorem exists_mesh {c D : ℝ} (a : ℝ) (hc : 0 < c) (hD : 0 < D) {e : ℝ} (he : 0 < e) :
    ∀ᶠ K : ℕ in atTop, c * ((K : ℝ) ^ 2 * Real.exp (a - D ^ 2 * K / 2)) ≤ e := by
  have h1 : Tendsto (fun K : ℕ ↦ D ^ 2 / 2 * (K : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by positivity)
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp h1
  have h3 : 0 < e / (c * (2 / D ^ 2) ^ 2 * Real.exp a) := by positivity
  filter_upwards [h2.eventually_lt_const h3] with K hK
  have h4 : (D ^ 2 / 2 * (K : ℝ)) ^ 2 * Real.exp (-(D ^ 2 / 2 * (K : ℝ))) <
      e / (c * (2 / D ^ 2) ^ 2 * Real.exp a) := hK
  have hc2 : 0 < c * (2 / D ^ 2) ^ 2 * Real.exp a := by positivity
  rw [lt_div_iff₀ hc2] at h4
  have h5 : a - D ^ 2 * K / 2 = a + -(D ^ 2 / 2 * (K : ℝ)) := by ring
  have h6 : 2 / D ^ 2 * (D ^ 2 / 2 * (K : ℝ)) = K := by
    rw [← mul_assoc, div_mul_div_comm, mul_comm (2 : ℝ) (D ^ 2),
      div_self (show D ^ 2 * 2 ≠ 0 by positivity), one_mul]
  have h7 : c * ((K : ℝ) ^ 2 * (Real.exp a * Real.exp (-(D ^ 2 / 2 * (K : ℝ))))) =
      (D ^ 2 / 2 * (K : ℝ)) ^ 2 * Real.exp (-(D ^ 2 / 2 * (K : ℝ))) *
        (c * (2 / D ^ 2) ^ 2 * Real.exp a) := by
    calc _ = c * ((2 / D ^ 2 * (D ^ 2 / 2 * (K : ℝ))) ^ 2 *
          (Real.exp a * Real.exp (-(D ^ 2 / 2 * (K : ℝ))))) := by rw [h6]
      _ = _ := by ring
  rw [h5, Real.exp_add, h7]
  exact h4.le

/-- **A tube that works on every scale.**  Let `D` be the precision and `R` the length of the tube,
in the units of the walk.  If the cells are short enough, then for every function `s` on the marks
with increments at most `M / K` the tube around `s` has a total weight that is bounded below, and
under this weight all but the part `e + 2 * exp (-L)` of the walks behave. -/
theorem tube_ok {A M D e : ℝ} {R : ℕ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hD : 0 < D) (hD1 : D ≤ 1)
    (he : 0 < e) (hR : 0 < R) (K₀ : ℕ) :
    ∃ K ≥ K₀, 0 < K ∧ ∀ s : ℕ → ℝ, (∀ j < R * K, |s (j + 1) - s j| ≤ M / K) →
      ∃ p : ℝ, 0 < p ∧ ∀ᶠ ρ : ℝ in atTop, ∀ X : ℕ → ℕ, Monotone X →
        (∀ j, |((X (j + 1) - X j : ℕ) : ℝ) - ρ ^ 2 / K| ≤ 1) → ∀ (r : ℕ) (L : ℝ),
          (p ≤ mean ((A + 1) / ρ) (steps r (cells X (fun j ↦ s (j + 1) - s j) 0 (R * K)))
            (tube ρ (D / (R * K)) (cells X (fun j ↦ s (j + 1) - s j) 0 (R * K)))) ∧
          open Classical in
          mean ((A + 1) / ρ) (steps r (cells X (fun j ↦ s (j + 1) - s j) 0 (R * K)))
            (fun l ↦ tube ρ (D / (R * K)) (cells X (fun j ↦ s (j + 1) - s j) 0 (R * K)) l *
              if Behaves (Ends A L ρ) ρ D (cells X (fun j ↦ s (j + 1) - s j) 0 (R * K)) l
                then 0 else 1) ≤
            (e + 2 * Real.exp (-L)) *
              mean ((A + 1) / ρ) (steps r (cells X (fun j ↦ s (j + 1) - s j) 0 (R * K)))
                (tube ρ (D / (R * K)) (cells X (fun j ↦ s (j + 1) - s j) 0 (R * K))) := by
  obtain ⟨c, hc, hcell⟩ := cell_estimate
  obtain ⟨K₁, hK₁, hcell⟩ := hcell (A + 1) M (by linarith) hM
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hC : 0 < 2 * (R : ℝ) ^ 2 / (c * D) := by positivity
  obtain ⟨K, hK, hK0, hKK₁⟩ := ((exists_mesh ((A + 1) * D + 1) hC hD he).and
    ((eventually_ge_atTop (max K₀ 1)).and (eventually_ge_atTop ⌈K₁⌉₊))).exists
  have hK1 : 1 ≤ K := (le_max_right _ _).trans hK0
  have hKr1 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hKr : (0 : ℝ) < K := by linarith
  have hKK : K₁ ≤ K := (Nat.le_ceil K₁).trans (by exact_mod_cast hKK₁)
  refine ⟨K, (le_max_left _ _).trans hK0, hK1, fun s hs ↦ ?_⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = D / (R * K) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    positivity
  have hηK : η ≤ 1 / K := by
    rw [hη]
    refine div_le_div₀ zero_le_one hD1 hKr ?_
    exact le_mul_of_one_le_left hKr.le hR1
  have hsq : 1 ≤ √(K : ℝ) := Real.one_le_sqrt.2 hKr1
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = c * η * √(K : ℝ) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    positivity
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 2 * Real.exp ((A + 1) * D + 1 - D ^ 2 * K / 2) := ⟨_, rfl⟩
  have hb0 : 0 < b := by
    rw [hb]
    positivity
  have hsum : ((R * K : ℕ) : ℝ) * (b / κ) ≤ e := by
    refine le_trans ?_ hK
    have h1 : c * η ≤ κ := by
      rw [hκ]
      exact le_mul_of_one_le_right (by positivity) hsq
    have h2 : b / κ ≤ b / (c * η) := div_le_div_of_nonneg_left hb0.le (by positivity) h1
    refine (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [hη, hb, Nat.cast_mul, ← mul_div_assoc c D, div_div_eq_mul_div, ← mul_div_assoc,
      div_mul_eq_mul_div]
    congr 1
    ring
  refine ⟨κ ^ (R * K), pow_pos hκ0 _, ?_⟩
  rw [← hη]
  have hall : ∀ᶠ ρ : ℝ in atTop, ∀ j ∈ range (R * K), ∀ n : ℕ, |(n : ℝ) - ρ ^ 2 / K| ≤ 1 →
      ∀ q : ℝ, |q| ≤ A + 1 → κ ≤ mean (q / ρ) n (near ρ η (s (j + 1) - s j)) ∧
        chance (q / ρ) n {l | ∃ x ≤ n, D * ρ ≤ |(rise (l.take x) : ℝ)|} ≤ b := by
    rw [eventually_all_finset]
    intro j hj
    rw [hκ, hb]
    exact hcell K hKK η D _ hη0 hηK hD (hs j (mem_range.1 hj))
  filter_upwards [hall, chance_ends hA] with ρ h1 h2 X hX hXK r L
  have h3 : ∀ p ∈ cells X (fun j ↦ s (j + 1) - s j) 0 (R * K),
      κ ≤ mean ((A + 1) / ρ) p.1 (near ρ η p.2) ∧
        chance ((A + 1) / ρ) p.1 {l | ∃ x ≤ p.1, D * ρ ≤ |(rise (l.take x) : ℝ)|} ≤ b := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := mem_cells hp
    exact h1 j (mem_range.2 (by omega)) _ (hXK j) (A + 1) (abs_of_nonneg (by linarith)).le
  constructor
  · have h4 := tube_lower (ρ := ρ) (η := η) r hκ0.le fun p hp ↦ (h3 p hp).1
    rwa [length_cells] at h4
  · have h4 : ∀ p ∈ cells X (fun j ↦ s (j + 1) - s j) 0 (R * K),
        chance ((A + 1) / ρ) p.1 {l | ∃ x ≤ p.1, D * ρ ≤ |(rise (l.take x) : ℝ)|} ≤
          b / κ * mean ((A + 1) / ρ) p.1 (near ρ η p.2) := by
      intro p hp
      refine (h3 p hp).2.trans ?_
      have h5 := mul_le_mul_of_nonneg_left (h3 p hp).1 (div_pos hb0 hκ0).le
      rwa [div_mul_cancel₀ _ hκ0.ne'] at h5
    refine (tube_bad (h2 r L) h4).trans
      (mul_le_mul_of_nonneg_right ?_ (mean_nonneg fun l _ ↦ tube_nonneg _ _ _ _))
    rw [length_cells]
    linarith

end FiniteRangeExclusion.Growth.Walk
