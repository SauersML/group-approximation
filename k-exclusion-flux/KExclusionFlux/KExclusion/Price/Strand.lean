/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Ways in small cells of time

Cut the unit of time number `u` into `N u` equal cells, and number all cells one after the other.
`cells N ω (i, c)` is the number of rings of the clock at the place `i` in the cell `c`.  A *strand*
is a way that stays at one place `P c` during each cell `c`.  Its price depends only on the numbers
`cells N ω` (`strandPrice`).

* `cost_le_strandPrice`: a strand costs at least the least price of a way.
* `exists_strand`: if a way costs less than `s`, then so does a strand, if all units are cut into
  `L` cells and `L` is a multiple of a certain number.

So the price is known from the numbers of rings in the cells and from their order, and it doesn't
matter how many cells belong to one unit of time.
-/

@[expose] public section

set_option autoImplicit false

open Finset (range)
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

open Growth.Line (Reading)

/-! ### The numbers of the cells -/

/-- The first cell of the unit of time number `u`. -/
def start (N : ℕ → ℕ) (u : ℕ) : ℕ :=
  ∑ v ∈ range u, N v

theorem start_zero (N : ℕ → ℕ) : start N 0 = 0 :=
  Finset.sum_range_zero _

theorem start_succ (N : ℕ → ℕ) (u : ℕ) : start N (u + 1) = start N u + N u :=
  Finset.sum_range_succ _ _

theorem start_const (L u : ℕ) : start (fun _ ↦ L) u = u * L := by
  unfold start
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- The unit of time of the cell `c`, and the number of the cell in this unit. -/
def locate (N : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | c + 1 =>
    if (locate N c).2 + 1 < N (locate N c).1 then ((locate N c).1, (locate N c).2 + 1)
    else ((locate N c).1 + 1, 0)

section Cells

variable {N : ℕ → ℕ} {c u : ℕ}

theorem locate_succ (N : ℕ → ℕ) (c : ℕ) : locate N (c + 1) =
    if (locate N c).2 + 1 < N (locate N c).1 then ((locate N c).1, (locate N c).2 + 1)
    else ((locate N c).1 + 1, 0) :=
  rfl

theorem locate_succ_of_lt {j : ℕ} (h : locate N c = (u, j)) (hj : j + 1 < N u) :
    locate N (c + 1) = (u, j + 1) := by
  rw [locate_succ, h]
  exact if_pos hj

theorem locate_succ_of_eq {j : ℕ} (h : locate N c = (u, j)) (hj : j + 1 = N u) :
    locate N (c + 1) = (u + 1, 0) := by
  rw [locate_succ, h]
  exact if_neg fun h1 ↦ absurd hj (Nat.ne_of_lt h1)

theorem locate_add (h : locate N c = (u, 0)) : ∀ j, j < N u → locate N (c + j) = (u, j) := by
  intro j
  induction j with
  | zero => exact fun _ ↦ h
  | succ j ih => exact fun hj ↦ locate_succ_of_lt (ih (Nat.lt_of_succ_lt hj)) hj

theorem locate_start (hN : ∀ u, 0 < N u) (u : ℕ) : locate N (start N u) = (u, 0) := by
  induction u with
  | zero =>
    rw [start_zero]
    rfl
  | succ u ih =>
    have h1 : start N (u + 1) = start N u + (N u - 1) + 1 := by
      have h2 := hN u
      rw [start_succ]
      omega
    rw [h1]
    exact locate_succ_of_eq (locate_add ih (N u - 1) (Nat.sub_lt (hN u) Nat.one_pos))
      (Nat.sub_add_cancel (hN u))

theorem locate_start_add (hN : ∀ u, 0 < N u) (u : ℕ) {j : ℕ} (hj : j < N u) :
    locate N (start N u + j) = (u, j) :=
  locate_add (locate_start hN u) j hj

theorem exists_eq_start_add (hN : ∀ u, 0 < N u) (c : ℕ) : ∃ u j, j < N u ∧ c = start N u + j := by
  induction c with
  | zero => exact ⟨0, 0, hN 0, by rw [start_zero]⟩
  | succ c ih =>
    obtain ⟨u, j, hj, hc⟩ := ih
    by_cases h : j + 1 < N u
    · exact ⟨u, j + 1, h, by omega⟩
    · exact ⟨u + 1, 0, hN _, by rw [start_succ]; omega⟩

theorem monotone_start (N : ℕ → ℕ) : Monotone (start N) :=
  monotone_nat_of_le_succ fun u ↦ by
    rw [start_succ]
    exact Nat.le_add_right _ _

/-- The number of rings at the place `p.1` in the cell `p.2`. -/
noncomputable def cells (N : ℕ → ℕ) (ω : Blocks) (p : ℤ × ℕ) : ℕ :=
  rings (ω (p.1, (locate N p.2).1)) (((locate N p.2).2 : ℝ) / N (locate N p.2).1)
    ((((locate N p.2).2 : ℝ) + 1) / N (locate N p.2).1)

theorem cells_start_add (hN : ∀ u, 0 < N u) (ω : Blocks) (i : ℤ) (u : ℕ) {j : ℕ} (hj : j < N u) :
    cells N ω (i, start N u + j) = rings (ω (i, u)) ((j : ℝ) / N u) (((j : ℝ) + 1) / N u) := by
  have h1 : cells N ω (i, start N u + j) = rings (ω (i, (locate N (start N u + j)).1))
      (((locate N (start N u + j)).2 : ℝ) / N (locate N (start N u + j)).1)
        ((((locate N (start N u + j)).2 : ℝ) + 1) / N (locate N (start N u + j)).1) := rfl
  rw [h1, locate_start_add hN u hj]

end Cells

/-! ### Rings in neighbouring intervals -/

theorem rings_self (r : Reading) (s : ℝ) : rings r s s = 0 := by
  unfold rings
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun j _ h ↦ absurd h.1 (not_lt.2 h.2)

theorem rings_add (r : Reading) {s t u : ℝ} (hst : s ≤ t) (htu : t ≤ u) :
    rings r s t + rings r t u = rings r s u := by
  unfold rings
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · exact ⟨h.1, h.2.trans htu⟩
      · exact ⟨hst.trans_lt h.1, h.2⟩
    · intro h
      rcases le_or_gt (r.2 j) t with h1 | h1
      · exact Or.inl ⟨h.1, h1⟩
      · exact Or.inr ⟨h1, h.2⟩
  · refine Finset.disjoint_filter.2 fun j _ h1 h2 ↦ absurd h1.2 (not_le.2 h2.1)

theorem sum_rings (r : Reading) {f : ℕ → ℝ} (hf : Monotone f) (g : ℕ) :
    ∑ l ∈ range g, rings r (f l) (f (l + 1)) = rings r (f 0) (f g) := by
  induction g with
  | zero => rw [Finset.sum_range_zero, rings_self]
  | succ g ih =>
    rw [Finset.sum_range_succ, ih, rings_add r (hf (Nat.zero_le g)) (hf (Nat.le_succ g))]

/-! ### Strands -/

variable {a b : ℝ}

/-- The price of the strand `P` from `x` to `P T`, if the place `i` rings `X (i, c)` times in the
cell `c`. -/
def strandPrice (a b : ℝ) (X : ℤ × ℕ → ℕ) (x : ℤ) (P : ℕ → ℤ) (T : ℕ) : ℝ :=
  toll a b x (P 0) + ∑ c ∈ range T, ((X (P c, c) : ℝ) + toll a b (P c) (P (c + 1)))

theorem strandPrice_zero (a b : ℝ) (X : ℤ × ℕ → ℕ) (x : ℤ) (P : ℕ → ℤ) :
    strandPrice a b X x P 0 = toll a b x (P 0) := by
  unfold strandPrice
  rw [Finset.sum_range_zero, add_zero]

theorem strandPrice_succ (a b : ℝ) (X : ℤ × ℕ → ℕ) (x : ℤ) (P : ℕ → ℤ) (T : ℕ) :
    strandPrice a b X x P (T + 1) =
      strandPrice a b X x P T + ((X (P T, T) : ℝ) + toll a b (P T) (P (T + 1))) := by
  unfold strandPrice
  rw [Finset.sum_range_succ, add_assoc]

theorem strandPrice_add (a b : ℝ) (X : ℤ × ℕ → ℕ) (x : ℤ) (P : ℕ → ℤ) (T T' : ℕ) :
    strandPrice a b X x P (T + T') = strandPrice a b X x P T +
      ∑ j ∈ range T', ((X (P (T + j), T + j) : ℝ) + toll a b (P (T + j)) (P (T + j + 1))) := by
  unfold strandPrice
  rw [Finset.sum_range_add, add_assoc]

theorem strandPrice_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (X : ℤ × ℕ → ℕ) (x : ℤ) (P : ℕ → ℤ) (T : ℕ) :
    0 ≤ strandPrice a b X x P T :=
  add_nonneg (toll_nonneg ha hb _ _) (Finset.sum_nonneg fun _ _ ↦
    add_nonneg (Nat.cast_nonneg _) (toll_nonneg ha hb _ _))

theorem strandPrice_congr (a b : ℝ) (X : ℤ × ℕ → ℕ) (x : ℤ) {P P' : ℕ → ℤ} {T : ℕ}
    (h : ∀ c ≤ T, P c = P' c) : strandPrice a b X x P T = strandPrice a b X x P' T := by
  unfold strandPrice
  rw [h 0 (Nat.zero_le T)]
  refine congrArg (toll a b x (P' 0) + ·) (Finset.sum_congr rfl fun c hc ↦ ?_)
  have h1 := Finset.mem_range.1 hc
  rw [h c h1.le, h (c + 1) h1]

/-- A strand may go to another place at its end. -/
theorem strandPrice_le (a b : ℝ) (X : ℤ × ℕ → ℕ) (x : ℤ) {P P' : ℕ → ℤ} {T : ℕ}
    (h : ∀ c < T, P' c = P c) :
    strandPrice a b X x P' T ≤ strandPrice a b X x P T + toll a b (P T) (P' T) := by
  cases T with
  | zero =>
    rw [strandPrice_zero, strandPrice_zero]
    exact toll_triangle a b x (P 0) (P' 0)
  | succ T =>
    have h1 := strandPrice_congr a b X x (P := P') (P' := P) (T := T)
      fun c hc ↦ h c (Nat.lt_succ_of_le hc)
    rw [strandPrice_succ, strandPrice_succ, h1, h T (Nat.lt_succ_self T)]
    linarith [toll_triangle a b (P T) (P (T + 1)) (P' (T + 1))]

/-- A strand that stays at the place `v` for `g` cells. -/
theorem strandPrice_stay (a b : ℝ) (X : ℤ × ℕ → ℕ) (x v : ℤ) {P : ℕ → ℤ} {T g : ℕ} (hg : 0 < g)
    (h : ∀ l < g, P (T + l) = v) :
    strandPrice a b X x P (T + g) = strandPrice a b X x P T +
      ∑ l ∈ range g, (X (v, T + l) : ℝ) + toll a b v (P (T + g)) := by
  have key : ∀ g, (∀ l ≤ g, P (T + l) = v) → strandPrice a b X x P (T + (g + 1)) =
      strandPrice a b X x P T + ∑ l ∈ range (g + 1), (X (v, T + l) : ℝ) +
        toll a b v (P (T + (g + 1))) := by
    intro g
    induction g with
    | zero =>
      intro h
      have h1 : P T = v := h 0 le_rfl
      rw [Nat.zero_add, Finset.sum_range_one, strandPrice_succ, h1]
      exact (add_assoc _ _ _).symm
    | succ g ih =>
      intro h
      have h1 := ih fun l hl ↦ h l (Nat.le_succ_of_le hl)
      have h2 : P (T + (g + 1)) = v := h (g + 1) le_rfl
      have h3 := strandPrice_succ a b X x P (T + (g + 1))
      rw [h2, toll_self, add_zero] at h1
      rw [h2, h1] at h3
      rw [← Nat.add_assoc T (g + 1) 1, h3, Finset.sum_range_succ _ (g + 1)]
      ring
  cases g with
  | zero => exact absurd hg (lt_irrefl 0)
  | succ g => exact key g fun l hl ↦ h l (Nat.lt_succ_of_le hl)

/-- The price of a way whose places are given by a function on all numbers. -/
theorem wayPrice_range (a b : ℝ) (r : ℤ → Reading) (x y : ℤ) (W : ℕ → ℤ) (k : ℕ) :
    wayPrice a b r x y ⟨k, fun j ↦ W j⟩ = toll a b x (W 0) +
      (∑ j ∈ range (k + 1), (rings (r (W j)) ((j : ℝ) / (k + 1)) (((j : ℝ) + 1) / (k + 1)) : ℝ) +
        ∑ j ∈ range k, toll a b (W j) (W (j + 1))) + toll a b (W k) y := by
  rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
      (rings (r (W j)) ((j : ℝ) / (k + 1)) (((j : ℝ) + 1) / (k + 1)) : ℝ)) (k + 1),
    ← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ toll a b (W j) (W (j + 1))) k]
  rfl

/-! ### A strand is a way -/

section Way

variable {N : ℕ → ℕ}

/-- The part of a strand in one unit of time, as a way. -/
theorem wayPrice_strand (hN : ∀ u, 0 < N u) (ω : Blocks) (P : ℕ → ℤ) (u : ℕ) :
    wayPrice a b (fun i ↦ ω (i, u)) (P (start N u)) (P (start N (u + 1)))
      ⟨N u - 1, fun j ↦ P (start N u + j)⟩ =
        ∑ j ∈ range (N u), ((cells N ω (P (start N u + j), start N u + j) : ℝ) +
          toll a b (P (start N u + j)) (P (start N u + j + 1))) := by
  obtain ⟨M, hM⟩ : ∃ M, N u = M + 1 := ⟨N u - 1, (Nat.sub_add_cancel (hN u)).symm⟩
  have hM1 : N u - 1 = M := by omega
  have hM2 : (N u : ℝ) = M + 1 := by
    rw [hM, Nat.cast_add_one]
  have h1 : ∑ j ∈ range (M + 1), (cells N ω (P (start N u + j), start N u + j) : ℝ) =
      ∑ j ∈ range (M + 1), (rings (ω (P (start N u + j), u)) ((j : ℝ) / (M + 1))
        (((j : ℝ) + 1) / (M + 1)) : ℝ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have h2 : j < N u := by
      rw [hM]
      exact Finset.mem_range.1 hj
    rw [cells_start_add hN ω _ u h2, hM2]
  have h2 : start N (u + 1) = start N u + M + 1 := by
    rw [start_succ, hM, Nat.add_assoc]
  have h3 := wayPrice_range a b (fun i ↦ ω (i, u)) (P (start N u)) (P (start N u + M + 1))
    (fun j ↦ P (start N u + j)) M
  have h4 : ∑ j ∈ range (N u), ((cells N ω (P (start N u + j), start N u + j) : ℝ) +
      toll a b (P (start N u + j)) (P (start N u + j + 1))) =
        ∑ j ∈ range (M + 1), (rings (ω (P (start N u + j), u)) ((j : ℝ) / (M + 1))
          (((j : ℝ) + 1) / (M + 1)) : ℝ) +
            (∑ j ∈ range M, toll a b (P (start N u + j)) (P (start N u + j + 1)) +
              toll a b (P (start N u + M)) (P (start N u + M + 1))) := by
    rw [hM, Finset.sum_add_distrib, h1,
      Finset.sum_range_succ (fun j ↦ toll a b (P (start N u + j)) (P (start N u + j + 1))) M]
  have h5 : toll a b (P (start N u)) (P (start N u + 0)) = 0 := toll_self a b _
  rw [h4, hM1, h2]
  refine h3.trans ?_
  rw [h5, zero_add]
  exact add_assoc _ _ _

/-- **A strand costs at least the least price of a way.** -/
theorem cost_le_strandPrice (ha : 0 ≤ a) (hb : 0 ≤ b) (hN : ∀ u, 0 < N u) {A : Set (ℤ × ℕ)}
    (ω : Blocks) (x : ℤ) (P : ℕ → ℤ) (n : ℕ) : (∀ c < start N n, (P c, (locate N c).1) ∈ A) →
      cost a b A ω 0 n x (P (start N n)) ≤
        ENNReal.ofReal (strandPrice a b (cells N ω) x P (start N n)) := by
  induction n with
  | zero =>
    intro _
    refine le_of_eq ?_
    rw [start_zero, strandPrice_zero, cost_zero]
  | succ n ih =>
    intro hA
    have h1 := ih fun c hc ↦ hA c (hc.trans_le (monotone_start N (Nat.le_succ n)))
    have h2 := wayPrice_strand (a := a) (b := b) hN ω P n
    have h3 : unitCost a b {i | (i, n) ∈ A} (fun i ↦ ω (i, n)) (P (start N n))
        (P (start N (n + 1))) ≤ ENNReal.ofReal (∑ j ∈ range (N n),
          ((cells N ω (P (start N n + j), start N n + j) : ℝ) +
            toll a b (P (start N n + j)) (P (start N n + j + 1)))) := by
      rw [← h2]
      refine iInf_le_of_le ⟨⟨N n - 1, fun j ↦ P (start N n + j)⟩, fun j ↦ ?_⟩ le_rfl
      have h4 : (j : ℕ) < N n := by
        have h5 : (j : ℕ) < N n - 1 + 1 := j.2
        have h6 := hN n
        omega
      have h7 := hA (start N n + j) (by rw [start_succ]; omega)
      rw [locate_start_add hN n h4] at h7
      exact h7
    have h4 : (0 : ℝ) ≤ ∑ j ∈ range (N n), ((cells N ω (P (start N n + j), start N n + j) : ℝ) +
        toll a b (P (start N n + j)) (P (start N n + j + 1))) :=
      Finset.sum_nonneg fun _ _ ↦ add_nonneg (Nat.cast_nonneg _) (toll_nonneg ha hb _ _)
    have h5 := cost_succ a b A ω 0 n x (P (start N (n + 1)))
    rw [Nat.zero_add] at h5
    have h6 : strandPrice a b (cells N ω) x P (start N (n + 1)) =
        strandPrice a b (cells N ω) x P (start N n) +
          ∑ j ∈ range (N n), ((cells N ω (P (start N n + j), start N n + j) : ℝ) +
            toll a b (P (start N n + j)) (P (start N n + j + 1))) := by
      rw [start_succ, strandPrice_add]
    rw [h5, h6, ENNReal.ofReal_add (strandPrice_nonneg ha hb _ _ _ _) h4]
    exact iInf_le_of_le (P (start N n)) (add_le_add h1 h3)

end Way

/-! ### A way is nearly a strand -/

/-- One unit of time: a way as a strand with `L` cells. -/
theorem strandPrice_way (ω : Blocks) (x y : ℤ) (n : ℕ) (W : ℕ → ℤ) {k L g : ℕ} (hg : 0 < g)
    (hL : L = (k + 1) * g) {P : ℕ → ℤ} (hP : ∀ i ≤ k, ∀ l < g, P (n * L + (i * g + l)) = W i)
    (hy : P (n * L + L) = y) :
    strandPrice a b (cells (fun _ ↦ L) ω) x P (n * L + L) =
      strandPrice a b (cells (fun _ ↦ L) ω) x P (n * L) +
        wayPrice a b (fun i ↦ ω (i, n)) (W 0) y ⟨k, fun j ↦ W j⟩ := by
  have hL0 : 0 < L := by
    rw [hL]
    exact Nat.mul_pos (Nat.succ_pos _) hg
  have hN : ∀ _ : ℕ, 0 < L := fun _ ↦ hL0
  have hg' : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hg.ne'
  have hL' : (L : ℝ) = ((k : ℝ) + 1) * g := by
    rw [hL, Nat.cast_mul, Nat.cast_add_one]
  obtain ⟨S, hS⟩ : ∃ S, S = strandPrice a b (cells (fun _ ↦ L) ω) x P := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℝ, ρ = fun i : ℕ ↦
    (rings (ω (W i, n)) ((i : ℝ) / (k + 1)) (((i : ℝ) + 1) / (k + 1)) : ℝ) := ⟨_, rfl⟩
  -- the rings at one place
  have h1 : ∀ i ≤ k, ∑ l ∈ range g, (cells (fun _ ↦ L) ω (W i, n * L + i * g + l) : ℝ) = ρ i := by
    intro i hi
    have h2 : ∀ l < g, cells (fun _ ↦ L) ω (W i, n * L + i * g + l) =
        rings (ω (W i, n)) (((i * g + l : ℕ) : ℝ) / L) (((i * g + (l + 1) : ℕ) : ℝ) / L) := by
      intro l hl
      have h3 : i * g + l < L := by
        have h5 := Nat.mul_le_mul_right g (Nat.succ_le_succ hi)
        have h6 : (i + 1) * g = i * g + g := Nat.succ_mul i g
        have h7 : (i + 1) * g ≤ L := by
          rw [hL]
          exact h5
        omega
      have h4 := cells_start_add (N := fun _ ↦ L) hN ω (W i) n h3
      rw [start_const] at h4
      rw [Nat.add_assoc, h4, ← Nat.add_assoc, Nat.cast_add_one]
    have h3 : Monotone fun l : ℕ ↦ ((i * g + l : ℕ) : ℝ) / L := fun l l' h ↦
      div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.add_le_add_left h _)) (Nat.cast_nonneg L)
    have h4 : ∑ l ∈ range g, rings (ω (W i, n)) (((i * g + l : ℕ) : ℝ) / L)
        (((i * g + (l + 1) : ℕ) : ℝ) / L) = rings (ω (W i, n)) (((i * g + 0 : ℕ) : ℝ) / L)
          (((i * g + g : ℕ) : ℝ) / L) := sum_rings (ω (W i, n)) h3 g
    have h5 : ((i * g + 0 : ℕ) : ℝ) / L = (i : ℝ) / (k + 1) := by
      rw [Nat.add_zero, Nat.cast_mul, hL', mul_div_mul_right _ _ hg']
    have h6 : ((i * g + g : ℕ) : ℝ) / L = ((i : ℝ) + 1) / (k + 1) := by
      rw [Nat.cast_add, Nat.cast_mul, hL', ← add_one_mul, mul_div_mul_right _ _ hg']
    rw [h5, h6] at h4
    have h7 : ρ i = (rings (ω (W i, n)) ((i : ℝ) / (k + 1)) (((i : ℝ) + 1) / (k + 1)) : ℝ) := by
      rw [hρ]
    rw [h7, ← h4, Nat.cast_sum]
    exact Finset.sum_congr rfl fun l hl ↦ by rw [h2 l (Finset.mem_range.1 hl)]
  -- one place more
  have h2 : ∀ i ≤ k, S (n * L + i * g + g) =
      S (n * L + i * g) + ρ i + toll a b (W i) (P (n * L + i * g + g)) := by
    intro i hi
    have h3 := strandPrice_stay a b (cells (fun _ ↦ L) ω) x (W i) (P := P) (T := n * L + i * g) hg
      fun l hl ↦ by
        rw [Nat.add_assoc]
        exact hP i hi l hl
    rw [h1 i hi, ← hS] at h3
    exact h3
  -- the first `i` places
  have h3 : ∀ i ≤ k, S (n * L + i * g) =
      S (n * L) + (∑ j ∈ range i, ρ j + ∑ j ∈ range i, toll a b (W j) (W (j + 1))) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [Nat.zero_mul, Nat.add_zero, Finset.sum_range_zero, Finset.sum_range_zero, add_zero,
        add_zero]
    | succ i ih =>
      intro hi
      have h4 := h2 i (Nat.le_of_succ_le hi)
      have h5 : P (n * L + i * g + g) = W (i + 1) := by
        have h6 := hP (i + 1) hi 0 hg
        have h7 : n * L + ((i + 1) * g + 0) = n * L + i * g + g := by ring
        rwa [h7] at h6
      have h6 : n * L + (i + 1) * g = n * L + i * g + g := by ring
      rw [h5, ih (Nat.le_of_succ_le hi)] at h4
      rw [h6, h4, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  -- the last place
  have h4 := h2 k le_rfl
  have h5 : n * L + k * g + g = n * L + L := by
    rw [hL]
    ring
  rw [h5, hy, h3 k le_rfl] at h4
  have h6 : ∑ j ∈ range (k + 1), ρ j = ∑ j ∈ range (k + 1),
      (rings (ω (W j, n)) ((j : ℝ) / (k + 1)) (((j : ℝ) + 1) / (k + 1)) : ℝ) := by
    rw [hρ]
  rw [← hS, h4, wayPrice_range, toll_self, ← h6, Finset.sum_range_succ]
  ring

/-- **A way that costs less than `s` can be replaced by a strand that costs less than `s`,** if the
cells are small enough and fit. -/
theorem exists_strand (A : Set (ℤ × ℕ)) (ω : Blocks) (x : ℤ) (n : ℕ) :
    ∀ (y : ℤ) (s : ℝ), cost a b A ω 0 n x y < ENNReal.ofReal s → ∃ D : ℕ, 0 < D ∧
      ∀ L : ℕ, 0 < L → D ∣ L → ∃ P : ℕ → ℤ, (∀ c < n * L, (P c, c / L) ∈ A) ∧ P (n * L) = y ∧
        strandPrice a b (cells (fun _ ↦ L) ω) x P (n * L) < s := by
  induction n with
  | zero =>
    intro y s h
    refine ⟨1, Nat.one_pos, fun L _ _ ↦ ⟨fun _ ↦ y, fun c hc ↦ ?_, rfl, ?_⟩⟩
    · rw [Nat.zero_mul] at hc
      exact absurd hc (Nat.not_lt_zero c)
    · rw [Nat.zero_mul, strandPrice_zero]
      rw [cost_zero] at h
      exact (ENNReal.ofReal_lt_ofReal_iff'.1 h).1
  | succ n ih =>
    intro y s h
    have h1 := cost_succ a b A ω 0 n x y
    rw [Nat.zero_add] at h1
    rw [h1] at h
    obtain ⟨z, hz⟩ := iInf_lt_iff.1 h
    obtain ⟨p, hp⟩ : ∃ p, p = cost a b A ω 0 n x z := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = unitCost a b {i | (i, n) ∈ A} (fun i ↦ ω (i, n)) z y := ⟨_, rfl⟩
    rw [← hp, ← hq] at hz
    have hpq : p + q ≠ ∞ := ne_top_of_lt hz
    have hp1 : p ≠ ∞ := fun e ↦ hpq (by rw [e, top_add])
    have hq1 : q ≠ ∞ := fun e ↦ hpq (by rw [e, add_top])
    have hs : p.toReal + q.toReal < s := by
      rw [← ENNReal.toReal_add hp1 hq1]
      exact ENNReal.toReal_lt_of_lt_ofReal hz
    obtain ⟨ε, hε⟩ : ∃ ε, ε = (s - (p.toReal + q.toReal)) / 2 := ⟨_, rfl⟩
    have hε0 : 0 < ε := by
      rw [hε]
      linarith
    have hp2 : cost a b A ω 0 n x z < ENNReal.ofReal (p.toReal + ε) := by
      rw [← hp]
      exact (ENNReal.lt_ofReal_iff_toReal_lt hp1).2 (by linarith)
    have hq2 : unitCost a b {i | (i, n) ∈ A} (fun i ↦ ω (i, n)) z y <
        ENNReal.ofReal (q.toReal + ε) := by
      rw [← hq]
      exact (ENNReal.lt_ofReal_iff_toReal_lt hq1).2 (by linarith)
    obtain ⟨D, hD, hD1⟩ := ih z _ hp2
    obtain ⟨⟨⟨k, f⟩, hw⟩, hw1⟩ := iInf_lt_iff.1 hq2
    obtain ⟨W, hW⟩ : ∃ W : ℕ → ℤ, ∀ i : Fin (k + 1), W i = f i :=
      ⟨fun i ↦ if hi : i < k + 1 then f ⟨i, hi⟩ else 0, fun i ↦ dif_pos i.2⟩
    have hf : f = fun j : Fin (k + 1) ↦ W j := funext fun j ↦ (hW j).symm
    have hw2 : wayPrice a b (fun i ↦ ω (i, n)) z y ⟨k, fun j ↦ W j⟩ < q.toReal + ε := by
      rw [← hf]
      exact (ENNReal.ofReal_lt_ofReal_iff'.1 hw1).1
    have hWA : ∀ i ≤ k, (W i, n) ∈ A := by
      intro i hi
      have h2 := hw ⟨i, Nat.lt_succ_of_le hi⟩
      have h3 : W i = f ⟨i, Nat.lt_succ_of_le hi⟩ := hW ⟨i, Nat.lt_succ_of_le hi⟩
      rw [h3]
      exact h2
    refine ⟨D * (k + 1), Nat.mul_pos hD (Nat.succ_pos _), fun L hL hDL ↦ ?_⟩
    obtain ⟨g, hg⟩ := (Dvd.intro_left D rfl : k + 1 ∣ D * (k + 1)).trans hDL
    have hg0 : 0 < g := Nat.pos_of_ne_zero fun e ↦ by
      rw [hg, e, Nat.mul_zero] at hL
      exact absurd hL (lt_irrefl 0)
    obtain ⟨P, hP, hPz, hP1⟩ := hD1 L hL ((Dvd.intro (k + 1) rfl).trans hDL)
    obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℤ, Q = fun c ↦ if c < n * L then P c else
      if c < n * L + L then W ((c - n * L) / g) else y := ⟨_, rfl⟩
    have hQ1 : ∀ c < n * L, Q c = P c := fun c hc ↦ by
      rw [hQ]
      exact if_pos hc
    have hQ2 : ∀ i ≤ k, ∀ l < g, Q (n * L + (i * g + l)) = W i := by
      intro i hi l hl
      have h2 : i * g + l < L := by
        have h5 := Nat.mul_le_mul_right g (Nat.succ_le_succ hi)
        have h6 : (i + 1) * g = i * g + g := Nat.succ_mul i g
        have h7 : (i + 1) * g ≤ L := by
          rw [hg]
          exact h5
        omega
      have h3 : (n * L + (i * g + l) - n * L) / g = i := by
        rw [Nat.add_sub_cancel_left, Nat.mul_comm, Nat.mul_add_div hg0, Nat.div_eq_of_lt hl,
          Nat.add_zero]
      rw [hQ]
      refine (if_neg (by omega)).trans ((if_pos (by omega)).trans ?_)
      rw [h3]
    have hQ3 : Q (n * L + L) = y := by
      rw [hQ]
      exact (if_neg (by omega)).trans (if_neg (lt_irrefl _))
    have e1 : (n + 1) * L = n * L + L := Nat.succ_mul n L
    refine ⟨Q, fun c hc ↦ ?_, by rw [e1, hQ3], ?_⟩
    · rw [e1] at hc
      by_cases h2 : c < n * L
      · rw [hQ1 c h2]
        exact hP c h2
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h2)
        have hj : j < L := by omega
        have h3 : j / g < k + 1 := by
          rw [Nat.div_lt_iff_lt_mul hg0, ← hg]
          exact hj
        have h4 := hQ2 (j / g) (Nat.le_of_lt_succ h3) (j % g) (Nat.mod_lt j hg0)
        have h5 : j / g * g + j % g = j := Nat.div_add_mod' j g
        have h6 : (n * L + j) / L = n := by
          rw [Nat.mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt hj, Nat.add_zero]
        rw [h5] at h4
        rw [h4, h6]
        exact hWA _ (Nat.le_of_lt_succ h3)
    · have h2 := strandPrice_way (a := a) (b := b) ω x y n W hg0 hg hQ2 hQ3
      have h3 := strandPrice_le a b (cells (fun _ ↦ L) ω) x hQ1
      have h4 : Q (n * L) = W 0 := by
        have h5 := hQ2 0 (Nat.zero_le k) 0 hg0
        rwa [Nat.zero_mul, Nat.zero_add, Nat.add_zero] at h5
      have h5 : wayPrice a b (fun i ↦ ω (i, n)) z y ⟨k, fun j ↦ W j⟩ =
          toll a b z (W 0) + wayPrice a b (fun i ↦ ω (i, n)) (W 0) y ⟨k, fun j ↦ W j⟩ := by
        rw [wayPrice_range, wayPrice_range, toll_self]
        ring
      rw [hPz, h4] at h3
      rw [e1, h2]
      linarith

end KExclusionFlux.KExclusion.Price
