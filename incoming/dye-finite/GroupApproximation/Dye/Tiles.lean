import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tiles with different labels look different

This is Lemma 2 of the proof that there is no quantitative Dye theorem, as a statement on two
labelled sequences.  There is no dynamics in it.

Positions are natural numbers.  The tile `tile v t` of size `v` consists of the positions
`t * v, ..., (t + 1) * v - 1`.  At every stage `i` each position `p` has a label `lab i p`, and there
is a set `B i` of bad positions.  Between the sizes `v i` and `v (i + 1)` there is a size
`u (i + 1) k` for every label `k` of stage `i + 1` except the last one.  A sequence is *tame*
(`Tame`) if every tile that contains one position outside `B (i + 1)` satisfies:

* a tile of size `v i` has a single label at stage `i`;
* a tile of size `u (i + 1) k` on which all labels of stage `i + 1` are larger than `k` has a single
  label at stage `i`;
* on a tile of size `u (i + 1) k` with the label `k` at stage `i + 1`, no label of stage `i` fills
  more than the fraction `ε i`.

**Theorem** (`Tame.far`).  Take two tame sequences, and the same tile of size `v i` in both.  If it
has a single label at stage `i` in each of them, and the two labels are different, then the labels
of the first stage `i₀` differ at almost all positions of the tile: the exceptions are at most the
fraction `1 - ∏ (1 - ε j)` and the bad positions of the stages in between.

The numbers of bad positions are added and not multiplied.  So nothing is asked of their size.
-/

open Finset

namespace NoQuantitativeDye

/-! ## Tiles -/

/-- The tile number `t` of size `v`. -/
def tile (v t : ℕ) : Finset ℕ := Ico (t * v) ((t + 1) * v)

theorem mem_tile {v t p : ℕ} : p ∈ tile v t ↔ t * v ≤ p ∧ p < (t + 1) * v := mem_Ico

theorem card_tile (v t : ℕ) : #(tile v t) = v := by
  rw [tile, Nat.card_Ico, add_mul, one_mul, Nat.add_sub_cancel_left]

theorem mem_tile_iff {v : ℕ} (hv : 0 < v) {t p : ℕ} : p ∈ tile v t ↔ p / v = t := by
  rw [mem_tile, ← Nat.le_div_iff_mul_le hv, ← Nat.div_lt_iff_lt_mul hv]
  generalize p / v = q
  omega

theorem first_mem_tile {v : ℕ} (hv : 0 < v) (t : ℕ) : t * v ∈ tile v t :=
  (mem_tile_iff hv).2 (Nat.mul_div_cancel t hv)

/-- A tile of size `n` in a tile of size `n * q`. -/
theorem mem_tile_mul {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {t a p : ℕ} (ha : a ∈ tile q t)
    (hp : p ∈ tile n a) : p ∈ tile (n * q) t := by
  rw [mem_tile_iff (Nat.mul_pos hn hq), ← Nat.div_div_eq_div_mul, (mem_tile_iff hn).1 hp]
  exact (mem_tile_iff hq).1 ha

/-- A tile of size `n * q` is cut into `q` tiles of size `n`. -/
theorem sum_tile {n q : ℕ} (hn : 0 < n) (hq : 0 < q) (t : ℕ) (f : ℕ → ℝ) :
    ∑ a ∈ tile q t, ∑ p ∈ tile n a, f p = ∑ p ∈ tile (n * q) t, f p := by
  have hmaps : ∀ p ∈ tile (n * q) t, p / n ∈ tile q t := fun p hp ↦ by
    rw [mem_tile_iff hq, Nat.div_div_eq_div_mul]
    exact (mem_tile_iff (Nat.mul_pos hn hq)).1 hp
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to hmaps f)
  refine sum_congr rfl fun a ha ↦ sum_congr (Finset.ext fun p ↦ ?_) fun _ _ ↦ rfl
  exact ⟨fun h ↦ mem_filter.2 ⟨mem_tile_mul hn hq ha h, (mem_tile_iff hn).1 h⟩,
    fun h ↦ (mem_tile_iff hn).2 (mem_filter.1 h).2⟩

/-! ## The number of positions with a property -/

open Classical in
/-- The number of positions in `s` with the property `A`, as a real number. -/
noncomputable def num (s : Finset ℕ) (A : ℕ → Prop) : ℝ := (#{p ∈ s | A p} : ℕ)

theorem num_nonneg (s : Finset ℕ) (A : ℕ → Prop) : 0 ≤ num s A := Nat.cast_nonneg _

theorem num_congr {s : Finset ℕ} {A A' : ℕ → Prop} (h : ∀ p ∈ s, (A p ↔ A' p)) :
    num s A = num s A' := by
  classical
  rw [num, num, filter_congr h]

theorem num_of_forall {s : Finset ℕ} {A : ℕ → Prop} (h : ∀ p ∈ s, A p) : num s A = #s := by
  classical
  rw [num, filter_true_of_mem h]

/-- If every position has one of two properties, the two numbers have at least the sum `#s`. -/
theorem card_le_num_add {s : Finset ℕ} {A A' : ℕ → Prop} (h : ∀ p ∈ s, A p ∨ A' p) :
    (#s : ℝ) ≤ num s A + num s A' := by
  classical
  have h1 : s ⊆ s.filter A ∪ s.filter A' := fun p hp ↦
    mem_union.2 ((h p hp).imp (fun x ↦ mem_filter.2 ⟨hp, x⟩) fun x ↦ mem_filter.2 ⟨hp, x⟩)
  have h2 : #s ≤ #(s.filter A) + #(s.filter A') := (card_le_card h1).trans (card_union_le _ _)
  have h3 : (#s : ℝ) ≤ ((#(s.filter A) + #(s.filter A') : ℕ) : ℝ) := Nat.cast_le.2 h2
  rw [Nat.cast_add] at h3
  exact h3

theorem sum_num {n q : ℕ} (hn : 0 < n) (hq : 0 < q) (t : ℕ) (A : ℕ → Prop) :
    ∑ a ∈ tile q t, num (tile n a) A = num (tile (n * q) t) A := by
  classical
  simp only [num, natCast_card_filter]
  exact sum_tile hn hq t _

/-! ## Tame sequences -/

section

variable {i₀ : ℕ} {m : ℕ → ℕ} {ε : ℕ → ℝ} {v : ℕ → ℕ} {u : ℕ → ℕ → ℕ}
  {lab lab' : ℕ → ℕ → ℕ} {B B' : ℕ → Set ℕ}

/-- The sizes divide each other in the order `v i`, `u (i + 1) k`, `v (i + 1)`. -/
structure Sizes (i₀ : ℕ) (m v : ℕ → ℕ) (u : ℕ → ℕ → ℕ) : Prop where
  /-- All sizes are positive. -/
  pos : ∀ i, i₀ ≤ i → 0 < v i
  /-- The size `v i` divides the sizes in between. -/
  inner : ∀ i, i₀ ≤ i → ∀ k, k + 1 < m (i + 1) → v i ∣ u (i + 1) k
  /-- The sizes in between divide `v (i + 1)`. -/
  outer : ∀ i, i₀ ≤ i → ∀ k, k + 1 < m (i + 1) → u (i + 1) k ∣ v (i + 1)

/-- A labelled sequence whose tiles behave well as soon as they contain one position that is not
bad. -/
structure Tame (i₀ : ℕ) (m : ℕ → ℕ) (ε : ℕ → ℝ) (v : ℕ → ℕ) (u : ℕ → ℕ → ℕ)
    (lab : ℕ → ℕ → ℕ) (B : ℕ → Set ℕ) : Prop where
  /-- There are `m i` labels at stage `i`. -/
  lab_lt : ∀ i p, lab i p < m i
  /-- A tile of size `v i` has a single label at stage `i`. -/
  pure : ∀ i, i₀ ≤ i → ∀ t, ∀ p₀ ∈ tile (v i) t, p₀ ∉ B (i + 1) →
    ∀ p ∈ tile (v i) t, lab i p = lab i p₀
  /-- A tile of size `u (i + 1) k` in blocks with long runs has a single label at stage `i`. -/
  run : ∀ i, i₀ ≤ i → ∀ k, k + 1 < m (i + 1) → ∀ t, ∀ p₀ ∈ tile (u (i + 1) k) t,
    p₀ ∉ B (i + 1) → (∀ p ∈ tile (u (i + 1) k) t, k < lab (i + 1) p) →
      ∀ p ∈ tile (u (i + 1) k) t, lab i p = lab i p₀
  /-- In a block of type `k` a tile of size `u (i + 1) k` sees every label of stage `i` seldom. -/
  mixed : ∀ i, i₀ ≤ i → ∀ k, k + 1 < m (i + 1) → ∀ t, ∀ p₀ ∈ tile (u (i + 1) k) t,
    p₀ ∉ B (i + 1) → (∀ p ∈ tile (u (i + 1) k) t, lab (i + 1) p = k) →
      ∀ l, num (tile (u (i + 1) k) t) (fun p ↦ lab i p = l) ≤ ε i * (u (i + 1) k : ℕ)

/-- The number of bad positions of both sequences in `s`, for the stages from `i₀ + 1` to `i`. -/
noncomputable def loss (i₀ : ℕ) (B B' : ℕ → Set ℕ) (i : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ j ∈ Ico i₀ i, (num s (fun p ↦ p ∈ B (j + 1)) + num s (fun p ↦ p ∈ B' (j + 1)))

theorem loss_nonneg (i : ℕ) (s : Finset ℕ) : 0 ≤ loss i₀ B B' i s :=
  sum_nonneg fun _ _ ↦ add_nonneg (num_nonneg _ _) (num_nonneg _ _)

theorem loss_comm (i : ℕ) (s : Finset ℕ) : loss i₀ B B' i s = loss i₀ B' B i s :=
  sum_congr rfl fun _ _ ↦ add_comm _ _

theorem loss_succ {i : ℕ} (hi : i₀ ≤ i) (s : Finset ℕ) : loss i₀ B B' (i + 1) s =
    loss i₀ B B' i s + (num s (fun p ↦ p ∈ B (i + 1)) + num s (fun p ↦ p ∈ B' (i + 1))) :=
  sum_Ico_succ_top hi _

theorem sum_loss {n q : ℕ} (hn : 0 < n) (hq : 0 < q) (i t : ℕ) :
    ∑ a ∈ tile q t, loss i₀ B B' i (tile n a) = loss i₀ B B' i (tile (n * q) t) := by
  unfold loss
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_add_distrib, sum_num hn hq, sum_num hn hq]

/-- The product of the factors `1 - ε j` for `i₀ ≤ j < i`. -/
noncomputable def shrink (i₀ : ℕ) (ε : ℕ → ℝ) (i : ℕ) : ℝ := ∏ j ∈ Ico i₀ i, (1 - ε j)

theorem shrink_succ {i : ℕ} (hi : i₀ ≤ i) :
    shrink i₀ ε (i + 1) = shrink i₀ ε i * (1 - ε i) := prod_Ico_succ_top hi _

theorem shrink_nonneg (hε1 : ∀ i, i₀ ≤ i → ε i ≤ 1) (i : ℕ) : 0 ≤ shrink i₀ ε i :=
  prod_nonneg fun j hj ↦ sub_nonneg.2 (hε1 j (mem_Ico.1 hj).1)

theorem shrink_le_one (hε0 : ∀ i, i₀ ≤ i → 0 ≤ ε i) (hε1 : ∀ i, i₀ ≤ i → ε i ≤ 1) (i : ℕ) :
    shrink i₀ ε i ≤ 1 :=
  prod_le_one (fun j hj ↦ sub_nonneg.2 (hε1 j (mem_Ico.1 hj).1))
    fun j hj ↦ sub_le_self _ (hε0 j (mem_Ico.1 hj).1)

/-- The product is at least `1` minus the sum. -/
theorem one_sub_sum_le_shrink (hε0 : ∀ i, i₀ ≤ i → 0 ≤ ε i) (hε1 : ∀ i, i₀ ≤ i → ε i ≤ 1)
    {i : ℕ} (hi : i₀ ≤ i) : 1 - ∑ j ∈ Ico i₀ i, ε j ≤ shrink i₀ ε i := by
  induction i, hi using Nat.le_induction with
  | base => simp [shrink]
  | succ i hi ih =>
    rw [shrink_succ hi, sum_Ico_succ_top hi]
    have h1 : shrink i₀ ε i * ε i ≤ 1 * ε i :=
      mul_le_mul_of_nonneg_right (shrink_le_one hε0 hε1 i) (hε0 i hi)
    have h2 : shrink i₀ ε i * (1 - ε i) = shrink i₀ ε i - shrink i₀ ε i * ε i := by ring
    rw [h2]
    linarith

/-! ## One tile of the size in between -/

/-- The step of the induction on one tile of size `u (i + 1) k`.  The first sequence has the label
`k` there, the second one has larger labels.  The number `d` is the bound for the smaller tiles. -/
theorem Tame.far_on_tile {i q a k : ℕ} (hi : i₀ ≤ i) (hn : 0 < v i) (hq : 0 < q)
    (hu : u (i + 1) k = v i * q) (hk : k + 1 < m (i + 1)) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hε0 : 0 ≤ ε i) (h : Tame i₀ m ε v u lab B) (h' : Tame i₀ m ε v u lab' B')
    (ih : ∀ b l l', l ≠ l' → (∀ p ∈ tile (v i) b, lab i p = l) →
      (∀ p ∈ tile (v i) b, lab' i p = l') →
        d * (v i : ℕ) - loss i₀ B B' i (tile (v i) b) ≤
          num (tile (v i) b) fun p ↦ lab i₀ p ≠ lab' i₀ p)
    (hV : ∀ p ∈ tile (v i * q) a, lab (i + 1) p = k)
    (hV' : ∀ p ∈ tile (v i * q) a, k < lab' (i + 1) p) :
    d * (1 - ε i) * (v i * q : ℕ) - loss i₀ B B' i (tile (v i * q) a) -
        (num (tile (v i * q) a) (fun p ↦ p ∈ B (i + 1)) +
          num (tile (v i * q) a) fun p ↦ p ∈ B' (i + 1)) ≤
      num (tile (v i * q) a) fun p ↦ lab i₀ p ≠ lab' i₀ p := by
  by_cases hgood : ∃ p₀ ∈ tile (v i * q) a, p₀ ∉ B (i + 1) ∧ p₀ ∉ B' (i + 1)
  · obtain ⟨p₀, hp₀, hB, hB'⟩ := hgood
    -- the second sequence has a single label `l'` here, and the first one has it seldom
    have hrun := h'.run i hi k hk a
    have hmixed := h.mixed i hi k hk a
    rw [hu] at hrun hmixed
    have hl' := hrun p₀ hp₀ hB' hV'
    have hfew := hmixed p₀ hp₀ hB hV (lab' i p₀)
    generalize lab' i p₀ = l' at hl' hfew
    have small : ∀ b ∈ tile q a,
        d * ((v i : ℕ) - num (tile (v i) b) (fun p ↦ lab i p = l') -
            (num (tile (v i) b) (fun p ↦ p ∈ B (i + 1)) +
              num (tile (v i) b) fun p ↦ p ∈ B' (i + 1))) -
          loss i₀ B B' i (tile (v i) b) ≤
        num (tile (v i) b) fun p ↦ lab i₀ p ≠ lab' i₀ p := by
      intro b hb
      have n1 := num_nonneg (tile (v i) b) fun p ↦ lab i p = l'
      have n2 := num_nonneg (tile (v i) b) fun p ↦ p ∈ B (i + 1)
      have n3 := num_nonneg (tile (v i) b) fun p ↦ p ∈ B' (i + 1)
      have n4 := num_nonneg (tile (v i) b) fun p ↦ lab i₀ p ≠ lab' i₀ p
      have n5 := loss_nonneg (i₀ := i₀) (B := B) (B' := B') i (tile (v i) b)
      by_cases hgood' : ∃ p₁ ∈ tile (v i) b, p₁ ∉ B (i + 1) ∧ p₁ ∉ B' (i + 1)
      · obtain ⟨p₁, hp₁, h1, _⟩ := hgood'
        have hl := h.pure i hi b p₁ hp₁ h1
        have hl'' : ∀ p ∈ tile (v i) b, lab' i p = l' := fun p hp ↦
          hl' p (mem_tile_mul hn hq hb hp)
        by_cases hll : lab i p₁ = l'
        · have e : num (tile (v i) b) (fun p ↦ lab i p = l') = (v i : ℕ) := by
            rw [num_of_forall fun p hp ↦ (hl p hp).trans hll, card_tile]
          have h2 := mul_nonpos_of_nonneg_of_nonpos hd0
            (show (v i : ℕ) - num (tile (v i) b) (fun p ↦ lab i p = l') -
              (num (tile (v i) b) (fun p ↦ p ∈ B (i + 1)) +
                num (tile (v i) b) fun p ↦ p ∈ B' (i + 1)) ≤ (0 : ℝ) by linarith)
          linarith
        · have h2 := ih b _ _ hll hl hl''
          have h3 := mul_le_mul_of_nonneg_left
            (show (v i : ℕ) - num (tile (v i) b) (fun p ↦ lab i p = l') -
              (num (tile (v i) b) (fun p ↦ p ∈ B (i + 1)) +
                num (tile (v i) b) fun p ↦ p ∈ B' (i + 1)) ≤ ((v i : ℕ) : ℝ) by linarith) hd0
          linarith
      · have hbad : ∀ p ∈ tile (v i) b, p ∈ B (i + 1) ∨ p ∈ B' (i + 1) := fun p hp ↦ by
          by_contra hcon
          exact hgood' ⟨p, hp, fun x ↦ hcon (Or.inl x), fun x ↦ hcon (Or.inr x)⟩
        have h1 := card_le_num_add hbad
        rw [card_tile] at h1
        have h2 := mul_nonpos_of_nonneg_of_nonpos hd0
          (show (v i : ℕ) - num (tile (v i) b) (fun p ↦ lab i p = l') -
            (num (tile (v i) b) (fun p ↦ p ∈ B (i + 1)) +
              num (tile (v i) b) fun p ↦ p ∈ B' (i + 1)) ≤ (0 : ℝ) by linarith)
        linarith
    -- the sum over the small tiles
    have hsum := sum_le_sum small
    rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_const, card_tile,
      sum_add_distrib, sum_num hn hq, sum_num hn hq, sum_num hn hq, sum_num hn hq, sum_loss hn hq,
      nsmul_eq_mul] at hsum
    have n2 := num_nonneg (tile (v i * q) a) fun p ↦ p ∈ B (i + 1)
    have n3 := num_nonneg (tile (v i * q) a) fun p ↦ p ∈ B' (i + 1)
    have h1 := mul_le_mul_of_nonneg_left hfew hd0
    have h2 := mul_le_of_le_one_left (add_nonneg n2 n3) hd1
    rw [Nat.cast_mul] at h1 ⊢
    rw [mul_sub, mul_sub] at hsum
    have e : d * (1 - ε i) * ((v i : ℝ) * q) =
        d * ((q : ℝ) * v i) - d * (ε i * ((v i : ℝ) * q)) := by ring
    rw [e]
    linarith
  · -- every position is bad for one of the two sequences
    have hbad : ∀ p ∈ tile (v i * q) a, p ∈ B (i + 1) ∨ p ∈ B' (i + 1) := fun p hp ↦ by
      by_contra hcon
      exact hgood ⟨p, hp, fun x ↦ hcon (Or.inl x), fun x ↦ hcon (Or.inr x)⟩
    have h1 := card_le_num_add hbad
    rw [card_tile] at h1
    have h2 : d * (1 - ε i) ≤ 1 :=
      (mul_le_of_le_one_right hd0 (sub_le_self 1 hε0)).trans hd1
    have h3 := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) (v i * q)) h2
    have n4 := num_nonneg (tile (v i * q) a) fun p ↦ lab i₀ p ≠ lab' i₀ p
    have n5 := loss_nonneg (i₀ := i₀) (B := B) (B' := B') i (tile (v i * q) a)
    linarith

/-! ## The induction -/

/-- The step of the induction, if the first sequence has the smaller label. -/
theorem Tame.far_step {i t k k' : ℕ} (hs : Sizes i₀ m v u) (hε0 : ∀ i, i₀ ≤ i → 0 ≤ ε i)
    (hε1 : ∀ i, i₀ ≤ i → ε i ≤ 1) (hi : i₀ ≤ i) (h : Tame i₀ m ε v u lab B)
    (h' : Tame i₀ m ε v u lab' B')
    (ih : ∀ b l l', l ≠ l' → (∀ p ∈ tile (v i) b, lab i p = l) →
      (∀ p ∈ tile (v i) b, lab' i p = l') →
        shrink i₀ ε i * (v i : ℕ) - loss i₀ B B' i (tile (v i) b) ≤
          num (tile (v i) b) fun p ↦ lab i₀ p ≠ lab' i₀ p)
    (hk : k < k') (hV : ∀ p ∈ tile (v (i + 1)) t, lab (i + 1) p = k)
    (hV' : ∀ p ∈ tile (v (i + 1)) t, lab' (i + 1) p = k') :
    shrink i₀ ε (i + 1) * (v (i + 1) : ℕ) - loss i₀ B B' (i + 1) (tile (v (i + 1)) t) ≤
      num (tile (v (i + 1)) t) fun p ↦ lab i₀ p ≠ lab' i₀ p := by
  have hn := hs.pos i hi
  have hV0 := hs.pos (i + 1) (hi.trans (Nat.le_succ i))
  have hk1 : k + 1 < m (i + 1) := by
    have h1 := h'.lab_lt (i + 1) (t * v (i + 1))
    rw [hV' _ (first_mem_tile hV0 t)] at h1
    omega
  obtain ⟨q, hq⟩ := hs.inner i hi k hk1
  obtain ⟨r, hr⟩ := hs.outer i hi k hk1
  rw [hq] at hr
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun e ↦ by
    rw [hr, e, Nat.mul_zero, Nat.zero_mul] at hV0
    exact lt_irrefl _ hV0
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun e ↦ by
    rw [hr, e, Nat.mul_zero] at hV0
    exact lt_irrefl _ hV0
  have hnq : 0 < v i * q := Nat.mul_pos hn hq0
  rw [shrink_succ hi, loss_succ hi]
  rw [hr] at hV hV' ⊢
  have key := fun a (ha : a ∈ tile r t) ↦
    Tame.far_on_tile (a := a) hi hn hq0 hq hk1 (shrink_nonneg hε1 i) (shrink_le_one hε0 hε1 i)
      (hε0 i hi) h h' ih (fun p hp ↦ hV p (mem_tile_mul hnq hr0 ha hp))
      fun p hp ↦ hk.trans_eq (hV' p (mem_tile_mul hnq hr0 ha hp)).symm
  have hsum := sum_le_sum key
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_tile, sum_loss hnq hr0, sum_add_distrib,
    sum_num hnq hr0, sum_num hnq hr0, sum_num hnq hr0, nsmul_eq_mul] at hsum
  have e : shrink i₀ ε i * (1 - ε i) * ((v i * q * r : ℕ) : ℝ) =
      (r : ℝ) * (shrink i₀ ε i * (1 - ε i) * ((v i * q : ℕ) : ℝ)) := by
    rw [Nat.cast_mul (v i * q) r]
    ring
  rw [e]
  linarith

/-- **Lemma 2.** Two tame sequences with different labels at stage `i` on the same tile of size
`v i` have different labels at stage `i₀` at almost all positions of the tile. -/
theorem Tame.far (hs : Sizes i₀ m v u) (hε0 : ∀ i, i₀ ≤ i → 0 ≤ ε i)
    (hε1 : ∀ i, i₀ ≤ i → ε i ≤ 1) (h : Tame i₀ m ε v u lab B) (h' : Tame i₀ m ε v u lab' B')
    {i : ℕ} (hi : i₀ ≤ i) : ∀ t k k', k ≠ k' → (∀ p ∈ tile (v i) t, lab i p = k) →
      (∀ p ∈ tile (v i) t, lab' i p = k') →
        shrink i₀ ε i * (v i : ℕ) - loss i₀ B B' i (tile (v i) t) ≤
          num (tile (v i) t) fun p ↦ lab i₀ p ≠ lab' i₀ p := by
  induction i, hi using Nat.le_induction with
  | base =>
    intro t k k' hkk hV hV'
    have h1 : ∀ p ∈ tile (v i₀) t, lab i₀ p ≠ lab' i₀ p := fun p hp ↦ by
      rw [hV p hp, hV' p hp]
      exact hkk
    have e : shrink i₀ ε i₀ * (v i₀ : ℕ) - loss i₀ B B' i₀ (tile (v i₀) t) = (v i₀ : ℕ) := by
      rw [shrink, loss, Ico_self, prod_empty, sum_empty, one_mul, sub_zero]
    rw [num_of_forall h1, card_tile]
    exact e.le
  | succ i hi ih =>
    intro t k k' hkk hV hV'
    rcases Nat.lt_or_gt_of_ne hkk with hlt | hlt
    · exact h.far_step hs hε0 hε1 hi h' ih hlt hV hV'
    · have hswap : ∀ s : Finset ℕ, (num s fun p ↦ lab' i₀ p ≠ lab i₀ p) =
          num s fun p ↦ lab i₀ p ≠ lab' i₀ p := fun s ↦ num_congr fun _ _ ↦ ne_comm
      have h1 := h'.far_step hs hε0 hε1 hi h (fun b l l' hll hl hl' ↦ by
        rw [hswap, loss_comm]
        exact ih b l' l hll.symm hl' hl) hlt hV' hV
      rwa [hswap, loss_comm] at h1

end

end NoQuantitativeDye
