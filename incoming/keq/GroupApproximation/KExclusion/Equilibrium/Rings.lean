import GroupApproximation.KExclusion.Equilibrium.Statement
import GroupApproximation.KExclusion.Line.Path

/-!
# Two rows that see the same rings: no ring adds a difference, and in the end none is left to lose

Here the particles move to the left, as in `KExclusion/Statement`: a ring of the bond `i` moves one
particle from `i + 1` to `i`, if there is one and if there is room (`ringRow`).  A pair of rows is
moved by the same rings (`ringPair`), and `gap z j` is the difference of their numbers at `j`.

* `gap_ring_le`: a ring of the bond `i` doesn't raise the sum of the gaps at `i` and `i + 1`.  What
  it takes away is `loss K i z`.
* `Quiet.ordered`: if no ring in any finite list of rings takes anything away, then one of the two
  rows is at most the other at every place.
* `load_ring`: the numbers of particles in `KExclusion/Statement`, which are computed from the
  numbers of crossings, change at a ring as the row does.

*Proof of `Quiet.ordered`.*  Suppose that the first row has more particles at `a`, and the second
one at `b`.  Let the bonds between `a` and `b` ring until none of them can move a particle in either
row.  Then both rows are packed to the left between `a` and `b`, and of two packed rows the one with
fewer particles is at most the other at every place (`stuck_ordered`).  So the sum of the gaps is
now the difference of the two numbers of particles between `a` and `b`.  These numbers have not
changed, and at the beginning the sum of the gaps was larger.  So one of the rings has taken
something away.

That two rows of an attractive process which see the same rings become ordered is a well-known
principle; see T. M. Liggett, *Interacting Particle Systems* (1985), Chapter VIII, for the exclusion
process, and Lemma 3.2 of C. Bahadoran, H. Guiol, K. Ravishankar and E. Saada, arXiv:1701.07994.

There is no probability in this file.
-/

set_option autoImplicit false

open Finset

namespace GroupApproximation.KExclusion.Equilibrium

variable {K : ℕ} {x y : ℤ → ℕ} {i j : ℤ}

/-! ### One row -/

/-- The row after a ring of the bond `i`: one particle moves from `i + 1` to `i`, if there is one
and if there is room. -/
def ringRow (K : ℕ) (i : ℤ) (x : ℤ → ℕ) (j : ℤ) : ℕ :=
  if 0 < x (i + 1) ∧ x i < K then
    if j = i then x i + 1 else if j = i + 1 then x (i + 1) - 1 else x j
  else x j

theorem ringRow_left (K : ℕ) (i : ℤ) (x : ℤ → ℕ) :
    ringRow K i x i = if 0 < x (i + 1) ∧ x i < K then x i + 1 else x i := by
  unfold ringRow
  rw [if_pos (rfl : i = i)]

theorem ringRow_right (K : ℕ) (i : ℤ) (x : ℤ → ℕ) :
    ringRow K i x (i + 1) = if 0 < x (i + 1) ∧ x i < K then x (i + 1) - 1 else x (i + 1) := by
  have h : i + 1 ≠ i := by omega
  unfold ringRow
  rw [if_neg h, if_pos (rfl : i + 1 = i + 1)]

theorem ringRow_of_ne (h : j ≠ i) (h' : j ≠ i + 1) : ringRow K i x j = x j := by
  unfold ringRow
  rw [if_neg h, if_neg h', ite_self]

/-- A ring that can't move a particle changes nothing. -/
theorem ringRow_eq_self (h : ¬ (0 < x (i + 1) ∧ x i < K)) : ringRow K i x = x := by
  funext j
  unfold ringRow
  rw [if_neg h]

/-- There are never more than `K` particles at a place. -/
theorem ringRow_le (h : ∀ j, x j ≤ K) (i j : ℤ) : ringRow K i x j ≤ K := by
  by_cases hj : j = i
  · have h0 := h i
    rw [hj, ringRow_left]
    split_ifs <;> omega
  · by_cases hj' : j = i + 1
    · have h1 := h (i + 1)
      rw [hj', ringRow_right]
      split_ifs <;> omega
    · rw [ringRow_of_ne hj hj']
      exact h j

/-- **A ring keeps the order of two rows.** -/
theorem ringRow_mono (h : x ≤ y) (K : ℕ) (i : ℤ) : ringRow K i x ≤ ringRow K i y := by
  intro j
  have h0 : x i ≤ y i := h i
  have h1 : x (i + 1) ≤ y (i + 1) := h (i + 1)
  change (ringRow K i x j : ℕ) ≤ ringRow K i y j
  by_cases hj : j = i
  · rw [hj, ringRow_left, ringRow_left]
    split_ifs <;> omega
  · by_cases hj' : j = i + 1
    · rw [hj', ringRow_right, ringRow_right]
      split_ifs <;> omega
    · rw [ringRow_of_ne hj hj', ringRow_of_ne hj hj']
      exact h j

/-- No particle is lost. -/
theorem ringRow_add (K : ℕ) (i : ℤ) (x : ℤ → ℕ) :
    ringRow K i x i + ringRow K i x (i + 1) = x i + x (i + 1) := by
  rw [ringRow_left, ringRow_right]
  split_ifs <;> omega

/-- What a ring does at `j` depends on the places `i`, `i + 1` and `j` only. -/
theorem ringRow_congr (h0 : x i = y i) (h1 : x (i + 1) = y (i + 1)) (hj : x j = y j) :
    ringRow K i x j = ringRow K i y j := by
  unfold ringRow
  rw [h0, h1, hj]

/-- All places are alike. -/
theorem ringRow_shift (K : ℕ) (i : ℤ) (x : ℤ → ℕ) :
    ringRow K i (shift x) = shift (ringRow K (i + 1) x) := by
  funext j
  change ringRow K i (shift x) j = ringRow K (i + 1) x (j + 1)
  by_cases hj : j = i
  · rw [hj, ringRow_left, ringRow_left]
    rfl
  · by_cases hj' : j = i + 1
    · rw [hj', ringRow_right, ringRow_right]
      rfl
    · have a : j + 1 ≠ i + 1 := by omega
      have b : j + 1 ≠ i + 1 + 1 := by omega
      rw [ringRow_of_ne hj hj', ringRow_of_ne a b]
      rfl

/-! ### The numbers of particles in the statement -/

/-- **The row that belongs to the numbers of crossings `c` changes at a ring by `ringRow`.** -/
theorem load_ring {η c : ℤ → ℕ} (h : ∀ j, load η c j = x j) (i j : ℤ) :
    load η (Function.update c i (Growth.Neighbours.move (jump K η) c i)) j = ringRow K i x j := by
  have h0 := h i
  have h1 := h (i + 1)
  have hc : CanMove K η c i ↔ (0 < x (i + 1) ∧ x i < K) := by
    unfold CanMove
    rw [h0, h1]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> omega
  rw [move_jump]
  by_cases hm : 0 < x (i + 1) ∧ x i < K
  · have hj := h j
    have e : i + 1 - 1 = i := by omega
    unfold load at h0 h1 hj ⊢
    rw [e] at h1
    rw [if_pos (hc.2 hm)]
    by_cases hj1 : j = i
    · have hne : i - 1 ≠ i := by omega
      rw [hj1, ringRow_left, if_pos hm, Function.update_self, Function.update_of_ne hne]
      omega
    · by_cases hj2 : j = i + 1
      · have hne : i + 1 ≠ i := by omega
        rw [hj2, ringRow_right, if_pos hm, Function.update_of_ne hne, e, Function.update_self]
        omega
      · have hne : j - 1 ≠ i := by omega
        rw [ringRow_of_ne hj1 hj2, Function.update_of_ne hj1, Function.update_of_ne hne]
        exact hj
  · rw [if_neg (mt hc.1 hm), Function.update_eq_self, ringRow_eq_self hm]
    exact h j

/-! ### Two rows -/

/-- Both rows after a ring of the bond `i`. -/
def ringPair (K : ℕ) (i : ℤ) (z : (ℤ → ℕ) × (ℤ → ℕ)) : (ℤ → ℕ) × (ℤ → ℕ) :=
  (ringRow K i z.1, ringRow K i z.2)

/-- The difference of the numbers of particles at the place `j`. -/
def gap (z : (ℤ → ℕ) × (ℤ → ℕ)) (j : ℤ) : ℕ :=
  (z.1 j - z.2 j) + (z.2 j - z.1 j)

variable {z : (ℤ → ℕ) × (ℤ → ℕ)}

theorem gap_ring_of_ne (h : j ≠ i) (h' : j ≠ i + 1) : gap (ringPair K i z) j = gap z j := by
  have h1 : (ringPair K i z).1 j = z.1 j := ringRow_of_ne h h'
  have h2 : (ringPair K i z).2 j = z.2 j := ringRow_of_ne h h'
  unfold gap
  rw [h1, h2]

/-- **A ring of the bond `i` doesn't raise the sum of the gaps at its two ends.** -/
theorem gap_ring_le (K : ℕ) (i : ℤ) (z : (ℤ → ℕ) × (ℤ → ℕ)) :
    gap (ringPair K i z) i + gap (ringPair K i z) (i + 1) ≤ gap z i + gap z (i + 1) := by
  simp only [gap, ringPair, ringRow_left, ringRow_right]
  split_ifs <;> omega

/-- What a ring of the bond `i` takes away from the sum of the gaps. -/
def loss (K : ℕ) (i : ℤ) (z : (ℤ → ℕ) × (ℤ → ℕ)) : ℕ :=
  gap z i + gap z (i + 1) - (gap (ringPair K i z) i + gap (ringPair K i z) (i + 1))

/-- Both rows after the rings in the list `l`, the head of the list first. -/
def ringsPair (K : ℕ) (l : List ℤ) (z : (ℤ → ℕ) × (ℤ → ℕ)) : (ℤ → ℕ) × (ℤ → ℕ) :=
  l.foldl (fun w i ↦ ringPair K i w) z

/-- No ring in any finite list of rings takes anything away from the gaps. -/
def Quiet (K : ℕ) (z : (ℤ → ℕ) × (ℤ → ℕ)) : Prop :=
  ∀ (l : List ℤ) (i : ℤ), loss K i (ringsPair K l z) = 0

theorem Quiet.ring (h : Quiet K z) (i : ℤ) : Quiet K (ringPair K i z) :=
  fun l j ↦ h (i :: l) j

/-! ### Sums over an interval -/

theorem sum_two {I : Finset ℤ} (h0 : i ∈ I) (h1 : i + 1 ∈ I) (g : ℤ → ℕ) :
    ∑ j ∈ I, g j = g i + (g (i + 1) + ∑ j ∈ (I.erase i).erase (i + 1), g j) := by
  have hne : i + 1 ≠ i := by omega
  rw [add_sum_erase _ g (mem_erase.2 ⟨hne, h1⟩), add_sum_erase _ g h0]

/-- If only the places `i` and `i + 1` change, so does the sum. -/
theorem sum_ring {I : Finset ℤ} (h0 : i ∈ I) (h1 : i + 1 ∈ I) {g g' : ℤ → ℕ}
    (h : ∀ j, j ≠ i → j ≠ i + 1 → g' j = g j) :
    ∑ j ∈ I, g' j + (g i + g (i + 1)) = ∑ j ∈ I, g j + (g' i + g' (i + 1)) := by
  have e : ∑ j ∈ (I.erase i).erase (i + 1), g' j = ∑ j ∈ (I.erase i).erase (i + 1), g j :=
    sum_congr rfl fun j hj ↦ h j (ne_of_mem_erase (mem_of_mem_erase hj)) (ne_of_mem_erase hj)
  have a := sum_two h0 h1 g
  have b := sum_two h0 h1 g'
  omega

/-! ### Packed rows -/

/-- If no bond between `m` and `M` can move a particle, then right of a place with room all places
are empty. -/
theorem stuck_zero {m M : ℤ} (hs : ∀ i, m ≤ i → i < M → x (i + 1) = 0 ∨ K ≤ x i) (hj : m ≤ j)
    (hx : x j < K) : ∀ k, j + 1 ≤ k → k ≤ M → x k = 0 := by
  intro k hk
  induction k, hk using Int.leInduction with
  | base =>
    intro h
    rcases hs j hj (by omega) with h' | h'
    · exact h'
    · omega
  | succ k hk ih =>
    intro h
    have h0 := ih (by omega)
    rcases hs k (by omega) (by omega) with h' | h'
    · exact h'
    · omega

/-- **Of two packed rows one is at most the other.** -/
theorem stuck_ordered {m M : ℤ} (hx : ∀ i, m ≤ i → i < M → x (i + 1) = 0 ∨ K ≤ x i)
    (hy : ∀ i, m ≤ i → i < M → y (i + 1) = 0 ∨ K ≤ y i) (hxK : ∀ j, x j ≤ K)
    (hyK : ∀ j, y j ≤ K) :
    (∀ j ∈ Icc m M, x j ≤ y j) ∨ ∀ j ∈ Icc m M, y j ≤ x j := by
  by_contra h
  obtain ⟨h1, h2⟩ := not_or.1 h
  simp only [not_forall, not_le, exists_prop] at h1 h2
  obtain ⟨j, hj, h3⟩ := h1
  obtain ⟨k, hk, h4⟩ := h2
  rw [mem_Icc] at hj hk
  rcases lt_trichotomy j k with hjk | hjk | hjk
  · have h5 := stuck_zero hy hj.1 (h3.trans_le (hxK j)) k (by omega) hk.2
    omega
  · rw [hjk] at h3
    omega
  · have h5 := stuck_zero hx hk.1 (h4.trans_le (hyK k)) j (by omega) hj.2
    omega

/-! ### If nothing is lost, the rows are ordered -/

/-- If no ring ever takes anything away, then the sum of the gaps between `m` and `M` is at most the
difference of the numbers of particles there.  The induction is over the sum of the distances of all
particles from `m`. -/
theorem sum_gap_le {m M : ℤ} : ∀ (n : ℕ) (z : (ℤ → ℕ) × (ℤ → ℕ)), (∀ j, z.1 j ≤ K) →
    (∀ j, z.2 j ≤ K) → Quiet K z → ∑ j ∈ Icc m M, (j - m).toNat * (z.1 j + z.2 j) = n →
      ∑ j ∈ Icc m M, gap z j ≤ (∑ j ∈ Icc m M, z.1 j - ∑ j ∈ Icc m M, z.2 j) +
        (∑ j ∈ Icc m M, z.2 j - ∑ j ∈ Icc m M, z.1 j) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro z h1 h2 hq hn
  by_cases hm : ∃ i, m ≤ i ∧ i < M ∧
      ((0 < z.1 (i + 1) ∧ z.1 i < K) ∨ (0 < z.2 (i + 1) ∧ z.2 i < K))
  · obtain ⟨i, hi, hi', hc⟩ := hm
    have h0 : i ∈ Icc m M := mem_Icc.2 ⟨hi, hi'.le⟩
    have h0' : i + 1 ∈ Icc m M := mem_Icc.2 ⟨by omega, by omega⟩
    have hl : loss K i z = 0 := hq [] i
    have hle := gap_ring_le K i z
    unfold loss at hl
    have a1 := sum_ring h0 h0' (g := z.1) (g' := ringRow K i z.1) fun _ a b ↦ ringRow_of_ne a b
    have a2 := sum_ring h0 h0' (g := z.2) (g' := ringRow K i z.2) fun _ a b ↦ ringRow_of_ne a b
    have a3 := sum_ring h0 h0' (g := gap z) (g' := gap (ringPair K i z))
      fun _ a b ↦ gap_ring_of_ne a b
    have a4 := sum_ring h0 h0' (g := fun j ↦ (j - m).toNat * (z.1 j + z.2 j))
      (g' := fun j ↦ (j - m).toNat * (ringRow K i z.1 j + ringRow K i z.2 j))
      fun _ a b ↦ by rw [ringRow_of_ne a b, ringRow_of_ne a b]
    have b1 := ringRow_add K i z.1
    have b2 := ringRow_add K i z.2
    have hlt : ringRow K i z.1 (i + 1) + ringRow K i z.2 (i + 1) < z.1 (i + 1) + z.2 (i + 1) := by
      rw [ringRow_right, ringRow_right]
      split_ifs <;> omega
    have e : (i + 1 - m).toNat = (i - m).toNat + 1 := by omega
    have hn' : ∑ j ∈ Icc m M, (j - m).toNat * (ringRow K i z.1 j + ringRow K i z.2 j) < n := by
      have c1 : (i - m).toNat * (z.1 i + z.2 i) +
          (i + 1 - m).toNat * (z.1 (i + 1) + z.2 (i + 1)) =
            (i - m).toNat * (z.1 i + z.1 (i + 1) + (z.2 i + z.2 (i + 1))) +
              (z.1 (i + 1) + z.2 (i + 1)) := by
        rw [e]
        ring
      have c2 : (i - m).toNat * (ringRow K i z.1 i + ringRow K i z.2 i) +
          (i + 1 - m).toNat * (ringRow K i z.1 (i + 1) + ringRow K i z.2 (i + 1)) =
            (i - m).toNat * (ringRow K i z.1 i + ringRow K i z.1 (i + 1) +
              (ringRow K i z.2 i + ringRow K i z.2 (i + 1))) +
              (ringRow K i z.1 (i + 1) + ringRow K i z.2 (i + 1)) := by
        rw [e]
        ring
      rw [b1, b2] at c2
      omega
    have hr : ∑ j ∈ Icc m M, gap (ringPair K i z) j ≤
        (∑ j ∈ Icc m M, ringRow K i z.1 j - ∑ j ∈ Icc m M, ringRow K i z.2 j) +
          (∑ j ∈ Icc m M, ringRow K i z.2 j - ∑ j ∈ Icc m M, ringRow K i z.1 j) :=
      ih _ hn' (ringPair K i z) (ringRow_le h1 i) (ringRow_le h2 i) (hq.ring i) rfl
    omega
  · have s1 : ∀ i, m ≤ i → i < M → z.1 (i + 1) = 0 ∨ K ≤ z.1 i := by
      intro i a b
      by_contra h
      exact hm ⟨i, a, b, Or.inl ⟨by omega, by omega⟩⟩
    have s2 : ∀ i, m ≤ i → i < M → z.2 (i + 1) = 0 ∨ K ≤ z.2 i := by
      intro i a b
      by_contra h
      exact hm ⟨i, a, b, Or.inr ⟨by omega, by omega⟩⟩
    rcases stuck_ordered s1 s2 h1 h2 with h | h
    · have e : ∑ j ∈ Icc m M, gap z j + ∑ j ∈ Icc m M, z.1 j = ∑ j ∈ Icc m M, z.2 j := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j hj ↦ ?_
        have h3 := h j hj
        unfold gap
        omega
      omega
    · have e : ∑ j ∈ Icc m M, gap z j + ∑ j ∈ Icc m M, z.2 j = ∑ j ∈ Icc m M, z.1 j := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j hj ↦ ?_
        have h3 := h j hj
        unfold gap
        omega
      omega

/-- If each of the two rows has more particles than the other somewhere, then some ring in some
finite list of rings takes something away from the gaps. -/
theorem not_quiet {a b : ℤ} (h1 : ∀ j, z.1 j ≤ K) (h2 : ∀ j, z.2 j ≤ K) (ha : z.2 a < z.1 a)
    (hb : z.1 b < z.2 b) : ¬ Quiet K z := by
  intro hq
  have h := sum_gap_le (m := min a b) (M := max a b) _ z h1 h2 hq rfl
  have ma : a ∈ Icc (min a b) (max a b) := mem_Icc.2 ⟨min_le_left a b, le_max_left a b⟩
  have mb : b ∈ Icc (min a b) (max a b) := mem_Icc.2 ⟨min_le_right a b, le_max_right a b⟩
  have e1 : ∑ j ∈ Icc (min a b) (max a b), z.2 j <
      ∑ j ∈ Icc (min a b) (max a b), gap z j + ∑ j ∈ Icc (min a b) (max a b), z.1 j := by
    rw [← sum_add_distrib]
    refine sum_lt_sum (fun j _ ↦ ?_) ⟨a, ma, ?_⟩ <;> simp only [gap] <;> omega
  have e2 : ∑ j ∈ Icc (min a b) (max a b), z.1 j <
      ∑ j ∈ Icc (min a b) (max a b), gap z j + ∑ j ∈ Icc (min a b) (max a b), z.2 j := by
    rw [← sum_add_distrib]
    refine sum_lt_sum (fun j _ ↦ ?_) ⟨b, mb, ?_⟩ <;> simp only [gap] <;> omega
  omega

/-- **If no ring ever takes anything away from the gaps, one row is at most the other.** -/
theorem Quiet.ordered (hq : Quiet K z) (h1 : ∀ j, z.1 j ≤ K) (h2 : ∀ j, z.2 j ≤ K) :
    z.1 ≤ z.2 ∨ z.2 ≤ z.1 := by
  by_contra h
  rw [not_or, Pi.le_def, Pi.le_def, not_forall, not_forall] at h
  obtain ⟨⟨a, ha⟩, b, hb⟩ := h
  exact not_quiet h1 h2 (not_le.1 ha) (not_le.1 hb) hq

end GroupApproximation.KExclusion.Equilibrium
