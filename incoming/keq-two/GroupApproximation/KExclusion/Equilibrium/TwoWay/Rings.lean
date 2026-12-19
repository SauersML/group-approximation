import GroupApproximation.KExclusion.Both.Leap
import GroupApproximation.KExclusion.Equilibrium.Rings

/-!
# Two rows that see the same rings, for jumps in both directions

Each bond `i` has two clocks.  A ring of `(i, true)` lets one particle try to go from `i` to
`i + 1`, a ring of `(i, false)` lets one try to go from `i + 1` to `i` (`hop`).

* A ring keeps the order of two rows (`hop_mono`), and it doesn't raise the sum of the gaps between
  them (`gap_hop_le`).
* `Calm.ordered`: take one of the two directions.  If no finite list of rings in this direction ever
  takes anything away from the gaps, one of the two rows is at most the other.

A ring to the left is `ringRow` from `KExclusion/Equilibrium/Rings`, and a ring to the right is its
mirror image.  So the second point follows from `Quiet.ordered` there, for the rows themselves or
for the rows read from right to left.

*Credit.*  Two rows with the same clocks are the basic coupling of T. M. Liggett, *Interacting
Particle Systems* (1985), Chapter VIII; see also Lemma 3.2 of C. Bahadoran, H. Guiol,
K. Ravishankar and E. Saada, arXiv:1701.07994.

There is no probability in this file.
-/

set_option autoImplicit false

namespace GroupApproximation.KExclusion.Equilibrium.TwoWay

variable {K : ℕ} {x y : ℤ → ℕ} {z : (ℤ → ℕ) × (ℤ → ℕ)} {j : ℤ}

/-! ### One row -/

/-- The row after a ring of the clock `c`: one particle tries to cross the bond `c.1`, to the right
if `c.2` is true and to the left if not. -/
def hop (K : ℕ) (c : ℤ × Bool) (x : ℤ → ℕ) : ℤ → ℕ :=
  if c.2 then Both.leap K c.1 (c.1 + 1) x else Both.leap K (c.1 + 1) c.1 x

theorem hop_true (K : ℕ) (i : ℤ) (x : ℤ → ℕ) : hop K (i, true) x = Both.leap K i (i + 1) x :=
  if_pos rfl

theorem hop_false (K : ℕ) (i : ℤ) (x : ℤ → ℕ) : hop K (i, false) x = ringRow K i x :=
  if_neg Bool.false_ne_true

/-- A ring changes nothing away from its bond. -/
theorem hop_of_ne {c : ℤ × Bool} (h : j ≠ c.1) (h' : j ≠ c.1 + 1) : hop K c x j = x j := by
  obtain ⟨i, _ | _⟩ := c
  · rw [hop_false]
    exact ringRow_of_ne h h'
  · rw [hop_true]
    exact Both.leap_ne h h' K x

/-- There are never more than `K` particles at a place. -/
theorem hop_le (h : ∀ j, x j ≤ K) (c : ℤ × Bool) (j : ℤ) : hop K c x j ≤ K := by
  obtain ⟨i, _ | _⟩ := c
  · rw [hop_false]
    exact ringRow_le h i j
  · rw [hop_true]
    exact Both.leap_le (B := fun _ ↦ K) (fun _ ↦ le_rfl) h i (i + 1) j

/-- **A ring keeps the order of two rows.** -/
theorem hop_mono (h : x ≤ y) (K : ℕ) (c : ℤ × Bool) : hop K c x ≤ hop K c y := by
  obtain ⟨i, _ | _⟩ := c
  · rw [hop_false, hop_false]
    exact ringRow_mono h K i
  · rw [hop_true, hop_true]
    exact fun j ↦ Both.leap_mono h i (i + 1) j

/-- What a ring does at `j` depends on the two ends of its bond and on `j` only. -/
theorem hop_congr {c : ℤ × Bool} (h0 : x c.1 = y c.1) (h1 : x (c.1 + 1) = y (c.1 + 1))
    (hj : x j = y j) : hop K c x j = hop K c y j := by
  obtain ⟨i, _ | _⟩ := c
  · rw [hop_false, hop_false]
    exact ringRow_congr h0 h1 hj
  · rw [hop_true, hop_true]
    exact Both.leap_congr h0 h1 hj

/-- All places are alike. -/
theorem hop_shift (K : ℕ) (c : ℤ × Bool) (x : ℤ → ℕ) :
    hop K c (shift x) = shift (hop K (c.1 + 1, c.2) x) := by
  obtain ⟨i, _ | _⟩ := c
  · change hop K (i, false) (shift x) = shift (hop K (i + 1, false) x)
    rw [hop_false, hop_false]
    exact ringRow_shift K i x
  · change hop K (i, true) (shift x) = shift (hop K (i + 1, true) x)
    rw [hop_true, hop_true]
    funext j
    exact (Both.leap_shift K i (i + 1) 1 x j).symm

/-! ### Two rows -/

/-- Both rows after a ring of the clock `c`. -/
def hopPair (K : ℕ) (c : ℤ × Bool) (z : (ℤ → ℕ) × (ℤ → ℕ)) : (ℤ → ℕ) × (ℤ → ℕ) :=
  (hop K c z.1, hop K c z.2)

theorem hopPair_false (K : ℕ) (i : ℤ) (z : (ℤ → ℕ) × (ℤ → ℕ)) :
    hopPair K (i, false) z = ringPair K i z :=
  Prod.ext (hop_false K i z.1) (hop_false K i z.2)

theorem gap_hop_of_ne {c : ℤ × Bool} (h : j ≠ c.1) (h' : j ≠ c.1 + 1) :
    gap (hopPair K c z) j = gap z j := by
  have h1 : (hopPair K c z).1 j = z.1 j := hop_of_ne h h'
  have h2 : (hopPair K c z).2 j = z.2 j := hop_of_ne h h'
  unfold gap
  rw [h1, h2]

/-- **A ring doesn't raise the sum of the gaps at the two ends of its bond.** -/
theorem gap_hop_le (K : ℕ) (c : ℤ × Bool) (z : (ℤ → ℕ) × (ℤ → ℕ)) :
    gap (hopPair K c z) c.1 + gap (hopPair K c z) (c.1 + 1) ≤ gap z c.1 + gap z (c.1 + 1) := by
  obtain ⟨i, _ | _⟩ := c
  · rw [hopPair_false]
    exact gap_ring_le K i z
  · have hne : i ≠ i + 1 := by omega
    simp only [gap, hopPair, hop_true, Both.leap_to, Both.leap_from hne]
    split_ifs <;> omega

/-- What a ring of the clock `c` takes away from the sum of the gaps. -/
def hopLoss (K : ℕ) (c : ℤ × Bool) (z : (ℤ → ℕ) × (ℤ → ℕ)) : ℕ :=
  gap z c.1 + gap z (c.1 + 1) - (gap (hopPair K c z) c.1 + gap (hopPair K c z) (c.1 + 1))

theorem hopLoss_false (K : ℕ) (i : ℤ) (z : (ℤ → ℕ) × (ℤ → ℕ)) :
    hopLoss K (i, false) z = loss K i z := by
  unfold hopLoss loss
  rw [hopPair_false]

/-- Both rows after rings at the bonds in the list `l`, all in the direction `d`, the head of the
list first. -/
def hopsPair (K : ℕ) (d : Bool) (l : List ℤ) (z : (ℤ → ℕ) × (ℤ → ℕ)) : (ℤ → ℕ) × (ℤ → ℕ) :=
  l.foldl (fun w i ↦ hopPair K (i, d) w) z

theorem hopsPair_false (K : ℕ) (l : List ℤ) (z : (ℤ → ℕ) × (ℤ → ℕ)) :
    hopsPair K false l z = ringsPair K l z := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih =>
    change hopsPair K false l (hopPair K (i, false) z) = ringsPair K l (ringPair K i z)
    rw [hopPair_false]
    exact ih (ringPair K i z)

/-- No ring in any finite list of rings in the direction `d` takes anything away from the gaps. -/
def Calm (K : ℕ) (d : Bool) (z : (ℤ → ℕ) × (ℤ → ℕ)) : Prop :=
  ∀ (l : List ℤ) (i : ℤ), hopLoss K (i, d) (hopsPair K d l z) = 0

/-! ### The mirror image -/

/-- The row read from right to left. -/
def mirror (x : ℤ → ℕ) (j : ℤ) : ℕ :=
  x (-j)

/-- Both rows read from right to left. -/
def mirrorPair (z : (ℤ → ℕ) × (ℤ → ℕ)) : (ℤ → ℕ) × (ℤ → ℕ) :=
  (mirror z.1, mirror z.2)

/-- **In the mirror a jump to the right is a jump to the left.** -/
theorem ringRow_mirror (K : ℕ) (i : ℤ) (x : ℤ → ℕ) :
    ringRow K i (mirror x) = mirror (hop K (-i - 1, true) x) := by
  funext l
  have e1 : -(i + 1) = -i - 1 := by omega
  have e2 : -i - 1 + 1 = -i := by omega
  have h1 : -l = -i ↔ l = i := by omega
  have h2 : -l = -i - 1 ↔ l = i + 1 := by omega
  rw [hop_true]
  simp only [ringRow, mirror, Both.leap, e1, e2, h1, h2]

theorem ringPair_mirror (K : ℕ) (i : ℤ) (z : (ℤ → ℕ) × (ℤ → ℕ)) :
    ringPair K i (mirrorPair z) = mirrorPair (hopPair K (-i - 1, true) z) :=
  Prod.ext (ringRow_mirror K i z.1) (ringRow_mirror K i z.2)

theorem ringsPair_mirror (K : ℕ) (l : List ℤ) (z : (ℤ → ℕ) × (ℤ → ℕ)) :
    ringsPair K l (mirrorPair z) =
      mirrorPair (hopsPair K true (l.map fun i ↦ -i - 1) z) := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih =>
    change ringsPair K l (ringPair K i (mirrorPair z)) =
      mirrorPair (hopsPair K true (l.map fun i ↦ -i - 1) (hopPair K (-i - 1, true) z))
    rw [ringPair_mirror]
    exact ih (hopPair K (-i - 1, true) z)

theorem loss_mirror (K : ℕ) (i : ℤ) (z : (ℤ → ℕ) × (ℤ → ℕ)) :
    loss K i (mirrorPair z) = hopLoss K (-i - 1, true) z := by
  have e1 : -(i + 1) = -i - 1 := by omega
  have e2 : -i - 1 + 1 = -i := by omega
  have h (w : (ℤ → ℕ) × (ℤ → ℕ)) (j : ℤ) : gap (mirrorPair w) j = gap w (-j) := rfl
  unfold loss hopLoss
  rw [ringPair_mirror]
  simp only [h, e1, e2]
  omega

/-! ### Calm rows are ordered -/

/-- **If in one direction no ring ever takes anything away from the gaps, one row is at most the
other.** -/
theorem Calm.ordered {d : Bool} (hz : Calm K d z) (h1 : ∀ j, z.1 j ≤ K) (h2 : ∀ j, z.2 j ≤ K) :
    z.1 ≤ z.2 ∨ z.2 ≤ z.1 := by
  cases d with
  | false =>
    have hq : Quiet K z := fun l i ↦ by
      rw [← hopLoss_false, ← hopsPair_false]
      exact hz l i
    exact hq.ordered h1 h2
  | true =>
    have hq : Quiet K (mirrorPair z) := fun l i ↦ by
      rw [ringsPair_mirror, loss_mirror]
      exact hz (l.map fun i ↦ -i - 1) (-i - 1)
    have back {u v : ℤ → ℕ} (h : mirror u ≤ mirror v) : u ≤ v := fun j ↦ by
      have hj : u (- -j) ≤ v (- -j) := h (-j)
      rwa [neg_neg] at hj
    exact (hq.ordered (fun j ↦ h1 (-j)) fun j ↦ h2 (-j)).imp back back

end GroupApproximation.KExclusion.Equilibrium.TwoWay
