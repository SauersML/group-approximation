import Mathlib
import ElboimSly.Frozen.Defs.RingIntensity
import ElboimSly.Frozen.Defs.LatticeAdj
import ElboimSly.Frozen.Defs.EdgeInstMeasurableSpace
import EndlessLoops.Heisenberg.LatticePaths
import EndlessLoops.Heisenberg.RoutedDissipation
import EndlessLoops.Heisenberg.PinLaw

/-!
# The time mesh in a cube, and how it is read off from Poisson clocks

The clocks of the stirring on `ℤ^(d+1)` are a random measure on `RingSpace (d+1) β`, the edges of the
grid times the circle of length `β` (Armstrong and Bou-Rabee, `elboim-sly`). The proof in a cube runs
on a mesh of times instead (as in OpenAI's proof for the Heisenberg ferromagnet): the period consists
of `k+1` rounds, each round goes once through all directed edges of the cube, and at every tick a
coin decides whether the two particles at the ends of the edge of this tick change places.

Every ring gets a direction by a fair coin. So the clocks with directions are a random measure on
`Bool × RingSpace (d+1) β`, and the coin of a tick says whether the directed edge of this tick rings
during the round of this tick. Then the coins are independent, and each shows a ring with the same
probability `ringProb β k`.

* `cube`, `inner`: the cube of radius `n+1` and the points of the cube of radius `n`.
* `edgeCount`, `edgeAt`: the directed edges of the cube and a numbering of them.
* `Tick`, `ticks`: the `(k+1) * edgeCount d n` ticks of a period.
* `meshPerm`: the permutation of all pairs of a tick and a site that follows the lines.
* `Inside`: the line of the origin comes back to its start without leaving `inner`.
* `coins`: the coins that belong to a configuration of clocks with directions.
-/

namespace EndlessLoops

open MeasureTheory OAI.Heisenberg
open scoped ENNReal

noncomputable section

/-- The cube of radius `n+1`. -/
abbrev cube (d n : ℕ) : Finset (Fin (d+1) → ℤ) := Geometry.boxFinset (d+1) (n+1)

/-- The points of the cube of radius `n`. All their neighbours lie in `cube d n`. -/
abbrev inner (d n : ℕ) : Finset (Fin (d+1) → ℤ) := Geometry.boxFinset (d+1) n

/-- The sites of the cube, one slot at each point. -/
abbrev Slot (d n : ℕ) := SpatialFrame.Slots (B := Unit) (cube d n)

/-- The directed edges of the cube: pairs of neighbours, in both orders. -/
abbrev DirEdge (d n : ℕ) := SpatialFrame.Edges (B := Unit) Geometry.Step (cube d n)

instance dirEdgeFintype (d n : ℕ) : Fintype (DirEdge d n) := Fintype.ofFinite _

/-- The number of directed edges. -/
def edgeCount (d n : ℕ) : ℕ := Fintype.card (DirEdge d n)

lemma zero_mem_cube (d n : ℕ) : (0 : Fin (d+1) → ℤ) ∈ cube d n := by
  rw [Geometry.mem_boxFinset]
  intro j
  simp only [Pi.zero_apply, abs_zero]
  positivity

lemma single_mem_cube (d n : ℕ) : (Pi.single 0 1 : Fin (d+1) → ℤ) ∈ cube d n := by
  rw [Geometry.mem_boxFinset]
  intro j
  by_cases h : j = 0
  · subst h
    simp only [Pi.single_eq_same, abs_one]
    omega
  · simp only [Pi.single_eq_of_ne h, abs_zero]
    positivity

/-- The slot of the origin. -/
def originSlot (d n : ℕ) : Slot d n := (⟨0, zero_mem_cube d n⟩, ())

instance edgeCount_neZero (d n : ℕ) : NeZero (edgeCount d n) := by
  have hstep : Geometry.Step (0 : Fin (d+1) → ℤ) (Pi.single 0 1) :=
    ⟨0, Or.inl (by simp), fun k hk => by simp [Pi.single_eq_of_ne hk]⟩
  haveI : Nonempty (DirEdge d n) :=
    ⟨⟨(originSlot d n, (⟨Pi.single 0 1, single_mem_cube d n⟩, ())), hstep⟩⟩
  exact ⟨Fintype.card_ne_zero⟩

/-- A numbering of the directed edges. -/
def edgeAt (d n : ℕ) : Fin (edgeCount d n) ≃ DirEdge d n := (Fintype.equivFin (DirEdge d n)).symm

/-- The start and the end of the directed edge with number `j`, read modulo their number. -/
def startAt (d n j : ℕ) : Slot d n := (edgeAt d n (Fin.ofNat (edgeCount d n) j)).val.1

/-- See `startAt`. -/
def endAt (d n j : ℕ) : Slot d n := (edgeAt d n (Fin.ofNat (edgeCount d n) j)).val.2

/-- The number of ticks of a period, minus one. -/
def lastTick (d n k : ℕ) : ℕ := (k+1) * edgeCount d n - 1

lemma lastTick_succ (d n k : ℕ) : lastTick d n k + 1 = (k+1) * edgeCount d n :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos k) (NeZero.pos (edgeCount d n)))

/-- The ticks of a period with `k+1` rounds. Tick `t` belongs to the round `t / edgeCount d n` and to
the directed edge with number `t % edgeCount d n`. -/
abbrev Tick (d n k : ℕ) := Fin (lastTick d n k + 1)

/-- The permutation of the pairs of a tick and a site that follows the lines: at tick `t` the ends of
the edge of `t` change places if the coin of `t` shows `true`, and then the next tick comes. After
the last tick comes the first one again, with the same coins. -/
def meshPerm (d n k : ℕ) (c : Tick d n k → Bool) : Equiv.Perm (Tick d n k × Slot d n) :=
  LayeredExchange.coinWiring (finRotate (lastTick d n k + 1))
    (fun t => startAt d n t.val) (fun t => endAt d n t.val) c

/-- The pairs of a tick and a site outside the inner cube: the boundary, at all times. -/
def outer (d n k : ℕ) : Set (Tick d n k × Slot d n) := {z | z.2.1.val ∉ inner d n}

/-- The line of the origin comes back to its start and never leaves the inner cube. -/
def Inside (d n k : ℕ) (c : Tick d n k → Bool) : Prop :=
  ¬ Return.HasHit (meshPerm d n k c) (outer d n k) (0, originSlot d n)

/-- The probability that a clock of rate `1/2` rings during one of `k+1` rounds of a period `β`. -/
def ringProb (β : ℝ) (k : ℕ) : ℝ := 1 - Real.exp (-(β / (2 * (k+1))))

/-- The probability of a sequence of coins. -/
def coinWeight (d n : ℕ) (β : ℝ) (k : ℕ) (c : Tick d n k → Bool) : ℝ :=
  LayeredExchange.layerWeight (fun _ => ringProb β k) c

/-! ## Reading the coins off from the clocks -/

/-- The direction of a pair of neighbours: does the sum of the coordinates grow? -/
def direction {d n : ℕ} (e : DirEdge d n) : Bool :=
  decide (∑ i, e.val.1.1.val i < ∑ i, e.val.2.1.val i)

lemma latticeAdj_of_step {d : ℕ} {x y : Fin d → ℤ} (h : Geometry.Step x y) :
    ElboimSly.LatticeAdj d x y := by
  obtain ⟨j, hj, hk⟩ := h
  unfold ElboimSly.LatticeAdj
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [hk i hi]; simp)
    (fun hj => absurd (Finset.mem_univ j) hj)]
  rcases hj with hj | hj <;> rw [hj] <;> simp

/-- The edge of the grid under a directed edge of the cube. -/
def gridEdge {d n : ℕ} (e : DirEdge d n) : ElboimSly.Edge (d+1) :=
  ⟨s(e.val.1.1.val, e.val.2.1.val), _, _, rfl, latticeAdj_of_step e.property⟩

/-- The times of round `j` out of `k+1` rounds of the circle of length `β`. -/
def round (β : ℝ) (k j : ℕ) : Set (AddCircle β) :=
  (fun t : ℝ => (t : AddCircle β)) '' Set.Ioc (j * β / (k+1)) ((j+1) * β / (k+1))

/-- What has to ring for the coin of tick `t` to show `true`. -/
def tickSet (d n k : ℕ) (β : ℝ) (t : Tick d n k) : Set (Bool × ElboimSly.RingSpace (d+1) β) :=
  let e := edgeAt d n (Fin.ofNat (edgeCount d n) t.val)
  {direction e} ×ˢ ({gridEdge e} ×ˢ round β k (t.val / edgeCount d n))

open scoped Classical in
/-- The coins that belong to a configuration of clocks with directions. -/
def coins (d n k : ℕ) (β : ℝ) (m : Measure (Bool × ElboimSly.RingSpace (d+1) β)) :
    Tick d n k → Bool :=
  fun t => decide (1 ≤ m (tickSet d n k β t))

/-- The intensity of the clocks with directions: rate `1/2` for each direction of each edge. -/
def directedIntensity (d : ℕ) (β : ℝ) [Fact (0 < β)] :
    Measure (Bool × ElboimSly.RingSpace (d+1) β) :=
  Measure.count.prod ((2⁻¹ : ℝ≥0∞) • ElboimSly.ringIntensity (d+1) β)

end

end EndlessLoops
