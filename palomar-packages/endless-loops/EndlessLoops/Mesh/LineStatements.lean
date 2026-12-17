import EndlessLoops.Mesh.Defs
import ElboimSly.Foundations.Interchange.BoundedPath

/-!
# From one configuration of clocks to the mesh: three lemmas

On a fine mesh every round contains at most one ring in the cube (`OneRingPerRound`). A
round with at most one coin moves the slots as this coin says (`RoundOnTheMesh`), and the time of the
round moves the lines of the stirring in the same way (`PathInARound`). Together they give
`LinesOnTheMesh`.
-/

namespace EndlessLoops

open MeasureTheory Filter OAI.Heisenberg

/-- On a fine mesh every round contains at most one ring on edges of the cube. -/
def OneRingPerRound (d : ℕ) : Prop :=
  ∀ (β : ℝ) [Fact (0 < β)] (ν : Measure (ElboimSly.RingSpace (d+1) β)), ElboimSly.Good ν →
    ∀ n : ℕ, ∀ᶠ k : ℕ in atTop, ∀ j ≤ k, ∀ e f : DirEdge d n,
      ∀ θ ∈ round β k j, ∀ θ' ∈ round β k j,
        θ ∈ ElboimSly.ringSet ν (gridEdge e) → θ' ∈ ElboimSly.ringSet ν (gridEdge f) →
          θ = θ' ∧ gridEdge e = gridEdge f

/-- The first tick of round `j`. -/
noncomputable def firstTick (d n k : ℕ) (j : Fin (k+1)) : Tick d n k :=
  ⟨j.val * edgeCount d n, by
    rw [lastTick_succ]
    exact Nat.mul_lt_mul_of_pos_right j.isLt (NeZero.pos (edgeCount d n))⟩

open scoped Classical in
/-- What a round does whose only coin with `true`, if there is one, is that of tick `t₀`. Pure
combinatorics. -/
def RoundOnTheMesh (d : ℕ) : Prop :=
  ∀ (n k : ℕ) (c : Tick d n k → Bool) (j : Fin (k+1)) (x : Slot d n),
    ((∀ t : Tick d n k, t.val / edgeCount d n = j.val → c t = false) →
      (∀ i ≤ edgeCount d n, ((meshPerm d n k c ^ i) (firstTick d n k j, x)).2 = x) ∧
      (meshPerm d n k c ^ edgeCount d n) (firstTick d n k j, x) =
        (firstTick d n k (finRotate (k+1) j), x)) ∧
    ∀ t₀ : Tick d n k, t₀.val / edgeCount d n = j.val → c t₀ = true →
      (∀ t : Tick d n k, t.val / edgeCount d n = j.val → c t = true → t = t₀) →
      let y := Equiv.swap (startAt d n t₀.val) (endAt d n t₀.val) x
      (∀ i ≤ edgeCount d n, ((meshPerm d n k c ^ i) (firstTick d n k j, x)).2 = x ∨
        ((meshPerm d n k c ^ i) (firstTick d n k j, x)).2 = y) ∧
      (meshPerm d n k c ^ edgeCount d n) (firstTick d n k j, x) =
        (firstTick d n k (finRotate (k+1) j), y)

/-- What a line of the stirring does during a time with at most one ring near it, and that it meets
only finitely many sites in a finite time. -/
def PathInARound (d : ℕ) : Prop :=
  ∀ (β : ℝ) [Fact (0 < β)] (ν : Measure (ElboimSly.RingSpace d β)) (a b : ℝ)
    (f : ℝ → Fin d → ℤ), a < b → ElboimSly.Interchange.IsPathOn ν a b f →
    ((∀ t ∈ Set.Ioc a b, ∀ e : ElboimSly.Edge d, e.Mem (f a) → ¬ ElboimSly.Rings ν e t) →
      ∀ t ∈ Set.Icc a b, f t = f a) ∧
    (∀ (s : ℝ) (e : ElboimSly.Edge d) (y : Fin d → ℤ), s ∈ Set.Ioc a b → e.1 = s(f a, y) →
      ElboimSly.Rings ν e s →
      (∀ t ∈ Set.Ioc a b, ∀ e' : ElboimSly.Edge d, e'.Mem (f a) ∨ e'.Mem y →
        ElboimSly.Rings ν e' t → t = s ∧ e' = e) →
      (∀ t ∈ Set.Ico a s, f t = f a) ∧ ∀ t ∈ Set.Icc s b, f t = y) ∧
    (f '' Set.Icc a b).Finite

end EndlessLoops
