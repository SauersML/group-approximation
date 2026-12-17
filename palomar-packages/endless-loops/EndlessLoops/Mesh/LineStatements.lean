import EndlessLoops.Mesh.Defs
import ElboimSly.Foundations.Interchange.BoundedPath

/-!
# From one configuration of clocks to the mesh: four lemmas

On a fine mesh every round contains at most one ring in the cube (`OneRingPerRound`), and the coins
of the round show this ring once (`CoinsInARound`). A round with at most one coin moves the slots as
this ring does (`RoundOnTheMesh`), and so does the time of this round with the lines of the stirring
(`PathInARound`). Together they give `LinesOnTheMesh`.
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

/-- In a round with at most one ring in the cube the coins show this ring once: without a ring they
all show `false`, and with a ring exactly one of them shows `true`, at one of the two directions of
the edge that rings. -/
def CoinsInARound (d : ℕ) : Prop :=
  ∀ (β : ℝ) [Fact (0 < β)] (m : Measure (Bool × ElboimSly.RingSpace (d+1) β)),
    ElboimSly.Good (m.map Prod.snd) → ∀ n k : ℕ,
    (∀ t : Tick d n k, ∃ i : ℕ, m (tickSet d n k β t) = i) → ∀ j ≤ k,
    (∀ e f : DirEdge d n, ∀ θ ∈ round β k j, ∀ θ' ∈ round β k j,
      θ ∈ ElboimSly.ringSet (m.map Prod.snd) (gridEdge e) →
      θ' ∈ ElboimSly.ringSet (m.map Prod.snd) (gridEdge f) →
        θ = θ' ∧ gridEdge e = gridEdge f) →
    ((∀ e : DirEdge d n, ∀ θ ∈ round β k j,
        θ ∉ ElboimSly.ringSet (m.map Prod.snd) (gridEdge e)) →
      ∀ t : Tick d n k, t.val / edgeCount d n = j → coins d n k β m t = false) ∧
    ∀ e : DirEdge d n, ∀ θ ∈ round β k j,
      θ ∈ ElboimSly.ringSet (m.map Prod.snd) (gridEdge e) →
        ∃ t₀ : Tick d n k, t₀.val / edgeCount d n = j ∧ coins d n k β m t₀ = true ∧
          gridEdge (edgeAt d n (Fin.ofNat (edgeCount d n) t₀.val)) = gridEdge e ∧
          ∀ t : Tick d n k, t.val / edgeCount d n = j → coins d n k β m t = true → t = t₀

/-- The first tick of round `j`. -/
def firstTick (d n k : ℕ) (j : Fin (k+1)) : Tick d n k :=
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
