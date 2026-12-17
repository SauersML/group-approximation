import Mathlib

/-!
# Which networks can hold a bit for ever: the statements

A network is a finite graph `G` with vertex set `V`.  Each vertex, or cell, carries a state.  In one
step all cells are renewed at the same time, and the new state of a cell depends only on the states of
the cells within distance `r` of it.  After each step an adversary rewrites a set of at most `ε |V|`
cells.  Can the network keep one bit?

The answer depends on whether the graph can be cut into small pieces by removing few vertices.

* `LostAtOnce`: if it can, then each rule of radius `r` forgets everything within `5 / ε` steps.
* `HeldForEver`: if it cannot, then some rule holds one bit for ever.  Its radius is larger; it depends
  on the bound for the degrees and on how badly the graph can be cut.
* `Dichotomy`: for a family of graphs of bounded degree, either all graphs of the family hold a bit for
  ever with one radius and one `ε`, or for each `ε ≤ 1` and each radius some graph of the family forgets
  everything within `5 / ε` steps.

This file only states these propositions; it proves none of them.

What the words mean here.

* *Cut into small pieces*, `Cuttable G η δ`: at most `δ |V|` vertices can be removed such that each
  connected component of the rest has at most `η |V|` vertices.
* *Forgets everything*, `Erased G r ε T`: the adversary fixes in advance, knowing only the graph and
  the radius, which cells to rewrite at each time.  Then for every rule of radius `r`, any two
  histories in which these cells receive the same values are equal from time `T` on.  The rule may
  depend on the time and on the cell, and the states of a cell may come from any set.  Shared
  randomness is covered too: apply the statement to each outcome of it.
* *Holds one bit*, `HoldsBit G r ε`: one rule, the same at all times, with states `true` and `false`.
  To store `b`, all cells start in the state `b`.  The adversary may know everything and may choose
  each step as they like, with at most `ε |V|` wrong cells per step.  At every later time the bit can
  still be read from the states of all cells.

What is not stated here.

* Reading the bit uses all cells at once.  Nothing is said about a single cell that knows the bit.
* The condition `ε ≤ 1` in `LostAtOnce` is needed only for the number `5 / ε`: for `ε ≥ 1` the
  adversary may rewrite all cells, which takes one step, and `5 / ε` can be less than one.
* For one graph the two results do not meet: `LostAtOnce` needs a cut whose size depends on the
  radius, and in `HeldForEver` the radius depends on the cut.  The clean alternative is the one for
  families, where `ε` and the radius do not depend on the graph.
* If `ε |V| < 1`, the adversary can rewrite nothing and `HoldsBit` is trivial.  So `HeldForEver` says
  something only about graphs with at least `128 / η` vertices.
* The condition has a known name: for bounded degree, not being cuttable means that the treewidth is at
  least a fixed share of the number of vertices, up to constants.  That is not proved here.
* Quantum rules, more than one bit, and infinite networks are left out.
-/

namespace GroupApproximation.NetworkMemory

variable {V : Type*}

/-- The vertices that a walk of length at most `r` reaches from `v`. -/
def ball (G : SimpleGraph V) (r : ℕ) (v : V) : Set V :=
  {w | ∃ p : G.Walk v w, p.length ≤ r}

/-- At most `δ |V|` vertices can be removed such that each connected component of the rest has at most
`η |V|` vertices. -/
def Cuttable [Fintype V] (G : SimpleGraph V) (η δ : ℝ) : Prop :=
  ∃ W : Set V, (W.ncard : ℝ) ≤ δ * Fintype.card V ∧
    ∀ C : (G.induce Wᶜ).ConnectedComponent, (C.supp.ncard : ℝ) ≤ η * Fintype.card V

/-- The new state of `v` depends only on the states in the ball of radius `r` around `v`. -/
def HasRadius (G : SimpleGraph V) (r : ℕ) {S : V → Type} (f : (∀ v, S v) → ∀ v, S v) : Prop :=
  ∀ (v : V) (x y : ∀ v, S v), (∀ w ∈ ball G r v, x w = y w) → f x v = f y v

/-- There are sets `R 0, R 1, …` of at most `ε |V|` cells, chosen before the rule, with the following
property.  Let `f 0, f 1, …` be rules of radius `r`, and let `x` and `y` be two histories: outside `R t`
the step from `t` to `t + 1` follows the rule `f t`, and in `R t` both histories receive the same
values.  Then `x` and `y` are equal from time `T` on. -/
def Erased [Fintype V] (G : SimpleGraph V) (r : ℕ) (ε T : ℝ) : Prop :=
  ∃ R : ℕ → Set V, (∀ t, ((R t).ncard : ℝ) ≤ ε * Fintype.card V) ∧
    ∀ (S : V → Type) (f : ℕ → (∀ v, S v) → ∀ v, S v), (∀ t, HasRadius G r (f t)) →
      ∀ x y : ℕ → ∀ v, S v,
        (∀ t, ∀ v ∉ R t, x (t + 1) v = f t (x t) v ∧ y (t + 1) v = f t (y t) v) →
        (∀ t, ∀ v ∈ R t, x (t + 1) v = y (t + 1) v) →
        ∀ t : ℕ, T ≤ t → x t = y t

/-- There are a rule `f` of radius `r` on the states `true` and `false` and a way `read` to read a bit
from all states together, such that the following holds for each bit `b`.  Let `x` be a history that
starts with `b` in every cell and breaks the rule in at most `ε |V|` cells at each step.  Then `read`
gives `b` at every time. -/
def HoldsBit [Fintype V] (G : SimpleGraph V) (r : ℕ) (ε : ℝ) : Prop :=
  ∃ (f : (V → Bool) → V → Bool) (read : (V → Bool) → Bool), HasRadius G r (S := fun _ => Bool) f ∧
    ∀ (b : Bool) (x : ℕ → V → Bool), (x 0 = fun _ => b) →
      (∀ t, ({v | x (t + 1) v ≠ f (x t) v}.ncard : ℝ) ≤ ε * Fintype.card V) →
      ∀ t, read (x t) = b

/-- **Lost at once.**  Let all balls of radius `r` have at most `B` vertices.  If `ε |V| / (2 B)`
vertices can be removed such that the components of the rest have at most `ε |V| / 2` vertices, then an
adversary who knows only the graph erases every rule of radius `r` within `5 / ε` steps. -/
def LostAtOnce : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (r B : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
    (∀ v, (ball G r v).ncard ≤ B) → Cuttable G (ε / 2) (ε / (2 * B)) → Erased G r ε (5 / ε)

/-- **Held for ever.**  Let all degrees be at most `D`, and suppose that `G` cannot be cut into pieces
of at most `η |V|` vertices by removing at most `δ |V|` vertices.  Then for each radius
`K > 2²⁴ D² / (δ² η)` a rule of radius `K` holds one bit for ever, against an adversary who rewrites
`η |V| / 128` cells in each step. -/
def HeldForEver : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (D K : ℕ) (η δ : ℝ), 0 < D → 0 < η → 0 < δ →
    (∀ v, (G.neighborSet v).ncard ≤ D) → ¬ Cuttable G η δ →
    2 ^ 24 * (D : ℝ) ^ 2 / (δ ^ 2 * η) < K → HoldsBit G K (η / 128)

/-- **The alternative for families.**  Let `G i` be finite graphs with degrees at most `D`.

1. There are one radius and one `ε > 0` with which all `G i` hold a bit for ever if and only if for some
   `η, δ > 0` none of the `G i` can be cut.
2. For each `ε` with `0 < ε ≤ 1` and each radius, some `G i` erases all rules within `5 / ε` steps if and
   only if for all `η, δ > 0` some `G i` can be cut.

The two right sides are the negations of each other, so exactly one of the two left sides is true. -/
def Dichotomy : Prop :=
  ∀ (ι : Type) (V : ι → Type) [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i)) (D : ℕ),
    (∀ i v, ((G i).neighborSet v).ncard ≤ D) →
    ((∃ ε : ℝ, 0 < ε ∧ ∃ r : ℕ, ∀ i, HoldsBit (G i) r ε) ↔
      ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ ∀ i, ¬ Cuttable (G i) η δ) ∧
    ((∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ r : ℕ, ∃ i, Erased (G i) r ε (5 / ε)) ↔
      ∀ η δ : ℝ, 0 < η → 0 < δ → ∃ i, Cuttable (G i) η δ)

end GroupApproximation.NetworkMemory
