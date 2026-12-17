import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Enumerative.Catalan.Tree
import Mathlib.Data.Matrix.Mul
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! For a trial only: lemmas on trees, copied from the files of this folder. -/

set_option autoImplicit false

namespace GroupApproximation.FlipWalk

open Finset Filter Topology
open scoped BinaryTree

variable {R : Type*} [CommRing R]

theorem numNodes_node (l r : BinaryTree Unit) :
    (l △ r).numNodes = l.numNodes + r.numNodes + 1 := rfl

theorem node_inj {a b c d : BinaryTree Unit} (h : a △ b = c △ d) : a = c ∧ b = d :=
  (BinaryTree.node.inj h).2

/-- Rotation at the root to the right: `(a △ b) △ r` becomes `a △ (b △ r)`. -/
def rotL : BinaryTree Unit → BinaryTree Unit → Finset (BinaryTree Unit)
  | .nil, _ => ∅
  | .node _ a b, r => {a △ (b △ r)}

/-- Rotation at the root to the left: `l △ (b △ c)` becomes `(l △ b) △ c`. -/
def rotR : BinaryTree Unit → BinaryTree Unit → Finset (BinaryTree Unit)
  | _, .nil => ∅
  | l, .node _ b c => {(l △ b) △ c}

/-- All rotations of a tree. -/
def nb : BinaryTree Unit → Finset (BinaryTree Unit)
  | .nil => ∅
  | .node _ l r =>
    (nb l).image (fun x => x △ r) ∪ (nb r).image (fun x => l △ x) ∪ rotL l r ∪ rotR l r

theorem mem_rotL {l r x : BinaryTree Unit} :
    x ∈ rotL l r ↔ ∃ a b : BinaryTree Unit, l = a △ b ∧ x = a △ (b △ r) := by
  cases l with
  | nil => simp [rotL]
  | node u a b =>
    rw [rotL, mem_singleton]
    constructor
    · intro h
      exact ⟨a, b, rfl, h⟩
    · rintro ⟨a', b', h, rfl⟩
      obtain ⟨h1, h2⟩ := node_inj h
      rw [h1, h2]

theorem mem_rotR {l r x : BinaryTree Unit} :
    x ∈ rotR l r ↔ ∃ b c : BinaryTree Unit, r = b △ c ∧ x = (l △ b) △ c := by
  cases r with
  | nil => simp [rotR]
  | node u b c =>
    rw [rotR, mem_singleton]
    constructor
    · intro h
      exact ⟨b, c, rfl, h⟩
    · rintro ⟨b', c', h, rfl⟩
      obtain ⟨h1, h2⟩ := node_inj h
      rw [h1, h2]

theorem mem_nb_node {l r x : BinaryTree Unit} :
    x ∈ nb (l △ r) ↔ (∃ y ∈ nb l, y △ r = x) ∨ (∃ y ∈ nb r, l △ y = x) ∨
      x ∈ rotL l r ∨ x ∈ rotR l r := by
  rw [nb, mem_union, mem_union, mem_union, mem_image, mem_image, or_assoc, or_assoc]

theorem numNodes_of_mem_nb (t : BinaryTree Unit) : ∀ x ∈ nb t, x.numNodes = t.numNodes := by
  induction t using BinaryTree.unitRecOn with
  | base => intro x hx; simp [nb] at hx
  | ind l r ihl ihr =>
    intro x hx
    rcases mem_nb_node.1 hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | hx | hx
    · rw [numNodes_node, numNodes_node, ihl y hy]
    · rw [numNodes_node, numNodes_node, ihr y hy]
    · obtain ⟨a, b, rfl, rfl⟩ := mem_rotL.1 hx
      simp only [numNodes_node]
      omega
    · obtain ⟨b, c, rfl, rfl⟩ := mem_rotR.1 hx
      simp only [numNodes_node]
      omega

theorem not_mem_nb_self (t : BinaryTree Unit) : t ∉ nb t := by
  induction t using BinaryTree.unitRecOn with
  | base => simp [nb]
  | ind l r ihl ihr =>
    intro h
    rcases mem_nb_node.1 h with ⟨y, hy, e⟩ | ⟨y, hy, e⟩ | h | h
    · rw [(node_inj e).1] at hy
      exact ihl hy
    · rw [(node_inj e).2] at hy
      exact ihr hy
    · obtain ⟨a, b, rfl, e⟩ := mem_rotL.1 h
      have := congrArg BinaryTree.numNodes (node_inj e).1
      rw [numNodes_node] at this
      omega
    · obtain ⟨b, c, rfl, e⟩ := mem_rotR.1 h
      have := congrArg BinaryTree.numNodes (node_inj e).1
      rw [numNodes_node] at this
      omega

/-- A sum over all rotations of a tree, sorted by the place of the rotation. -/
theorem sum_nb_node {M : Type*} [AddCommMonoid M] (l r : BinaryTree Unit)
    (F : BinaryTree Unit → M) :
    ∑ x ∈ nb (l △ r), F x = ∑ x ∈ nb l, F (x △ r) + ∑ x ∈ nb r, F (l △ x) +
      ∑ x ∈ rotL l r, F x + ∑ x ∈ rotR l r, F x := by
  have i1 : Function.Injective fun x : BinaryTree Unit => x △ r := fun _ _ h => (node_inj h).1
  have i2 : Function.Injective fun x : BinaryTree Unit => l △ x := fun _ _ h => (node_inj h).2
  have d1 : Disjoint ((nb l).image fun x => x △ r) ((nb r).image fun x => l △ x) := by
    rw [disjoint_left]
    intro x h1 h2
    obtain ⟨y, hy, rfl⟩ := mem_image.1 h1
    obtain ⟨z, hz, h⟩ := mem_image.1 h2
    obtain ⟨h3, h4⟩ := node_inj h
    rw [h4] at hz
    exact not_mem_nb_self r hz
  have d2 : Disjoint ((nb l).image (fun x => x △ r) ∪ (nb r).image (fun x => l △ x))
      (rotL l r) := by
    rw [disjoint_left]
    intro x h1 h2
    obtain ⟨a, b, rfl, rfl⟩ := mem_rotL.1 h2
    rcases mem_union.1 h1 with h1 | h1
    · obtain ⟨y, hy, h⟩ := mem_image.1 h1
      obtain ⟨h3, h4⟩ := node_inj h
      have := numNodes_of_mem_nb _ _ hy
      rw [h3, numNodes_node] at this
      omega
    · obtain ⟨y, hy, h⟩ := mem_image.1 h1
      obtain ⟨h3, h4⟩ := node_inj h
      have := congrArg BinaryTree.numNodes h3
      rw [numNodes_node] at this
      omega
  have d3 : Disjoint ((nb l).image (fun x => x △ r) ∪ (nb r).image (fun x => l △ x) ∪ rotL l r)
      (rotR l r) := by
    rw [disjoint_left]
    intro x h1 h2
    obtain ⟨b, c, rfl, rfl⟩ := mem_rotR.1 h2
    rcases mem_union.1 h1 with h1 | h1
    · rcases mem_union.1 h1 with h1 | h1
      · obtain ⟨y, hy, h⟩ := mem_image.1 h1
        obtain ⟨h3, h4⟩ := node_inj h
        have := numNodes_of_mem_nb _ _ hy
        rw [h3, numNodes_node] at this
        omega
      · obtain ⟨y, hy, h⟩ := mem_image.1 h1
        obtain ⟨h3, h4⟩ := node_inj h
        have := congrArg BinaryTree.numNodes h3
        rw [numNodes_node] at this
        omega
    · obtain ⟨a, b', rfl, h⟩ := mem_rotL.1 h1
      obtain ⟨h3, h4⟩ := node_inj h
      have := congrArg BinaryTree.numNodes h3
      rw [numNodes_node, numNodes_node] at this
      omega
  rw [nb, sum_union d3, sum_union d2, sum_union d1, sum_image i1.injOn,
    sum_image i2.injOn]

/-- The trees with `m` inner nodes. -/
abbrev trees (m : ℕ) : Finset (BinaryTree Unit) := BinaryTree.treesOfNumNodesEq m

/-- Sum of `ψ` over the side branches of the path from the root to the leaf number `h`. -/
def path (ψ : BinaryTree Unit → R) : BinaryTree Unit → ℕ → R
  | .nil, _ => 0
  | .node _ l r, h =>
    if h ≤ l.numNodes then ψ r + path ψ l h else ψ l + path ψ r (h - (l.numNodes + 1))

theorem path_nil (ψ : BinaryTree Unit → R) (h : ℕ) : path ψ .nil h = 0 := rfl

theorem path_left (ψ : BinaryTree Unit → R) (l r : BinaryTree Unit) {h : ℕ}
    (hh : h ≤ l.numNodes) : path ψ (l △ r) h = ψ r + path ψ l h := by
  rw [path, if_pos hh]

theorem path_right (ψ : BinaryTree Unit → R) (l r : BinaryTree Unit) (h : ℕ) :
    path ψ (l △ r) (l.numNodes + 1 + h) = ψ l + path ψ r h := by
  rw [path, if_neg (by omega), Nat.add_sub_cancel_left]

/-- A leaf of `l △ r` is a leaf of `l` or a leaf of `r`. -/
theorem leaf_cases {l r : BinaryTree Unit} {h : ℕ} (hh : h ≤ (l △ r).numNodes) :
    h ≤ l.numNodes ∨ ∃ k, k ≤ r.numNodes ∧ h = l.numNodes + 1 + k := by
  rw [numNodes_node] at hh
  by_cases h1 : h ≤ l.numNodes
  · exact Or.inl h1
  · exact Or.inr ⟨h - (l.numNodes + 1), by omega, by omega⟩

/-- What `ψ` loses when the two branches of the root are joined, squared. -/
def join (ψ : BinaryTree Unit → ℝ) : BinaryTree Unit → ℝ
  | .nil => 0
  | .node _ b c => (ψ b + ψ c - ψ (b △ c)) ^ 2

/-- The squared changes of `ψ` under all rotations. -/
def inside (ψ : BinaryTree Unit → ℝ) (t : BinaryTree Unit) : ℝ :=
  ∑ x ∈ nb t, (ψ t - ψ x) ^ 2

/-- The weighted sum of `F` over the trees with `i` inner nodes. -/
noncomputable def level (F : BinaryTree Unit → ℝ) (i : ℕ) : ℝ :=
  (∑ t ∈ trees i, F t) / 4 ^ (i + 1)

/-- `t'` arises from `t` when the two branches at one node are exchanged. -/
inductive Swap : BinaryTree Unit → BinaryTree Unit → Prop
  | root (l r : BinaryTree Unit) : Swap (l △ r) (r △ l)
  | left {l l' : BinaryTree Unit} (r : BinaryTree Unit) (h : Swap l l') : Swap (l △ r) (l' △ r)
  | right (l : BinaryTree Unit) {r r' : BinaryTree Unit} (h : Swap r r') : Swap (l △ r) (l △ r')

/-- `ψ` has mean 1, mean square at most `R`, and squared changes of at most `D` in the sum. (All
three are written for the weights with the sum `1 / 2`.) The condition `swap` is only needed for
cladograms, where the two branches at a node have no order. -/
structure IsProfile (R D : ℝ) (ψ : BinaryTree Unit → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ ψ t
  swap : ∀ t t', Swap t t' → ψ t = ψ t'
  mean : Tendsto (fun M => ∑ i ∈ range M, level ψ i) atTop (𝓝 (1 / 2))
  square : ∀ M, ∑ i ∈ range M, level (fun t => ψ t ^ 2) i ≤ R / 2
  change : ∀ M, ∑ i ∈ range M, level (fun t => inside ψ t + 2 * join ψ t) i ≤ D

/-- For every `R ≥ 2` there is a profile whose changes are at most of the order `R ^ (-β)`. -/
def ProfilesExist : Prop :=
  ∃ β C : ℝ, 0 < β ∧ ∀ R : ℝ, 2 ≤ R → ∃ ψ : BinaryTree Unit → ℝ, IsProfile R (C * R ^ (-β)) ψ

end GroupApproximation.FlipWalk
