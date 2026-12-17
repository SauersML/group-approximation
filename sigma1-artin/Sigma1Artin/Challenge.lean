/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.GroupTheory.PresentedGroup

/-!
# The `Σ¹`-conjecture for Artin groups is false

K. Almeida and D. H. Kochloukova suggested the conjecture, after results of J. Meier: Forum Math. 27
(2015), 2901-2925. It is printed as Conjecture 1.1 of M. Escartín-Ferrer, *On the Σ¹ and
Σ²-invariants of Artin groups*, arXiv:2501.08692v3 (J. Pure Appl. Algebra 230 (2026), 108209).
Verbatim, with the formulas typed in Unicode:

> Given a character `χ : A_Γ → ℝ`, define the living subgraph `Liv^χ ⊂ Γ` by deleting: All vertices
> `v ∈ V(Γ)` with `χ(v) = 0` (called dead vertices); The interior of every edge
> `e = {u, v} ∈ E(Γ)` with `χ(u) + χ(v) = 0` and even label `l(e) ≥ 4` (called dead edges). We say
> that `Liv^χ` is dominating if every dead vertex `v ∈ V(Γ)` is adjacent to some living vertex
> `w ∈ V(Γ)`, i.e. a vertex `w` such that `χ(w) ≠ 0`.
>
> Conjecture 1.1. Let `A_Γ` be an Artin group, then:
> `Σ¹(A_Γ) = {[χ] ∈ S(A_Γ) | Liv^χ is connected and dominant}`.

The theorem `not_sigma1Conjecture` below says that this is not true for all Artin groups.

The theorem `sigma1_ne_conjecturedSigma1` names counterexamples: the complete graph on four vertices
`v, s, u, w` with the labels `2` for `{v, s}` and `{u, w}`, `2 * q` for `{s, u}`, and `4` for the
other three edges, for every odd `q ≥ 3`. For `q = 3` this is the group of example 1 in Section 7 of
D. H. Kochloukova, *On the Bieri-Neumann-Strebel-Renz Σ¹-invariant of even Artin groups*,
arXiv:2009.14269v1 (Pacific J. Math. 312 (2021), 149-169).

## Vocabulary

Mathlib has free groups, presented groups, simple graphs, subgraphs, connectedness and the Cayley
graph `SimpleGraph.mulCayley`. Defined here:

* `CharacterSphere G` and `characterClass χ`: the sphere `S(G)` of all nonzero characters up to
  positive multiples, and the class `[χ]`. A character is a homomorphism from `G` to the additive
  group of the real numbers, written `G →* Multiplicative ℝ`; `value χ g` is its value as a number.
* `InSigma1 χ` and `Sigma1 G`: the invariant of R. Bieri, W. D. Neumann and R. Strebel, Invent.
  Math. 90 (1987), 451-477, in the form of Section 2.1 of arXiv:2009.14269v1: "By definition
  `[χ] ∈ Σ¹(G)` if and only if for a Cayley graph `Γ` of `G`, that corresponds to a finite
  generating set of `G`, the subgraph `Γ_χ` spanned by all vertices in `G_χ` is connected", where
  `G_χ` is the set of all `g` with `χ(g) ≥ 0`.
* `LabelledGraph` and `LabelledGraph.ArtinGroup`: a graph with labels `≥ 2` on its edges, and its
  Artin group.
* `LabelledGraph.living`, `LabelledGraph.LivingDominates`: the living subgraph, and the condition
  that it is dominating, as in the quotation.
* `LabelledGraph.conjecturedSigma1` and `Sigma1Conjecture`: the right side of the conjecture, and
  the conjecture.
* `Vertex`, `exampleLabel`, `exampleGraph`: the counterexamples.

## Scope, mismatches and limitations

* `InSigma1` asks for one finite generating set with a connected subgraph. Every other finite
  generating set then has the same property: this is the theorem `inSigma1_iff` of the proof.
* The Cayley graph has the edges `{g, g * x}`, so the group acts from the left. With multiplication
  from the other side `Σ¹(G)` becomes `-Σ¹(G)`. The characters `χ` and `-χ` have the same living
  subgraph, so the conjecture is the same statement in both conventions.
* The graphs have a finite set of vertices in `Type`. Every finite graph is isomorphic to such a
  graph.
* `LabelledGraph.label` is defined on all pairs of vertices. The values on pairs that are no edges
  are never used.
* Mathlib's `Connected` asks for at least one vertex. A nonzero character of an Artin group is
  nonzero on some vertex, so this makes no difference.
* The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* No human expert has reviewed this work; see `README.md` and `formalization.yaml` for how it was
  made.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `Sigma1Artin/Challenge.lean` and `Sigma1Artin/Defs.lean`)

set_option autoImplicit false

namespace Sigma1Artin

/-! ### Characters and the character sphere -/

section Sigma

variable {G : Type*} [Group G]

/-- The value of a character as a real number. -/
def value (χ : G →* Multiplicative ℝ) (g : G) : ℝ :=
  Multiplicative.toAdd (χ g)

/-- Two nonzero characters are equivalent if one is a positive multiple of the other. -/
instance characterSetoid (G : Type*) [Group G] :
    Setoid {χ : G →* Multiplicative ℝ // χ ≠ 1} where
  r χ ψ := ∃ t : ℝ, 0 < t ∧ ∀ g, value χ.1 g = t * value ψ.1 g
  iseqv :=
    { refl := fun _ => ⟨1, one_pos, fun _ => (one_mul _).symm⟩
      symm := fun ⟨t, ht, h⟩ =>
        ⟨t⁻¹, inv_pos.mpr ht, fun g => by rw [h g, inv_mul_cancel_left₀ ht.ne']⟩
      trans := fun ⟨s, hs, h⟩ ⟨t, ht, h'⟩ =>
        ⟨s * t, mul_pos hs ht, fun g => by rw [h g, h' g, mul_assoc]⟩ }

/-- The character sphere `S(G)`: the nonzero characters of `G` up to positive multiples. -/
def CharacterSphere (G : Type*) [Group G] : Type _ :=
  Quotient (characterSetoid G)

/-- The class `[χ]` of a nonzero character. -/
def characterClass (χ : G →* Multiplicative ℝ) (h : χ ≠ 1) : CharacterSphere G :=
  Quotient.mk (characterSetoid G) ⟨χ, h⟩

/-! ### The invariant `Σ¹` -/

/-- The subgraph of the Cayley graph of `G` for `X` that is spanned by the vertices `g` with
`0 ≤ χ g`. -/
def upperCayleyGraph (X : Set G) (χ : G →* Multiplicative ℝ) :
    SimpleGraph {g : G | 0 ≤ value χ g} :=
  (SimpleGraph.mulCayley X).induce {g : G | 0 ≤ value χ g}

/-- The condition for `[χ] ∈ Σ¹(G)`: for a finite generating set `X` of `G`, the part of the Cayley
graph where `0 ≤ χ` is connected. -/
def InSigma1 (χ : G →* Multiplicative ℝ) : Prop :=
  ∃ X : Set G, X.Finite ∧ Subgroup.closure X = ⊤ ∧ (upperCayleyGraph X χ).Connected

/-- The invariant `Σ¹(G)`, a subset of the character sphere. -/
def Sigma1 (G : Type*) [Group G] : Set (CharacterSphere G) :=
  {c | ∃ (χ : G →* Multiplicative ℝ) (h : χ ≠ 1), c = characterClass χ h ∧ InSigma1 χ}

end Sigma

/-! ### Artin groups -/

/-- The alternating product `x * y * x * ⋯` with `n` factors. -/
def alternating {M : Type*} [Monoid M] : ℕ → M → M → M
  | 0, _, _ => 1
  | n + 1, x, y => x * alternating n y x

/-- A graph without loops and double edges, with a label `≥ 2` on every edge. (`label` also has
values on pairs that are no edges; they are never used.) -/
structure LabelledGraph (V : Type*) where
  /-- The graph. -/
  graph : SimpleGraph V
  /-- The labels of the edges. -/
  label : Sym2 V → ℕ
  /-- The labels of the edges are at least `2`. -/
  two_le_label : ∀ e ∈ graph.edgeSet, 2 ≤ label e

namespace LabelledGraph

variable {V : Type*} (Γ : LabelledGraph V)

/-- The relations of the Artin group: for every edge `{u, v}` with label `n`, the relation
`u * v * u * ⋯ = v * u * v * ⋯` with `n` factors on both sides. -/
def relators : Set (FreeGroup V) :=
  {r | ∃ u v : V, Γ.graph.Adj u v ∧
    r = alternating (Γ.label s(u, v)) (FreeGroup.of u) (FreeGroup.of v) *
      (alternating (Γ.label s(u, v)) (FreeGroup.of v) (FreeGroup.of u))⁻¹}

/-- The Artin group `A_Γ`: the generators are the vertices, and every edge gives one relation. -/
abbrev ArtinGroup : Type _ :=
  PresentedGroup Γ.relators

/-- The value of a character of `A_Γ` on a vertex. -/
def vertexValue (χ : Γ.ArtinGroup →* Multiplicative ℝ) (v : V) : ℝ :=
  value χ (PresentedGroup.of v)

/-- The edge `{u, v}` is dead: `χ(u) + χ(v) = 0`, and the label is even and at least `4`. -/
def IsDeadEdge (χ : Γ.ArtinGroup →* Multiplicative ℝ) (u v : V) : Prop :=
  Γ.vertexValue χ u + Γ.vertexValue χ v = 0 ∧ Even (Γ.label s(u, v)) ∧ 4 ≤ Γ.label s(u, v)

/-- The living subgraph `Liv^χ`: all vertices `v` with `χ(v) ≠ 0`, and all edges between them that
are not dead. -/
def living (χ : Γ.ArtinGroup →* Multiplicative ℝ) : Γ.graph.Subgraph where
  verts := {v | Γ.vertexValue χ v ≠ 0}
  Adj u v := Γ.graph.Adj u v ∧ Γ.vertexValue χ u ≠ 0 ∧ Γ.vertexValue χ v ≠ 0 ∧
    ¬ Γ.IsDeadEdge χ u v
  adj_sub h := h.1
  edge_vert h := h.2.1
  symm := ⟨fun u v h => ⟨h.1.symm, h.2.2.1, h.2.1, fun hd => h.2.2.2 (by
    unfold IsDeadEdge at hd ⊢
    rwa [add_comm, Sym2.eq_swap])⟩⟩

/-- The living subgraph is dominating: every vertex `v` with `χ(v) = 0` has a neighbour `w` in `Γ`
with `χ(w) ≠ 0`. -/
def LivingDominates (χ : Γ.ArtinGroup →* Multiplicative ℝ) : Prop :=
  ∀ v, Γ.vertexValue χ v = 0 → ∃ w, Γ.graph.Adj v w ∧ Γ.vertexValue χ w ≠ 0

/-- The right side of the conjecture: all classes `[χ]` for which the living subgraph of `χ` is
connected and dominating. -/
def conjecturedSigma1 : Set (CharacterSphere Γ.ArtinGroup) :=
  {c | ∃ (χ : Γ.ArtinGroup →* Multiplicative ℝ) (h : χ ≠ 1),
    c = characterClass χ h ∧ (Γ.living χ).Connected ∧ Γ.LivingDominates χ}

end LabelledGraph

/-! ### The conjecture -/

/-- **The `Σ¹`-conjecture for Artin groups** (Conjecture 1.1 of arXiv:2501.08692v3): for every
finite graph `Γ` with labels, `Σ¹(A_Γ)` is the set of all classes `[χ]` for which the living
subgraph of `χ` is connected and dominating. -/
def Sigma1Conjecture : Prop :=
  ∀ (V : Type) [Finite V] (Γ : LabelledGraph V), Sigma1 Γ.ArtinGroup = Γ.conjecturedSigma1

/-! ### The example

For `q = 3` this is the graph of example 1 in Section 7 of Kochloukova's paper. -/

/-- The four vertices of the example. -/
inductive Vertex
  | v
  | s
  | u
  | w

/-- The labels of the example: `2` for `{v, s}` and `{u, w}`, `2 * q` for `{s, u}`, and `4` for
`{u, v}`, `{v, w}` and `{w, s}`. (The values for two equal vertices are never used.) -/
def exampleLabel (q : ℕ) : Vertex → Vertex → ℕ
  | .v, .s => 2
  | .s, .v => 2
  | .u, .w => 2
  | .w, .u => 2
  | .s, .u => 2 * q
  | .u, .s => 2 * q
  | _, _ => 4

theorem exampleLabel_comm (q : ℕ) (x y : Vertex) : exampleLabel q x y = exampleLabel q y x := by
  cases x <;> cases y <;> rfl

theorem two_le_exampleLabel {q : ℕ} (hq : 3 ≤ q) (x y : Vertex) : 2 ≤ exampleLabel q x y := by
  have h : 2 ≤ 2 * q := Nat.le_mul_of_pos_right 2 (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hq)
  have h2 : 2 ≤ 2 := Nat.le_refl 2
  have h4 : 2 ≤ 4 := Nat.le_add_left 2 2
  cases x <;> cases y <;> first | exact h | exact h2 | exact h4

/-- The complete graph on the four vertices with the labels of the example. -/
def exampleGraph (q : ℕ) (hq : 3 ≤ q) : LabelledGraph Vertex where
  graph := ⊤
  label := Sym2.lift ⟨exampleLabel q, exampleLabel_comm q⟩
  two_le_label := by
    intro e _
    induction e using Sym2.ind with
    | _ x y => exact two_le_exampleLabel hq x y

-- END SHARED BLOCK

/-- **The `Σ¹`-conjecture for Artin groups is false.** -/
theorem not_sigma1Conjecture : ¬ Sigma1Conjecture := by
  sorry

/-- **Each of these groups is a counterexample**: for every odd `q ≥ 3`, the set `Σ¹` of the Artin
group is different from the set in the conjecture. -/
theorem sigma1_ne_conjecturedSigma1 (q : ℕ) (hq' : 3 ≤ q) (hq : Odd q) :
    Sigma1 (exampleGraph q hq').ArtinGroup ≠ (exampleGraph q hq').conjecturedSigma1 := by
  sorry

end Sigma1Artin
