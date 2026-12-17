import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.PresentedGroup

/-!
# The invariant `Σ¹` of a group and the `Σ¹`-conjecture for Artin groups

This file has the definitions, the `Σ¹`-conjecture as a proposition, `Sigma1Artin.Sigma1Conjecture`,
and the labelled graphs of the counterexamples, `Sigma1Artin.exampleGraph`. The proof that the
conjecture is false is in
`GroupApproximation.Sigma1.ConjectureFails`.

## Sources

* M. Escartín-Ferrer, arXiv:2501.08692v3, Introduction and Conjecture 1.1:

  > Given a character `χ : A_Γ → ℝ`, define the living subgraph `Liv^χ ⊂ Γ` by deleting: all
  > vertices `v ∈ V(Γ)` with `χ(v) = 0` (called dead vertices); the interior of every edge
  > `e = {u, v} ∈ E(Γ)` with `χ(u) + χ(v) = 0` and even label `l(e) ≥ 4` (called dead edges). We
  > say that `Liv^χ` is dominating if every dead vertex `v ∈ V(Γ)` is adjacent to some living
  > vertex `w ∈ V(Γ)`, i.e. a vertex `w` such that `χ(w) ≠ 0`.
  >
  > [...]
  >
  > Conjecture 1.1. Let `A_Γ` be an Artin group, then:
  > `Σ¹(A_Γ) = {[χ] ∈ S(A_Γ) | Liv^χ is connected and dominant}`.

* D. H. Kochloukova, arXiv:2009.14269v1, Section 2.1:

  > By definition `[χ] ∈ Σ¹(G)` if and only if for a Cayley graph `Γ` of `G`, that corresponds to a
  > finite generating set of `G`, the subgraph `Γ_χ` spanned by all vertices in `G_χ` is connected.

  Here `G_χ = {g ∈ G | χ(g) ≥ 0}`.

The conjecture was suggested by K. Almeida and D. H. Kochloukova, after results of J. Meier.

## Conventions

* A character is a homomorphism `χ : G →* Multiplicative ℝ`, that is, a homomorphism from `G` to
  the additive group of the real numbers. Its values as real numbers are `value χ g`.
* The Cayley graph is `SimpleGraph.mulCayley X` of Mathlib: `g` and `h` are neighbours if `g ≠ h`
  and `h = g * x` or `g = h * x` for some `x ∈ X`. So `G` acts on it from the left. (Authors who
  multiply from the other side get `-Σ¹(G)`. The living subgraphs of `χ` and `-χ` are equal, so this
  makes no difference for the conjecture.)
* "For a Cayley graph" is read as "for at least one finite generating set". That every finite
  generating set gives the same answer is proved in `GroupApproximation.Sigma1.Basic`.
-/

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

end Sigma1Artin
