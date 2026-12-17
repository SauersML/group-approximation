import Mathlib.Data.PEquiv
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Two questions of Bowen and Burton: the definitions and the statements

Source: L. Bowen and P. Burton, *Locally compact sofic groups*, arXiv:2106.09118v3 (Israel J. Math.
251 (2022), 239-270). The pages given here are those of the arXiv version.
The definitions are those printed there, on top of Mathlib only, with two exceptions, which are
explained at their places: `IsSofic` asks for nonempty spaces, and `IsSoficRelation` is not printed
in the paper.

The conjecture (Problem 18, page 30), in their words:

> "Suppose `G` acts on a standard probability space `(X, μ)` preserving the measure. For
> simplicity, let us assume the action is essentially free. [...] there is a complete lacunary
> section `S ⊂ X`. This means that `S` is Borel, `GS` is conull in `X` and there is an open
> neighborhood `U ⊂ G` of the identity such that `Ux ∩ S = {x}` for all `x ∈ S`. [...]
> The measure is defined by `ν(A) = μ(VA) / Haar_G(V)` where `A ⊂ S` is any Borel set and
> `V ⊂ G` is a symmetric open neighborhood of `1_G` in `G` such that `V² ⊂ U`. This does not
> depend on the choice of `V`. [...] We conjecture: if there exists a pmp action `G ↷ (X, μ)` and
> a section `S ⊂ X` as above such that the discrete measured equivalence relation `(S, ν, R^S_G)`
> is sofic then `G` is sofic."

`SoficSectionConjecture` below is this sentence. Here "lcsc" is locally compact, second countable
and Hausdorff.

The other question is Problem 2, page 26: "If `G` is linear and unimodular then is `G` sofic?" The
paper does not define "linear". Here a group is called linear if it has an injective continuous
homomorphism to a group `GL_n(K)` over a topological field `K`; the image need not be closed.
`LinearUnimodularSofic` below is the case `K = ℚ_p`, so a counterexample to it is one for this
reading. Another reading asks for closed subgroups of one group `GL_n(k)` over a local field `k`;
nothing is said about it here.
-/

namespace SectionConjecture

open MeasureTheory Set Topology Filter
open scoped Pointwise ENNReal

universe u

/-! ### Local `G`-spaces -/

section LocalSpaces

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- "A partial right-action of `G` on a Hausdorff space `M` is a continuous map `α : dom(α) → M`
where `dom(α) ⊂ M × G` is open", with Axioms 1, 2 and 3. We write `act p g` for `p.g = α(p, g)`;
its values outside `dom` carry no information and are never used. -/
structure PartialRightAction (M : Type u) [TopologicalSpace M] where
  /-- The domain of the partial action. -/
  dom : Set (M × G)
  /-- The map `(p, g) ↦ p.g`. -/
  act : M → G → M
  isOpen_dom : IsOpen dom
  continuousOn_act : ContinuousOn (fun z : M × G ↦ act z.1 z.2) dom
  /-- Axiom 1, first half. -/
  one_mem : ∀ p, (p, 1) ∈ dom
  /-- Axiom 1, second half. -/
  act_one : ∀ p, act p 1 = p
  /-- Axiom 2, first half. -/
  inv_mem : ∀ p g, (p, g) ∈ dom → (act p g, g⁻¹) ∈ dom
  /-- Axiom 2, second half. -/
  act_inv : ∀ p g, (p, g) ∈ dom → act (act p g) g⁻¹ = p
  /-- Axiom 3. -/
  act_mul : ∀ p g h, (p, g) ∈ dom → (act p g, h) ∈ dom → (p, g * h) ∈ dom →
    act p (g * h) = act (act p g) h

variable {G}

namespace PartialRightAction

variable {M : Type u} [TopologicalSpace M] (α : PartialRightAction G M)

/-- The map `g ↦ p.g` is defined on `O` and "is a homeomorphism from `O` to an open neighborhood
of `p`". -/
structure IsHomeoOn (p : M) (O : Set G) : Prop where
  mem_dom : ∀ g ∈ O, (p, g) ∈ α.dom
  isOpenEmbedding : IsOpenEmbedding (fun g : O ↦ α.act p g)
  mem_image : p ∈ α.act p '' O

/-- Axiom 4: "for every `p ∈ M` there is an open neighborhood `O_p` of `1_G` in `G` such that
`{p} × O_p ⊂ dom(α)` and the restriction of `α(p, ·)` to `{p} × O_p` is a homeomorphism onto an open
neighborhood of `p` in `M`". -/
def IsHomogeneous : Prop :=
  ∀ p : M, ∃ O : Set G, IsOpen O ∧ 1 ∈ O ∧ α.IsHomeoOn p O

/-- `M[U]`: "the set of all `p ∈ M` such that if `g, h, gh ∈ U` then `p.g.h = p.gh` (in particular,
both sides are well-defined). Moreover, we require that the map `g ↦ α(p, g)` is a homeomorphism
from `U` to an open neighborhood of `p`." -/
def core (U : Set G) : Set M :=
  {p | (∀ g ∈ U, ∀ h ∈ U, g * h ∈ U →
      (p, g) ∈ α.dom ∧ (α.act p g, h) ∈ α.dom ∧ (p, g * h) ∈ α.dom ∧
        α.act (α.act p g) h = α.act p (g * h)) ∧ α.IsHomeoOn p U}

/-- The canonical measure `vol_M`: the measure on the Borel sets of `M` with
`vol_M(B) = Haar_G({g ∈ O : p.g ∈ B})` whenever `O` is an open neighborhood of `1` which `g ↦ p.g`
maps homeomorphically onto an open neighborhood of `p` that contains the Borel set `B`. (Here
`Haar_G` is Mathlib's left Haar measure; another normalisation multiplies `vol_M` by a constant,
which changes nothing below.) -/
def IsCanonicalMeasure [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] [MeasurableSpace M] (vol : Measure M) : Prop :=
  ∀ (p : M) (O : Set G), IsOpen O → 1 ∈ O → α.IsHomeoOn p O →
    ∀ B : Set M, MeasurableSet B → B ⊆ α.act p '' O →
      vol B = Measure.haar {g : G | g ∈ O ∧ α.act p g ∈ B}

end PartialRightAction

variable (G) in
/-- "A local `G`-space is a pair `(M, α)` where `M` is an lcsc space and `α` is a partial
homogeneous right-action." -/
structure LocalGSpace where
  /-- The points. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [locallyCompactSpace : LocallyCompactSpace carrier]
  [secondCountableTopology : SecondCountableTopology carrier]
  /-- The partial right-action. -/
  α : PartialRightAction G carrier
  isHomogeneous : α.IsHomogeneous

namespace LocalGSpace

instance : CoeSort (LocalGSpace G) (Type u) := ⟨carrier⟩

variable (M : LocalGSpace G)

instance : TopologicalSpace M := M.topologicalSpace
instance : T2Space M := M.t2Space
instance : LocallyCompactSpace M := M.locallyCompactSpace
instance : SecondCountableTopology M := M.secondCountableTopology
instance : MeasurableSpace M := borel M
instance : BorelSpace M := ⟨rfl⟩

/-- "We say `M` is a `(U, ε)`-sofic approximation to `G` if `vol_M(M) < ∞` and
`vol_M(M[U]) ≥ (1 - ε) vol_M(M)`." -/
def IsSoficApproximation [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (U : Set G) (ε : ℝ) : Prop :=
  ∃ vol : Measure M, M.α.IsCanonicalMeasure vol ∧ vol univ < ∞ ∧
    ENNReal.ofReal (1 - ε) * vol univ ≤ vol (M.α.core U)

end LocalGSpace

variable (G) in
/-- "A sofic approximation to `G` is a sequence `Σ = (M_i)` where `M_i` is a `(U_i, ε_i)`-sofic
approximation such that the `U_i` are pre-compact open sets increasing to `G` and the sequence `ε_i`
decreases to `0`. We say `G` is sofic if it admits a sofic approximation."

One word is added: the spaces `M_i` are nonempty. Without it the empty space would be a sofic
approximation for every `U` and `ε`, and every group would be sofic. -/
def IsSofic [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] : Prop :=
  ∃ (M : ℕ → LocalGSpace G) (U : ℕ → Set G) (ε : ℕ → ℝ),
    (∀ i, Nonempty (M i)) ∧
    (∀ i, IsOpen (U i) ∧ IsCompact (closure (U i))) ∧ Monotone U ∧ ⋃ i, U i = univ ∧
    (∀ i, 0 < ε i) ∧ Antitone ε ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ i, (M i).IsSoficApproximation (U i) (ε i)

end LocalSpaces

/-! ### Sections of free actions -/

section Sections

variable {G X : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace X] [MulAction G X]

/-- "`S` is Borel, `GS` is conull in `X` and there is an open neighborhood `U ⊂ G` of the identity
such that `Ux ∩ S = {x}` for all `x ∈ S`." The neighborhood `U` is kept as an argument because the
measure on `S` is defined through it. -/
structure IsCompleteLacunarySection (μ : Measure X) (U : Set G) (S : Set X) : Prop where
  measurableSet : MeasurableSet S
  conull : ∀ᵐ x ∂μ, ∃ g : G, ∃ s ∈ S, g • s = x
  isOpen : IsOpen U
  one_mem : 1 ∈ U
  lacunary : ∀ x ∈ S, {y | ∃ g ∈ U, g • x = y} ∩ S = {x}

/-- "`ν(A) = μ(VA) / Haar_G(V)` where `A ⊂ S` is any Borel set and `V ⊂ G` is a symmetric open
neighborhood of `1_G` in `G` such that `V² ⊂ U`. This does not depend on the choice of `V`": the
equation is demanded for every such `V`. -/
def IsSectionMeasure [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure X) (U : Set G) (S : Set X) (ν : Measure S) : Prop :=
  ∀ V : Set G, IsOpen V → 1 ∈ V → V⁻¹ = V → V * V ⊆ U →
    ∀ A : Set S, MeasurableSet A →
      ν A = μ (V • ((↑) '' A : Set X)) / Measure.haar V

variable (G) in
/-- The relation `R^S_G` on `S`: two points of `S` are related if they lie in one `G`-orbit. -/
def orbitRelOn (S : Set X) (x y : S) : Prop :=
  ∃ g : G, g • (x : X) = y

end Sections

/-! ### Sofic measured equivalence relations -/

section Relations

variable {S : Type*} [MeasurableSpace S]

/-- The elements of the full pseudogroup `[[R]]`: Borel bijections `φ : A → B` between Borel subsets
of `S` with `(x, φ(x)) ∈ R` for all `x ∈ A`. Mathlib's type of bijections between subsets is
`S ≃. S`, where `φ x = some y` says that `x ∈ A` and `φ(x) = y`. -/
structure IsPartialIsomorphism (R : S → S → Prop) (φ : S ≃. S) : Prop where
  measurable_preimage : ∀ B : Set S, MeasurableSet B → MeasurableSet {x | ∃ y ∈ B, φ x = some y}
  measurable_image : ∀ A : Set S, MeasurableSet A → MeasurableSet {y | ∃ x ∈ A, φ x = some y}
  rel : ∀ x y, φ x = some y → R x y

/-- A discrete measured equivalence relation `(S, ν, R)` is sofic if for every finite set `F` of
elements of the full pseudogroup `[[R]]` and every `ε > 0` there are a finite nonempty set `V` and
a map `Θ` from `[[R]]` to the bijections between subsets of `V` which

* is multiplicative on `F`, up to a proportion `ε` of the points of `V`, and
* preserves on `F` the normalised trace, up to `ε`: the proportion of the points of `V` fixed by
  `Θ(φ)` is the proportion `ν {x : φ(x) = x} / ν(S)` of the points fixed by `φ`.

Bowen and Burton do not print a definition; they refer to G. Elek and G. Lippner, *Sofic equivalence
relations* (arXiv:0906.3619). The definition here is Definition 2.1 of L. Cordeiro, *An elementary
approach to sofic equivalence relations* (arXiv:1608.05608v2), which is taken from N. Ozawa there,
without condition (i), which is called unnecessary there, and with the measure divided by `ν(S)`.
In that paper `[[R]]` is taken modulo null sets; this makes no difference, because maps which
preserve products and the trace preserve the distance as well (Theorem 2.2 there). By the remark
after Proposition 2.4 there, the definition is equivalent to the one of L. Păunescu, *On sofic
actions and equivalence relations* (arXiv:1002.0605), where it is proved that this one agrees with
the one of Elek and Lippner. None of this is proved in Lean here. -/
def IsSoficRelation (ν : Measure S) (R : S → S → Prop) : Prop :=
  ∀ F : Finset (S ≃. S), (∀ φ ∈ F, IsPartialIsomorphism R φ) → ∀ ε : ℝ, 0 < ε →
    ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (Θ : (S ≃. S) → (V ≃. V)),
      (∀ φ ∈ F, ∀ ψ ∈ F,
        ({v | Θ (φ.trans ψ) v ≠ ((Θ φ).trans (Θ ψ)) v}.ncard : ℝ) ≤ ε * Nat.card V) ∧
      ∀ φ ∈ F, |({v | Θ φ v = some v}.ncard : ℝ) / Nat.card V -
        (ν {x | φ x = some x}).toReal / (ν univ).toReal| ≤ ε

/-- The relation `R` on `(S, ν)` is the orbit relation of a free action, which preserves `ν`, of a
countable residually finite group. This is not a notion of Bowen and Burton; it is used to say what
the section of the example looks like. -/
def IsFreeOrbitRelationOfResiduallyFinite (ν : Measure S) (R : S → S → Prop) : Prop :=
  ∃ (Γ : Type) (_ : Group Γ) (_ : Countable Γ) (_ : Group.ResiduallyFinite Γ) (_ : MulAction Γ S),
    (∀ (γ : Γ) (x : S), γ • x = x → γ = 1) ∧
    (∀ γ : Γ, MeasurePreserving (fun x : S ↦ γ • x) ν ν) ∧
    ∀ x y, R x y ↔ ∃ γ : Γ, γ • x = y

end Relations

/-! ### The two statements -/

/-- A positive answer to Problem 2 of arXiv:2106.09118v3 for matrices over `ℚ_p`: every unimodular
locally compact second countable group with an injective continuous homomorphism to a group
`GL_n(ℚ_p)` is sofic. -/
def LinearUnimodularSofic (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G],
    (Measure.haar : Measure G).IsMulRightInvariant →
    (∃ (n : ℕ) (f : G →* GL (Fin n) ℚ_[p]), Continuous f ∧ Function.Injective f) → IsSofic G

/-- Bowen and Burton's conjecture in Problem 18 of arXiv:2106.09118v3: if a locally compact second
countable group `G` has an essentially free action on a standard probability space which preserves
the measure, and a complete lacunary section `S` of it such that the relation `(S, ν, R^S_G)` is
sofic, then `G` is sofic. -/
def SoficSectionConjecture : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [MulAction G X] [MeasurableSMul₂ G X] [SMulInvariantMeasure G X μ],
    (∀ᵐ x ∂μ, ∀ g : G, g • x = x → g = 1) →
    ∀ (U : Set G) (S : Set X), IsCompleteLacunarySection μ U S →
    ∀ ν : Measure S, IsSectionMeasure μ U S ν →
      IsSoficRelation ν (orbitRelOn G S) → IsSofic G

end SectionConjecture
