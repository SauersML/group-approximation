/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Matching.PermutationConservation
public import SoficSectionConjecture.Library.Matching.Refinement
public import SoficSectionConjecture.Library.Matching.Selection

/-!
# Partitions into blocks, and decompositions into expanders
-/

@[expose] public section

namespace GroupApproximation

open scoped BigOperators symmDiff

/-! ### Component partitions -/

/-- A partition of a finite model into blocks, presented by the block map. -/
structure BlockStructure (Y : FiniteModel) where
  block : Y → Finset Y
  self_mem : ∀ y, y ∈ block y
  eq_of_mem : ∀ x y, y ∈ block x → block y = block x

namespace BlockStructure

variable {Y : FiniteModel} (P : BlockStructure Y)

/-- Two blocks are equal or disjoint. -/
theorem block_disjoint {x y : Y} (h : P.block x ≠ P.block y) :
    Disjoint (P.block x) (P.block y) := by
  classical
  apply Finset.disjoint_left.mpr
  intro z hzx hzy
  exact h ((P.eq_of_mem x z hzx).symm.trans (P.eq_of_mem y z hzy))

end BlockStructure

/-! ### The normalization and its one-sided estimate -/

variable {α : Type*} [DecidableEq α]

/-! ### Data used by the matching development -/

/-- The loopless generator multigraph of a finite permutation model.  Its edge
type consists of generator/vertex arc occurrences, so parallel edges and labels
are retained and fixed-point loops are discarded. -/
noncomputable abbrev generatorGraph {G : Type} [Group G] (Y : FiniteModel)
    (T : Finset G) (act : G → Equiv.Perm Y) : FiniteMultiGraph := by
  classical
  letI : Fintype T := Fintype.ofFinset T (fun _ ↦ Iff.rfl)
  let arcs : Finset (T × Y) :=
    Finset.univ.filter fun p ↦ act p.1.1 p.2 ≠ p.2
  exact
    { vertex := Y
      edge :=
        { carrier := ↥arcs
          fintype := Fintype.ofFinset arcs (fun _ ↦ Iff.rfl)
          decidableEq := Classical.decEq _ }
      first := fun a ↦ a.1.2
      second := fun a ↦ act a.1.1.1 a.1.2
      loopless := fun a ↦ by
        have ha0 := a.2
        change a.1 ∈
          (Finset.univ.filter fun p : T × Y ↦ act p.1.1 p.2 ≠ p.2) at ha0
        have ha : act a.1.1.1 a.1.2 ≠ a.1.2 := (Finset.mem_filter.mp ha0).2
        exact ha.symm }

/-- The generator graph has the model itself as its vertex type. -/
noncomputable def generatorGraphVertexEquiv {G : Type} [Group G]
    (Y : FiniteModel) (T : Finset G) (act : G → Equiv.Perm Y) :
    (generatorGraph Y T act).vertex ≃ Y := by
  change Y ≃ Y
  exact Equiv.refl Y

/-- A generator multigraph has degree at most twice the number of labels:
at a fixed vertex there is at most one outgoing and one incoming occurrence
for each permutation label. -/
theorem generatorGraph_degree_le {G : Type} [Group G]
    (Y : FiniteModel) (T : Finset G) (act : G → Equiv.Perm Y)
    (x : Y) : (generatorGraph Y T act).degree x ≤ 2 * T.card := by
  classical
  let f : {e : (generatorGraph Y T act).edge //
      e ∈ (generatorGraph Y T act).incidentEdges x} → T × Bool := fun e ↦
    if (generatorGraph Y T act).first e.1 = x then
      (e.1.1.1, false)
    else
      (e.1.1.1, true)
  have hf : Function.Injective f := by
    intro e e' heq
    by_cases he : (generatorGraph Y T act).first e.1 = x
    · have he' : (generatorGraph Y T act).first e'.1 = x := by
        by_contra hne'
        have htag := congrArg (fun z : T × Bool ↦ z.2) heq
        rw [show f e = (e.1.1.1, false) from dif_pos he,
          show f e' = (e'.1.1.1, true) from dif_neg hne'] at htag
        exact Bool.noConfusion htag
      have hs : e.1.1.1 = e'.1.1.1 := by
        have hfirst := congrArg (fun z : T × Bool ↦ z.1) heq
        rw [show f e = (e.1.1.1, false) from dif_pos he,
          show f e' = (e'.1.1.1, false) from dif_pos he'] at hfirst
        exact hfirst
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext hs (he.trans he'.symm)
    · have he' : (generatorGraph Y T act).first e'.1 ≠ x := by
        intro he'x
        have htag := congrArg (fun z : T × Bool ↦ z.2) heq
        rw [show f e = (e.1.1.1, true) from dif_neg he,
          show f e' = (e'.1.1.1, false) from dif_pos he'x] at htag
        exact Bool.noConfusion htag
      have hs : e.1.1.1 = e'.1.1.1 := by
        have hfirst := congrArg (fun z : T × Bool ↦ z.1) heq
        rw [show f e = (e.1.1.1, true) from dif_neg he,
          show f e' = (e'.1.1.1, true) from dif_neg he'] at hfirst
        exact hfirst
      have hsecond : (generatorGraph Y T act).second e.1 = x := by
        have hi := (Finset.mem_filter.mp e.2).2
        exact hi.resolve_left he
      have hsecond' : (generatorGraph Y T act).second e'.1 = x := by
        have hi := (Finset.mem_filter.mp e'.2).2
        exact hi.resolve_left he'
      have hsval : e.1.1.1.1 = e'.1.1.1.1 := congrArg Subtype.val hs
      change act e.1.1.1.1 e.1.1.2 = x at hsecond
      change act e'.1.1.1.1 e'.1.1.2 = x at hsecond'
      have hsource : e.1.1.2 = e'.1.1.2 := by
        rw [hsval] at hsecond
        apply (act e'.1.1.1.1).injective
        exact hsecond.trans hsecond'.symm
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext hs hsource
  have hcard := Fintype.card_le_of_injective f hf
  simpa [FiniteMultiGraph.degree, Fintype.card_coe, Fintype.card_prod,
    Nat.mul_comm]
    using hcard

theorem generatorGraph_hasDegreeBound {G : Type} [Group G]
    (Y : FiniteModel) (T : Finset G) (act : G → Equiv.Perm Y) :
    (generatorGraph Y T act).HasDegreeBound (2 * T.card) :=
  generatorGraph_degree_le Y T act

/-- An expander decomposition in the precise form consumed by the subsequent
finite matching argument.  `KunDecomposition` constructs this data from
property `(T)`; this structure merely records the resulting interface. -/
structure ExpanderDecomposition {G : Type} [Group G]
    (S : SoficApproximation G) (T : Finset G) where
  blocks : ∀ n, BlockStructure (S.model n)
  cheeger : ℝ
  cheeger_pos : 0 < cheeger
  graph : ℕ → FiniteMultiGraph
  vertexEquiv : ∀ n, (graph n).vertex ≃ S.model n
  degreeBound : ℕ
  degree_le : ∀ n, (graph n).HasDegreeBound degreeBound
  /-- The edited graph is occurrence-close to the actual generator graph. -/
  edit_negligible : S.cardScale.Negligible
    fun n ↦ ((generatorGraph (S.model n) T (S.map n)).editDistance
      ((graph n).transport (S.model n) (vertexEquiv n)) (Equiv.refl _) : ℕ)
  /-- Occurrence-level realization of the edge edits, preserving every kept
  parallel occurrence and its unordered endpoint pair. -/
  editWitness : ∀ n, EdgeEditWitness
    (generatorGraph (S.model n) T (S.map n))
      ((graph n).transport (S.model n) (vertexEquiv n)) (Equiv.refl _)
  unmatched_negligible : S.cardScale.Negligible
    fun n ↦ ((editWitness n).unmatchedCount : ℝ)
  /-- Every edited edge stays inside one block. -/
  edge_inside : ∀ n (e : ((graph n).transport (S.model n) (vertexEquiv n)).edge),
    (blocks n).block (((graph n).transport (S.model n) (vertexEquiv n)).first e) =
      (blocks n).block (((graph n).transport (S.model n) (vertexEquiv n)).second e)
  /-- Each induced component has the uniform Cheeger bound. -/
  component_expands : ∀ n (y : S.model n),
    (((graph n).transport (S.model n) (vertexEquiv n)).induce
      ((blocks n).block y)).HasCheegerLowerBound cheeger
  /-- Almost invariance, equation `eq:gamma-inv`. -/
  almost_invariant : ∀ t ∈ T, S.cardScale.Negligible
    fun n ↦ ((Finset.univ.filter fun y : S.model n ↦
      (blocks n).block (S.map n t y) ≠ (blocks n).block y).card : ℝ)

/-- A localized sofic approximation of `K × J` whose `K`-generator graphs form
an essential expander sequence.  The structure records the output of the
finite matching construction; it does not imply the Kun--Thom conclusion. -/
structure MatchingCertificate (K J : Type) [Group K] [Group J] where
  generatorsK : Finset K
  generatorsK_generate : Subgroup.closure (generatorsK : Set K) = ⊤
  generatorsJ : Finset J
  generatorsJ_generate : Subgroup.closure (generatorsJ : Set J) = ⊤
  infiniteK : Infinite K
  approx : SoficApproximation (K × J)
  graphs : ℕ → FiniteMultiGraph
  vertexEquiv : ∀ n, (graphs n).vertex ≃ approx.model n
  cheeger : ℝ
  cheeger_pos : 0 < cheeger
  expands : ∀ n, (graphs n).HasCheegerLowerBound cheeger
  /-- The expanders are of uniformly bounded degree. -/
  degreeBound : ℕ
  graphs_degree_le : ∀ n, (graphs n).HasDegreeBound degreeBound
  edit_negligible : approx.cardScale.Negligible
    fun n ↦ ((generatorGraph (approx.model n) generatorsK
      (fun k ↦ approx.map n (k, 1))).editDistance (graphs n)
        ((generatorGraphVertexEquiv (approx.model n) generatorsK
          (fun k ↦ approx.map n (k, 1))).trans (vertexEquiv n).symm) : ℕ)

end GroupApproximation
