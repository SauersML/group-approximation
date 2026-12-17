/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Sofic.Sofic

/-!
# Finite multigraphs and median edge cases
-/

@[expose] public noncomputable section

namespace GroupApproximation

/-- A finite loopless multigraph.  Distinct elements of `edge` may have the
same endpoints and remain distinct edge occurrences. -/
structure FiniteMultiGraph where
  vertex : FiniteModel
  edge : FiniteModel
  first : edge → vertex
  second : edge → vertex
  loopless : ∀ e, first e ≠ second e

/-- An occurrence-level witness that two finite multigraphs differ by edge
edits.  Kept occurrences are bijected and preserve their unordered endpoint
pair; parallel occurrences therefore remain distinct throughout. -/
structure EdgeEditWitness (X Z : FiniteMultiGraph) (e : X.vertex ≃ Z.vertex) where
  sourceKept : Finset X.edge
  targetKept : Finset Z.edge
  edgeEquiv : sourceKept ≃ targetKept
  preservesEndpoints : ∀ a : sourceKept,
    (e (X.first a.1) = Z.first (edgeEquiv a).1 ∧
      e (X.second a.1) = Z.second (edgeEquiv a).1) ∨
    (e (X.first a.1) = Z.second (edgeEquiv a).1 ∧
      e (X.second a.1) = Z.first (edgeEquiv a).1)

namespace EdgeEditWitness

variable {X Z : FiniteMultiGraph} {e : X.vertex ≃ Z.vertex}

/-- Deleted source occurrences. -/
def sourceUnmatched (W : EdgeEditWitness X Z e) : Finset X.edge :=
  Finset.univ \ W.sourceKept

/-- Inserted target occurrences. -/
def targetUnmatched (W : EdgeEditWitness X Z e) : Finset Z.edge :=
  Finset.univ \ W.targetKept

/-- Total number of occurrence edits represented by the witness. -/
def unmatchedCount (W : EdgeEditWitness X Z e) : ℕ :=
  W.sourceUnmatched.card + W.targetUnmatched.card

end EdgeEditWitness

namespace FiniteMultiGraph

/-- Edge occurrences incident to a vertex.  Parallel occurrences are counted
separately, exactly as they are in boundaries and edit distances. -/
def incidentEdges (X : FiniteMultiGraph) (x : X.vertex) : Finset X.edge :=
  Finset.univ.filter fun e ↦ X.first e = x ∨ X.second e = x

/-- The occurrence-counting degree of a vertex. -/
def degree (X : FiniteMultiGraph) (x : X.vertex) : ℕ :=
  (X.incidentEdges x).card

/-- A uniform upper bound for all occurrence-counting vertex degrees. -/
def HasDegreeBound (X : FiniteMultiGraph) (d : ℕ) : Prop :=
  ∀ x, X.degree x ≤ d

/-- The occurrence-sensitive subgraph induced by a finite vertex set. -/
def induce (X : FiniteMultiGraph) (U : Finset X.vertex) : FiniteMultiGraph where
  vertex :=
    { carrier := ↑U
      fintype := inferInstance
      decidableEq := inferInstance }
  edge :=
    { carrier := {e : X.edge // X.first e ∈ U ∧ X.second e ∈ U}
      fintype := inferInstance
      decidableEq := inferInstance }
  first e := ⟨X.first e.1, e.2.1⟩
  second e := ⟨X.second e.1, e.2.2⟩
  loopless e := by
    intro h
    exact X.loopless e.1 (congrArg Subtype.val h)

/-- Boundary edge occurrences of a vertex finset. -/
def boundary (X : FiniteMultiGraph) (U : Finset X.vertex) : Finset X.edge :=
  Finset.univ.filter fun e ↦
    (X.first e ∈ U ∧ X.second e ∉ U) ∨ (X.second e ∈ U ∧ X.first e ∉ U)

/-- Boundary cardinality, counting edge occurrences and hence multiplicity. -/
def boundaryCard (X : FiniteMultiGraph) (U : Finset X.vertex) : ℕ :=
  (X.boundary U).card

/-- Transport a multigraph along a vertex equivalence.  The edge-occurrence
type is unchanged, so multiplicities are preserved definitionally. -/
abbrev transport (X : FiniteMultiGraph) (Z : FiniteModel) (e : X.vertex ≃ Z) :
    FiniteMultiGraph where
  vertex := Z
  edge := X.edge
  first a := e (X.first a)
  second a := e (X.second a)
  loopless a h := X.loopless a (e.injective h)

@[simp] theorem transport_first (X : FiniteMultiGraph) (Z : FiniteModel)
    (e : X.vertex ≃ Z) (a : X.edge) :
    (X.transport Z e).first a = e (X.first a) := rfl

@[simp] theorem transport_second (X : FiniteMultiGraph) (Z : FiniteModel)
    (e : X.vertex ≃ Z) (a : X.edge) :
    (X.transport Z e).second a = e (X.second a) := rfl

/-- Multiplicity of the unordered endpoint pair `{x,y}`.  Since graphs are
loopless, every occurrence is counted at exactly its two distinct endpoints. -/
def edgeMultiplicity (X : FiniteMultiGraph) (x y : X.vertex) : ℕ :=
  (Finset.univ.filter fun a ↦
    (X.first a = x ∧ X.second a = y) ∨
      (X.first a = y ∧ X.second a = x)).card

/-- Occurrence-sensitive edit distance after identifying the vertex sets.
Summing over ordered endpoint pairs counts every undirected occurrence twice;
this fixed factor is harmless for all negligible-density statements. -/
def editDistance (X Z : FiniteMultiGraph) (e : X.vertex ≃ Z.vertex) : ℕ :=
  ∑ x, ∑ y,
    ((X.edgeMultiplicity x y - Z.edgeMultiplicity (e x) (e y)) +
      (Z.edgeMultiplicity (e x) (e y) - X.edgeMultiplicity x y))

@[simp] theorem editDistance_self (X : FiniteMultiGraph) :
    X.editDistance X (Equiv.refl X.vertex) = 0 := by
  simp [editDistance]

/-- Strict superlevel set of a function on the vertices. -/
noncomputable def superlevel (X : FiniteMultiGraph) (g : X.vertex → ℝ) (t : ℝ) :
    Finset X.vertex :=
  Finset.univ.filter fun x ↦ t < g x

/-- Total absolute variation over edge occurrences. -/
def edgeVariation (X : FiniteMultiGraph) (g : X.vertex → ℝ) : ℝ :=
  ∑ e, |g (X.first e) - g (X.second e)|

/-- Remove the bottom positive layer of height `m`. -/
def peel (m x : ℝ) : ℝ := max (x - m) 0

theorem peel_nonnegative (m x : ℝ) : 0 ≤ peel m x := by
  exact le_max_right _ _

/-- Peeling a common bottom layer decomposes the variation of one edge into
its boundary contribution and its residual variation. -/
theorem abs_sub_eq_layer_add_peel {m a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : 0 ≤ m) (hma : 0 < a → m ≤ a) (hmb : 0 < b → m ≤ b) :
    |a - b| =
      m * (if (0 < a ∧ ¬ 0 < b) ∨ (0 < b ∧ ¬ 0 < a) then 1 else 0) +
        |peel m a - peel m b| := by
  by_cases hapos : 0 < a <;> by_cases hbpos : 0 < b
  · rw [if_neg (by simp [hapos, hbpos]), peel, peel,
      max_eq_left (sub_nonneg.mpr (hma hapos)),
      max_eq_left (sub_nonneg.mpr (hmb hbpos))]
    simp only [mul_zero, zero_add]
    congr 1
    ring
  · have hb0 : b = 0 := le_antisymm (not_lt.mp hbpos) hb
    subst b
    have hpa : peel m a = a - m := max_eq_left (sub_nonneg.mpr (hma hapos))
    have hp0 : peel m 0 = 0 := by simp [peel, hm]
    rw [hpa, hp0]
    simp [hapos, abs_of_nonneg ha, abs_of_nonneg (sub_nonneg.mpr (hma hapos))]
  · have ha0 : a = 0 := le_antisymm (not_lt.mp hapos) ha
    subst a
    have hp0 : peel m 0 = 0 := by simp [peel, hm]
    have hpb : peel m b = b - m := max_eq_left (sub_nonneg.mpr (hmb hbpos))
    rw [hp0, hpb]
    simp [hbpos, abs_of_nonneg hb, abs_of_nonpos (sub_nonpos.mpr (hmb hbpos))]
  · have ha0 : a = 0 := le_antisymm (not_lt.mp hapos) ha
    have hb0 : b = 0 := le_antisymm (not_lt.mp hbpos) hb
    subst a
    subst b
    simp [peel, hm]

theorem edgeVariation_eq_layer_add_peel (X : FiniteMultiGraph) (g : X.vertex → ℝ)
    (m : ℝ) (hg : ∀ x, 0 ≤ g x) (hm : 0 ≤ m)
    (hmin : ∀ x, 0 < g x → m ≤ g x) :
    X.edgeVariation g = m * X.boundaryCard (X.superlevel g 0) +
      X.edgeVariation (fun x ↦ peel m (g x)) := by
  calc
    X.edgeVariation g = ∑ e, (m *
        (if (0 < g (X.first e) ∧ ¬ 0 < g (X.second e)) ∨
          (0 < g (X.second e) ∧ ¬ 0 < g (X.first e)) then 1 else 0) +
        |peel m (g (X.first e)) - peel m (g (X.second e))|) := by
      apply Finset.sum_congr rfl
      intro e _
      exact abs_sub_eq_layer_add_peel (hg _) (hg _) hm (hmin _) (hmin _)
    _ = m * (∑ e, if (0 < g (X.first e) ∧ ¬ 0 < g (X.second e)) ∨
          (0 < g (X.second e) ∧ ¬ 0 < g (X.first e)) then 1 else 0) +
        X.edgeVariation (fun x ↦ peel m (g x)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    _ = m * X.boundaryCard (X.superlevel g 0) +
        X.edgeVariation (fun x ↦ peel m (g x)) := by
      congr 2
      simp [boundaryCard, boundary, superlevel]

/-- The explicit quantitative assertion that every nonempty set of at most
half the vertices has boundary ratio at least `h`. -/
def HasCheegerLowerBound (X : FiniteMultiGraph) (h : ℝ) : Prop :=
  0 < h ∧ ∀ U : Finset X.vertex, U.Nonempty →
    2 * U.card ≤ Fintype.card X.vertex →
      h * U.card ≤ X.boundaryCard U

/-- A singleton graph satisfies the Cheeger cut condition for every positive
constant because it has no nonempty subset of size at most half its vertices.
This is intentionally explicit: callers may use singleton components only
when the vertices they isolate are controlled separately. -/
theorem induce_singleton_hasCheegerLowerBound (X : FiniteMultiGraph)
    (y : X.vertex) {h : ℝ} (hh : 0 < h) :
    (X.induce {y}).HasCheegerLowerBound h := by
  refine ⟨hh, ?_⟩
  intro U hUne hhalf
  have hUpos : 0 < U.card := Finset.card_pos.mpr hUne
  have hvertexCard : Fintype.card (X.induce {y}).vertex = 1 := by
    simp only [induce, Fintype.card_coe]
    exact Finset.card_singleton y
  rw [hvertexCard] at hhalf
  omega

end FiniteMultiGraph
end GroupApproximation
