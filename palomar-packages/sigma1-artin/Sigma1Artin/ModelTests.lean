/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Sigma1Artin.Artin
public import Sigma1Artin.Tests

/-!
# Two families for which the `Σ¹`-conjecture is true

These are tests of the statement of the conjecture: it is not false for a trivial reason.

* `sigma1_eq_of_complete`: the complete graph with all labels `2`. The Artin group is free abelian,
  and both sides of the conjecture are the whole character sphere.
* `sigma1_eq_of_edgeless`: a graph with at least two vertices and no edges. The Artin group is free,
  and both sides are empty.

Both are special cases of a theorem of J. Meier and L. VanWyk, Proc. London Math. Soc. 71 (1995),
263-280: the equality holds for every graph with all labels `2`.

The second one uses that `Σ¹` passes to quotients, `inSigma1_of_surjective`.
-/

@[expose] public section

set_option autoImplicit false

namespace Sigma1Artin

namespace LabelledGraph

variable {V : Type*} (Γ : LabelledGraph V)

/-! ### Complete graphs with all labels `2` -/

/-- **The conjecture is true for the complete graph with all labels `2`.** Both sides are the whole
character sphere. -/
theorem sigma1_eq_of_complete [Finite V] (hadj : ∀ u v, u ≠ v → Γ.graph.Adj u v)
    (hlabel : ∀ u v, u ≠ v → Γ.label s(u, v) = 2) :
    Sigma1 Γ.ArtinGroup = Set.univ ∧ Γ.conjecturedSigma1 = Set.univ := by
  have hrel : ∀ u v : V, (PresentedGroup.of u * PresentedGroup.of v : Γ.ArtinGroup) =
      PresentedGroup.of v * PresentedGroup.of u := by
    intro u v
    by_cases huv : u = v
    · rw [huv]
    · have h1 := Γ.artin_relation_even (hadj u v huv) (n := 1) (hlabel u v huv)
      rw [pow_one, pow_one] at h1
      exact h1
  have hcomm : ∀ g h : Γ.ArtinGroup, g * h = h * g := by
    have h1 : ∀ (v : V) (g : Γ.ArtinGroup),
        g * PresentedGroup.of v = PresentedGroup.of v * g := by
      intro v g
      have hg : g ∈ Subgroup.centralizer {(PresentedGroup.of v : Γ.ArtinGroup)} := by
        apply PresentedGroup.generated_by
        intro u
        rw [Subgroup.mem_centralizer_singleton_iff]
        exact hrel u v
      exact Subgroup.mem_centralizer_singleton_iff.mp hg
    intro g h
    have hh : h ∈ Subgroup.centralizer {g} := by
      apply PresentedGroup.generated_by
      intro v
      rw [Subgroup.mem_centralizer_singleton_iff]
      exact (h1 v g).symm
    exact (Subgroup.mem_centralizer_singleton_iff.mp hh).symm
  constructor
  · rw [Set.eq_univ_iff_forall]
    intro x
    obtain ⟨χ, hχ, rfl⟩ := exists_characterClass_eq x
    exact (characterClass_mem_Sigma1_iff χ hχ).mpr (inSigma1_of_commute Γ.fg_artinGroup hcomm χ)
  · rw [Set.eq_univ_iff_forall]
    intro x
    obtain ⟨χ, hχ, rfl⟩ := exists_characterClass_eq x
    obtain ⟨a, ha⟩ := Γ.exists_vertexValue_ne_zero hχ
    refine ⟨χ, hχ, rfl, ⟨?_⟩, fun v hv => ⟨a, hadj v a ?_, ha⟩⟩
    · rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨a, ha⟩, fun b => ?_⟩
      by_cases hab : a = b.1
      · have h1 : (⟨a, ha⟩ : (Γ.living χ).verts) = b := Subtype.ext hab
        rw [h1]
      · have hdead : ¬ Γ.IsDeadEdge χ a b.1 := by
          rintro ⟨-, -, h4⟩
          rw [hlabel a b.1 hab] at h4
          exact absurd h4 (by decide)
        have h1 : (Γ.living χ).coe.Adj ⟨a, ha⟩ b := ⟨hadj a b.1 hab, ha, b.2, hdead⟩
        exact h1.reachable
    · intro hva
      rw [hva] at hv
      exact ha hv

/-! ### Graphs without edges -/

/-- **The conjecture is true for graphs with at least two vertices and no edges.** Both sides are
empty. -/
theorem sigma1_eq_of_edgeless [Finite V] [Nontrivial V] (hadj : ∀ u v, ¬ Γ.graph.Adj u v) :
    Sigma1 Γ.ArtinGroup = ∅ ∧ Γ.conjecturedSigma1 = ∅ := by
  constructor
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨χ, hχ, -, h⟩
    have hrel : ∀ r ∈ Γ.relators, FreeGroup.lift (FreeGroup.of : V → FreeGroup V) r = 1 := by
      rintro r ⟨u, v, huv, -⟩
      exact absurd huv (hadj u v)
    have hp : Function.Surjective (PresentedGroup.toGroup hrel) := by
      rw [← MonoidHom.range_eq_top, eq_top_iff, ← FreeGroup.closure_range_of V,
        Subgroup.closure_le]
      rintro _ ⟨v, rfl⟩
      exact ⟨PresentedGroup.of v, PresentedGroup.toGroup.of hrel⟩
    have hcomp : (FreeGroup.lift fun v => χ (PresentedGroup.of v)).comp
        (PresentedGroup.toGroup hrel) = χ := by
      apply PresentedGroup.ext
      intro v
      rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of, FreeGroup.lift_apply_of]
    have hne : (FreeGroup.lift fun v => χ (PresentedGroup.of v)) ≠ 1 := by
      intro h1
      rw [h1, MonoidHom.one_comp] at hcomp
      exact hχ hcomp.symm
    rw [← hcomp] at h
    exact not_inSigma1_freeGroup _ hne (inSigma1_of_surjective _ hp _ h)
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨χ, hχ, -, hcon, hdom⟩
    obtain ⟨a, ha⟩ := Γ.exists_vertexValue_ne_zero hχ
    obtain ⟨b, hb⟩ := exists_ne a
    by_cases hb0 : Γ.vertexValue χ b = 0
    · obtain ⟨w, hw, -⟩ := hdom b hb0
      exact hadj b w hw
    · have hreach := hcon.coe.preconnected ⟨a, ha⟩ ⟨b, hb0⟩
      rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
      rcases hreach.cases_head with h | ⟨c, hc, -⟩
      · exact hb (congrArg Subtype.val h).symm
      · exact hadj _ _ ((Γ.living χ).adj_sub hc)

end LabelledGraph

end Sigma1Artin
