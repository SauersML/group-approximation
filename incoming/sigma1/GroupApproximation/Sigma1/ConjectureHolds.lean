import GroupApproximation.Sigma1.Artin
import GroupApproximation.Sigma1.Tests
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Two families for which the `Σ¹`-conjecture is true

These are tests of the statement of the conjecture: it is not false for a trivial reason.

* `sigma1_eq_of_complete`: the complete graph with all labels `2`. The Artin group is free abelian,
  and both sides of the conjecture are the whole character sphere.
* `sigma1_eq_of_edgeless`: a graph with at least two vertices and no edges. The Artin group is free,
  and both sides are empty.

The second one uses that `Σ¹` passes to quotients (`inSigma1_of_surjective`).
-/

namespace Sigma1Artin

/-! ### Two general facts -/

/-- If the pullback of `χ` along a surjective homomorphism lies in `Σ¹`, then so does `χ`. -/
theorem inSigma1_of_surjective {G H : Type*} [Group G] [Group H] (p : G →* H)
    (hp : Function.Surjective p) (χ : H →* Multiplicative ℝ) (h : InSigma1 (χ.comp p)) :
    InSigma1 χ := by
  obtain ⟨X, hfin, hgen, hcon⟩ := h
  refine ⟨p '' X, hfin.image p, ?_, ?_⟩
  · rw [← MonoidHom.map_closure, hgen]
    exact Subgroup.map_top_of_surjective p hp
  · rw [connected_iff] at hcon ⊢
    have key : ∀ g, Joined X (χ.comp p) 0 1 g → Joined (p '' X) χ 0 1 (p g) := by
      intro g hj
      induction hj with
      | refl => exact joined_of_eq (map_one p).symm
      | tail _ hs ih =>
        obtain ⟨h1, h2, x, hx, h3⟩ := hs
        refine ih.tail ⟨h1, h2, p x, Set.mem_image_of_mem p hx, ?_⟩
        rcases h3 with h3 | h3
        · exact Or.inl (by rw [← h3, map_mul])
        · exact Or.inr (by rw [h3, map_mul])
    intro k hk
    obtain ⟨g, rfl⟩ := hp k
    exact key g (hcon g hk)

/-- If any two elements of a finitely generated group commute, then all its characters lie
in `Σ¹`. -/
theorem inSigma1_of_commute {G : Type*} [Group G] (hG : Group.FG G)
    (hcomm : ∀ g h : G, g * h = h * g) (χ : G →* Multiplicative ℝ) : InSigma1 χ := by
  have hbot : (Abelianization.of : G →* Abelianization G).ker = ⊥ := by
    rw [Abelianization.ker_of, eq_bot_iff, commutator_def, Subgroup.commutator_le]
    intro g _ h _
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact hcomm g h
  refine inSigma1_of_ker_fg hG Abelianization.of ?_ χ ?_
  · rw [hbot]
    exact Subgroup.FG.bot
  · rw [hbot]
    exact bot_le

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
