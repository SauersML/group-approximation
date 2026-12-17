/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.AcyclicCovering
public import AsphericalHopfQuestion.Aspherical.CliqueCover

/-!
# Two descriptions of the covering of a complex of cliques

Let `κ` be a voltage on the full subgraph of `G` on `V₁` with values in the subgroup `P`, the
restriction of the voltage `γ` on `G`.  The covering of the complex of `V₁` with the group `P` has
two descriptions: the space `κ.cliqueAtlas.Total`, whose homology is known, and the complex of the
graph `γ.cover P V₁`, which has the maps to other spaces.

* `Voltage.toCover`: the map from the first to the second.  The point `x` with the group element
  `a` goes to the combination of the vertices `(a⁻¹ * κ.g i y, y)` with the weights `x y`, where `i`
  is a vertex of the support of `x`.
* `Voltage.exists_core_covering`: for a homomorphism `c` from `P` onto `ℤ` with an acyclic kernel,
  the first space is a covering of the infinite cyclic covering of the complex.  This gives the
  hypotheses of `IsConical.exchange_cover` on the core.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open CategoryTheory.Limits Set Topology
open AsphericalHopfQuestion.Construction

noncomputable section

namespace Voltage

variable {V : Type} {G : SimpleGraph V} {Γ : Type} [Group Γ] {γ : Voltage G Γ} {P : Subgroup Γ}
  {V₁ : Set V} (κ : Voltage (G.induce V₁) P)

/-! ## 1. The weights -/

open Classical in
/-- The weight of the vertex `b` of the covering graph. -/
def coverWeight (e : κ.cliqueAtlas.Total) (b : P × V₁) : ℝ :=
  if b.1 = e.val⁻¹ * κ.g (base e.pt) b.2 then e.pt.1 b.2 else 0

variable {κ}

theorem of_coverWeight_ne {e : κ.cliqueAtlas.Total} {b : P × V₁} (h : κ.coverWeight e b ≠ 0) :
    b.1 = e.val⁻¹ * κ.g (base e.pt) b.2 ∧ e.pt.1 b.2 ≠ 0 := by
  unfold coverWeight at h
  by_cases hb : b.1 = e.val⁻¹ * κ.g (base e.pt) b.2
  · rw [if_pos hb] at h
    exact ⟨hb, h⟩
  · rw [if_neg hb] at h
    exact absurd rfl h

/-- The vertex over `y` with the weight of `y`. -/
def coverVertex (e : κ.cliqueAtlas.Total) (y : V₁) : P × V₁ := (e.val⁻¹ * κ.g (base e.pt) y, y)

theorem coverWeight_vertex (e : κ.cliqueAtlas.Total) (y : V₁) :
    κ.coverWeight e (coverVertex e y) = e.pt.1 y := if_pos rfl

theorem eq_coverVertex {e : κ.cliqueAtlas.Total} {b : P × V₁} (h : κ.coverWeight e b ≠ 0) :
    b = coverVertex e b.2 := Prod.ext (of_coverWeight_ne h).1 rfl

theorem coverVertex_injective (e : κ.cliqueAtlas.Total) : Function.Injective (coverVertex e) :=
  fun _ _ h ↦ congrArg Prod.snd h

/-- **The weights on a sheet**: in place of the base vertex one can take any vertex `i`. -/
theorem coverWeight_sheet {e : κ.cliqueAtlas.Total} {i : V₁} (hi : e.pt ∈ openStar (G.induce V₁) i)
    {s : P} (hs : κ.g i (base e.pt) * e.val = s) (b : P × V₁) [Decidable (b.1 = s⁻¹ * κ.g i b.2)] :
    κ.coverWeight e b = if b.1 = s⁻¹ * κ.g i b.2 then e.pt.1 b.2 else 0 := by
  classical
  unfold coverWeight
  by_cases h : e.pt.1 b.2 = 0
  · rw [h, ite_self, ite_self]
  · have h1 : e.val⁻¹ * κ.g (base e.pt) b.2 = s⁻¹ * κ.g i b.2 := by
      rw [← hs, ← κ.g_tri (close_base hi).symm (close_of_ne_zero e.pt.2.1 (base_spec e.pt) h)
        (close_of_ne_zero e.pt.2.1 (ne_of_gt hi) h), mul_inv_rev, mul_assoc,
        inv_mul_cancel_left]
    exact if_congr (by rw [h1]) rfl rfl

theorem continuous_coverWeight : Continuous κ.coverWeight := by
  classical
  refine continuous_pi fun b ↦ continuous_iff_continuousAt.2 fun e ↦ ?_
  obtain ⟨i, hi⟩ := exists_mem_star e.pt
  obtain ⟨s, hs⟩ : ∃ s, κ.g i (base e.pt) * e.val = s := ⟨_, rfl⟩
  have h1 : Continuous fun e' : κ.cliqueAtlas.Total ↦
      if b.1 = s⁻¹ * κ.g i b.2 then e'.pt.1 b.2 else 0 := by
    by_cases hb : b.1 = s⁻¹ * κ.g i b.2
    · have h2 : Continuous fun e' : κ.cliqueAtlas.Total ↦ e'.pt.1 b.2 :=
        (continuous_apply b.2).comp
          (continuous_subtypeVal.comp κ.cliqueAtlas.continuous_proj)
      exact h2.congr fun e' ↦ (if_pos hb).symm
    · exact continuous_const.congr fun e' ↦ (if_neg hb).symm
  refine h1.continuousAt.congr
    (Filter.eventually_of_mem ((κ.cliqueAtlas.isOpen_sheet i s).mem_nhds ⟨hi, hs⟩) ?_)
  rintro e' ⟨h2, h3⟩
  exact (coverWeight_sheet h2 h3 b).symm

/-- **The action of `P`** moves the weights. -/
theorem coverWeight_smul (a b : P) (y : V₁) (e : κ.cliqueAtlas.Total) :
    κ.coverWeight (a • e) (a * b, y) = κ.coverWeight e (b, y) := by
  classical
  have h1 : a * b = (e.val * a⁻¹)⁻¹ * κ.g (base e.pt) y ↔ b = e.val⁻¹ * κ.g (base e.pt) y := by
    rw [mul_inv_rev, inv_inv, mul_assoc, mul_right_inj]
  unfold coverWeight
  exact if_congr h1 rfl rfl

/-- The sum over the vertices above one vertex. -/
theorem push_coverWeight (e : κ.cliqueAtlas.Total) (y : V₁) :
    push (κ.coverWeight e) (y : V) = e.pt.1 y := by
  refine (finsum_eq_single (fun a : {a : P × V₁ // (a.2 : V) = y} ↦ κ.coverWeight e a.1)
    ⟨coverVertex e y, rfl⟩ fun a ha ↦ ?_).trans (coverWeight_vertex e y)
  by_contra h
  have h1 := eq_coverVertex h
  have h2 : a.1.2 = y := Subtype.ext a.2
  rw [h2] at h1
  exact ha (Subtype.ext h1)

theorem push_coverWeight_of_notMem (e : κ.cliqueAtlas.Total) {y : V} (hy : y ∉ V₁) :
    push (κ.coverWeight e) y = 0 := by
  haveI : IsEmpty {a : P × V₁ // (a.2 : V) = y} := ⟨fun a ↦ hy (a.2 ▸ a.1.2.2)⟩
  exact finsum_of_isEmpty _

/-! ## 2. The map -/

theorem coverWeight_mem [Finite V₁]
    (hκ : ∀ y z, (G.induce V₁).Adj y z → (κ.g y z : Γ) = γ.g y z) (e : κ.cliqueAtlas.Total) :
    κ.coverWeight e ∈ Realization (γ.cover P V₁) := by
  refine ⟨⟨fun b ↦ ?_, fun b b' hb hadj ↦ ?_⟩, ?_, ?_⟩
  · by_cases h : κ.coverWeight e b = 0
    · exact h.ge
    · rw [eq_coverVertex h, coverWeight_vertex]
      exact e.pt.2.1.1 _
  · by_contra h
    rw [not_or] at h
    obtain ⟨h1, h2⟩ := of_coverWeight_ne h.1
    obtain ⟨h3, h4⟩ := of_coverWeight_ne h.2
    rcases close_of_ne_zero e.pt.2.1 h2 h4 with h5 | h5
    · exact hb (Prod.ext (by rw [h1, h3, h5]) h5)
    · have h6 : b'.1 = b.1 * κ.g b.2 b'.2 := by
        rw [h1, h3, mul_assoc, κ.g_tri (close_of_ne_zero e.pt.2.1 (base_spec e.pt) h2) (Or.inr h5)
          (close_of_ne_zero e.pt.2.1 (base_spec e.pt) h4)]
      refine hadj ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hb, Or.inl ⟨h5, ?_⟩⟩)
      rw [h6, Subgroup.coe_mul, hκ _ _ h5]
  · exact (finite_range (coverVertex e)).subset fun b hb ↦ ⟨b.2, (eq_coverVertex hb).symm⟩
  · have h1 : ∑ᶠ b, κ.coverWeight e b = ∑ᶠ b ∈ range (coverVertex e), κ.coverWeight e b :=
      (finsum_mem_univ _).symm.trans (finsum_mem_inter_support_eq' _ _ _ fun b hb ↦
        ⟨fun _ ↦ ⟨b.2, (eq_coverVertex hb).symm⟩, fun _ ↦ mem_univ b⟩)
    rw [h1, finsum_mem_range (coverVertex_injective e)]
    exact (finsum_congr fun y ↦ coverWeight_vertex e y).trans e.pt.2.2.2

/-- **The map from the space `Total` to the complex of the covering graph.** -/
def toCover [Finite V₁] (hκ : ∀ y z, (G.induce V₁).Adj y z → (κ.g y z : Γ) = γ.g y z) :
    C(κ.cliqueAtlas.Total, Realization (γ.cover P V₁)) :=
  ⟨fun e ↦ ⟨κ.coverWeight e, coverWeight_mem hκ e⟩, continuous_coverWeight.subtype_mk _⟩

/-! ## 3. The coverings of the core -/

/-- **The coverings of the core.**  Let the complex of `V₁` be aspherical with the group `P`, and
let `c` be a homomorphism from `P` onto `ℤ` with an acyclic kernel.  Then there are a map `u` from
the complex to the circle and a map `π` from the universal covering to the infinite cyclic covering
that belongs to `u`, such that `π` is the quotient map by the kernel of `c`.  The infinite cyclic
covering has no homology in positive degrees. -/
theorem exists_core_covering [Fintype V₁] [Nonempty V₁] (h₁ : κ.transport.Full)
    (h₂ : κ.transport.Faithful) (h₃ : IsAsph (Realization (G.induce V₁)))
    {c : P →* Multiplicative ℤ} (hc : Function.Surjective c)
    (hker : IsAcyclicRep (Rep.trivial ℤ c.ker ℤ)) :
    ∃ (u : C(Realization (G.induce V₁), Circle))
      (π : C(κ.cliqueAtlas.Total, unroll (graphOver u))), IsQuotientMap π ∧
        (∀ e, (π e).1.2 = e.pt) ∧ (∀ (a : P) e, π (a • e) = c a • π e) ∧
        (∀ e e', π e = π e' → ∃ a, c a = 1 ∧ a • e' = e) ∧
        PathConnectedSpace κ.cliqueAtlas.Total ∧
          ∀ i : ℕ, 0 < i → IsZero (Homology i (unroll (graphOver u))) := by
  have hE := κ.isWeakPoint_total h₁ h₂ h₃
  have hp := κ.cliqueAtlas.isQuotientCoveringMap
  have hq := unr_covering hp (κ.continuous_windHeight c) (κ.exp_windHeight c)
    (κ.windHeight_smul c) (hc _)
  obtain ⟨-, h4⟩ := unr_acyclic hp (κ.continuous_windHeight c) (κ.exp_windHeight c)
    (κ.windHeight_smul c) (hc _) hE hker
  haveI := hE.simplyConnected
  refine ⟨⟨κ.windMap c, κ.continuous_windMap c⟩,
    ⟨unrMap (κ.exp_windHeight c), hq.continuous⟩, hq.toIsQuotientMap, fun _ ↦ rfl, fun a e ↦ ?_,
    fun e e' h ↦ ?_, inferInstance, h4⟩
  · exact Subtype.ext (Prod.ext (κ.windHeight_smul c a e) rfl)
  · obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.1 (hq.apply_eq_iff_mem_orbit.1 h)
    exact ⟨a.1, MonoidHom.mem_ker.1 a.2, ha⟩

end Voltage

end

end AsphericalHopfQuestion.Aspherical
