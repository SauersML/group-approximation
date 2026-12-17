/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.ConicalSphere
public import AsphericalHopfQuestion.Aspherical.CoreLift
public import AsphericalHopfQuestion.Aspherical.CoreSplit

/-!
# The core of the exchange

The core is the complex of the cliques in a set `V₁` of vertices, on which the group is `P`.  This
file gives the data about the core in `IsConical.exchange_cover`.

* `Sphere.coreMap_coreProj_eq_smul`: the retraction of the conical space to the core is the
  multiplication by `0`.
* `Sphere.exists_core`: the covering `L` of the core with the group `P`, its map to the infinite
  cyclic covering, and its map to the covering `E` of `W`.
* `Sphere.exists_circle_piece`: the conical space is an open part of `Circle × S` for a sphere `S`,
  and the core has a given angle.  The infinite cyclic covering of the complement of the core is
  simply connected and has no homology in positive degrees.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open CategoryTheory.Limits Set Topology
open AsphericalHopfQuestion.Construction
open scoped NNReal

noncomputable section

namespace Sphere

variable {V : Type} [Fintype V] {G : SimpleGraph V} {V₁ : Set V}

/-- **The retraction to the core is the multiplication by `0`.** -/
theorem coreMap_coreProj_eq_smul {I : Type} [Fintype I] (S : Sphere G I) {φ : (I → ℝ) →ₗ[ℝ] ℝ}
    (hφ : ∀ y ∈ V₁, φ (S.w (S.ι (y, true))) + φ (S.w (S.ι (y, false))) = 0)
    (x : S.CoreNbhd V₁ φ) : S.coreMap hφ (S.coreProj V₁ x) = (0 : ℝ≥0) • x := by
  have h := S.isConical_radius V₁ φ
  have h1 : S.radius V₁ φ ((0 : ℝ≥0) • x) = 0 := by rw [h.smul, zero_mul]
  have h2 : ∀ y ∈ V₁, S.pairMin ((0 : ℝ≥0) • x).1 y = S.pairMin x.1 y := fun y hy ↦ by
    rw [← S.corePart_in _ hy true, S.smul_val, S.corePart_dilate V₁ (0 : ℝ≥0).coe_nonneg,
      S.corePart_in _ hy true]
  have h3 : S.coreProj V₁ ((0 : ℝ≥0) • x) = S.coreProj V₁ x :=
    Subtype.ext (funext fun y ↦ congrArg (2 * ·) (h2 y y.2))
  rw [← h3]
  exact S.coreMap_coreProj hφ (S.corePart_eq_of_radius V₁ φ h1)

/-- **The coverings of the core, and the lift to the covering of `W`.**

* The voltage `κ` on `V₁` with values in `P` is the restriction of `γ`; the complex of `V₁` is
  aspherical, and `P` is its group by `κ`.  The homomorphism `c` from `P` onto `ℤ` has an acyclic
  kernel.
* `q` is a map from the complex of the covering graph to `E`, over the copy of the complex in `W`,
  and `α : P → N` is the homomorphism that belongs to it.

Then there are a map `u` from the complex to the circle and a covering `L` of the complex, with maps
`π` to the infinite cyclic covering that belongs to `u` and `l` to `E`, as in
`IsConical.exchange_cover`. -/
theorem exists_core {I Γ E N : Type} [Group Γ] [TopologicalSpace E] [Group N] [MulAction N E]
    (S : Sphere G I) {W : Set (S.U → ℝ)} {p : E → W} {γ : Voltage G Γ} {P : Subgroup Γ}
    (hne : V₁.Nonempty) {κ : Voltage (G.induce V₁) P}
    (hκ : ∀ y z, (G.induce V₁).Adj y z → (κ.g y z : Γ) = γ.g y z) (h₁ : κ.transport.Full)
    (h₂ : κ.transport.Faithful) (h₃ : IsAsph (Realization (G.induce V₁)))
    {c : P →* Multiplicative ℤ} (hc : Function.Surjective c)
    (hker : IsAcyclicRep (Rep.trivial ℤ c.ker ℤ)) {α : P →* N}
    {q : C(Realization (γ.cover P V₁), E)} (hq : ∀ ξ, (p (q ξ)).1 = S.lam (Voltage.push ξ.1))
    (hqa : ∀ (a : P) (ξ ξ' : Realization (γ.cover P V₁)),
      (∀ b : P × V₁, ξ'.1 (a * b.1, b.2) = ξ.1 b) → q ξ' = α a • q ξ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (_ : MulAction P L)
      (u : C(Realization (G.induce V₁), Circle)) (π : C(L, unroll (graphOver u))) (l : C(L, E)),
      PathConnectedSpace L ∧ IsQuotientMap π ∧ (∀ (a : P) z, π (a • z) = c a • π z) ∧
        (∀ z z', π z = π z' → ∃ a, c a = 1 ∧ a • z' = z) ∧
        (∀ (a : P) z, l (a • z) = α a • l z) ∧
        (∀ z (f : V → ℝ), (∀ y (hy : y ∈ V₁), f y = (π z).1.2.1 ⟨y, hy⟩) →
          (∀ y ∉ V₁, f y = 0) → (p (l z)).1 = S.lam f) ∧
          ∀ i : ℕ, 0 < i → IsZero (Homology i (unroll (graphOver u))) := by
  classical
  haveI := hne.to_subtype
  obtain ⟨u, π, hπ, hπ1, hπA, hπ', hL, hX⟩ := Voltage.exists_core_covering h₁ h₂ h₃ hc hker
  refine ⟨κ.cliqueAtlas.Total, inferInstance, inferInstance, u, π, q.comp (Voltage.toCover hκ), hL,
    hπ, hπA, hπ', fun a z ↦ hqa a (Voltage.toCover hκ z) (Voltage.toCover hκ (a • z)) fun b ↦
      Voltage.coverWeight_smul a b.1 b.2 z,
    fun z f h4 h5 ↦ ?_, hX⟩
  refine (hq (Voltage.toCover hκ z)).trans (congrArg S.lam (funext fun y ↦ ?_))
  by_cases hy : y ∈ V₁
  · rw [h4 y hy, hπ1]
    exact Voltage.push_coverWeight z ⟨y, hy⟩
  · rw [h5 y hy]
    exact Voltage.push_coverWeight_of_notMem z hy

/-- **The conical space as an open part of `Circle × S`.**  The angle of the core is a given map `u`
to the circle.  If the infinite cyclic covering that belongs to `u` is path connected and has no
homology in positive degrees, then that of the complement of the core is simply connected and has
no homology in positive degrees. -/
theorem exists_circle_piece [DecidableEq V] {m : ℕ} {S : Sphere G ((V × Bool) ⊕ Fin (m + 4))}
    (hS : S.IsUnit) (hne : V₁.Nonempty) (u : C(Realization (G.induce V₁), Circle))
    [PathConnectedSpace (unroll (graphOver u))]
    (hX : ∀ i : ℕ, 0 < i → IsZero (Homology i (unroll (graphOver u)))) :
    ∃ i' : S.CoreNbhd V₁ (pairForm V (m + 4)) → Circle ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * Fintype.card V + m + 2))) 1,
      IsOpenEmbedding i' ∧ (∀ ξ, (i' (S.coreMap (hS.pairForm_add V₁) ξ)).1 = u ξ) ∧
      SimplyConnectedSpace (IsConical.NewCover i' (S.radius V₁ (pairForm V (m + 4)))) ∧
      (∀ i : ℕ, 0 < i → IsZero (Homology i
        (IsConical.NewCover i' (S.radius V₁ (pairForm V (m + 4)))))) ∧
      SimplyConnectedSpace
        (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * Fintype.card V + m + 2))) 1) := by
  classical
  haveI := hne.to_subtype
  obtain ⟨j', i', -, hi', hij, f, g, a, b, s, hfa, hfb, hga, hgb, hfg, hfs, hgs, hs⟩ :=
    exists_circle_side hS hne u.continuous
  have h0 := hS.pairForm_add V₁
  have h := S.isConical_radius V₁ (pairForm V (m + 4))
  -- the core in `Circle × S`
  have hcore : i' '' {x | S.radius V₁ (pairForm V (m + 4)) x = 0} = range (i' ∘ S.coreMap h0) := by
    rw [range_comp, S.range_coreMap]
  have hret : IsEuclideanRetract (i' '' {x | S.radius V₁ (pairForm V (m + 4)) x = 0}) := by
    rw [hcore]
    exact (isEuclideanRetract_realization (G.induce V₁)).of_homeomorph
      (hi'.isEmbedding.comp (S.isEmbedding_coreMap h0)).toHomeomorph
  have hs' : ((1 : Circle), s) ∉ i' '' {x | S.radius V₁ (pairForm V (m + 4)) x = 0} := by
    rw [hcore]
    rintro ⟨ξ, hξ⟩
    exact hs ⟨ξ, congrArg Prod.snd ((hij ξ).symm.trans hξ)⟩
  have hf : ∀ ξ, f (i' (S.coreMap h0 ξ)).2.1 = 0 := fun ξ ↦ by
    rw [hij]
    exact (hfg ξ).1
  have hg : ∀ ξ, g (i' (S.coreMap h0 ξ)).2.1 = 0 := fun ξ ↦ by
    rw [hij]
    exact (hfg ξ).2
  obtain ⟨h1, h2⟩ := h.acyclic_newCover hi' (j := ⟨S.coreMap h0, S.continuous_coreMap h0⟩)
    (r := ⟨S.coreProj V₁, S.continuous_coreProj V₁⟩) (u := u) (S.coreMap_coreProj_eq_smul h0)
    (S.coreProj_coreMap h0) (fun ξ ↦ congrArg Prod.fst (hij ξ)) hret hX f g a b hfa hfb hga hgb
    hf hg (y := (1, s)) hfs hgs hs'
  exact ⟨i', hi', fun ξ ↦ congrArg Prod.fst (hij ξ), h1, h2,
    simplyConnectedSpace_prod_sphere f g a b hfa hfb hga hgb hfs hgs⟩

end Sphere

end

end AsphericalHopfQuestion.Aspherical
