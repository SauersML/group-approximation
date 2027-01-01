/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Smooth.Glue
public import SmoothAsphericalDimFour.Aspherical.Conical

/-!
# The exchange of smooth manifolds is smooth

`IsConical.Exchange` glues `W` without the core and `T` without the core along `O` without the core, by
the flip `x ↦ ρ(x)⁻² • x`.  If `W` and `T` are smooth manifolds, the two embeddings of `O` are smooth
embeddings for one smooth structure of `O`, and the flip is smooth away from the core, then the new space
is a smooth manifold (`exists_isManifold_exchange`).
-/

@[expose] public section

open Set Topology Filter
open scoped Manifold ContDiff NNReal

noncomputable section

namespace SmoothAsphericalDimFour.Smooth

open SmoothAsphericalDimFour.Aspherical SmoothAsphericalDimFour.Aspherical.IsConical

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {O : Type*} {W T : Type u} [TopologicalSpace O] [MulAction ℝ≥0 O] [TopologicalSpace W] [TopologicalSpace T]
  [ChartedSpace E O] [ChartedSpace E W] [ChartedSpace E T]
  [IsManifold 𝓘(ℝ, E) ∞ W] [IsManifold 𝓘(ℝ, E) ∞ T]
  {ρ : O → ℝ≥0} {i : O → W} {i' : O → T}

/-- An open embedding of manifolds that is smooth in both directions. -/
structure IsSmoothOpenEmbedding (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O W : Type*} [TopologicalSpace O] [TopologicalSpace W] [ChartedSpace E O] [ChartedSpace E W]
    (i : O → W) : Prop where
  isOpenEmbedding : IsOpenEmbedding i
  smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ i
  smooth_inv : ∃ j : W → O, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j (range i) ∧ ∀ x, j (i x) = x

/-- The two open pieces, as one family. -/
def TwoPieces (P Q : Type u) : Bool → Type u
  | true => P
  | false => Q

instance (P Q : Type u) [TopologicalSpace P] [TopologicalSpace Q] :
    ∀ b, TopologicalSpace (TwoPieces P Q b)
  | true => inferInstanceAs (TopologicalSpace P)
  | false => inferInstanceAs (TopologicalSpace Q)

instance (E : Type*) [TopologicalSpace E] (P Q : Type u) [TopologicalSpace P] [TopologicalSpace Q]
    [ChartedSpace E P] [ChartedSpace E Q] : ∀ b, ChartedSpace E (TwoPieces P Q b)
  | true => inferInstanceAs (ChartedSpace E P)
  | false => inferInstanceAs (ChartedSpace E Q)

instance (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (P Q : Type u) [TopologicalSpace P]
    [TopologicalSpace Q] [ChartedSpace E P] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ P]
    [IsManifold 𝓘(ℝ, E) ∞ Q] : ∀ b, IsManifold 𝓘(ℝ, E) ∞ (TwoPieces P Q b)
  | true => inferInstanceAs (IsManifold 𝓘(ℝ, E) ∞ P)
  | false => inferInstanceAs (IsManifold 𝓘(ℝ, E) ∞ Q)

theorem exists_isManifold_exchange [T2Space W] [T2Space T] (h : IsConical ρ)
    (hi : IsSmoothOpenEmbedding E i) (hi' : IsSmoothOpenEmbedding E i')
    (hflip : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : O => (ρ x)⁻¹ ^ 2 • x) {x | ρ x ≠ 0}) :
    ∃ _ : ChartedSpace E
        (h.Exchange hi.isOpenEmbedding.injective hi'.isOpenEmbedding.injective),
      IsManifold 𝓘(ℝ, E) ∞
        (h.Exchange hi.isOpenEmbedding.injective hi'.isOpenEmbedding.injective) := by
  set hinj := hi.isOpenEmbedding.injective with hhinj
  set hinj' := hi'.isOpenEmbedding.injective with hhinj'
  -- the two pieces as open subsets
  let A : TopologicalSpace.Opens W := ⟨(i '' {x | ρ x = 0})ᶜ,
    (h.isCompact_core.image hi.isOpenEmbedding.continuous).isClosed.isOpen_compl⟩
  let B : TopologicalSpace.Opens T := ⟨(i' '' {x | ρ x = 0})ᶜ,
    (h.isCompact_core.image hi'.isOpenEmbedding.continuous).isClosed.isOpen_compl⟩
  let M : Bool → Type u := TwoPieces A B
  let ι : ∀ b, M b → h.Exchange hinj hinj' := fun b => by
    cases b
    · exact h.new hinj hinj'
    · exact h.old hinj hinj'
  have hι : ∀ b, IsOpenEmbedding (ι b) := fun b => by
    cases b
    · exact h.isOpenEmbedding_new hi.isOpenEmbedding hi'.isOpenEmbedding
    · exact h.isOpenEmbedding_old hi.isOpenEmbedding hi'.isOpenEmbedding
  -- the change of coordinates, in either direction
  have key : ∀ {U V : Type _} [TopologicalSpace U] [TopologicalSpace V] [ChartedSpace E U]
      [ChartedSpace E V] [IsManifold 𝓘(ℝ, E) ∞ U] [IsManifold 𝓘(ℝ, E) ∞ V]
      (a : O → U) (b : O → V) (ha : IsSmoothOpenEmbedding E a) (hb : IsSmoothOpenEmbedding E b)
      (P : TopologicalSpace.Opens U) (Q : TopologicalSpace.Opens V)
      (x : P) (r : Rim ρ), a r.1 = x.1 → ∀ y₀ : Q, y₀.1 = b (h.flip r).1 →
      (∀ z : Rim ρ, a z.1 ∈ P ∧ b (h.flip z).1 ∈ Q) →
      ∃ g : P → Q, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g x ∧
        ∀ᶠ x' in 𝓝 x, ∃ z : Rim ρ, a z.1 = x'.1 ∧ (g x').1 = b (h.flip z).1 := by
    intro U V _ _ _ _ _ _ a b ha hb P Q x r hr y₀ _ hmem
    obtain ⟨j, hj, hja⟩ := ha.smooth_inv
    classical
    set G : U → V := fun u => b ((fun z : O => (ρ z)⁻¹ ^ 2 • z) (j u)) with hG
    set S : Set U := a '' {z | ρ z ≠ 0} with hS
    have hSo : IsOpen S :=
      ha.isOpenEmbedding.isOpenMap _ (isOpen_ne_fun h.continuous continuous_const)
    have hxS : x.1 ∈ S := ⟨r.1, r.2, hr⟩
    have hGs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ G S := by
      have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j S := hj.mono (image_subset_range _ _)
      have h2 : MapsTo j S {z | ρ z ≠ 0} := by
        rintro _ ⟨z, hz, rfl⟩
        rwa [hja]
      exact hb.smooth.comp_contMDiffOn (hflip.comp h1 h2)
    have hQ : ∀ x' : P, x'.1 ∈ S → G x'.1 ∈ Q := by
      rintro x' ⟨z, hz, e⟩
      have h1 := (hmem ⟨z, hz⟩).2
      change b ((ρ (j x'.1))⁻¹ ^ 2 • j x'.1) ∈ Q
      rw [← e, hja]
      exact h1
    set g : P → Q := fun x' => if hx' : x'.1 ∈ S then ⟨G x'.1, hQ x' hx'⟩ else y₀ with hg
    have hev : ∀ᶠ x' : P in 𝓝 x, x'.1 ∈ S :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (hSo.mem_nhds hxS)
    refine ⟨g, ?_, ?_⟩
    · have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Subtype.val ∘ g) x := by
        have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x' : P => G x'.1) x :=
          (hGs.contMDiffAt (hSo.mem_nhds hxS)).comp x contMDiff_subtypeVal.contMDiffAt
        refine h2.congr_of_eventuallyEq ?_
        filter_upwards [hev] with x' hx'
        simp only [hg, Function.comp_apply, dif_pos hx']
      exact (ContMDiffAt.subtypeVal_comp_iff Q g x).1 h1
    · filter_upwards [hev] with x' hx'
      obtain ⟨z, hz, e⟩ := hx'
      refine ⟨⟨z, hz⟩, e, ?_⟩
      have hx'' : x'.1 ∈ S := ⟨z, hz, e⟩
      simp only [hg, dif_pos hx'']
      change b ((ρ (j x'.1))⁻¹ ^ 2 • j x'.1) = _
      rw [← e, hja]
      rfl
  have hA : ∀ z : Rim ρ, i z.1 ∈ A := fun z => (rimMap hinj z).2
  have hB : ∀ z : Rim ρ, i' z.1 ∈ B := fun z => (rimMap hinj' z).2
  have glued : ∀ (x : A) (y : B), h.old hinj hinj' x = h.new hinj hinj' y ↔
      ∃ z : Rim ρ, i z.1 = x.1 ∧ i' (h.flip z).1 = y.1 := by
    intro x y
    refine (Glued.left_eq_right _ _).trans (exists_congr fun z => and_congr ?_ ?_)
    · exact Subtype.ext_iff
    · exact Subtype.ext_iff
  refine exists_isManifold_of_cover ι hι (fun z => ?_) fun k l x y hxy => ?_
  · rcases Glued.exists_rep _ _ z with ⟨a, ha⟩ | ⟨b, hb⟩
    · exact ⟨true, a, ha⟩
    · exact ⟨false, b, hb⟩
  · cases k <;> cases l
    · refine ⟨id, contMDiffAt_id, Eventually.of_forall fun _ => rfl⟩
    · obtain ⟨z, h1, h2⟩ := (glued y x).1 hxy.symm
      have hz' : i' (h.flip z).1 = x.1 := h2
      have e : i (h.flip (h.flip z)).1 = i z.1 := by
        have : h.flip (h.flip z) = z := Subtype.ext (h.flip_flip z)
        rw [this]
      obtain ⟨g, hg, hev⟩ := key i' i hi' hi B A x (h.flip z) hz' y (by rw [e, h1])
        fun w => ⟨hB w, hA (h.flip w)⟩
      refine ⟨g, hg, ?_⟩
      filter_upwards [hev] with x' hx'
      obtain ⟨w, hw1, hw2⟩ := hx'
      refine (glued (g x') x').2 ⟨h.flip w, hw2.symm, ?_⟩
      have : h.flip (h.flip w) = w := Subtype.ext (h.flip_flip w)
      rw [this]
      exact hw1
    · obtain ⟨z, h1, h2⟩ := (glued x y).1 hxy
      obtain ⟨g, hg, hev⟩ := key i i' hi hi' A B x z h1 y h2.symm fun w => ⟨hA w, hB (h.flip w)⟩
      refine ⟨g, hg, ?_⟩
      filter_upwards [hev] with x' hx'
      exact ((glued x' (g x')).2 (by
        obtain ⟨w, hw1, hw2⟩ := hx'
        exact ⟨w, hw1, hw2.symm⟩)).symm
    · refine ⟨id, contMDiffAt_id, Eventually.of_forall fun _ => rfl⟩

end SmoothAsphericalDimFour.Smooth
