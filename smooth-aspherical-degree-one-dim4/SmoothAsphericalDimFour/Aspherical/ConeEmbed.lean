/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Aspherical.ConeSlide
public import SmoothAsphericalDimFour.Aspherical.Conical

/-!
# The complex of a flat subgraph has a conical neighbourhood in `W`

Let `V₁` be a nonempty set of vertices such that the integers of all edges in `V₁` are zero.  Let `φ` be a
linear function on the space of the fan with opposite values `c y > 0` and `- c y` on the two rays of each
pair in `V₁`.  Then the copy of the complex of `V₁` lies in `W`, and it is the core of a conical open
subset of `W` (`Sphere.exists_conical_nbhd`).

The conical space is `S.CoreNbhd V₁ φ`, of `FanCone.lean`.  By `CoreCircle.lean` it is also an open piece
of the product of the circle and a sphere, if a second linear function, independent of `φ`, has opposite
values on these pairs too.  Then a neighbourhood of the complex in `W` can be taken out, and something
else can be put in its place (`Conical.lean`).

The proof slides twice: from the section of the cone to `Theta` (`ConeSlide.lean`), and from the zero
set of `φ` in `Theta` to `W` (`WSlide.lean`).
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace SmoothAsphericalDimFour.Aspherical

open Set Topology

noncomputable section

namespace Sphere

variable {V I : Type} {G : SimpleGraph V} (S : Sphere G I) {V₁ : Set V} {φ : (I → ℝ) →ₗ[ℝ] ℝ}

/-- A point of the complex of `V₁`, as a function on all vertices. -/
theorem exists_extend (ξ : Realization (G.induce V₁)) : ∃ u : V → ℝ,
    (∀ y (hy : y ∈ V₁), u y = ξ.1 ⟨y, hy⟩) ∧ ∀ y ∉ V₁, u y = 0 := by
  classical
  exact ⟨fun y ↦ if h : y ∈ V₁ then ξ.1 ⟨y, h⟩ else 0, fun _ hy ↦ dif_pos hy, fun _ hy ↦ dif_neg hy⟩

theorem ne_zero_of_extend (ξ : Realization (G.induce V₁)) {u : V → ℝ}
    (h1 : ∀ y (hy : y ∈ V₁), u y = ξ.1 ⟨y, hy⟩) : u ≠ 0 := by
  intro h
  have h2 : ∀ y : V₁, ξ.1 y = 0 := fun y ↦ (h1 y.1 y.2).symm.trans (congrFun h y.1)
  have h3 := ξ.2.2.2
  rw [finsum_congr h2, finsum_zero] at h3
  exact zero_ne_one h3

variable [Fintype V]

/-- On the core, the section of the cone is the copy of the complex in `Theta`. -/
theorem section_coreMap
    (hφ : ∀ y ∈ V₁, φ (S.w (S.ι (y, true))) + φ (S.w (S.ι (y, false))) = 0)
    (ξ : Realization (G.induce V₁)) {u : V → ℝ} (h1 : ∀ y (hy : y ∈ V₁), u y = ξ.1 ⟨y, hy⟩)
    (h2 : ∀ y ∉ V₁, u y = 0) : (S.sectionHomeo hφ (S.coreMap hφ ξ)).1 = S.lam u := by
  change (3 / 8 / ‖S.corePart V₁ (S.doubled V₁ ξ.1)‖) • S.doubled V₁ ξ.1 = S.lam u
  rw [S.corePart_doubled V₁]
  refine smul_eq_lam (r := 1 / 2) one_half_pos (ne_zero_of_extend ξ h1) (fun y b ↦ ?_) fun v hv ↦ ?_
  · by_cases hy : y ∈ V₁
    · rw [S.doubled_in V₁ _ hy, h1 y hy]
      ring
    · rw [h2 y hy, mul_zero]
      rcases S.core_cases V₁ (S.ι (y, b)) with ⟨y', hy', b', e⟩ | ⟨-, h⟩
      · have h3 : y' = y := (Prod.ext_iff.1 (S.ι.injective e)).1
        exact absurd (h3 ▸ hy') hy
      · exact h ξ.1
  · rcases S.core_cases V₁ v with ⟨y, -, b, e⟩ | ⟨-, h⟩
    · exact absurd e (hv _)
    · exact h ξ.1

variable [Fintype I] {Γ : Type} [Group Γ] (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ)

/-- **The conical neighbourhood of the complex in `W`.**  The set `V₁` is not empty, the integers of all
edges in `V₁` are zero, and `φ` has opposite values `c y > 0` and `- c y` on the two rays of each pair in
`V₁`. -/
theorem exists_conical_nbhd {c : V → ℝ} (hne : V₁.Nonempty)
    (hl : ∀ y ∈ V₁, ∀ z ∈ V₁, G.Adj y z → γ.zeta l y z = 0)
    (hφ : ∀ y ∈ V₁, 0 < c y ∧ φ (S.w (S.ι (y, true))) = c y ∧ φ (S.w (S.ι (y, false))) = -c y)
    (h0 : ∀ y ∈ V₁, φ (S.w (S.ι (y, true))) + φ (S.w (S.ι (y, false))) = 0) :
    ∃ i : S.CoreNbhd V₁ φ → S.W γ l, IsOpenEmbedding i ∧
      ∀ (ξ : Realization (G.induce V₁)) (u : V → ℝ), (∀ y (hy : y ∈ V₁), u y = ξ.1 ⟨y, hy⟩) →
        (∀ y ∉ V₁, u y = 0) → (i (S.coreMap h0 ξ)).1 = S.lam u := by
  have hc := S.isConical_radius V₁ φ
  obtain ⟨h, hh⟩ : ∃ h, h = S.sectionHomeo h0 := ⟨_, rfl⟩
  have key : ∀ x : S.CoreNbhd V₁ φ, S.radius V₁ φ x ≤ 0 → ∃ u : V → ℝ, (h x).1 = S.lam u ∧
      (∀ w, 0 ≤ u w) ∧ u ≠ 0 ∧ ∀ w, u w ≠ 0 → w ∈ V₁ := fun x hx ↦ by
    have h1 := S.corePart_eq_of_radius V₁ φ (nonpos_iff_eq_zero.1 hx)
    obtain ⟨u, h3, h4⟩ := exists_extend (S.coreProj V₁ x)
    have h5 := S.section_coreMap h0 (S.coreProj V₁ x) h3 h4
    rw [S.coreMap_coreProj h0 h1, ← hh] at h5
    refine ⟨u, h5, fun w ↦ ?_, ne_zero_of_extend _ h3, fun w hw ↦
      Classical.byContradiction fun h ↦ hw (h4 w h)⟩
    by_cases hw : w ∈ V₁
    · rw [h3 w hw]
      exact (S.coreProj V₁ x).2.1.1 _
    · exact (h4 w hw).ge
  have hT : ∀ x : S.CoreNbhd V₁ φ, S.radius V₁ φ x ≤ 0 → (h x).1 ∈ S.Theta := fun x hx ↦ by
    obtain ⟨u, h1, h2, h3, -⟩ := key x hx
    have h4 := (h x).2.1.1
    rw [h1] at h4 ⊢
    exact lam_mem_Theta h4 h2 h3
  have hK : CompactSpace {x : S.CoreNbhd V₁ φ | S.radius V₁ φ x ≤ 0} :=
    isCompact_iff_compactSpace.1 (hc.compact 0)
  have hx₀ : Nonempty {x : S.CoreNbhd V₁ φ | S.radius V₁ φ x ≤ 0} := by
    obtain ⟨y₀, hy₀⟩ := hne
    obtain ⟨x₁, h1⟩ : ∃ x : S.CoreNbhd V₁ φ, S.radius V₁ φ x ≤ 0 :=
      ⟨S.coreMap h0 (vtx (G.induce V₁) ⟨y₀, hy₀⟩), le_of_eq (S.radius_coreMap h0 _)⟩
    exact ⟨⟨x₁, h1⟩⟩
  have c₁ : Continuous fun x : {x : S.CoreNbhd V₁ φ | S.radius V₁ φ x ≤ 0} ↦ h x.1 :=
    h.continuous.comp continuous_subtypeVal
  have c0 : Continuous fun x : {x : S.CoreNbhd V₁ φ | S.radius V₁ φ x ≤ 0} ↦ (h x.1).1 :=
    continuous_subtypeVal.comp c₁
  obtain ⟨e₁, he₁⟩ := S.exists_slide_W γ l hl hφ
    (K := range fun x : {x : S.CoreNbhd V₁ φ | S.radius V₁ φ x ≤ 0} ↦
      (⟨(h x.1).1, hT x.1 x.2⟩ : S.Theta))
    (isCompact_range (c0.subtype_mk _)) (range_nonempty _)
    (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨u, h1, h2, -, h3⟩ := key x.1 x.2
      exact ⟨u, h1, h2, h3⟩)
    (by
      rintro _ ⟨x, rfl⟩
      exact (h x.1).2.1.2)
  obtain ⟨e₂, he₂⟩ := S.exists_slide_cone (V₁ := V₁) (φ := φ)
    (K := range fun x : {x : S.CoreNbhd V₁ φ | S.radius V₁ φ x ≤ 0} ↦
      (⟨(h x.1).1, (h x.1).2.1⟩ : S.kerCone φ))
    (isCompact_range (c0.subtype_mk _)) (range_nonempty _)
    (by
      rintro _ ⟨x, rfl⟩
      exact key x.1 x.2)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : OpenPartialHomeomorph (S.CoreNbhd V₁ φ) (S.W γ l),
      ψ = h.transOpenPartialHomeomorph (e₁.trans e₂).symm := ⟨_, rfl⟩
  have hs : ∀ x : S.CoreNbhd V₁ φ, S.radius V₁ φ x ≤ 0 →
      x ∈ ψ.source ∧ (ψ x : S.U → ℝ) = (h x).1 := fun x hx ↦ by
    obtain ⟨a₁, b₁, s₁, v₁⟩ := he₁ ⟨(h x).1, hT x hx⟩ ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨a₂, b₂, s₂, v₂⟩ := he₂ ⟨(h x).1, (h x).2.1⟩ ⟨⟨x, hx⟩, rfl⟩
    have w₁ : e₁ ⟨(h x).1, a₁⟩ = ⟨(h x).1, b₁⟩ := v₁
    have w₂ : e₂ ⟨(h x).1, b₁⟩ = h x := v₂
    have s₃ : (⟨(h x).1, a₁⟩ : S.W γ l) ∈ (e₁.trans e₂).source := by
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨s₁, ?_⟩
      change e₁ ⟨(h x).1, a₁⟩ ∈ e₂.source
      rw [w₁]
      exact s₂
    have v₃ : (e₁.trans e₂) ⟨(h x).1, a₁⟩ = h x := by
      change e₂ (e₁ ⟨(h x).1, a₁⟩) = h x
      rw [w₁]
      exact w₂
    have t₃ := (e₁.trans e₂).map_source s₃
    have l₃ := (e₁.trans e₂).left_inv s₃
    rw [v₃] at t₃ l₃
    rw [hψ]
    have l₄ := congrArg Subtype.val l₃
    exact ⟨t₃, l₄⟩
  obtain ⟨i, hi, hi'⟩ := hc.exists_openEmbedding ψ fun x hx ↦ (hs x (le_of_eq hx)).1
  refine ⟨i, hi, fun ξ u h1 h2 ↦ ?_⟩
  have h3 := S.radius_coreMap h0 ξ
  rw [hi' _ h3, (hs _ (le_of_eq h3)).2, hh]
  exact S.section_coreMap h0 ξ h1 h2

end Sphere

end

end SmoothAsphericalDimFour.Aspherical
