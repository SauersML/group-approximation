/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Support

/-!
# `Θ_R` under a symmetry of the cells

The first half of lemma L5 of `DESIGN-P7.md`: `Θ` is carried along by a bijection `ρ` of the cells
and a bijection `τ` of the walls which keep the plaquette counts, the allowed groups, the excess and
the factors of the feet.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas Finset PolymerGas PolymerGas.Interaction
open Contours (Site)
open ColdIsing.Frame (IsAllowed Sizes groupExcess)

variable {k H L M Rm : ℕ} {g g' : Cell k → ℤ} {Q : Finset (Site k)} {b₀ b₀' : Cell k → Col}
  {S : Finset (Cell k → Col)} {β : ℝ}

/-- What a symmetry has to keep. -/
structure WallSym (H M : ℕ) (β : ℝ) (Q : Finset (Site k)) (b₀ b₀' : Cell k → Col)
    (S : Finset (Cell k → Col)) where
  ρ : Site k ≃ Site k
  τ : (Cell k → Col) ≃ (Cell k → Col)
  flat : τ flatB = flatB
  plaqs : ∀ (b : Cell k → Col) u, Groups.plaqs (τ b) (ρ u) = Groups.plaqs b u
  plaqs_base : ∀ u, Groups.plaqs b₀' (ρ u) = Groups.plaqs b₀ u
  gap : ∀ u v, Groups.gap (ρ u) (ρ v) = Groups.gap u v
  dist : ∀ u v : Site k, dist (ρ u) (ρ v) = dist u v
  support : ∀ b : Cell k → Col, IsStandard b → ∀ u,
    ρ u ∈ Groups.support (τ b) ↔ u ∈ Groups.support b
  allowed : ∀ G : Finset (Cell k → Col),
    IsAllowed (Q.image ρ) M (G.image τ) ↔ IsAllowed Q M G
  excess : ∀ G : Finset (Cell k → Col), groupExcess (G.image τ) = groupExcess G
  phi : Phi (Q.image ρ) H = (Phi Q H).image (image ρ)
  fval : ∀ T, Admissible Q M b₀ S T → ∀ F ∈ Phi Q H,
    fC H (Q.image ρ) β b₀' (S.image τ) (F.image ρ) (T.image (image τ)) = fC H Q β b₀ S F T
  fval_flat : ∀ T, Admissible Q M (flatB : Cell k → Col) ∅ T → ∀ F ∈ Phi Q H,
    fC H (Q.image ρ) β flatB ∅ (F.image ρ) (T.image (image τ)) = fC H Q β flatB ∅ F T

namespace WallSym

variable (σ : WallSym H M β Q b₀ b₀' S)

/-- The image of a group. -/
noncomputable def grp : Finset (Cell k → Col) ≃ Finset (Cell k → Col) := σ.τ.finsetCongr

/-- The image of a foot. -/
noncomputable def foot' : Finset (Site k) ≃ Finset (Site k) := σ.ρ.finsetCongr

theorem grp_apply (G : Finset (Cell k → Col)) : σ.grp G = G.image σ.τ := by
  rw [grp, Equiv.finsetCongr_apply, map_eq_image]
  rfl

theorem foot_apply (F : Finset (Site k)) : σ.foot' F = F.image σ.ρ := by
  rw [foot', Equiv.finsetCongr_apply, map_eq_image]
  rfl

theorem load_grp (G : Finset (Cell k → Col)) (u : Site k) :
    Groups.load Groups.plaqs (σ.grp G) (σ.ρ u) = Groups.load Groups.plaqs G u := by
  unfold Groups.load
  rw [grp_apply, sum_image σ.τ.injective.injOn]
  exact sum_congr rfl fun b _ ↦ σ.plaqs b u

/-- Two sets of walls whose plaquette counts correspond are far apart at the same time. -/
theorem farApart_of {A B A' B' : Finset (Cell k → Col)} (f f' : (Cell k → Col) → (Cell k → Col))
    (hA : A' = A.image f) (hB : B' = B.image f') (iA : Set.InjOn f A) (iB : Set.InjOn f' B)
    (pA : ∀ b ∈ A, ∀ u, Groups.plaqs (f b) (σ.ρ u) = Groups.plaqs b u)
    (pB : ∀ b ∈ B, ∀ u, Groups.plaqs (f' b) (σ.ρ u) = Groups.plaqs b u) :
    Groups.FarApart Groups.plaqs (Groups.root k) A' B' ↔
      Groups.FarApart Groups.plaqs (Groups.root k) A B := by
  have lA : ∀ u, Groups.load Groups.plaqs A' (σ.ρ u) = Groups.load Groups.plaqs A u := by
    intro u
    unfold Groups.load
    rw [hA, sum_image iA]
    exact sum_congr rfl fun b hb ↦ pA b hb u
  have lB : ∀ u, Groups.load Groups.plaqs B' (σ.ρ u) = Groups.load Groups.plaqs B u := by
    intro u
    unfold Groups.load
    rw [hB, sum_image iB]
    exact sum_congr rfl fun b hb ↦ pB b hb u
  constructor
  · intro h b hb b' hb' u u' hu hu'
    have := h (f b) (hA ▸ mem_image_of_mem _ hb) (f' b') (hB ▸ mem_image_of_mem _ hb')
      (σ.ρ u) (σ.ρ u') (by rwa [pA b hb]) (by rwa [pB b' hb'])
    rwa [lA, lB, σ.dist] at this
  · intro h c hc c' hc' u u' hu hu'
    rw [hA] at hc
    rw [hB] at hc'
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hc
    obtain ⟨b', hb', rfl⟩ := mem_image.1 hc'
    obtain ⟨v, rfl⟩ := σ.ρ.surjective u
    obtain ⟨v', rfl⟩ := σ.ρ.surjective u'
    rw [pA b hb] at hu
    rw [pB b' hb'] at hu'
    rw [lA, lB, σ.dist]
    exact h b hb b' hb' v v' hu hu'

theorem farApart_grp (G G' : Finset (Cell k → Col)) :
    Groups.FarApart Groups.plaqs (Groups.root k) (σ.grp G) (σ.grp G') ↔
      Groups.FarApart Groups.plaqs (Groups.root k) G G' :=
  σ.farApart_of σ.τ σ.τ (σ.grp_apply G) (σ.grp_apply G') σ.τ.injective.injOn
    σ.τ.injective.injOn (fun b _ u ↦ σ.plaqs b u) fun b _ u ↦ σ.plaqs b u

theorem close_grp (G G' : Finset (Cell k → Col)) : Close (σ.grp G) (σ.grp G') ↔ Close G G' :=
  not_congr (σ.farApart_grp G G')

theorem thick_grp {G : Finset (Cell k → Col)} (hG : ∀ b ∈ G, IsStandard b) :
    thick (σ.grp G) = (thick G).image σ.ρ := by
  have hc : cells (σ.grp G) = (cells G).image σ.ρ := by
    ext y
    obtain ⟨u, rfl⟩ := σ.ρ.surjective y
    rw [σ.ρ.injective.mem_finset_image]
    unfold cells
    rw [grp_apply, mem_biUnion, mem_biUnion]
    constructor
    · rintro ⟨c, hc, h⟩
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hc
      exact ⟨b, hb, (σ.support b (hG b hb) u).1 h⟩
    · rintro ⟨b, hb, h⟩
      exact ⟨_, mem_image_of_mem _ hb, (σ.support b (hG b hb) u).2 h⟩
  ext y
  obtain ⟨u, rfl⟩ := σ.ρ.surjective y
  rw [σ.ρ.injective.mem_finset_image]
  unfold thick
  rw [hc, image_biUnion, mem_biUnion, mem_biUnion]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [Groups.mem_cube, Groups.mem_cube, σ.gap]

theorem meets_grp {G : Finset (Cell k → Col)} (hG : ∀ b ∈ G, IsStandard b)
    (F : Finset (Site k)) : Meets (σ.foot' F) (σ.grp G) ↔ Meets F G := by
  unfold Meets
  rw [σ.thick_grp hG, foot_apply, disjoint_image σ.ρ.injective]

theorem fat_grp {G : Finset (Cell k → Col)} (hG : ∀ b ∈ G, IsStandard b) :
    Groups.fat Groups.plaqs (Groups.root k) Groups.support (σ.grp G) =
      (Groups.fat Groups.plaqs (Groups.root k) Groups.support G).image σ.ρ := by
  ext y
  obtain ⟨x, rfl⟩ := σ.ρ.surjective y
  rw [σ.ρ.injective.mem_finset_image, Groups.mem_fat, Groups.mem_fat]
  constructor
  · rintro ⟨c, hc, u, hu, h⟩
    rw [grp_apply] at hc
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hc
    obtain ⟨v, rfl⟩ := σ.ρ.surjective u
    rw [σ.load_grp, σ.gap] at h
    exact ⟨b, hb, v, (σ.support b (hG b hb) v).1 hu, h⟩
  · rintro ⟨b, hb, v, hv, h⟩
    refine ⟨σ.τ b, ?_, σ.ρ v, (σ.support b (hG b hb) v).2 hv, ?_⟩
    · rw [grp_apply]
      exact mem_image_of_mem _ hb
    · rwa [σ.load_grp, σ.gap]

/-- The map of the particles and feet. -/
noncomputable def part : (Finset (Cell k → Col) ⊕ Finset (Site k)) ≃
    (Finset (Cell k → Col) ⊕ Finset (Site k)) := Equiv.sumCongr σ.grp σ.foot'

theorem part_inl (G : Finset (Cell k → Col)) : σ.part (.inl G) = .inl (σ.grp G) := rfl

theorem part_inr (F : Finset (Site k)) : σ.part (.inr F) = .inr (σ.foot' F) := rfl

/-- The map of the polymers. -/
noncomputable def poly : Finset (Finset (Cell k → Col) ⊕ Finset (Site k)) ≃
    Finset (Finset (Cell k → Col) ⊕ Finset (Site k)) := σ.part.finsetCongr

theorem poly_apply (A : Finset (Finset (Cell k → Col) ⊕ Finset (Site k))) :
    σ.poly A = A.image σ.part := by
  rw [poly, Equiv.finsetCongr_apply, map_eq_image]
  rfl

theorem toLeft_poly (A : Finset (Finset (Cell k → Col) ⊕ Finset (Site k))) :
    (σ.poly A).toLeft = A.toLeft.image σ.grp := by
  ext G
  rw [mem_toLeft, poly_apply, mem_image, mem_image]
  constructor
  · rintro ⟨v, hv, e⟩
    cases v with
    | inl G' => exact ⟨G', mem_toLeft.2 hv, Sum.inl.inj e⟩
    | inr F => exact absurd e Sum.inr_ne_inl
  · rintro ⟨G', hG', rfl⟩
    exact ⟨_, mem_toLeft.1 hG', rfl⟩

theorem toRight_poly (A : Finset (Finset (Cell k → Col) ⊕ Finset (Site k))) :
    (σ.poly A).toRight = A.toRight.image σ.foot' := by
  ext F
  rw [mem_toRight, poly_apply, mem_image, mem_image]
  constructor
  · rintro ⟨v, hv, e⟩
    cases v with
    | inl G => exact absurd e Sum.inl_ne_inr
    | inr F' => exact ⟨F', mem_toRight.2 hv, Sum.inr.inj e⟩
  · rintro ⟨F', hF', rfl⟩
    exact ⟨_, mem_toRight.1 hF', rfl⟩

theorem filter_meets {G : Finset (Finset (Cell k → Col))} (hG : ∀ X ∈ G, ∀ b ∈ X, IsStandard b)
    (F : Finset (Site k)) :
    ((G.image σ.grp).filter fun X ↦ Meets (σ.foot' F) X) =
      (G.filter fun X ↦ Meets F X).image σ.grp := by
  rw [filter_image]
  exact congrArg (image _) (filter_congr fun X hX ↦ σ.meets_grp (hG X hX) F)

/-! ## The factors -/

theorem phi_mem (F : Finset (Site k)) : σ.foot' F ∈ Phi (Q.image σ.ρ) H ↔ F ∈ Phi Q H := by
  rw [σ.phi, foot_apply, (image_injective σ.ρ.injective).mem_finset_image]

theorem sum_phi (f : Finset (Site k) → ℝ) :
    ∑ F ∈ Phi (Q.image σ.ρ) H, f F = ∑ F ∈ Phi Q H, f (σ.foot' F) := by
  rw [σ.phi, sum_image (image_injective σ.ρ.injective).injOn]
  exact sum_congr rfl fun F _ ↦ by rw [foot_apply]

theorem grp_empty : (∅ : Finset (Finset (Cell k → Col))).image (image σ.τ) = ∅ := image_empty _

theorem dC {F : Finset (Site k)} (hF : F ∈ Phi Q H) {G : Finset (Cell k → Col)}
    (hG : IsAllowed Q M G) :
    DC H (Q.image σ.ρ) β (σ.foot' F) (σ.grp G) = DC H Q β F G := by
  unfold DC
  have h₁ := σ.fval_flat {G} (admissible_flat_single hG) F hF
  have h₂ := σ.fval_flat ∅ (admissible_empty _ _) F hF
  rw [image_singleton] at h₁
  rw [image_empty] at h₂
  rw [foot_apply, grp_apply, h₁, h₂]

theorem zC_grp (G : Finset (Cell k → Col)) : zC β (σ.grp G) = zC β G := by
  unfold zC
  rw [grp_apply, σ.excess]

theorem act_grp {G : Finset (Cell k → Col)} (hG : IsAllowed Q M G) :
    act (Phi (Q.image σ.ρ) H) (zC β) (DC H (Q.image σ.ρ) β) (σ.grp G) =
      act (Phi Q H) (zC β) (DC H Q β) G := by
  unfold act
  have e : ∑ F ∈ Phi Q H, DC H (Q.image σ.ρ) β (σ.foot' F) (σ.grp G) =
      ∑ F ∈ Phi Q H, DC H Q β F G := sum_congr rfl fun F hF ↦ σ.dC hF hG
  rw [σ.zC_grp, σ.sum_phi, e]

/-! ## The class -/

variable (h : Env g Q H L M Rm b₀ S)
  (h' : Env g' (Q.image σ.ρ) H L M Rm b₀' (S.image σ.τ))

include h h' in
theorem pool_grp (hk : 2 ≤ k) (G : Finset (Cell k → Col)) :
    σ.grp G ∈ pool g' (Q.image σ.ρ) H M b₀' (S.image σ.τ) ↔ G ∈ pool g Q H M b₀ S := by
  have P := facts_of_two_le hk
  rw [mem_pool_iff hk h', mem_pool_iff hk h]
  refine and_congr (by rw [grp_apply]; exact σ.allowed G) ?_
  have n₀ := notMem_base P h.special.family
  have n₀' := notMem_base P h'.special.family
  refine σ.farApart_of (Function.update σ.τ b₀ b₀') σ.τ ?_ (σ.grp_apply G) ?_
    σ.τ.injective.injOn (fun b hb u ↦ ?_) fun b _ u ↦ σ.plaqs b u
  · rw [image_insert, Function.update_self]
    refine congrArg _ (image_congr fun b hb ↦ ?_)
    have ne : b ≠ b₀ := fun h₀ ↦ n₀ (by rw [← h₀]; exact hb)
    rw [Function.update_of_ne ne]
  · intro a ha c hc e
    have ne : ∀ x ∈ S, x ≠ b₀ := fun x hx h₀ ↦ n₀ (by rwa [h₀] at hx)
    rcases mem_insert.1 (mem_coe.1 ha) with ha | ha <;>
      rcases mem_insert.1 (mem_coe.1 hc) with hc | hc
    · rw [ha, hc]
    · rw [ha, Function.update_self, Function.update_of_ne (ne c hc)] at e
      refine absurd (mem_image_of_mem σ.τ hc) ?_
      rw [← e]
      exact n₀'
    · rw [hc, Function.update_self, Function.update_of_ne (ne a ha)] at e
      refine absurd (mem_image_of_mem σ.τ ha) ?_
      rw [e]
      exact n₀'
    · rw [Function.update_of_ne (ne a ha), Function.update_of_ne (ne c hc)] at e
      exact σ.τ.injective e
  · rcases mem_insert.1 hb with e | e
    · rw [e, Function.update_self]
      exact σ.plaqs_base u
    · have ne : b ≠ b₀ := fun h₀ ↦ n₀ (by rwa [h₀] at e)
      rw [Function.update_of_ne ne]
      exact σ.plaqs b u

theorem mem_disj {P P' : Finset (Finset (Cell k → Col))} {Φ Φ' : Finset (Finset (Site k))}
    (hP : ∀ G, σ.grp G ∈ P' ↔ G ∈ P) (hΦ : ∀ F, σ.foot' F ∈ Φ' ↔ F ∈ Φ)
    (v : Finset (Cell k → Col) ⊕ Finset (Site k)) :
    σ.part v ∈ P'.disjSum Φ' ↔ v ∈ P.disjSum Φ := by
  cases v with
  | inl G => rw [part_inl, inl_mem_disjSum, inl_mem_disjSum, hP]
  | inr F => rw [part_inr, inr_mem_disjSum, inr_mem_disjSum, hΦ]

include h h' in
theorem polys_map (hk : 2 ≤ k) (A : Finset (Finset (Cell k → Col) ⊕ Finset (Site k))) :
    σ.poly A ∈ polyC g' (Q.image σ.ρ) H M b₀' (S.image σ.τ) ↔ A ∈ polyC g Q H M b₀ S := by
  have hP : ∀ G ∈ pool g Q H M b₀ S, ∀ b ∈ G, IsStandard b := fun G hG b hb ↦
    (allowed_of_pool hk h hG).separate.1 b hb
  have hpool := σ.pool_grp h h' hk
  have hΦ := σ.phi_mem
  have mem := σ.mem_disj hpool hΦ
  unfold polyC
  rw [mem_polys, mem_polys]
  have sub : σ.poly A ⊆ (pool g' (Q.image σ.ρ) H M b₀' (S.image σ.τ)).disjSum
      (Phi (Q.image σ.ρ) H) ↔ A ⊆ (pool g Q H M b₀ S).disjSum (Phi Q H) := by
    rw [poly_apply, image_subset_iff]
    exact ⟨fun h v hv ↦ (mem v).1 (h v hv), fun h v hv ↦ (mem v).2 (h hv)⟩
  rw [sub]
  refine and_congr_right fun hA ↦ ?_
  have hstd : ∀ G ∈ A.toLeft, ∀ b ∈ G, IsStandard b := fun G hG ↦
    hP G (inl_mem_disjSum.1 (hA (mem_toLeft.1 hG)))
  refine and_congr (by rw [poly_apply, image_nonempty]) (and_congr ?_ ?_)
  · have nb : ∀ u ∈ A, ∀ v ∈ A,
        σ.part v ∈ nbr (pool g' (Q.image σ.ρ) H M b₀' (S.image σ.τ)) (Phi (Q.image σ.ρ) H)
          Meets (σ.part u) ↔ v ∈ nbr (pool g Q H M b₀ S) (Phi Q H) Meets u := by
      intro u hu v hv
      have std : ∀ G, (.inl G : _ ⊕ Finset (Site k)) ∈ A → ∀ b ∈ G, IsStandard b :=
        fun G hG ↦ hstd G (mem_toLeft.2 hG)
      cases u with
      | inl G =>
        rw [part_inl]
        unfold nbr
        simp only [Sum.elim_inl, mem_insert, hpool]
        refine or_congr ?_ ?_
        · rw [← part_inl, σ.part.injective.eq_iff]
        cases v with
        | inl G' => split_ifs <;> simp [part_inl]
        | inr F =>
          rw [part_inr]
          split_ifs
          · simp only [mem_image, mem_filter, Sum.inr.injEq, exists_eq_right, hΦ,
              σ.meets_grp (std G hu)]
          · simp
      | inr F =>
        rw [part_inr]
        unfold nbr
        simp only [Sum.elim_inr, mem_insert, hΦ]
        refine or_congr ?_ ?_
        · rw [← part_inr, σ.part.injective.eq_iff]
        cases v with
        | inr F' => split_ifs <;> simp [part_inr]
        | inl G =>
          rw [part_inl]
          split_ifs
          · simp only [mem_image, mem_filter, Sum.inl.injEq, exists_eq_right, hpool,
              σ.meets_grp (std G hv)]
          · simp
    rw [poly_apply]
    constructor
    · intro hl B hB hne hne'
      obtain ⟨a, ha, b, hb, hab⟩ := hl (B.image σ.part) (image_subset_image hB) (hne.image _)
        (by rw [← image_sdiff _ _ σ.part.injective]; exact hne'.image _)
      rw [← image_sdiff _ _ σ.part.injective] at ha
      obtain ⟨a', ha', rfl⟩ := mem_image.1 ha
      obtain ⟨b', hb', rfl⟩ := mem_image.1 hb
      exact ⟨a', ha', b', hb', (nb a' (mem_sdiff.1 ha').1 b' (hB hb')).1 hab⟩
    · intro hl B hB hne hne'
      obtain ⟨B₀, hB₀, rfl⟩ := subset_image_iff.1 hB
      rw [← image_sdiff _ _ σ.part.injective] at hne' ⊢
      obtain ⟨a, ha, b, hb, hab⟩ := hl B₀ (by simpa using hB₀) (image_nonempty.1 hne)
        (image_nonempty.1 hne')
      exact ⟨_, mem_image_of_mem _ ha, _, mem_image_of_mem _ hb,
        (nb a (mem_sdiff.1 ha).1 b ((by simpa using hB₀ : B₀ ⊆ A) hb)).2 hab⟩
  · unfold Valid
    rw [toLeft_poly, toRight_poly]
    refine and_congr ?_ ?_
    · unfold Spread
      simp only [forall_mem_image, ne_eq, σ.grp.injective.eq_iff, σ.close_grp]
    · rw [forall_mem_image]
      refine forall₂_congr fun F _ ↦ ?_
      rw [exists_mem_image]
      exact exists_congr fun G ↦ and_congr_right fun hG ↦ σ.meets_grp (hstd G hG) F

include h in
theorem weight_map (hk : 2 ≤ k) {A : Finset (Finset (Cell k → Col) ⊕ Finset (Site k))}
    (hA : A ∈ polyC g Q H M b₀ S) :
    wC H (Q.image σ.ρ) β b₀' (S.image σ.τ) (σ.poly A) = wC H Q β b₀ S A := by
  obtain ⟨hsub, -, -, hval⟩ := mem_polys.1 hA
  have hG : ∀ G ∈ A.toLeft, IsAllowed Q M G := fun G hG ↦
    allowed_of_pool hk h (inl_mem_disjSum.1 (hsub (mem_toLeft.1 hG)))
  unfold wC wgt
  rw [poly_apply σ A, prod_image σ.part.injective.injOn, ← poly_apply]
  refine prod_congr rfl fun v hv ↦ ?_
  cases v with
  | inl G =>
    rw [part_inl, vw_inl, vw_inl]
    exact σ.act_grp (hG G (mem_toLeft.2 hv))
  | inr F =>
    rw [part_inr, vw_inr, vw_inr, toLeft_poly,
      σ.filter_meets (fun X hX b hb ↦ (hG X hX).separate.1 b hb)]
    have hF : F ∈ Phi Q H := inr_mem_disjSum.1 (hsub hv)
    have hsp : Spread Close (A.toLeft.filter fun G ↦ Meets F G) :=
      fun G hG' G' hG'' hne ↦ hval.1 G (mem_filter.1 hG').1 G' (mem_filter.1 hG'').1 hne
    have hadm : Admissible Q M b₀ S (A.toLeft.filter fun G ↦ Meets F G) :=
      (admissible_iff hk h).2 ⟨fun G hG' ↦
        inl_mem_disjSum.1 (hsub (mem_toLeft.1 (mem_filter.1 hG').1)), hsp⟩
    have e : (A.toLeft.filter fun G ↦ Meets F G).image σ.grp =
        (A.toLeft.filter fun G ↦ Meets F G).image (image σ.τ) :=
      image_congr fun G _ ↦ σ.grp_apply G
    have ed : ∑ G ∈ A.toLeft.filter (fun G ↦ Meets F G),
        DC H (Q.image σ.ρ) β (σ.foot' F) (σ.grp G) =
          ∑ G ∈ A.toLeft.filter (fun G ↦ Meets F G), DC H Q β F G :=
      sum_congr rfl fun G hG' ↦ σ.dC hF (hG G (mem_filter.1 hG').1)
    have e₀ := σ.fval ∅ (admissible_empty _ _) F hF
    rw [image_empty] at e₀
    unfold PolymerGas.Interaction.rest
    rw [sum_image σ.grp.injective.injOn, ed, e, foot_apply, σ.fval _ hadm F hF, e₀]

include h h' in
theorem clC_map (hk : 2 ≤ k) (R : Finset (Site k)) :
    clC g' (Q.image σ.ρ) H M β b₀' (S.image σ.τ) (R.image σ.ρ) = clC g Q H M β b₀ S R := by
  have himg : polyC g' (Q.image σ.ρ) H M b₀' (S.image σ.τ) =
      (polyC g Q H M b₀ S).map σ.poly.toEmbedding := by
    ext A
    obtain ⟨B, rfl⟩ := σ.poly.surjective A
    rw [σ.polys_map h h' hk, mem_map_equiv, Equiv.symm_apply_apply]
  have cl : ∀ K ⊆ polyC g Q H M b₀ S,
      cluster (Inc Close Meets) (wC H (Q.image σ.ρ) β b₀' (S.image σ.τ))
          (K.map σ.poly.toEmbedding) = cluster (Inc Close Meets) (wC H Q β b₀ S) K := by
    intro K hK
    have std : ∀ A ∈ polyC g Q H M b₀ S, ∀ G, (.inl G : _ ⊕ Finset (Site k)) ∈ A →
        ∀ b ∈ G, IsStandard b := fun A hA G hG b hb ↦
      (allowed_of_pool hk h (inl_mem_disjSum.1 ((mem_polys.1 hA).1 hG))).separate.1 b hb
    have inc : ∀ A ∈ polyC g Q H M b₀ S, ∀ B ∈ polyC g Q H M b₀ S,
        Inc Close Meets (σ.poly A) (σ.poly B) ↔ Inc Close Meets A B := by
      intro A hA B hB
      have bad : ∀ u ∈ A, ∀ v ∈ B,
          Bad Close Meets (σ.part u) (σ.part v) ↔ Bad Close Meets u v := by
        intro u hu v hv
        cases u with
        | inl G =>
          cases v with
          | inl G' =>
            change (σ.grp G = σ.grp G' ∨ Close (σ.grp G) (σ.grp G')) ↔ (G = G' ∨ Close G G')
            rw [σ.grp.injective.eq_iff, σ.close_grp]
          | inr F => exact σ.meets_grp (std A hA G hu) F
        | inr F =>
          cases v with
          | inl G => exact σ.meets_grp (std B hB G hv) F
          | inr F' => exact σ.foot'.injective.eq_iff
      unfold Inc
      rw [poly_apply, poly_apply, exists_mem_image]
      refine exists_congr fun u ↦ and_congr_right fun hu ↦ ?_
      rw [exists_mem_image]
      exact exists_congr fun v ↦ and_congr_right fun hv ↦ bad u hu v hv
    let e₁ : {A // A ∈ polyC g Q H M b₀ S} ↪ Finset (Finset (Cell k → Col) ⊕ Finset (Site k)) :=
      Function.Embedding.subtype _
    have eK : (K.subtype (· ∈ polyC g Q H M b₀ S)).map e₁ = K :=
      subtype_map_of_mem fun A hA ↦ hK hA
    have h₁ := cluster_map (inc := fun p q ↦ Inc Close Meets (e₁ p) (e₁ q))
      (inc' := Inc Close Meets) (w := fun p ↦ wC H Q β b₀ S (e₁ p)) (w' := wC H Q β b₀ S)
      e₁ (fun _ _ ↦ Iff.rfl) (fun _ ↦ rfl) (K.subtype (· ∈ polyC g Q H M b₀ S))
    have h₂ := cluster_map (inc := fun p q ↦ Inc Close Meets (e₁ p) (e₁ q))
      (inc' := Inc Close Meets) (w := fun p ↦ wC H Q β b₀ S (e₁ p))
      (w' := wC H (Q.image σ.ρ) β b₀' (S.image σ.τ))
      (e₁.trans σ.poly.toEmbedding) (fun p q ↦ inc _ p.2 _ q.2)
      (fun p ↦ σ.weight_map h hk p.2) (K.subtype (· ∈ polyC g Q H M b₀ S))
    rw [← map_map, eK] at h₂
    rw [eK] at h₁
    rw [h₂, h₁]
  have supp : ∀ K ⊆ polyC g Q H M b₀ S,
      csupp suppC (K.map σ.poly.toEmbedding) = (csupp suppC K).image σ.ρ := by
    intro K hK
    unfold csupp
    rw [map_eq_image, image_biUnion, biUnion_image]
    refine biUnion_congr rfl fun A hA ↦ ?_
    unfold psupp
    change (σ.poly A).biUnion suppC = _
    rw [poly_apply, image_biUnion, biUnion_image]
    refine biUnion_congr rfl fun v hv ↦ ?_
    cases v with
    | inl G =>
      exact σ.fat_grp fun b hb ↦
        (allowed_of_pool hk h (inl_mem_disjSum.1 ((mem_polys.1 (hK hA)).1 hv))).separate.1 b hb
    | inr F => exact σ.foot_apply F
  unfold clC
  rw [sum_filter, sum_filter, himg, map_eq_image (f := σ.poly.toEmbedding), powerset_image,
    sum_image (image_injective σ.poly.toEmbedding.injective).injOn]
  refine sum_congr rfl fun K hK ↦ ?_
  have hK' := mem_powerset.1 hK
  have e : K.image σ.poly.toEmbedding = K.map σ.poly.toEmbedding := (map_eq_image _ _).symm
  rw [e, supp K hK', cl K hK']
  exact if_congr (image_injective σ.ρ.injective).eq_iff rfl rfl

theorem ownC_map (R : Finset (Site k)) :
    ownC (Q.image σ.ρ) H β b₀' (S.image σ.τ) (R.image σ.ρ) = ownC Q H β b₀ S R := by
  have iff : R.image σ.ρ ∈ Phi (Q.image σ.ρ) H ↔ R ∈ Phi Q H := by
    have := σ.phi_mem R
    rwa [foot_apply] at this
  unfold ownC
  by_cases hR : R ∈ Phi Q H
  · have h₁ := σ.fval ∅ (admissible_empty _ _) R hR
    have h₂ := σ.fval_flat ∅ (admissible_empty _ _) R hR
    rw [image_empty] at h₁ h₂
    rw [if_pos hR, if_pos (iff.2 hR), h₁, h₂]
  · rw [if_neg hR, if_neg (mt iff.1 hR)]

include h h' in
/-- **`Θ_R` is carried along by the symmetry.** -/
theorem theta_map (hk : 2 ≤ k) (R : Finset (Site k))
    (hflat : clC (fun _ ↦ 0) (Q.image σ.ρ) H M β (flatB : Cell k → Col) ∅ (R.image σ.ρ) =
      clC (fun _ ↦ 0) Q H M β flatB ∅ R) :
    Theta g' (Q.image σ.ρ) H M β b₀' (S.image σ.τ) (R.image σ.ρ) = Theta g Q H M β b₀ S R := by
  have own := σ.ownC_map R
  have cl := σ.clC_map h h' hk R
  unfold Theta
  rw [own, cl, hflat]

end WallSym

end ColdIsing.Stepped
