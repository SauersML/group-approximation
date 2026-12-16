import GroupApproximation.Sofic.SoficTransfer
import GroupApproximation.Tiles.Window
import GroupApproximation.TwoTapes.Hotel.PaperGroup

/-!
# Tiles in wreath products with free groups: the theorems

All statements of `Statement.lean` are proved here.

* `wreathProductsHaveCheapTiles`: for every group `L`, any `m ≥ 1` elements of `F₂ ≀ L` lie in a tile with at most `2 m`
  elements.
* `wreathProductsAreMonotileable`: `F₂ ≀ L` is monotileable for every group `L`.
* `finiteTopCostsAtMostItsOrder`: for finite `L` a tile with at most `m + |L|` elements is enough.
* `existsNonsoficWithCheapTiles`: there is a group that is not sofic in which any `m ≥ 1` elements lie in a tile with at
  most `2 m` elements.  It is `F₂ ≀ G`, where `G` is the group `PaperGroup` of `TwoTapes/Hotel/Words.lean`.  This `G` is
  not sofic (`paperGroup_not_approximable`).  It is a subgroup of `F₂ ≀ G`, and subgroups of sofic groups are sofic.
  This is not the first example, see `Statement.lean`.

What is left to do after `Window.lean` is to find a window with few places.  If `L` acts on itself, then every finite
set `F` has a window with at most `|F|` places (`exists_window`), and if `L` is finite, then the set of all places is a
window (`isWindow_univ`).
-/

set_option autoImplicit false

namespace GroupApproximation.Tiles

universe u

section Windows

variable {H : Type*} [Group H] {L : Type*} [Group L]

theorem wreath_ext {x y : Wreath H L L} (h : x.right = y.right) (h' : ∀ s, place x s = place y s) : x = y :=
  SemidirectProduct.ext (Lamp.ext h') h

/-- What `f * f'⁻¹` has at the places, if `f` and `f'` have the same element of `L`. -/
theorem place_mul_inv {f f' : Wreath H L L} (h : f.right = f'.right) (s : L) :
    place (f * f'⁻¹) s = place f s * (place f' s)⁻¹ := by
  have h1 : place (f * f'⁻¹ * f') s = place (f * f'⁻¹) s * place f' ((f * f'⁻¹).right⁻¹ • s) := place_mul _ _ _
  have h2 : (f * f'⁻¹).right = 1 := by
    rw [SemidirectProduct.mul_right, SemidirectProduct.inv_right, h, mul_inv_cancel]
  rw [inv_mul_cancel_right, h2, inv_one, one_smul] at h1
  rw [h1, mul_inv_cancel_right]

/-- Places that separate the elements of `F`: all elements of `L` that occur in `F`, and for any two different elements
of `F` with the same element of `L` a place where they differ.  At most `|F|` places are enough. -/
theorem exists_separating (F : Finset (Wreath H L L)) : ∃ P : Finset L, P.card ≤ F.card ∧ (∀ f ∈ F, f.right ∈ P) ∧
    ∀ f ∈ F, ∀ f' ∈ F, f ≠ f' → f.right = f'.right → ∃ p ∈ P, place f p ≠ place f' p := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨∅, le_rfl, fun f hf => absurd hf (Finset.notMem_empty f), fun f hf => absurd hf (Finset.notMem_empty f)⟩
  | insert a F ha ih =>
    obtain ⟨P, hP, h1, h2⟩ := ih
    -- one more place `q` is enough, if it does what is missing
    suffices h : ∃ q : L, a.right ∈ insert q P ∧
        ∀ f ∈ F, f.right = a.right → ∃ p ∈ insert q P, place f p ≠ place a p by
      obtain ⟨q, hq, hq'⟩ := h
      refine ⟨insert q P, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem ha]
        exact (Finset.card_insert_le q P).trans (Nat.add_le_add_right hP 1)
      · intro f hf
        rcases Finset.mem_insert.1 hf with rfl | hf
        · exact hq
        · exact Finset.mem_insert_of_mem (h1 f hf)
      · intro f hf f' hf' hne hr
        rcases Finset.mem_insert.1 hf with hfa | hf
        · rcases Finset.mem_insert.1 hf' with hfa' | hf'
          · exact absurd (hfa.trans hfa'.symm) hne
          · rw [hfa] at hr ⊢
            obtain ⟨p, hp, hpp⟩ := hq' f' hf' hr.symm
            exact ⟨p, hp, hpp.symm⟩
        · rcases Finset.mem_insert.1 hf' with hfa' | hf'
          · rw [hfa'] at hr ⊢
            exact hq' f hf hr
          · obtain ⟨p, hp, hpp⟩ := h2 f hf f' hf' hne hr
            exact ⟨p, Finset.mem_insert_of_mem hp, hpp⟩
    by_cases hex : ∃ g ∈ F, g.right = a.right ∧ ∀ p ∈ P, place g p = place a p
    · -- the only element of `F` that is not yet separated from `a`
      obtain ⟨g, hg, hgr, hgp⟩ := hex
      obtain ⟨q, hq⟩ : ∃ q, place g q ≠ place a q := by
        by_contra hn
        have hga : g = a := wreath_ext hgr fun s => by
          by_contra hs
          exact hn ⟨s, hs⟩
        exact ha (hga ▸ hg)
      refine ⟨q, Finset.mem_insert_of_mem (hgr ▸ h1 g hg), fun f hf hfr => ?_⟩
      by_cases hfg : f = g
      · exact ⟨q, Finset.mem_insert_self q P, by rw [hfg]; exact hq⟩
      · obtain ⟨p, hp, hpp⟩ := h2 f hf g hg hfg (hfr.trans hgr.symm)
        exact ⟨p, Finset.mem_insert_of_mem hp, by rw [← hgp p hp]; exact hpp⟩
    · refine ⟨a.right, Finset.mem_insert_self _ _, fun f hf hfr => ?_⟩
      by_contra hn
      refine hex ⟨f, hf, hfr, fun p hp => ?_⟩
      by_contra hpp
      exact hn ⟨p, Finset.mem_insert_of_mem hp, hpp⟩

/-- If `L` acts on itself, then every finite set `F` has a window with at most `|F|` places. -/
theorem exists_window {F : Finset (Wreath H L L)} (hF : F.Nonempty) : ∃ P : Finset L, P.card ≤ F.card ∧ IsWindow F P := by
  obtain ⟨P, hP, h1, h2⟩ := exists_separating F
  obtain ⟨f₀, hf₀⟩ := hF
  refine ⟨P, hP, ⟨f₀.right, h1 f₀ hf₀⟩, fun f hf f' hf' hne => ?_⟩
  have hr : (f * f'⁻¹).right = f.right * f'.right⁻¹ := rfl
  by_cases h : f.right = f'.right
  · obtain ⟨p, hp, hpp⟩ := h2 f hf f' hf' hne h
    have hr1 : (f * f'⁻¹).right • p = p := by rw [hr, h, mul_inv_cancel, one_smul]
    refine ⟨p, hp, by rwa [hr1], Or.inr ?_⟩
    rw [hr1, place_mul_inv h]
    exact fun h' => hpp (mul_inv_eq_one.1 h')
  · have hr1 : (f * f'⁻¹).right • f'.right = f.right := by rw [hr, smul_eq_mul, inv_mul_cancel_right]
    exact ⟨f'.right, h1 f' hf', by rw [hr1]; exact h1 f hf, Or.inl (by rw [hr1]; exact h)⟩

/-- If `L` is finite, then the set of all places is a window. -/
theorem isWindow_univ [Fintype L] (F : Finset (Wreath H L L)) : IsWindow F Finset.univ := by
  refine ⟨⟨1, Finset.mem_univ 1⟩, fun f _ f' _ hne => ?_⟩
  have hr : (f * f'⁻¹).right = f.right * f'.right⁻¹ := rfl
  by_cases h : f.right = f'.right
  · obtain ⟨p, hp⟩ : ∃ p, place f p ≠ place f' p := by
      by_contra hn
      refine hne (wreath_ext h fun s => ?_)
      by_contra hs
      exact hn ⟨s, hs⟩
    have hr1 : (f * f'⁻¹).right • p = p := by rw [hr, h, mul_inv_cancel, one_smul]
    refine ⟨p, Finset.mem_univ p, Finset.mem_univ _, Or.inr ?_⟩
    rw [hr1, place_mul_inv h]
    exact fun h' => hp (mul_inv_eq_one.1 h')
  · have hr1 : (f * f'⁻¹).right • f'.right = f.right := by rw [hr, smul_eq_mul, inv_mul_cancel_right]
    exact ⟨f'.right, Finset.mem_univ _, Finset.mem_univ _, Or.inl (by rw [hr1]; exact h)⟩

end Windows

/-- A window gives a tile, for wreath products with a free group, also if `F` does not contain `1`. -/
theorem exists_tile_free {α : Type} {a b : α} (hab : b ≠ a) {L : Type u} [Group L]
    {F : Finset (Wreath (FreeGroup α) L L)} (hF : F.Nonempty) {P : Finset L} (W : IsWindow F P) :
    ∃ T : Finset (Wreath (FreeGroup α) L L),
      F ⊆ T ∧ T.card ≤ F.card + P.card ∧ IsTile T := by
  classical
  obtain ⟨f₀, hf₀⟩ := hF
  -- move `F` such that it contains `1`
  let F' : Finset (Wreath (FreeGroup α) L L) := F.image fun f => f * f₀⁻¹
  have h1 : 1 ∈ F' := Finset.mem_image.2 ⟨f₀, hf₀, mul_inv_cancel f₀⟩
  have hq : ∀ f f' : Wreath (FreeGroup α) L L, f * f₀⁻¹ * (f' * f₀⁻¹)⁻¹ = f * f'⁻¹ := fun f f' => by
    rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  have W' : IsWindow F' P := by
    refine ⟨W.nonempty, fun g hg g' hg' hne => ?_⟩
    obtain ⟨f, hf, hfg⟩ := Finset.mem_image.1 hg
    obtain ⟨f', hf', hfg'⟩ := Finset.mem_image.1 hg'
    have hfg1 : f * f₀⁻¹ = g := hfg
    have hfg2 : f' * f₀⁻¹ = g' := hfg'
    subst hfg1 hfg2
    rw [hq]
    exact W.sees f hf f' hf' fun h => hne (by rw [h])
  obtain ⟨T, hFT, hT, hTt⟩ := exists_tile_of_window (FreeGroup.norm : FreeGroup α → ℕ) F' P FreeGroup.norm_one
    FreeGroup.norm_mul_le (fun g => FreeGroup.norm_inv_eq) (fun B hB K => Free.exists_directions hab hB K (P × P)) h1 W'
  refine ⟨T.image fun t => t * f₀, fun f hf => ?_, ?_, hTt.image_mul_right f₀⟩
  · exact Finset.mem_image.2 ⟨f * f₀⁻¹, hFT (Finset.mem_image_of_mem _ hf), inv_mul_cancel_right f f₀⟩
  · exact Finset.card_image_le.trans (hT.trans (Nat.add_le_add_right Finset.card_image_le _))

/-- **Any `m` elements of `F₂ ≀ L` lie in a tile with at most `2 m` elements.**  Nothing is assumed about `L`. -/
theorem wreathProductsHaveCheapTiles : WreathProductsHaveCheapTiles.{u} := by
  intro L _ F hF
  obtain ⟨P, hP, W⟩ := exists_window hF
  obtain ⟨T, h1, h2, h3⟩ := exists_tile_free (a := (0 : Fin 2)) (b := 1) (by decide) hF W
  exact ⟨T, h1, by omega, h3⟩

/-- **`F₂ ≀ L` is monotileable for every group `L`.** -/
theorem wreathProductsAreMonotileable : WreathProductsAreMonotileable.{u} := by
  classical
  intro L _ F
  obtain ⟨T, h1, -, h3⟩ := wreathProductsHaveCheapTiles L (insert 1 F) (Finset.insert_nonempty 1 F)
  exact ⟨T, (Finset.subset_insert 1 F).trans h1, h3⟩

/-- **For finite `L` a tile with at most `m + |L|` elements is enough.** -/
theorem finiteTopCostsAtMostItsOrder : FiniteTopCostsAtMostItsOrder.{u} := by
  intro L _ _ F hF
  haveI := Fintype.ofFinite L
  obtain ⟨T, h1, h2, h3⟩ :=
    exists_tile_free (a := (0 : Fin 2)) (b := 1) (by decide) hF (isWindow_univ F)
  refine ⟨T, h1, ?_, h3⟩
  rwa [Nat.card_eq_fintype_card, ← Finset.card_univ]

/-- `F₂ ≀ L` is sofic only if `L` is, since `L` is a subgroup of it. -/
theorem isSofic_of_wreath {L : Type u} [Group L] (h : IsSofic (F2Wreath L)) : IsSofic L :=
  isSofic_of_injective (SemidirectProduct.inr : L →* F2Wreath L) SemidirectProduct.inr_injective h

/-- **Small tiles do not make a group sofic.** -/
theorem existsNonsoficWithCheapTiles : ExistsNonsoficWithCheapTiles :=
  ⟨F2Wreath TwoTapes.Thirteen.PaperGroup, inferInstance,
    fun h => TwoTapes.Thirteen.paperGroup_not_approximable.1 (isSofic_of_wreath h), wreathProductsHaveCheapTiles _⟩

end GroupApproximation.Tiles
