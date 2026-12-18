/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Nerve
public import HenryConjecture641.StrictCat.Poly.PolyNerve

/-!
# The nerve of polygraphs keeps the structure

The simplices of the nerve of a polygraph `X` are the maps of polygraphs from the orientals to `X`.
This nerve is the right adjoint in the general Simpson conjecture of S. Henry (arXiv:1807.02627,
6.4.1). It takes

* fibrant polygraphs to Kan complexes (`Polygraph.kan_nerve`),
* fibrations to Kan fibrations (`Polygraph.kanFib_nerve`), also between polygraphs that are not
  fibrant,
* acyclic fibrations to trivial fibrations (`Polygraph.trivFib_nerve`).

A map from a part `G` of the standard simplex to the nerve of `X` is the same as a map of polygraphs
to `X` from the part of the oriental that belongs to `G` (`SSSet.exists_hom_of_map`): the functor is
known from the nerve of categories, and it takes generators to generators because each generator is
the top arrow of a face. So a lifting property passes from the inclusion of this part to the
inclusion of `G` (`SSSet.hasLiftingProperty_nerve`). The boundary of the oriental is included by a
cofibration, and the horn by an anodyne map (`SSSet.anodyne_partHom`): what is missing is a facet
and the top cell, and the facet occurs once in one end of the top cell and not in the other.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory Opposite

namespace HenryConjecture641.Lib

universe u

/-- If `x` occurs once in `w`, then this stays so after a functor. -/
theorem NUCat.Once.map {U V W : NUCat.{u}} {i : NUCat.Hom U V} (j : NUCat.Hom V W)
    {x w : V.carrier} (h : NUCat.Once i x w) :
    NUCat.Once (i.comp j) (j.toFun x) (j.toFun w) := by
  induction h with
  | self => exact NUCat.Once.self
  | left k w a h _ ih =>
    obtain ⟨h', e⟩ := j.map_comp k w (i.toFun a) h
    rw [e]
    exact NUCat.Once.left k (j.toFun w) a h' ih
  | right k w a h _ ih =>
    obtain ⟨h', e⟩ := j.map_comp k (i.toFun a) w h
    rw [e]
    exact NUCat.Once.right k (j.toFun w) a h' ih

/-- The same, with names for the images. -/
theorem NUCat.Once.map_of_eq {U V W : NUCat.{u}} {i : NUCat.Hom U V} {j : NUCat.Hom V W}
    {i' : NUCat.Hom U W} (hi : i.comp j = i') {x w : V.carrier} {x' w' : W.carrier}
    (hx : j.toFun x = x') (hw : j.toFun w = w') (h : NUCat.Once i x w) : NUCat.Once i' x' w' := by
  subst hi hx hw
  exact h.map j

namespace SSSet

/-- Kan fibrations: the right lifting property against the inclusions of the horns. -/
def KanFib {X Y : SSSet} (p : X ⟶ Y) : Prop :=
  ∀ (n : ℕ) (k : Fin (n + 2)), HasLiftingProperty (hornι (n + 1) k) p

/-! ## Maps from a part of the simplex are maps of polygraphs -/

theorem functor_congr {X Y : Polygraph.{0}} {f g : X ⟶ Y} (h : f = g) :
    f.functor = g.functor := by
  rw [h]

section Part

variable {N : ℕ} (G : Subfunctor (simplex N))

/-- The oriental, as a polygraph. -/
abbrev ori (n : ℕ) : Polygraph.{0} := Polygraph.nu (DirCx.simplex n) (DirCx.simplex_good n)

/-- The part of the oriental that belongs to `G`, as a polygraph. -/
noncomputable abbrev partPoly : Polygraph.{0} := Polygraph.nu (part G) (part_good G)

/-- The inclusion of this part. -/
noncomputable abbrev partHom : partPoly G ⟶ ori N :=
  Polygraph.nuMap (partIncl G) (part_good G) (DirCx.simplex_good N)

theorem faces_partIncl (s : (part G).B) : Faces G ((partIncl G).toFun s) :=
  (mem_partIncl G _).1 ⟨s, rfl⟩

theorem partHom_atom (s : (part G).B) :
    (partHom G).functor.toFun (DirCx.atom (part_good G) s) =
      DirCx.atom (DirCx.simplex_good N) ((partIncl G).toFun s) :=
  (partIncl G).functor_atom (part_good G) (DirCx.simplex_good N) s

variable {X Y : Polygraph.{0}} (t : G.toFunctor ⟶ Polygraph.nerve.obj X)

/-- The value of a map to the nerve, as a map of polygraphs on an oriental. -/
def homAt {k : SemiSimplexCategory} (α : k ⟶ SemiSimplexCategory.mk N) (h : α ∈ G.obj (op k)) :
    ori k.len ⟶ X :=
  t.app (op k) ⟨α, h⟩

/-- **A map from a part of the simplex to the nerve of `X` is a map of polygraphs to `X`.** -/
theorem exists_hom_of_map : ∃ F : partPoly G ⟶ X,
    ∀ (k : SemiSimplexCategory) (α : k ⟶ SemiSimplexCategory.mk N) (h : α ∈ G.obj (op k)),
      toPartFunctor G α h ≫ F.functor = (homAt G t α h).functor := by
  obtain ⟨F, hF⟩ := exists_functor_of_map G (t ≫ Polygraph.toNerve X)
  refine (fun hgen => ⟨(⟨F, hgen⟩ : Polygraph.Hom (partPoly G) X), hF⟩) fun x hx => ?_
  obtain ⟨⟨s, k, α, hα, hs⟩, rfl⟩ := hx
  -- the generator is the top arrow of the face `α`
  have e : (toPart G α hα).toFun (DirCx.whole k.len) = ⟨s, k, α, hα, hs⟩ := Subtype.ext hs
  have e₁ := (toPart G α hα).functor_atom (DirCx.simplex_good k.len) (part_good G)
    (DirCx.whole k.len)
  rw [e] at e₁
  have e₂ : NUCat.Hom.toFun (homAt G t α hα).functor
      (DirCx.atom (DirCx.simplex_good k.len) (DirCx.whole k.len)) =
        NUCat.Hom.toFun F (DirCx.atom (part_good G) ⟨s, k, α, hα, hs⟩) :=
    (congrArg (fun f : oriental k.len ⟶ X.cat => NUCat.Hom.toFun f
      (DirCx.atom (DirCx.simplex_good k.len) (DirCx.whole k.len))) (hF k α hα)).symm.trans
        (congrArg (NUCat.Hom.toFun F) e₁)
  exact (congrArg X.gen e₂).mp ((homAt G t α hα).map_gen _ ⟨DirCx.whole k.len, rfl⟩)

variable {t}

/-- If a map on the oriental extends the map of `t`, then the simplex extends `t`. -/
theorem ι_comp_symm_hom {F : partPoly G ⟶ X}
    (hF : ∀ (k : SemiSimplexCategory) (α : k ⟶ SemiSimplexCategory.mk N) (h : α ∈ G.obj (op k)),
      toPartFunctor G α h ≫ F.functor = (homAt G t α h).functor)
    (g : ori N ⟶ X) (hg : partHom G ≫ g = F) :
    G.ι ≫ yonedaEquiv.symm
      (show (Polygraph.nerve.obj X).obj (op (SemiSimplexCategory.mk N)) from g) = t := by
  have h₀ := ι_comp_symm G (t := t ≫ Polygraph.toNerve X) hF g.functor
    (functor_congr hg)
  ext ⟨k⟩ a
  have h₁ : ∀ b c : ori k.len ⟶ X, b.functor = c.functor → b = c := fun _ _ => Polygraph.hom_ext
  exact h₁ _ _ (app_congr h₀ (op k) a)

/-- Maps to the nerve extend along `G` if maps of polygraphs extend along its part of the
oriental. -/
theorem exists_extension_nerve (h : ∀ F : partPoly G ⟶ X, ∃ g, partHom G ≫ g = F)
    (t : G.toFunctor ⟶ Polygraph.nerve.obj X) :
    ∃ g : simplex N ⟶ Polygraph.nerve.obj X, G.ι ≫ g = t := by
  obtain ⟨F, hF⟩ := exists_hom_of_map G t
  obtain ⟨g, hg⟩ := h F
  exact ⟨_, ι_comp_symm_hom G hF g hg⟩

/-- **A lifting property passes from polygraphs to their nerves.** -/
theorem hasLiftingProperty_nerve {p : X ⟶ Y} (h : HasLiftingProperty (partHom G) p) :
    HasLiftingProperty G.ι (Polygraph.nerve.map p) := by
  constructor
  intro t v sq
  obtain ⟨F, hF⟩ := exists_hom_of_map G t
  obtain ⟨g, hg⟩ : ∃ g : ori N ⟶ Y, g = yonedaEquiv v := ⟨_, rfl⟩
  let g' : oriental N ⟶ Y.cat := g.functor
  let p' : X.cat ⟶ Y.cat := p.functor
  let F' : (part G).nu (part_good G) ⟶ X.cat := F.functor
  have h₁ : partFunctor G ≫ g' = F' ≫ p' := by
    refine part_hom_ext G fun k α hα => ?_
    let a : G.toFunctor.obj (op k) := ⟨α, hα⟩
    let b : ori k.len ⟶ Y := v.app (op k) α
    have e₁ : homAt G t α hα ≫ p = b := app_congr sq.w (op k) a
    have e₂ : Polygraph.orientals.map α ≫ g = b := by
      rw [hg]
      exact map_yonedaEquiv v α
    have e₁' : (homAt G t α hα).functor ≫ p' = b.functor := functor_congr e₁
    have e₂' : orientalMap (SemiSimplexCategory.homEquiv α) ≫ g' = b.functor :=
      functor_congr e₂
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun f : oriental k.len ⟶ oriental N =>
      f ≫ g') (toPart_comp G α hα)).trans (e₂'.trans (e₁'.symm.trans
        ((congrArg (fun f : oriental k.len ⟶ X.cat => f ≫ p') (hF k α hα)).symm.trans
          (Category.assoc _ _ _)))))
  have h₂ : partHom G ≫ g = F ≫ p := Polygraph.hom_ext h₁
  have sq' : CommSq F (partHom G) p g := ⟨h₂.symm⟩
  have := h
  refine CommSq.HasLift.mk' ⟨yonedaEquiv.symm
    (show (Polygraph.nerve.obj X).obj (op (SemiSimplexCategory.mk N)) from sq'.lift),
    ι_comp_symm_hom G hF sq'.lift sq'.fac_left, ?_⟩
  refine yonedaEquiv.injective ?_
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← hg]
  exact sq'.fac_right

end Part

/-! ## The inclusion of a horn is anodyne -/

/-- **The horn is included in the oriental by an anodyne map.** The two generators that are missing
are the facet opposite to the vertex `k` and the top cell. -/
theorem anodyne_partHom {n : ℕ} (k : Fin (n + 2)) :
    Polygraph.Anodyne (partHom (avoiding (n + 1) {i | i ≠ k})) n
      (DirCx.atom (DirCx.simplex_good (n + 1)) (opp k))
      (DirCx.atom (DirCx.simplex_good (n + 1)) (DirCx.whole (n + 1))) where
  cof := Polygraph.nuMap_cofibration _ _ _
  gen_x := ⟨opp k, rfl⟩
  gen_t := ⟨DirCx.whole (n + 1), rfl⟩
  dim_x := (DirCx.dim_atom (DirCx.simplex_good (n + 1)) (opp k)).trans (opp_dim k)
  dim_t := (DirCx.dim_atom (DirCx.simplex_good (n + 1)) (DirCx.whole (n + 1))).trans
    (DirCx.whole_dim (n + 1))
  new_x := by
    intro a ha h
    obtain ⟨s, rfl⟩ := ha
    have e := DirCx.atom_injective (DirCx.simplex_good (n + 1))
      ((partHom_atom (avoiding (n + 1) {i | i ≠ k}) s).symm.trans h)
    exact ((faces_horn k _).1 (faces_partIncl _ s)).2 e
  new_t := by
    intro a ha h
    obtain ⟨s, rfl⟩ := ha
    have e := DirCx.atom_injective (DirCx.simplex_good (n + 1))
      ((partHom_atom (avoiding (n + 1) {i | i ≠ k}) s).symm.trans h)
    exact ((faces_horn k _).1 (faces_partIncl _ s)).1 e
  gens := by
    intro y hy
    obtain ⟨b, rfl⟩ := hy
    by_cases h₁ : b = opp k
    · exact Or.inl (congrArg (DirCx.atom (DirCx.simplex_good (n + 1))) h₁)
    by_cases h₂ : b = DirCx.whole (n + 1)
    · exact Or.inr (Or.inl (congrArg (DirCx.atom (DirCx.simplex_good (n + 1))) h₂))
    obtain ⟨s, hs⟩ := (mem_partIncl (avoiding (n + 1) {i | i ≠ k}) b).2
      ((faces_horn k b).2 ⟨h₂, h₁⟩)
    exact Or.inr (Or.inr ⟨DirCx.atom (part_good _) s, ⟨s, rfl⟩,
      (partHom_atom (avoiding (n + 1) {i | i ≠ k}) s).trans
        (congrArg (DirCx.atom (DirCx.simplex_good (n + 1))) hs)⟩)
  once := by
    -- the inclusion of the horn goes through the boundary
    have h₁ : (hornIncl k).trans (bdryIncl (n + 1)) =
        partIncl (avoiding (n + 1) {i | i ≠ k}) :=
      DirCx.Incl.toSub_trans (whole_closed (n + 1)) _ _
    have h₂ := (hornIncl k).functor_trans (bdryIncl (n + 1))
      (part_good (avoiding (n + 1) {i | i ≠ k})) (bdryCx_good (n + 1))
      (DirCx.simplex_good (n + 1))
    rw [h₁] at h₂
    have hx := (bdryIncl (n + 1)).functor_atom (bdryCx_good (n + 1)) (DirCx.simplex_good (n + 1))
      (oppB k)
    rcases (horn_anodyne k).once with ⟨w, a, hw, hs, ha⟩ | ⟨w, a, hw, hs, ha⟩
    · exact Or.inl ⟨NUCat.Once.map_of_eq h₂.symm hx hs hw, a,
        (congrArg (fun f : (part (avoiding (n + 1) {i | i ≠ k})).nu (part_good _) ⟶
          oriental (n + 1) => NUCat.Hom.toFun f a) h₂).trans ha⟩
    · exact Or.inr ⟨NUCat.Once.map_of_eq h₂.symm hx hs hw, a,
        (congrArg (fun f : (part (avoiding (n + 1) {i | i ≠ k})).nu (part_good _) ⟶
          oriental (n + 1) => NUCat.Hom.toFun f a) h₂).trans ha⟩

end SSSet

/-! ## The nerve keeps the structure -/

namespace Polygraph

variable {X Y : Polygraph.{0}}

/-- **The nerve of a fibrant polygraph is a Kan complex.** -/
theorem kan_nerve (hX : Fibrant X) : SSSet.Kan (nerve.obj X) := by
  intro n k t
  exact SSSet.exists_extension_nerve (SSSet.avoiding (n + 1) {i | i ≠ k})
    (fun F => hX _ _ _ n _ _ (SSSet.anodyne_partHom k) F) t

/-- **The nerve of a fibration is a Kan fibration.** -/
theorem kanFib_nerve {p : X ⟶ Y} (hp : Fibration p) : SSSet.KanFib (nerve.map p) :=
  fun n k => SSSet.hasLiftingProperty_nerve (SSSet.avoiding (n + 1) {i | i ≠ k})
    (hp _ _ _ n _ _ (SSSet.anodyne_partHom k))

/-- **The nerve of an acyclic fibration is a trivial fibration.** -/
theorem trivFib_nerve {p : X ⟶ Y} (hp : AcyclicFib p) : SSSet.TrivFib (nerve.map p) :=
  fun N => SSSet.hasLiftingProperty_nerve (SSSet.boundarySub N)
    (hp.2 _ _ _ (nuMap_cofibration _ _ _))

end Polygraph

end HenryConjecture641.Lib
