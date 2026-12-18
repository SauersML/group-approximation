/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Faces
public import HenryConjecture641.StrictCat.Statement
public import HenryConjecture641.StrictCat.Sub

/-!
# The nerve of a fibrant category is a Kan complex

* `kan_nerve`: the nerve of a fibrant category without identities is a Kan complex.
* `trivFib_nerve`: the nerve of a trivial fibration is a trivial fibration.

These are the two facts that make the nerve a functor between the homotopy categories; see S. Henry,
arXiv:1807.02627, section 6.4. The proof goes through R. Steiner's theorem that the category of a
complex is free on its atoms. A map from a part of the standard simplex to the nerve of `C` is the
same as a functor to `C` from the category of the corresponding part of the oriental
(`exists_functor_of_map`). The oriental arises from its boundary by adding the top cell, and from a
horn by adding the missing facet and then the top cell, in one end of which this facet occurs once
(`horn_anodyne`).
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory Opposite

namespace HenryConjecture641.Lib

/-! ## The category of a good complex is a finite polygraph -/

theorem DirCx.finPoly_nu (n : ℕ) : ∀ (K : DirCx) (hK : K.Good), Fintype.card K.B ≤ n →
    NUCat.FinPoly (K.nu hK) := by
  have base : ∀ (K : DirCx) (hK : K.Good), IsEmpty K.B → NUCat.FinPoly (K.nu hK) := by
    intro K hK hE
    refine NUCat.FinPoly.empty _ fun (c : K.Cell) => ?_
    have h₁ : ∑ b with K.dim b = 0, c.x true b = 0 :=
      Finset.sum_eq_zero fun b _ => (hE.false b).elim
    exact zero_ne_one (h₁.symm.trans (c.aug true))
  induction n with
  | zero => exact fun K hK h => base K hK (Fintype.card_eq_zero_iff.1 (Nat.le_zero.1 h))
  | succ n ih =>
    intro K hK h
    rcases isEmpty_or_nonempty K.B with hE | hN
    · exact base K hK hE
    · -- a basis element of the highest dimension is the last cell
      obtain ⟨b₀⟩ := hN
      obtain ⟨b, -, hb⟩ :=
        Finset.exists_max_image Finset.univ K.dim ⟨b₀, Finset.mem_univ b₀⟩
      have hS : K.Closed fun a => a ≠ b := by
        intro e b' a _ ha hab
        have h₁ := K.bd_dim e b' a ha
        have h₂ := hb b' (Finset.mem_univ b')
        rw [hab] at h₁
        omega
      obtain ⟨σ, hσ⟩ := steiner_attach (K.sub (fun a => a ≠ b) hS) K (DirCx.sub_good hS hK) hK
        (DirCx.subIncl hS) b fun a => DirCx.mem_range_subIncl hS
      refine NUCat.FinPoly.cell _ _ σ _ (ih _ (DirCx.sub_good hS hK) ?_) hσ
      have h₁ : Fintype.card (K.sub (fun a => a ≠ b) hS).B < Fintype.card K.B :=
        Fintype.card_lt_of_injective_of_notMem (DirCx.subIncl hS).toFun (DirCx.subIncl hS).inj
          (b := b) fun h' => (DirCx.mem_range_subIncl hS).1 h' rfl
      exact Nat.le_of_lt_succ (lt_of_lt_of_le h₁ h)

namespace SSSet

/-- Maps of semi-simplicial sets are compatible with faces. -/
theorem app_map_apply {X Y : SSSet} (t : X ⟶ Y) {k l : SemiSimplexCategory} (β : l ⟶ k)
    (x : X.obj (op k)) : t.app (op l) (X.map β.op x) = Y.map β.op (t.app (op k) x) :=
  NatTrans.naturality_apply t β.op x

/-- The faces of a simplex of the nerve. -/
theorem nerve_map {C : NUCat.{0}} {k l : SemiSimplexCategory} (β : l ⟶ k)
    (f : oriental k.len ⟶ C) :
    ((streetNerve.obj C).map β.op (show (streetNerve.obj C).obj (op k) from f) :
      oriental l.len ⟶ C) = orientalMap (SemiSimplexCategory.homEquiv β) ≫ f := rfl

/-! ## Maps from a part of the simplex are functors -/

section Part

variable {N : ℕ} (G : Subfunctor (simplex N))

theorem mem_comp {k l : SemiSimplexCategory} {α : k ⟶ SemiSimplexCategory.mk N}
    (h : α ∈ G.obj (op k)) (β : l ⟶ k) : β ≫ α ∈ G.obj (op l) := by
  have h' : (simplex N).map β.op α ∈ G.obj (op l) := G.map β.op h
  rw [simplex_map] at h'
  exact h'

/-- The basis elements that belong to `G`. -/
def Faces (s : (DirCx.simplex N).B) : Prop :=
  ∃ (k : SemiSimplexCategory) (α : k ⟶ SemiSimplexCategory.mk N), α ∈ G.obj (op k) ∧
    (incl α).toFun (DirCx.whole k.len) = s

theorem faces_incl {k : SemiSimplexCategory} {α : k ⟶ SemiSimplexCategory.mk N}
    (h : α ∈ G.obj (op k)) (a : (DirCx.simplex k.len).B) : Faces G ((incl α).toFun a) := by
  obtain ⟨l, β, hβ⟩ := exists_face a
  exact ⟨l, β ≫ α, mem_comp G h β, (incl_comp β α _).trans (congrArg (incl α).toFun hβ)⟩

theorem faces_closed : (DirCx.simplex N).Closed (Faces G) := by
  rintro e _ a ⟨k, α, hα, rfl⟩ h
  obtain ⟨a', rfl⟩ := (incl α).closed e (DirCx.whole k.len) a h
  exact faces_incl G hα a'

open Classical in
/-- The part of the complex of the simplex that belongs to `G`. -/
noncomputable def part : DirCx := (DirCx.simplex N).sub (Faces G) (faces_closed G)

open Classical in
theorem part_good : (part G).Good := DirCx.sub_good (faces_closed G) (DirCx.simplex_good N)

open Classical in
/-- The inclusion of this part. -/
noncomputable def partIncl : DirCx.Incl (part G) (DirCx.simplex N) :=
  DirCx.subIncl (faces_closed G)

open Classical in
theorem mem_partIncl (a : (DirCx.simplex N).B) :
    a ∈ Set.range (partIncl G).toFun ↔ Faces G a :=
  DirCx.mem_range_subIncl (faces_closed G)

open Classical in
/-- A face in `G`, as an inclusion into this part. -/
noncomputable def toPart {k : SemiSimplexCategory} (α : k ⟶ SemiSimplexCategory.mk N)
    (h : α ∈ G.obj (op k)) : DirCx.Incl (DirCx.simplex k.len) (part G) :=
  DirCx.Incl.toSub (faces_closed G) (incl α) (faces_incl G h)

/-- The functor of a face in `G`. -/
noncomputable abbrev toPartFunctor {k : SemiSimplexCategory} (α : k ⟶ SemiSimplexCategory.mk N)
    (h : α ∈ G.obj (op k)) : oriental k.len ⟶ (part G).nu (part_good G) :=
  (toPart G α h).functor (DirCx.simplex_good k.len) (part_good G)

/-- The functor of the inclusion. -/
noncomputable abbrev partFunctor : (part G).nu (part_good G) ⟶ oriental N :=
  (partIncl G).functor (part_good G) (DirCx.simplex_good N)

open Classical in
theorem toPart_comp {k : SemiSimplexCategory} (α : k ⟶ SemiSimplexCategory.mk N)
    (h : α ∈ G.obj (op k)) :
    toPartFunctor G α h ≫ partFunctor G = orientalMap (SemiSimplexCategory.homEquiv α) :=
  ((toPart G α h).functor_trans (partIncl G) (DirCx.simplex_good k.len) (part_good G)
    (DirCx.simplex_good N)).symm.trans
    (congrArg (fun i : DirCx.Incl (DirCx.simplex k.len) (DirCx.simplex N) =>
      i.functor (DirCx.simplex_good k.len) (DirCx.simplex_good N))
      (DirCx.Incl.toSub_trans (faces_closed G) (incl α) (faces_incl G h)))

/-- Functors on the part are equal if they are equal on all faces. -/
theorem part_hom_ext {C : NUCat.{0}} {F F' : (part G).nu (part_good G) ⟶ C}
    (h : ∀ (k : SemiSimplexCategory) (α : k ⟶ SemiSimplexCategory.mk N) (hα : α ∈ G.obj (op k)),
      toPartFunctor G α hα ≫ F = toPartFunctor G α hα ≫ F') : F = F' := by
  refine DirCx.nu_hom_ext ?_
  rintro ⟨s, k, α, hα, hs⟩
  have e : (toPart G α hα).toFun (DirCx.whole k.len) = ⟨s, k, α, hα, hs⟩ := Subtype.ext hs
  have e₁ := (toPart G α hα).functor_atom (DirCx.simplex_good k.len) (part_good G)
    (DirCx.whole k.len)
  rw [e] at e₁
  rw [← e₁]
  exact congrArg (fun f : oriental k.len ⟶ C => NUCat.Hom.toFun f
    (DirCx.atom (DirCx.simplex_good k.len) (DirCx.whole k.len))) (h k α hα)

variable {C : NUCat.{0}} (t : G.toFunctor ⟶ streetNerve.obj C)

/-- The value of a map to the nerve, as a functor on an oriental. -/
def simplexAt {k : SemiSimplexCategory} (α : k ⟶ SemiSimplexCategory.mk N)
    (h : α ∈ G.obj (op k)) : oriental k.len ⟶ C :=
  t.app (op k) ⟨α, h⟩

theorem simplexAt_comp {k l : SemiSimplexCategory} (α : k ⟶ SemiSimplexCategory.mk N)
    (h : α ∈ G.obj (op k)) (β : l ⟶ k) : simplexAt G t (β ≫ α) (mem_comp G h β) =
      orientalMap (SemiSimplexCategory.homEquiv β) ≫ simplexAt G t α h := by
  let a : G.toFunctor.obj (op k) := ⟨α, h⟩
  let b : G.toFunctor.obj (op l) := ⟨β ≫ α, mem_comp G h β⟩
  have h₀ : b = G.toFunctor.map β.op a :=
    Subtype.ext ((toFunctor_map_val G β.op a).trans (simplex_map β.op α)).symm
  have h₁ : t.app (op l) b = t.app (op l) (G.toFunctor.map β.op a) :=
    congrArg (fun x => t.app (op l) x) h₀
  have h₂ : t.app (op l) (G.toFunctor.map β.op a) =
      (streetNerve.obj C).map β.op (t.app (op k) a) := app_map_apply t β a
  exact h₁.trans (h₂.trans (nerve_map β (simplexAt G t α h)))

theorem simplexAt_congr {k : SemiSimplexCategory} {α β : k ⟶ SemiSimplexCategory.mk N}
    (e : α = β) (h : α ∈ G.obj (op k)) (h' : β ∈ G.obj (op k)) :
    simplexAt G t α h = simplexAt G t β h' := by
  subst e
  rfl

/-- The value at an atom is the value of a face at its top arrow. -/
theorem simplexAt_atom {k r : SemiSimplexCategory} (α : k ⟶ SemiSimplexCategory.mk N)
    (h : α ∈ G.obj (op k)) (β : r ⟶ k) {a : (DirCx.simplex k.len).B}
    (hβ : (incl β).toFun (DirCx.whole r.len) = a) :
    (simplexAt G t α h).toFun (DirCx.atom (DirCx.simplex_good k.len) a) =
      (simplexAt G t (β ≫ α) (mem_comp G h β)).toFun
        (DirCx.atom (DirCx.simplex_good r.len) (DirCx.whole r.len)) := by
  rw [← hβ, simplexAt_comp]
  exact congrArg (NUCat.Hom.toFun (simplexAt G t α h))
    ((incl β).functor_atom (DirCx.simplex_good r.len) (DirCx.simplex_good k.len)
      (DirCx.whole r.len)).symm

/-- Equal faces of two faces have equal values at the top arrow. -/
theorem simplexAt_top_congr {k k' r : SemiSimplexCategory} {α : k ⟶ SemiSimplexCategory.mk N}
    {α' : k' ⟶ SemiSimplexCategory.mk N} (h : α ∈ G.obj (op k)) (h' : α' ∈ G.obj (op k'))
    {β : r ⟶ k} {β' : r ⟶ k'} (e : β ≫ α = β' ≫ α') :
    (simplexAt G t (β ≫ α) (mem_comp G h β)).toFun
        (DirCx.atom (DirCx.simplex_good r.len) (DirCx.whole r.len)) =
      (simplexAt G t (β' ≫ α') (mem_comp G h' β')).toFun
        (DirCx.atom (DirCx.simplex_good r.len) (DirCx.whole r.len)) :=
  congrArg (fun f : oriental r.len ⟶ C => NUCat.Hom.toFun f
    (DirCx.atom (DirCx.simplex_good r.len) (DirCx.whole r.len)))
    (simplexAt_congr G t e (mem_comp G h β) (mem_comp G h' β'))

/-- **A map from a part of the simplex to the nerve of `C` is a functor to `C`.** -/
theorem exists_functor_of_map : ∃ F : (part G).nu (part_good G) ⟶ C,
    ∀ (k : SemiSimplexCategory) (α : k ⟶ SemiSimplexCategory.mk N) (h : α ∈ G.obj (op k)),
      toPartFunctor G α h ≫ F = simplexAt G t α h := by
  refine (DirCx.exists_glue (part_good G) (D := C)
    (J := Σ k : SemiSimplexCategory, {α : k ⟶ SemiSimplexCategory.mk N // α ∈ G.obj (op k)})
    (fun j => DirCx.simplex j.1.len) (fun j => DirCx.simplex_good j.1.len)
    (fun j => toPart G j.2.1 j.2.2) (fun j => simplexAt G t j.2.1 j.2.2) ?_ ?_).elim
    fun F hF => ⟨F, fun k α h => hF ⟨k, α, h⟩⟩
  · rintro ⟨s, k, α, hα, hs⟩
    have e : (toPart G α hα).toFun (DirCx.whole k.len) = ⟨s, k, α, hα, hs⟩ := Subtype.ext hs
    exact ⟨⟨k, α, hα⟩, DirCx.whole k.len, e⟩
  · rintro ⟨k, α, hα⟩ ⟨k', α', hα'⟩ a a' h
    have h₀ : (toPart G α hα).toFun a = (toPart G α' hα').toFun a' := h
    have h₁ : (incl α).toFun a = (incl α').toFun a' :=
      congrArg (fun x : (part G).B => (partIncl G).toFun x) h₀
    obtain ⟨r, β, hβ⟩ := exists_face (m := k) a
    obtain ⟨r', β', hβ'⟩ := exists_face (m := k') a'
    have e : (incl (β ≫ α)).toFun (DirCx.whole r.len) =
        (incl (β' ≫ α')).toFun (DirCx.whole r'.len) :=
      (incl_comp β α _).trans ((congrArg (incl α).toFun hβ).trans (h₁.trans
        ((congrArg (incl α').toFun hβ').symm.trans (incl_comp β' α' _).symm)))
    have e₁ : r.len + 1 = r'.len + 1 :=
      (card_incl_whole (β ≫ α)).symm.trans ((congrArg (fun s : (DirCx.simplex N).B => s.1.card)
        e).trans (card_incl_whole (β' ≫ α')))
    obtain rfl : r = r' := SemiSimplexCategory.ext (Nat.succ.inj e₁)
    have e₂ : β ≫ α = β' ≫ α' := hom_eq_of_incl_whole e
    exact (simplexAt_atom G t α hα β hβ).trans ((simplexAt_top_congr G t hα hα' e₂).trans
      (simplexAt_atom G t α' hα' β' hβ').symm)

variable {t}

/-- If a functor on the oriental extends the functor of `t`, then the simplex extends `t`. -/
theorem ι_comp_symm {F : (part G).nu (part_good G) ⟶ C}
    (hF : ∀ (k : SemiSimplexCategory) (α : k ⟶ SemiSimplexCategory.mk N) (h : α ∈ G.obj (op k)),
      toPartFunctor G α h ≫ F = simplexAt G t α h)
    (g : oriental N ⟶ C) (hg : partFunctor G ≫ g = F) :
    G.ι ≫ yonedaEquiv.symm (show (streetNerve.obj C).obj (op (SemiSimplexCategory.mk N)) from g) =
      t := by
  ext ⟨k⟩ a
  obtain ⟨α, h⟩ := a
  have h₁ : orientalMap (SemiSimplexCategory.homEquiv α) ≫ g = simplexAt G t α h :=
    (congrArg (fun f : oriental k.len ⟶ oriental N => f ≫ g) (toPart_comp G α h)).symm.trans
      ((Category.assoc _ _ _).trans ((congrArg (fun f : (part G).nu (part_good G) ⟶ C =>
        toPartFunctor G α h ≫ f) hg).trans (hF k α h)))
  exact h₁

end Part

/-! ## Trivial fibrations -/

theorem faces_boundary {N : ℕ} (s : (DirCx.simplex N).B) :
    Faces (boundarySub N) s ↔ s ≠ DirCx.whole N := by
  constructor
  · rintro ⟨k, α, hα, rfl⟩ h
    have h₁ : k.len < N := hα
    have h₂ : k.len + 1 = N + 1 := (card_incl_whole α).symm.trans
      ((congrArg (fun s : (DirCx.simplex N).B => s.1.card) h).trans (DirCx.card_whole N))
    omega
  · intro h
    obtain ⟨k, α, hα⟩ := exists_face (m := SemiSimplexCategory.mk N) s
    refine ⟨k, α, ?_, hα⟩
    have h₁ : s.1 ≠ Finset.univ := fun h' => h (Subtype.ext h')
    have h₂ : s.1.card < N + 1 := (Finset.card_lt_card (Finset.ssubset_univ_iff.2 h₁)).trans_eq
      (Finset.card_fin (N + 1))
    have h₃ : s.1.card = k.len + 1 :=
      (congrArg (fun s : (DirCx.simplex N).B => s.1.card) hα).symm.trans (card_incl_whole α)
    have h₄ : k.len < N := by omega
    exact h₄

/-- **The nerve of a trivial fibration is a trivial fibration.** -/
theorem trivFib_nerve {C D : NUCat.{0}} {p : C ⟶ D} (hp : NUCat.TrivFib p) :
    TrivFib (streetNerve.map p) := by
  intro N
  constructor
  intro t v sq
  obtain ⟨F, hF⟩ := exists_functor_of_map (boundarySub N) t
  obtain ⟨g, hg⟩ : ∃ g : oriental N ⟶ D, g = yonedaEquiv v := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ := steiner_attach (part (boundarySub N)) (DirCx.simplex N)
    (part_good (boundarySub N)) (DirCx.simplex_good N) (partIncl (boundarySub N)) (DirCx.whole N)
    fun a => (mem_partIncl (boundarySub N) a).trans (faces_boundary a)
  have h₁ : partFunctor (boundarySub N) ≫ g = F ≫ p := by
    refine part_hom_ext (boundarySub N) fun k α hα => ?_
    let a : (boundarySub N).toFunctor.obj (op k) := ⟨α, hα⟩
    have e₁ : simplexAt (boundarySub N) t α hα ≫ p = v.app (op k) α :=
      app_congr sq.w (op k) a
    have e₂ : orientalMap (SemiSimplexCategory.homEquiv α) ≫ g = v.app (op k) α := by
      rw [hg]
      exact map_yonedaEquiv v α
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun f : oriental k.len ⟶ oriental N =>
      f ≫ g) (toPart_comp (boundarySub N) α hα)).trans (e₂.trans (e₁.symm.trans
        ((congrArg (fun f : oriental k.len ⟶ C => f ≫ p) (hF k α hα)).symm.trans
          (Category.assoc _ _ _)))))
  obtain ⟨k, hk, hk'⟩ := hσ.lift hp F g h₁
  refine CommSq.HasLift.mk' ⟨yonedaEquiv.symm
    (show (streetNerve.obj C).obj (op (SemiSimplexCategory.mk N)) from k),
    ι_comp_symm (boundarySub N) hF k hk, ?_⟩
  refine yonedaEquiv.injective ?_
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← hg]
  exact hk'

/-! ## Horns -/

section Horn

variable {n : ℕ} (k : Fin (n + 2))

/-- The facet opposite to the vertex `k`. -/
def opp : (DirCx.simplex (n + 1)).B :=
  ⟨Finset.univ.erase k,
    ⟨k.succAbove 0, Finset.mem_erase.2 ⟨Fin.succAbove_ne k 0, Finset.mem_univ _⟩⟩⟩

theorem opp_dim : (DirCx.simplex (n + 1)).dim (opp k) = n := by
  have h : (opp k).1.card = n + 1 + 1 - 1 :=
    (Finset.card_erase_of_mem (Finset.mem_univ k)).trans
      (congrArg (· - 1) (Finset.card_fin (n + 1 + 1)))
  change (opp k).1.card - 1 = n
  omega

theorem opp_ne_whole : opp k ≠ DirCx.whole (n + 1) := by
  intro h
  have h₁ : k ∈ (opp k).1 := by
    rw [h]
    exact Finset.mem_univ k
  exact (Finset.mem_erase.1 h₁).1 rfl

/-- The missing facet occurs in exactly one end of the top arrow. -/
theorem atom_opp (e : Bool) :
    (DirCx.atom (DirCx.simplex_good (n + 1)) (DirCx.whole (n + 1))).x e (opp k) =
      if Simplex.par (Finset.univ.erase k) k = e then 1 else 0 := by
  refine (congrArg (fun x : (DirCx.simplex (n + 1)).Cell => x.x e (opp k))
    (DirCx.atom_simplexOn _ _)).trans ?_
  change Simplex.af e Finset.univ (Finset.univ.erase k) = _
  unfold Simplex.af
  by_cases h : Simplex.par (Finset.univ.erase k) k = e
  · rw [ite_eq_left h]
    refine ite_eq_left ⟨Finset.erase_subset _ _, fun w hw => ?_⟩
    have hw' := (Finset.mem_sdiff.1 hw).2
    have hwk : w = k := Classical.byContradiction fun h' =>
      hw' (Finset.mem_erase.2 ⟨h', Finset.mem_univ w⟩)
    rw [hwk]
    exact h
  · rw [ite_eq_right h]
    exact ite_eq_right fun h' => h (h'.2 k (Finset.mem_sdiff.2
      ⟨Finset.mem_univ k, fun h₁ => (Finset.mem_erase.1 h₁).1 rfl⟩))

theorem faces_horn (s : (DirCx.simplex (n + 1)).B) :
    Faces (avoiding (n + 1) {i | i ≠ k}) s ↔ s ≠ DirCx.whole (n + 1) ∧ s ≠ opp k := by
  constructor
  · rintro ⟨l, α, ⟨i, hi, hx⟩, rfl⟩
    have h₁ : i ∉ ((incl α).toFun (DirCx.whole l.len)).1 := fun h' => by
      obtain ⟨x, h⟩ := (mem_incl_whole α i).1 h'
      exact hx x h
    refine ⟨fun h => h₁ ?_, fun h => h₁ ?_⟩
    · rw [h]
      exact Finset.mem_univ i
    · rw [h]
      exact Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨i, hi, his⟩ : ∃ i, i ≠ k ∧ i ∉ s.1 := by
      refine Classical.byContradiction fun no => ?_
      have h₃ : ∀ i, i ≠ k → i ∈ s.1 := fun i hi =>
        Classical.byContradiction fun h => no ⟨i, hi, h⟩
      by_cases hk : k ∈ s.1
      · refine h₁ (Subtype.ext (Finset.eq_univ_iff_forall.2 fun i => ?_))
        by_cases hi : i = k
        · rw [hi]
          exact hk
        · exact h₃ i hi
      · refine h₂ (Subtype.ext (Finset.ext fun i => ⟨fun hi => ?_, fun hi => ?_⟩))
        · exact Finset.mem_erase.2 ⟨fun h => hk (h ▸ hi), Finset.mem_univ i⟩
        · exact h₃ i (Finset.mem_erase.1 hi).1
    obtain ⟨l, α, hα⟩ := exists_face (m := SemiSimplexCategory.mk (n + 1)) s
    refine ⟨l, α, ⟨i, hi, fun x hx => his ?_⟩, hα⟩
    rw [← hα]
    exact (mem_incl_whole α i).2 ⟨x, hx⟩

theorem whole_closed (N : ℕ) : (DirCx.simplex N).Closed fun a => a ≠ DirCx.whole N := by
  intro e b a _ ha hab
  have h₁ := (DirCx.simplex N).bd_dim e b a ha
  have h₂ : b.1.card ≤ N + 1 := (Finset.card_le_univ b.1).trans_eq (Fintype.card_fin (N + 1))
  have h₃ : (DirCx.simplex N).dim b = b.1.card - 1 := rfl
  rw [hab, DirCx.whole_dim] at h₁
  omega

/-- The boundary of the oriental. -/
def bdryCx (N : ℕ) : DirCx :=
  (DirCx.simplex N).sub (fun a => a ≠ DirCx.whole N) (whole_closed N)

theorem bdryCx_good (N : ℕ) : (bdryCx N).Good :=
  DirCx.sub_good (whole_closed N) (DirCx.simplex_good N)

/-- Its inclusion. -/
def bdryIncl (N : ℕ) : DirCx.Incl (bdryCx N) (DirCx.simplex N) := DirCx.subIncl (whole_closed N)

theorem mem_bdryIncl {N : ℕ} (a : (DirCx.simplex N).B) :
    a ∈ Set.range (bdryIncl N).toFun ↔ a ≠ DirCx.whole N :=
  DirCx.mem_range_subIncl (whole_closed N)

/-- The missing facet in the boundary. -/
def oppB : (bdryCx (n + 1)).B := ⟨opp k, opp_ne_whole k⟩

/-- The horn in the boundary. -/
noncomputable def hornIncl :
    DirCx.Incl (part (avoiding (n + 1) {i | i ≠ k})) (bdryCx (n + 1)) :=
  DirCx.Incl.toSub (whole_closed (n + 1)) (partIncl (avoiding (n + 1) {i | i ≠ k}))
    fun a => ((faces_horn k a.1).1 a.2).1

theorem mem_hornIncl (a : (bdryCx (n + 1)).B) :
    a ∈ Set.range (hornIncl k).toFun ↔ a ≠ oppB k := by
  constructor
  · rintro ⟨s, rfl⟩ h
    have h' := congrArg Subtype.val h
    exact ((faces_horn k s.1).1 s.2).2 h'
  · intro h
    exact ⟨⟨a.1, (faces_horn k a.1).2 ⟨a.2, fun h' => h (Subtype.ext h')⟩⟩, Subtype.ext rfl⟩

/-- **The inclusion of a horn is anodyne.** The missing facet is added first, then the top cell;
the facet occurs once in one end of the top cell and not in the other. -/
theorem horn_anodyne : NUCat.Anodyne
    ((hornIncl k).functor (part_good (avoiding (n + 1) {i | i ≠ k})) (bdryCx_good (n + 1)))
    ((bdryIncl (n + 1)).functor (bdryCx_good (n + 1)) (DirCx.simplex_good (n + 1))) n
    (DirCx.atom (bdryCx_good (n + 1)) (oppB k))
    (DirCx.atom (DirCx.simplex_good (n + 1)) (DirCx.whole (n + 1))) where
  poly := DirCx.finPoly_nu _ _ _ le_rfl
  first := by
    have h := steiner_attach (part (avoiding (n + 1) {i | i ≠ k})) (bdryCx (n + 1))
      (part_good _) (bdryCx_good (n + 1)) (hornIncl k) (oppB k) (mem_hornIncl k)
    have hd : (bdryCx (n + 1)).dim (oppB k) = n := opp_dim k
    rw [hd] at h
    exact h
  second := by
    have h := steiner_attach (bdryCx (n + 1)) (DirCx.simplex (n + 1)) (bdryCx_good (n + 1))
      (DirCx.simplex_good (n + 1)) (bdryIncl (n + 1)) (DirCx.whole (n + 1)) mem_bdryIncl
    rw [DirCx.whole_dim] at h
    exact h
  once := by
    obtain ⟨t, ht⟩ : ∃ t : (DirCx.simplex (n + 1)).Cell,
      t = DirCx.atom (DirCx.simplex_good (n + 1)) (DirCx.whole (n + 1)) := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q : Bool, q = Simplex.par (Finset.univ.erase k) k := ⟨_, rfl⟩
    have ht₁ : (DirCx.simplex (n + 1)).cat.HasDim (n + 1) t := by
      have h := (DirCx.isAtom_atom (DirCx.simplex_good (n + 1)) (DirCx.whole (n + 1))).hasDim
      rw [DirCx.whole_dim] at h
      rw [ht]
      exact h
    have ht₂ (e : Bool) : t.x e (opp k) = if q = e then 1 else 0 := by
      rw [ht, hq]
      exact atom_opp k e
    -- both ends of the top cell lie in the boundary
    have hcut (e : Bool) : (DirCx.simplex (n + 1)).cat.HasDim n (t.cut e n) := by
      cases e
      · exact (DirCx.nonUnital (DirCx.simplex_good (n + 1))).src_dim n (n + 1) t ht₁
          (Nat.lt_succ_self n)
      · exact (DirCx.nonUnital (DirCx.simplex_good (n + 1))).tgt_dim n (n + 1) t ht₁
          (Nat.lt_succ_self n)
    have hy (e : Bool) : ∃ y : (bdryCx (n + 1)).Cell, (bdryIncl (n + 1)).push y = t.cut e n := by
      refine (bdryIncl (n + 1)).exists_push mem_bdryIncl (t.cut e n) fun e' => ?_
      refine DirCx.Cell.cut_gt t e' ?_
      rw [DirCx.whole_dim]
      exact Nat.lt_succ_self n
    have hval (e : Bool) (y : (bdryCx (n + 1)).Cell)
        (h : (bdryIncl (n + 1)).push y = t.cut e n) (e' : Bool) :
        y.x e' (oppB k) = if q = e then 1 else 0 := by
      rw [← (bdryIncl (n + 1)).push_f y e' (oppB k), h]
      exact (DirCx.Cell.cut_eq t e' (opp_dim k)).trans (ht₂ e)
    -- the end that contains the missing facet
    obtain ⟨w, hw, hw'⟩ : ∃ w : (bdryCx (n + 1)).Cell, NUCat.Once
        ((hornIncl k).functor (part_good (avoiding (n + 1) {i | i ≠ k})) (bdryCx_good (n + 1)))
        (DirCx.atom (bdryCx_good (n + 1)) (oppB k)) w ∧
        (bdryIncl (n + 1)).push w = t.cut q n := by
      obtain ⟨y, h⟩ := hy q
      have h₁ : (DirCx.simplex (n + 1)).cat.HasDim n ((bdryIncl (n + 1)).push y) := by
        rw [h]
        exact hcut q
      have h₂ : (bdryCx (n + 1)).cat.HasDim n y := (NUCat.Hom.hasDim_iff ((bdryIncl
        (n + 1)).functor (bdryCx_good (n + 1)) (DirCx.simplex_good (n + 1)))).1 h₁
      have hd : (bdryCx (n + 1)).dim (oppB k) = n := opp_dim k
      refine ⟨y, steiner_once (e := true) _ _ _ _ _ _ (mem_hornIncl k) y ?_ ?_, h⟩
      · rw [hd]
        exact h₂
      · exact (hval q y h true).trans (ite_eq_left rfl)
    -- the other end lies in the horn
    obtain ⟨a, ha⟩ : ∃ a : (part (avoiding (n + 1) {i | i ≠ k})).Cell,
        (bdryIncl (n + 1)).push ((hornIncl k).push a) = t.cut (!q) n := by
      obtain ⟨y, h⟩ := hy (!q)
      have hne : ∀ p : Bool, ¬ p = !p := by decide
      obtain ⟨a, ha⟩ := (hornIncl k).exists_push (mem_hornIncl k) y fun e' =>
        (hval (!q) y h e').trans (ite_eq_right (hne q))
      exact ⟨a, by rw [ha, h]⟩
    rw [← ht]
    cases q with
    | false => exact Or.inl ⟨w, a, hw, hw', ha⟩
    | true => exact Or.inr ⟨w, a, hw, hw', ha⟩

end Horn

/-- **The nerve of a fibrant category is a Kan complex.** -/
theorem kan_nerve {C : NUCat.{0}} (hC : NUCat.Fibrant C) : Kan (streetNerve.obj C) := by
  intro n k t
  obtain ⟨F, hF⟩ := exists_functor_of_map (avoiding (n + 1) {i | i ≠ k}) t
  obtain ⟨g, hg⟩ := hC _ _ _ _ _ n _ _ (horn_anodyne k) F
  refine ⟨yonedaEquiv.symm
    (show (streetNerve.obj C).obj (op (SemiSimplexCategory.mk (n + 1))) from g),
    ι_comp_symm (avoiding (n + 1) {i | i ≠ k}) hF g (Eq.trans ?_ hg)⟩
  have h₁ : (hornIncl k).trans (bdryIncl (n + 1)) = partIncl (avoiding (n + 1) {i | i ≠ k}) :=
    DirCx.Incl.toSub_trans (whole_closed (n + 1)) _ _
  have h₂ := (hornIncl k).functor_trans (bdryIncl (n + 1))
    (part_good (avoiding (n + 1) {i | i ≠ k})) (bdryCx_good (n + 1)) (DirCx.simplex_good (n + 1))
  rw [h₁] at h₂
  exact (congrArg (fun f : (part (avoiding (n + 1) {i | i ≠ k})).nu (part_good _) ⟶
    oriental (n + 1) => f ≫ g) h₂).trans (Category.assoc _ _ _)

end SSSet

end HenryConjecture641.Lib
