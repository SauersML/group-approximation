import GroupApproximation.SemiSimplicial.Lifting
import GroupApproximation.StrictCat.Filler
import GroupApproximation.StrictCat.Statement

set_option autoImplicit false

/-!
# The nerve of a fibrant category is a Kan complex

* `streetNerve_kan`: the nerve of a fibrant category is a Kan complex.
* `streetNerve_trivFib`: the nerve of a trivial fibration is a trivial fibration.

In print this is S. Henry, arXiv:1807.02627, Proposition 5.4.10 with Lemma 6.3.5.

Boundary and horn are treated together. Let `G` be a family of faces of `Δ^n` that contains with a
face all its faces, and let `S` be the part of the complex of `Δ^n` that consists of these faces
(`Covers`). Then maps from `G` to the nerve of `C` are the same as functors from the category of `S`
to `C` (`exists_glues`, `Glues.hom_ext`, `Glues.inj`). For the boundary, a functor on this part
lifts through a trivial fibration because the category of `Δ^n` arises by adding a free cell. For
the horn, two free cells are added, the missing facet and the whole simplex, and the facet occurs
exactly once in one end of the simplex and not in the other (`horn_anodyne`).
-/

open CategoryTheory Opposite

namespace Simpson

namespace DirCx

/-! ## Finite polygraphs -/

theorem finPoly_of_isEmpty (K : DirCx) (hK : K.Good) (h : IsEmpty K.B) :
    NUCat.FinPoly (K.nu hK) := by
  refine .empty _ fun (x : K.Cell) => ?_
  have h₁ : ∑ b with K.dim b = 0, x.x true b = 0 :=
    Finset.sum_eq_zero fun b _ => (h.false b).elim
  exact zero_ne_one (h₁.symm.trans (x.aug true))

/-- The induction, on a bound for the number of basis elements. -/
theorem finPoly_of_card (n : ℕ) :
    ∀ (K : DirCx) (hK : K.Good), Fintype.card K.B ≤ n → NUCat.FinPoly (K.nu hK) := by
  induction n with
  | zero =>
    exact fun K hK h => finPoly_of_isEmpty K hK (Fintype.card_eq_zero_iff.1 (Nat.le_zero.1 h))
  | succ n ih =>
    intro K hK h
    rcases isEmpty_or_nonempty K.B with h₀ | h₀
    · exact finPoly_of_isEmpty K hK h₀
    · obtain ⟨b, _, hb⟩ := Finset.exists_max_image (Finset.univ : Finset K.B) K.dim
        Finset.univ_nonempty
      have hS : K.Closed (fun a => a ≠ b) := by
        intro e c a _ hca hab
        have h₁ := K.bd_dim e c a hca
        have h₂ := hb c (Finset.mem_univ c)
        rw [hab] at h₁
        omega
      have hc : Fintype.card (K.sub (fun a => a ≠ b) hS).B < Fintype.card K.B :=
        Fintype.card_lt_of_injective_of_notMem (subIncl hS).toFun (subIncl hS).inj (b := b)
          fun h' => (mem_range_subIncl hS).1 h' rfl
      obtain ⟨σ, hσ⟩ := steiner_attach (K.sub (fun a => a ≠ b) hS) K (sub_good hS hK) hK
        (subIncl hS) b fun _ => mem_range_subIncl hS
      exact .cell _ _ σ _ (ih _ (sub_good hS hK) (by omega)) hσ

/-- **The category of a good complex is a finite polygraph**: remove an element of the largest
dimension, one after the other. -/
theorem finPoly_nu (K : DirCx) (hK : K.Good) : NUCat.FinPoly (K.nu hK) :=
  finPoly_of_card _ K hK le_rfl

/-- `steiner_attach` with a name for the dimension. -/
theorem attach_dim {L K : DirCx} (i : Incl L K) (hL : L.Good) (hK : K.Good) {b : K.B}
    (hb : ∀ a, a ∈ Set.range i.toFun ↔ a ≠ b) {n : ℕ} (hd : K.dim b = n) :
    ∃ σ, NUCat.Attach (i.functor hL hK) n σ (atom hK b) := by
  subst hd
  exact steiner_attach L K hL hK i b hb

/-! ## Faces of the simplex -/

variable {m n : ℕ}

theorem exists_face_trans (f : Fin (m + 1) ↪o Fin (n + 1)) (a : (simplex m).B) :
    ∃ (l : ℕ) (g : Fin (l + 1) ↪o Fin (m + 1)), (simplexIncl g).toFun (full l) = a ∧
      (simplexIncl f).toFun a = (simplexIncl (g.trans f)).toFun (full l) := by
  obtain ⟨l, g, hg, _⟩ := exists_face a
  refine ⟨l, g, hg, ?_⟩
  rw [← hg]
  exact (congrArg (fun i => Incl.toFun i (full l)) (simplexIncl_trans g f)).symm

theorem face_card (f : Fin (m + 1) ↪o Fin (n + 1)) :
    ((simplexIncl f).toFun (full m)).1.card = m + 1 :=
  (Finset.card_map f.toEmbedding).trans (Finset.card_univ.trans (Fintype.card_fin _))

theorem mem_face (f : Fin (m + 1) ↪o Fin (n + 1)) (i : Fin (n + 1)) :
    i ∈ ((simplexIncl f).toFun (full m)).1 ↔ ∃ x, f x = i := by
  refine Finset.mem_map.trans ⟨?_, ?_⟩
  · rintro ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, Finset.mem_univ x, hx⟩

theorem eq_full {b : (simplex n).B} (h : (simplex n).dim b = n) : b = full n := by
  have h₁ := Finset.card_pos.2 b.2
  have h₂ : b.1.card - 1 = n := h
  exact Subtype.ext (Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega))

theorem face_eq_full (f : Fin (m + 1) ↪o Fin (n + 1)) :
    (simplexIncl f).toFun (full m) = full n ↔ m = n := by
  constructor
  · intro h
    have h₁ := congrArg (fun s : (simplex n).B => (simplex n).dim s) h
    have h₂ : (simplex n).dim ((simplexIncl f).toFun (full m)) = m :=
      ((simplexIncl f).dim_eq (full m)).trans (full_dim m)
    exact h₂.symm.trans (h₁.trans (full_dim n))
  · intro h
    exact eq_full (((simplexIncl f).dim_eq (full m)).trans ((full_dim m).trans h))

theorem facet_dim (k : Fin (n + 2)) : (simplex (n + 1)).dim (facet k) = n :=
  ((simplexIncl (Fin.succAboveOrderEmb k)).dim_eq (full n)).trans (full_dim n)

/-- The facet opposite to `k` occurs once in one half of the atom of the whole simplex, and not in
the other half. -/
theorem atom_full_facet (k : Fin (n + 2)) (s : Bool) :
    (atom (simplex_good (n + 1)) (full (n + 1))).x s (facet k) =
      if Simplex.par (facet k).1 k = s then 1 else 0 := by
  have hn : k ∉ (facet k).1 := by
    rw [facet_val]
    exact Finset.notMem_erase k _
  rw [atom_simplexOn]
  change Simplex.af s (full (n + 1)).1 (facet k).1 = _
  refine if_congr ⟨fun h => h.2 k (Finset.mem_sdiff.2 ⟨Finset.mem_univ k, hn⟩),
    fun h => ⟨Finset.subset_univ _, fun w hw => ?_⟩⟩ rfl rfl
  have hwk : w = k := by
    by_contra hne
    refine (Finset.mem_sdiff.1 hw).2 ?_
    rw [facet_val]
    exact Finset.mem_erase.2 ⟨hne, Finset.mem_univ w⟩
  rw [hwk]
  exact h

/-! ## The boundary and the horn, as parts of the complex -/

/-- `s` is not the whole simplex. -/
def Proper (s : (simplex n).B) : Prop := s ≠ full n

instance : DecidablePred (Proper (n := n)) := fun s =>
  inferInstanceAs (Decidable (s ≠ full n))

theorem proper_closed (n : ℕ) : (simplex n).Closed Proper := fun e b a _ h h' =>
  h (by rw [h']; exact full_out e b)

/-- `s` is neither the whole simplex nor the facet opposite to `k`. -/
def InHorn (k : Fin (n + 2)) (s : (simplex (n + 1)).B) : Prop := s ≠ full (n + 1) ∧ s ≠ facet k

instance (k : Fin (n + 2)) : DecidablePred (InHorn k) := fun s =>
  inferInstanceAs (Decidable (s ≠ full (n + 1) ∧ s ≠ facet k))

theorem inHorn_closed (k : Fin (n + 2)) : (simplex (n + 1)).Closed (InHorn k) := by
  intro e b a hb h
  refine ⟨proper_closed (n + 1) e b a hb.1 h, fun h' => hb.1 ?_⟩
  have h₁ := (simplex (n + 1)).bd_dim e b a h
  rw [h', facet_dim k] at h₁
  exact eq_full h₁.symm

/-- The complex of the boundary. -/
abbrev boundaryCx (n : ℕ) : DirCx := (simplex n).sub Proper (proper_closed n)

/-- The horn, as a part of the boundary. -/
def hornIncl (k : Fin (n + 2)) :
    Incl ((simplex (n + 1)).sub (InHorn k) (inHorn_closed k)) (boundaryCx (n + 1)) :=
  (subIncl (inHorn_closed k)).toSub (proper_closed (n + 1)) fun a => a.2.1

/-- The facet opposite to `k`, as an element of the boundary. -/
def facetIn (k : Fin (n + 2)) : (boundaryCx (n + 1)).B :=
  ⟨facet k, fun h => by
    have h₁ := facet_dim k
    rw [h, full_dim] at h₁
    omega⟩

theorem hornIncl_range (k : Fin (n + 2)) (a : (boundaryCx (n + 1)).B) :
    a ∈ Set.range (hornIncl k).toFun ↔ a ≠ facetIn k := by
  constructor
  · rintro ⟨u, rfl⟩ h
    exact u.2.2 (congrArg Subtype.val h)
  · exact fun h => ⟨⟨a.1, a.2, fun h' => h (Subtype.ext h')⟩, rfl⟩

/-- The end `s` of the whole simplex, as an arrow of the boundary. The facet opposite to `k` occurs
in it once, or not at all. -/
theorem exists_half (k : Fin (n + 2)) (s : Bool) : ∃ w : (boundaryCx (n + 1)).Cell,
    (subIncl (proper_closed (n + 1))).push w =
        (atom (simplex_good (n + 1)) (full (n + 1))).cut s n ∧
      (boundaryCx (n + 1)).cat.HasDim n w ∧
      ∀ e, w.x e (facetIn k) = if Simplex.par (facet k).1 k = s then 1 else 0 := by
  have hW := simplex_good (n + 1)
  have hV := sub_good (proper_closed (n + 1)) hW
  have hd := full_dim (n + 1)
  obtain ⟨w, hw⟩ := (subIncl (proper_closed (n + 1))).exists_push (b := full (n + 1))
    (fun _ => mem_range_subIncl (proper_closed (n + 1))) ((atom hW (full (n + 1))).cut s n)
    fun e => Cell.cut_gt _ e (by rw [hd]; exact Nat.lt_succ_self n)
  refine ⟨w, hw, ?_, fun e => ?_⟩
  · refine (NUCat.Hom.hasDim_iff ((subIncl (proper_closed (n + 1))).functor hV hW)).1 ?_
    have h₁ := (isAtom_atom hW (full (n + 1))).hasDim
    rw [hd] at h₁
    have h₂ : (simplex (n + 1)).cat.HasDim n ((atom hW (full (n + 1))).cut s n) := by
      cases s
      · exact (nonUnital hW).src_dim n _ _ h₁ (Nat.lt_succ_self n)
      · exact (nonUnital hW).tgt_dim n _ _ h₁ (Nat.lt_succ_self n)
    exact Eq.mpr (congrArg ((simplex (n + 1)).cat.HasDim n) hw) h₂
  · have h₁ := (subIncl (proper_closed (n + 1))).push_f w e (facetIn k)
    rw [hw] at h₁
    exact h₁.symm.trans ((Cell.cut_eq _ e (facet_dim k)).trans (atom_full_facet k s))

end DirCx

/-! ## Simplices of the nerve -/

open DirCx

variable {l m n : ℕ} {C D : NUCat.{0}}

/-- The face map of an order embedding of the vertices. -/
def faceMor (f : Fin (m + 1) ↪o Fin (n + 1)) :
    SemiSimplexCategory.mk m ⟶ SemiSimplexCategory.mk n :=
  SemiSimplexCategory.homEquiv.symm f

theorem homEquiv_faceMor (f : Fin (m + 1) ↪o Fin (n + 1)) :
    SemiSimplexCategory.homEquiv (faceMor f) = f :=
  SemiSimplexCategory.homEquiv.apply_symm_apply f

theorem exists_faceMor (α : SemiSimplexCategory.mk m ⟶ SemiSimplexCategory.mk n) :
    ∃ f : Fin (m + 1) ↪o Fin (n + 1), faceMor f = α :=
  ⟨SemiSimplexCategory.homEquiv α, SemiSimplexCategory.homEquiv.symm_apply_apply α⟩

theorem vert_faceMor (f : Fin (m + 1) ↪o Fin (n + 1)) (x : Fin (m + 1)) :
    SSSet.vert (faceMor f) x = f x :=
  congrArg (fun e : Fin (m + 1) ↪o Fin (n + 1) => e x) (homEquiv_faceMor f)

theorem faceMor_trans (g : Fin (l + 1) ↪o Fin (m + 1)) (f : Fin (m + 1) ↪o Fin (n + 1)) :
    faceMor (g.trans f) = faceMor g ≫ faceMor f := by
  apply SemiSimplexCategory.homEquiv.injective
  rw [SemiSimplexCategory.homEquiv_comp, homEquiv_faceMor, homEquiv_faceMor, homEquiv_faceMor]

/-- The faces of a simplex of the nerve. -/
theorem streetNerve_map (f : Fin (m + 1) ↪o Fin (n + 1)) (s : oriental n ⟶ C) :
    ((streetNerve.obj C).map (faceMor f).op s : oriental m ⟶ C) = orientalMap f ≫ s := by
  have h := congrArg (fun e : Fin (m + 1) ↪o Fin (n + 1) => orientalMap e ≫ s) (homEquiv_faceMor f)
  exact h

/-- The simplices of the nerve, as maps of semi-simplicial sets. -/
def simplexEquiv (C : NUCat.{0}) (n : ℕ) :
    (SSSet.simplex n ⟶ streetNerve.obj C) ≃ (oriental n ⟶ C) := yonedaEquiv

theorem simplexEquiv_comp (y : SSSet.simplex n ⟶ streetNerve.obj C) (p : C ⟶ D) :
    simplexEquiv D n (y ≫ streetNerve.map p) = simplexEquiv C n y ≫ p := rfl

theorem app_faceMor (y : SSSet.simplex n ⟶ streetNerve.obj C) (f : Fin (m + 1) ↪o Fin (n + 1)) :
    (y.app (op ⟨m⟩) (faceMor f) : oriental m ⟶ C) = orientalMap f ≫ simplexEquiv C n y :=
  (map_yonedaEquiv y (faceMor f)).symm.trans (streetNerve_map f (simplexEquiv C n y))

/-! ## Families of faces -/

variable {G : Subfunctor (SSSet.simplex n)} {f : Fin (m + 1) ↪o Fin (n + 1)}

/-- The face `f` belongs to the family `G`. -/
def HasFace (G : Subfunctor (SSSet.simplex n)) (f : Fin (m + 1) ↪o Fin (n + 1)) : Prop :=
  Membership.mem (α := (SSSet.simplex n).obj (op ⟨m⟩)) (G.obj (op ⟨m⟩)) (faceMor f)

/-- A face that belongs to the family, as a simplex of it. -/
def faceIn (h : HasFace G f) : G.toFunctor.obj (op ⟨m⟩) := ⟨faceMor f, h⟩

theorem faceIn_map (h : HasFace G f) (g : Fin (l + 1) ↪o Fin (m + 1)) :
    (G.toFunctor.map (faceMor g).op (faceIn h)).1 = faceMor (g.trans f) :=
  (SSSet.simplex_map (faceMor g).op (faceMor f)).trans (faceMor_trans g f).symm

theorem HasFace.trans (h : HasFace G f) (g : Fin (l + 1) ↪o Fin (m + 1)) :
    HasFace G (g.trans f) :=
  Eq.mp (congrArg (fun a : (SSSet.simplex n).obj (op ⟨l⟩) => a ∈ G.obj (op ⟨l⟩))
    (faceIn_map h g)) (G.toFunctor.map (faceMor g).op (faceIn h)).2

/-- The value of a map to the nerve on a face. -/
def onFace (t : G.toFunctor ⟶ streetNerve.obj C) (h : HasFace G f) : oriental m ⟶ C :=
  t.app (op ⟨m⟩) (faceIn h)

theorem onFace_comp (t : G.toFunctor ⟶ streetNerve.obj C) (p : C ⟶ D) (h : HasFace G f) :
    onFace (t ≫ streetNerve.map p) h = onFace t h ≫ p := rfl

theorem onFace_ι (y : SSSet.simplex n ⟶ streetNerve.obj C) (h : HasFace G f) :
    onFace (G.ι ≫ y) h = orientalMap f ≫ simplexEquiv C n y :=
  app_faceMor y f

theorem onFace_trans (t : G.toFunctor ⟶ streetNerve.obj C) (h : HasFace G f)
    (g : Fin (l + 1) ↪o Fin (m + 1)) : orientalMap g ≫ onFace t h = onFace t (h.trans g) := by
  have h₁ : t.app (op ⟨l⟩) (G.toFunctor.map (faceMor g).op (faceIn h)) =
      (streetNerve.obj C).map (faceMor g).op (onFace t h) :=
    NatTrans.naturality_apply t (faceMor g).op (faceIn h)
  have h₂ : G.toFunctor.map (faceMor g).op (faceIn h) = faceIn (h.trans g) :=
    Subtype.ext (faceIn_map h g)
  exact (streetNerve_map g (onFace t h)).symm.trans (h₁.symm.trans
    (congrArg (fun z : G.toFunctor.obj (op ⟨l⟩) => t.app (op ⟨l⟩) z) h₂))

theorem onFace_injective {t t' : G.toFunctor ⟶ streetNerve.obj C}
    (h : ∀ (m : ℕ) (f : Fin (m + 1) ↪o Fin (n + 1)) (hf : HasFace G f),
      onFace t hf = onFace t' hf) : t = t' := by
  ext ⟨⟨m⟩⟩ z
  obtain ⟨α, hα⟩ := z
  obtain ⟨f, hf⟩ := exists_faceMor (m := m) (n := n) α
  subst hf
  exact h m f hα

/-! ## A family of faces and the part of the complex that it covers -/

/-- The part `S` of the simplex consists of the faces in the family `G`. -/
def Covers (G : Subfunctor (SSSet.simplex n)) (S : (DirCx.simplex n).B → Prop) : Prop :=
  ∀ (m : ℕ) (f : Fin (m + 1) ↪o Fin (n + 1)), HasFace G f ↔ S ((simplexIncl f).toFun (full m))

variable {S : (DirCx.simplex n).B → Prop}

theorem Covers.mem (hc : Covers G S) (h : HasFace G f) (a : (DirCx.simplex m).B) :
    S ((simplexIncl f).toFun a) := by
  obtain ⟨l, g, _, e⟩ := exists_face_trans f a
  rw [e]
  exact (hc l (g.trans f)).1 (h.trans g)

theorem Covers.exists_face (hc : Covers G S) {b : (DirCx.simplex n).B} (hb : S b) :
    ∃ (m : ℕ) (f : Fin (m + 1) ↪o Fin (n + 1)), HasFace G f ∧
      (simplexIncl f).toFun (full m) = b := by
  obtain ⟨m, f, hf, _⟩ := DirCx.exists_face b
  exact ⟨m, f, (hc m f).2 (by rw [hf]; exact hb), hf⟩

variable [DecidablePred S]

/-- The category of the part `S`. -/
abbrev partCat (hS : (DirCx.simplex n).Closed S) : NUCat.{0} :=
  ((DirCx.simplex n).sub S hS).nu (sub_good hS (simplex_good n))

/-- The functor from this category to the oriental. -/
def partFun (hS : (DirCx.simplex n).Closed S) : partCat hS ⟶ oriental n :=
  (subIncl hS).functor (sub_good hS (simplex_good n)) (simplex_good n)

/-- A face in the family, as an inclusion into the part. -/
def faceIncl (hS : (DirCx.simplex n).Closed S) (hc : Covers G S) (h : HasFace G f) :
    Incl (DirCx.simplex m) ((DirCx.simplex n).sub S hS) := (simplexIncl f).toSub hS (hc.mem h)

/-- The functor of this inclusion. -/
def faceFun (hS : (DirCx.simplex n).Closed S) (hc : Covers G S) (h : HasFace G f) :
    oriental m ⟶ partCat hS :=
  (faceIncl hS hc h).functor (simplex_good m) (sub_good hS (simplex_good n))

theorem faceFun_partFun (hS : (DirCx.simplex n).Closed S) (hc : Covers G S) (h : HasFace G f) :
    faceFun hS hc h ≫ partFun hS = orientalMap f := by
  have h₁ := Incl.functor_trans (faceIncl hS hc h) (subIncl hS) (simplex_good m)
    (sub_good hS (simplex_good n)) (simplex_good n)
  have h₂ : (faceIncl hS hc h).trans (subIncl hS) = simplexIncl f :=
    Incl.toSub_trans hS (simplexIncl f) (hc.mem h)
  rw [h₂] at h₁
  exact h₁.symm

/-- The map `t` on the family and the functor `g` on the part have the same value on each face. -/
def Glues (hS : (DirCx.simplex n).Closed S) (hc : Covers G S)
    (t : G.toFunctor ⟶ streetNerve.obj C) (g : partCat hS ⟶ C) : Prop :=
  ∀ (m : ℕ) (f : Fin (m + 1) ↪o Fin (n + 1)) (h : HasFace G f), faceFun hS hc h ≫ g = onFace t h

/-- The value of `t` at an atom of a face is the value of `t` at the top arrow of a smaller face. -/
theorem onFace_atom (t : G.toFunctor ⟶ streetNerve.obj C) (h : HasFace G f)
    (a : (DirCx.simplex m).B) :
    ∃ (l : ℕ) (u : Fin (l + 1) ↪o Fin (n + 1)) (hu : HasFace G u),
      (simplexIncl f).toFun a = (simplexIncl u).toFun (full l) ∧
        (onFace t h).toFun (atom (simplex_good m) a) =
          (onFace t hu).toFun (atom (simplex_good l) (full l)) := by
  obtain ⟨l, g, hg, e⟩ := exists_face_trans f a
  refine ⟨l, g.trans f, h.trans g, e, ?_⟩
  have h₁ := comp_atom (simplexIncl g) (simplex_good l) (simplex_good m) (onFace t h) (full l)
  rw [hg] at h₁
  exact h₁.symm.trans (toFun_congr (onFace_trans t h g) (atom (simplex_good l) (full l)))

/-- **Every map from the family to the nerve is a functor on the part.** -/
theorem exists_glues (hS : (DirCx.simplex n).Closed S) (hc : Covers G S)
    (t : G.toFunctor ⟶ streetNerve.obj C) : ∃ g, Glues hS hc t g := by
  have cover (b : ((DirCx.simplex n).sub S hS).B) :
      ∃ (j : {q : Σ m : ℕ, Fin (m + 1) ↪o Fin (n + 1) // HasFace G q.2})
        (a : (DirCx.simplex j.1.1).B), (faceIncl hS hc j.2).toFun a = b := by
    obtain ⟨m, f, h, hf⟩ := hc.exists_face b.2
    exact ⟨⟨⟨m, f⟩, h⟩, full m, Subtype.ext hf⟩
  have agree (j j' : {q : Σ m : ℕ, Fin (m + 1) ↪o Fin (n + 1) // HasFace G q.2})
      (a : (DirCx.simplex j.1.1).B) (a' : (DirCx.simplex j'.1.1).B)
      (e : (faceIncl hS hc j.2).toFun a = (faceIncl hS hc j'.2).toFun a') :
      (onFace t j.2).toFun (atom (simplex_good j.1.1) a) =
        (onFace t j'.2).toFun (atom (simplex_good j'.1.1) a') := by
    obtain ⟨l, u, hu, e₁, v₁⟩ := onFace_atom t j.2 a
    obtain ⟨l', u', hu', e₂, v₂⟩ := onFace_atom t j'.2 a'
    have e₃ : (simplexIncl u).toFun (full l) = (simplexIncl u').toFun (full l') :=
      e₁.symm.trans ((congrArg Subtype.val e).trans e₂)
    cases face_inj e₃
    exact v₁.trans v₂.symm
  obtain ⟨g, hg⟩ := exists_glue (sub_good hS (simplex_good n))
    (J := {q : Σ m : ℕ, Fin (m + 1) ↪o Fin (n + 1) // HasFace G q.2})
    (fun j => DirCx.simplex j.1.1) (fun j => simplex_good j.1.1) (fun j => faceIncl hS hc j.2)
    (fun j => onFace t j.2) cover agree
  exact ⟨g, fun m f h => hg ⟨⟨m, f⟩, h⟩⟩

theorem Glues.comp {hS : (DirCx.simplex n).Closed S} {hc : Covers G S}
    {t : G.toFunctor ⟶ streetNerve.obj C} {g : partCat hS ⟶ C} (h : Glues hS hc t g)
    (p : C ⟶ D) : Glues hS hc (t ≫ streetNerve.map p) (g ≫ p) := fun m f hf =>
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) (h m f hf)).trans (onFace_comp t p hf).symm)

/-- A simplex of the nerve, restricted to the family and to the part. -/
theorem glues_ι (hS : (DirCx.simplex n).Closed S) (hc : Covers G S)
    (y : SSSet.simplex n ⟶ streetNerve.obj C) :
    Glues hS hc (G.ι ≫ y) (partFun hS ≫ simplexEquiv C n y) := fun m f h => by
  rw [← Category.assoc, faceFun_partFun]
  exact (onFace_ι y h).symm

/-- The functor is determined by the map. -/
theorem Glues.hom_ext {hS : (DirCx.simplex n).Closed S} {hc : Covers G S}
    {t t' : G.toFunctor ⟶ streetNerve.obj C} {g g' : partCat hS ⟶ C} (h : Glues hS hc t g)
    (h' : Glues hS hc t' g') (e : t = t') : g = g' := by
  subst e
  refine nu_hom_ext fun b => ?_
  obtain ⟨m, f, hf, hfb⟩ := hc.exists_face b.2
  have e : (faceIncl hS hc hf).toFun (full m) = b := Subtype.ext hfb
  have h₁ := toFun_congr ((h m f hf).trans (h' m f hf).symm) (atom (simplex_good m) (full m))
  have h₂ := (comp_atom (faceIncl hS hc hf) (simplex_good m) (sub_good hS (simplex_good n)) g
    (full m)).symm.trans (h₁.trans (comp_atom (faceIncl hS hc hf) (simplex_good m)
      (sub_good hS (simplex_good n)) g' (full m)))
  rw [e] at h₂
  exact h₂

/-- The map is determined by the functor. -/
theorem Glues.inj {hS : (DirCx.simplex n).Closed S} {hc : Covers G S}
    {t t' : G.toFunctor ⟶ streetNerve.obj C} {g : partCat hS ⟶ C} (h : Glues hS hc t g)
    (h' : Glues hS hc t' g) : t = t' :=
  onFace_injective fun m f hf => (h m f hf).symm.trans (h' m f hf)

/-- If a functor on the oriental extends `g`, then its simplex extends `t`. -/
theorem Glues.ι_comp {hS : (DirCx.simplex n).Closed S} {hc : Covers G S}
    {t : G.toFunctor ⟶ streetNerve.obj C} {g : partCat hS ⟶ C} (h : Glues hS hc t g)
    {s : oriental n ⟶ C} (hs : partFun hS ≫ s = g) : G.ι ≫ (simplexEquiv C n).symm s = t := by
  have h₁ := glues_ι hS hc ((simplexEquiv C n).symm s)
  rw [Equiv.apply_symm_apply, hs] at h₁
  exact h₁.inj h

/-! ## The boundary and the horn -/

theorem covers_boundary (n : ℕ) : Covers (SSSet.boundarySub n) (Proper (n := n)) := by
  intro m f
  have h₁ : HasFace (SSSet.boundarySub n) f ↔ m < n := Iff.rfl
  have h₂ : m ≤ n := SSSet.len_le (faceMor f)
  rw [h₁]
  exact ⟨fun h h' => h.ne ((face_eq_full f).1 h'),
    fun h => lt_of_le_of_ne h₂ fun h' => h ((face_eq_full f).2 h')⟩

theorem covers_horn (k : Fin (n + 2)) :
    Covers (SSSet.avoiding (n + 1) {i | i ≠ k}) (InHorn k) := by
  intro m f
  have h₁ : HasFace (SSSet.avoiding (n + 1) {i | i ≠ k}) f ↔ ∃ i, i ≠ k ∧ ∀ x, f x ≠ i := by
    constructor
    · rintro ⟨i, hi, h⟩
      exact ⟨i, hi, fun x hx => h x ((vert_faceMor f x).trans hx)⟩
    · rintro ⟨i, hi, h⟩
      exact ⟨i, hi, fun x hx => h x ((vert_faceMor f x).symm.trans hx)⟩
  rw [h₁]
  constructor
  · rintro ⟨i, hi, hx⟩
    have h₂ : i ∉ ((simplexIncl f).toFun (full m)).1 := fun h => by
      obtain ⟨x, e⟩ := (mem_face f i).1 h
      exact hx x e
    refine ⟨fun h => h₂ ?_, fun h => h₂ ?_⟩
    · rw [h]
      exact Finset.mem_univ i
    · rw [h, facet_val]
      exact Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩
  · intro h
    by_contra hno
    have h₂ (i : Fin (n + 2)) (hi : i ≠ k) : i ∈ ((simplexIncl f).toFun (full m)).1 := by
      by_contra hn
      exact hno ⟨i, hi, fun x hx => hn ((mem_face f i).2 ⟨x, hx⟩)⟩
    by_cases hk : k ∈ ((simplexIncl f).toFun (full m)).1
    · refine h.1 (Subtype.ext (Finset.eq_univ_iff_forall.2 fun i => ?_))
      by_cases hi : i = k
      · rw [hi]
        exact hk
      · exact h₂ i hi
    · refine h.2 (Subtype.ext (Eq.trans (Finset.ext fun i => ?_) (facet_val k).symm))
      rw [Finset.mem_erase]
      refine ⟨fun hi => ⟨fun e => hk ?_, Finset.mem_univ i⟩, fun hi => h₂ i hi.1⟩
      rw [← e]
      exact hi

/-- **The inclusion of a horn into the oriental is anodyne**: first the missing facet is added and
then the whole simplex. The facet occurs exactly once in one end of the simplex, in the target if
the number of vertices below `k` is even and in the source if it is odd. -/
theorem horn_anodyne (n : ℕ) (k : Fin (n + 2)) :
    ∃ (V : NUCat.{0}) (i : partCat (inHorn_closed k) ⟶ V) (j : V ⟶ oriental (n + 1))
      (x : V.carrier) (t : (oriental (n + 1)).carrier),
      NUCat.Anodyne i j n x t ∧ i ≫ j = partFun (inHorn_closed k) := by
  have hW := simplex_good (n + 1)
  have hU := sub_good (inHorn_closed k) hW
  have hV := sub_good (proper_closed (n + 1)) hW
  have hd : (boundaryCx (n + 1)).dim (facetIn k) = n := facet_dim k
  obtain ⟨e, he⟩ : ∃ e, Simplex.par (facet k).1 k = e := ⟨_, rfl⟩
  have hne : ¬ Simplex.par (facet k).1 k = !e := by
    rw [he]
    cases e <;> decide
  -- the end that contains the facet
  obtain ⟨w, hw, hwd, hwx⟩ := exists_half k e
  have h₁ : NUCat.Once ((hornIncl k).functor hU hV) (atom hV (facetIn k)) w :=
    steiner_once _ _ hU hV (hornIncl k) (facetIn k) (hornIncl_range k) w (by rw [hd]; exact hwd)
      ((hwx true).trans (if_pos he))
  -- the other end lies in the horn
  obtain ⟨w', hw', _, hwx'⟩ := exists_half k (!e)
  obtain ⟨a, ha⟩ := (hornIncl k).exists_push (hornIncl_range k) w' fun s =>
    (hwx' s).trans (if_neg hne)
  have ha' := (congrArg (subIncl (proper_closed (n + 1))).push ha).trans hw'
  refine ⟨_, (hornIncl k).functor hU hV, (subIncl (proper_closed (n + 1))).functor hV hW,
    atom hV (facetIn k), atom hW (full (n + 1)), ⟨finPoly_nu _ hU,
      attach_dim _ hU hV (hornIncl_range k) hd,
      attach_dim _ hV hW (fun _ => mem_range_subIncl (proper_closed (n + 1))) (full_dim (n + 1)),
      ?_⟩, ?_⟩
  · cases e with
    | false => exact Or.inl ⟨w, a, h₁, hw, ha'⟩
    | true => exact Or.inr ⟨w, a, h₁, hw, ha'⟩
  · have h₂ : (hornIncl k).trans (subIncl (proper_closed (n + 1))) = subIncl (inHorn_closed k) :=
      Incl.toSub_trans (proper_closed (n + 1)) (subIncl (inHorn_closed k)) fun a => a.2.1
    have h₃ := Incl.functor_trans (hornIncl k) (subIncl (proper_closed (n + 1))) hU hV hW
    rw [h₂] at h₃
    exact h₃.symm

/-! ## The nerve -/

/-- **The nerve of a trivial fibration is a trivial fibration.** -/
theorem streetNerve_trivFib (C D : NUCat.{0}) (p : C ⟶ D) (hp : NUCat.TrivFib p) :
    SSSet.TrivFib (streetNerve.map p) := by
  intro n
  refine ⟨fun {t y} sq => ?_⟩
  have hS := proper_closed n
  have hc := covers_boundary n
  obtain ⟨g, hg⟩ := exists_glues hS hc t
  have h : g ≫ p = partFun hS ≫ simplexEquiv D n y := (hg.comp p).hom_ext (glues_ι hS hc y) sq.w
  obtain ⟨s, hs, hsp⟩ := exists_lift (subIncl hS) (sub_good hS (simplex_good n)) (simplex_good n)
    hp g (simplexEquiv D n y) h
  refine CommSq.HasLift.mk' ⟨(simplexEquiv C n).symm s, hg.ι_comp hs, ?_⟩
  apply (simplexEquiv D n).injective
  exact (simplexEquiv_comp _ p).trans
    ((congrArg (· ≫ p) ((simplexEquiv C n).apply_symm_apply s)).trans hsp)

/-- **The nerve of a fibrant category is a Kan complex.** -/
theorem streetNerve_kan (C : NUCat.{0}) (hC : NUCat.Fibrant C) :
    SSSet.Kan (streetNerve.obj C) := by
  intro n k t
  obtain ⟨g, hg⟩ := exists_glues (inHorn_closed k) (covers_horn k) t
  obtain ⟨V, i, j, x, s, h, hij⟩ := horn_anodyne n k
  obtain ⟨r, hr⟩ : ∃ r : oriental (n + 1) ⟶ C, i ≫ j ≫ r = g := hC _ _ _ i j n x s h g
  refine ⟨(simplexEquiv C (n + 1)).symm r, hg.ι_comp ?_⟩
  rw [← hij, Category.assoc]
  exact hr

end Simpson
