/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.SemiSimplicial.Cup
public import HenryConjecture641.SemiSimplicial.Lifting
public import HenryConjecture641.StrictCat.Cocycle
public import HenryConjecture641.StrictCat.Faces
public import HenryConjecture641.StrictCat.Orientals
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Cocycles on a semi-simplicial set are maps to the nerve of `EM A n`

The nerve of a category `C` without identities is `n ↦ Hom(O_n, C)`, with R. Street's orientals
`O_n`. For `C = EM A n` it represents cocycles of degree `n`, as in the classical case:

* `SSSet.fundamental A n`: the class of degree `n` on the nerve of `EM A n`. It takes a functor
  `O_n → EM A n` to the element of the top arrow. It is a cocycle (`SSSet.δ_fundamental`).
* `SSSet.classify c hc : X ⟶ nerve of EM A n`, for a cocycle `c` of degree `n` on `X`. The class
  `fundamental` pulled back along this map is `c` itself (`SSSet.fundamental_classify`).

A simplex of `X` gives a cocycle on the chain complex of the standard simplex, and strict functors
on `O_m` with values in `EM A n` are such cocycles (`EM_homEquiv`).
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory Opposite

namespace HenryConjecture641.Lib

/-! ### The boundary of a simplex as an alternating sum -/

namespace Simplex

variable {V : Type} [LinearOrder V]

theorem below_orderEmb (s : Finset V) {k : ℕ} (h : s.card = k) (i : Fin k) :
    below s (s.orderEmbOfFin h i) = i := by
  have e := below_map (s.orderEmbOfFin h) Finset.univ i
  rw [Finset.map_orderEmbOfFin_univ] at e
  rw [e]
  have e' : Finset.univ.filter (· < i) = Finset.Iio i := by
    ext j
    simp
  unfold below
  rw [e', Fin.card_Iio]

/-- The facet without the vertex number `i` has the sign `(-1) ^ i`. -/
theorem sd_erase (s : Finset V) {k : ℕ} (h : s.card = k) (i : Fin k) :
    sd s (s.erase (s.orderEmbOfFin h i)) = (-1) ^ (i : ℕ) := by
  obtain ⟨v, ev⟩ : ∃ v, v = s.orderEmbOfFin h i := ⟨_, rfl⟩
  rw [← ev]
  have hv : v ∈ s := by
    rw [ev]
    exact s.orderEmbOfFin_mem h i
  have hv' : v ∉ s.erase v := Finset.notMem_erase v s
  have e := sd_insert hv'
  rw [Finset.insert_erase hv] at e
  have e₁ : below (s.erase v) v = i := by
    rw [← below_insert_self hv', Finset.insert_erase hv, ev]
    exact below_orderEmb s h i
  refine e.trans ?_
  unfold par
  rw [e₁]
  rcases Nat.even_or_odd (i : ℕ) with hi | hi
  · rw [decide_eq_true hi, hi.neg_one_pow]
    rfl
  · rw [decide_eq_false (Nat.not_even_iff_odd.2 hi), hi.neg_one_pow]
    rfl

end Simplex

namespace DirCx

section Facet

variable {m n : ℕ} (e : (simplex m).B) (h : e.1.card = n + 2)

theorem card_erase_orderEmb (i : Fin (n + 2)) :
    (e.1.erase (e.1.orderEmbOfFin h i)).card = n + 1 := by
  have h₁ := Finset.card_erase_of_mem (e.1.orderEmbOfFin_mem h i)
  omega

/-- The face of `e` without its vertex number `i`. -/
def facetOf (i : Fin (n + 2)) : (simplex m).B :=
  ⟨e.1.erase (e.1.orderEmbOfFin h i), Finset.card_pos.1 (by
    rw [card_erase_orderEmb]
    exact Nat.succ_pos n)⟩

theorem facetOf_dim (i : Fin (n + 2)) : (simplex m).dim (facetOf e h i) = n :=
  congrArg (· - 1) (card_erase_orderEmb e h i)

/-- The boundary of a simplex is the alternating sum of its facets. -/
theorem sum_d_simplex {A : Type} [AddCommGroup A] (g : (simplex m).B → A) :
    ∑ b : {b // (simplex m).dim b = n}, (simplex m).d e b.1 • g b.1 =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • g (facetOf e h i) := by
  refine (Fintype.sum_of_injective
    (fun i => (⟨facetOf e h i, facetOf_dim e h i⟩ : {b // (simplex m).dim b = n}))
    (fun i j hij => ?_) _ _ (fun b hb => ?_) (fun i => ?_)).symm
  · have h₁ : e.1.erase (e.1.orderEmbOfFin h i) = e.1.erase (e.1.orderEmbOfFin h j) :=
      congrArg (fun b => b.1.1) hij
    by_contra hne
    have h₂ : e.1.orderEmbOfFin h i ∈ e.1.erase (e.1.orderEmbOfFin h j) :=
      Finset.mem_erase.2 ⟨fun h' => hne ((e.1.orderEmbOfFin h).injective h'),
        e.1.orderEmbOfFin_mem h i⟩
    rw [← h₁] at h₂
    exact Finset.notMem_erase _ _ h₂
  · have h₁ : (simplex m).d e b.1 = 0 := by
      refine Simplex.sd_eq_zero ?_
      rintro ⟨u, hu, hub⟩
      have hue : u ∈ e.1 := by
        rw [← hub]
        exact Finset.mem_insert_self u b.1.1
      have hr : u ∈ Set.range (e.1.orderEmbOfFin h) := by
        rw [Finset.range_orderEmbOfFin]
        exact hue
      obtain ⟨i, hi⟩ := hr
      refine hb ⟨i, Subtype.ext (Subtype.ext ?_)⟩
      change e.1.erase (e.1.orderEmbOfFin h i) = b.1.1
      rw [hi, ← hub, Finset.erase_insert hu]
    rw [h₁, zero_smul]
  · exact congrArg (· • g (facetOf e h i)) (Simplex.sd_erase e.1 h i).symm

end Facet

end DirCx

namespace SSSet

/-! ### Faces given by sets of vertices -/

section FaceMap

variable {m n : ℕ}

/-- The face map onto a set of `n + 1` vertices. -/
def faceMap (s : Finset (Fin (m + 1))) (h : s.card = n + 1) :
    SemiSimplexCategory.mk n ⟶ SemiSimplexCategory.mk m :=
  SemiSimplexCategory.homEquiv.symm (s.orderEmbOfFin h)

theorem vert_faceMap (s : Finset (Fin (m + 1))) (h : s.card = n + 1) (x : Fin (n + 1)) :
    vert (faceMap s h) x = s.orderEmbOfFin h x :=
  congrArg (fun e : Fin (n + 1) ↪o Fin (m + 1) => e x)
    (SemiSimplexCategory.homEquiv.apply_symm_apply (s.orderEmbOfFin h))

theorem eq_faceMap {s : Finset (Fin (m + 1))} (h : s.card = n + 1)
    {β : SemiSimplexCategory.mk n ⟶ SemiSimplexCategory.mk m} (hβ : ∀ x, vert β x ∈ s) :
    β = faceMap s h :=
  hom_ext_vert fun x => (congrArg (fun e : Fin (n + 1) ↪o Fin (m + 1) => e x)
    (Finset.orderEmbOfFin_unique' h (f := SemiSimplexCategory.homEquiv β) hβ)).trans
      (vert_faceMap s h x).symm

variable {X : SSSet}

theorem face_faceMap (s : Finset (Fin (m + 1))) (h : s.card = n + 1 + 1) (i : Fin (n + 2))
    (h' : (s.erase (s.orderEmbOfFin h i)).card = n + 1) (z : X.obj (op ⟨m⟩)) :
    X.face i (X.map (faceMap s h).op z) =
      X.map (faceMap (s.erase (s.orderEmbOfFin h i)) h').op z := by
  unfold face
  rw [map_map]
  refine congrArg (fun γ : SemiSimplexCategory.mk n ⟶ SemiSimplexCategory.mk m => X.map γ.op z)
    (eq_faceMap h' fun x => ?_)
  rw [vert_comp, vert_faceMap, vert_coface]
  exact Finset.mem_erase.2 ⟨fun e => Fin.succAbove_ne i x ((s.orderEmbOfFin h).injective e),
    s.orderEmbOfFin_mem h _⟩

end FaceMap

/-! ### A simplex gives a cocycle on the complex of the standard simplex -/

section Classify

variable {X : SSSet} {A : Type} [AddCommGroup A] {m n : ℕ}

/-- The value of the cochain `c` on the face `b` of the simplex `z`; zero in other dimensions. -/
def valueAt (c : X.obj (op ⟨n⟩) → A) (z : X.obj (op ⟨m⟩)) (b : (DirCx.simplex m).B) : A :=
  if h : b.1.card = n + 1 then c (X.map (faceMap b.1 h).op z) else 0

theorem valueAt_of (c : X.obj (op ⟨n⟩) → A) (z : X.obj (op ⟨m⟩)) {b : (DirCx.simplex m).B}
    (h : b.1.card = n + 1) : valueAt c z b = c (X.map (faceMap b.1 h).op z) := dite_eq_left h

theorem card_of_dim {k : ℕ} {b : (DirCx.simplex m).B} (h : (DirCx.simplex m).dim b = k) :
    b.1.card = k + 1 := by
  have h₁ := Finset.card_pos.2 b.2
  have h₂ : b.1.card - 1 = k := h
  omega

variable {c : X.obj (op ⟨n⟩) → A} (hc : δ n c = 0)

/-- The cocycle on the complex of the standard simplex. -/
def cocycleOn (z : X.obj (op ⟨m⟩)) : (DirCx.simplex m).Cocycle A n :=
  ⟨fun b => valueAt c z b.1, fun e he => by
    have h : e.1.card = n + 2 := card_of_dim he
    have k : δ n c (X.map (faceMap e.1 h).op z) = 0 := congrFun hc _
    rw [δ_apply] at k
    refine (DirCx.sum_d_simplex e h (valueAt c z)).trans
      ((Finset.sum_congr rfl fun i _ => ?_).trans k)
    exact congrArg ((-1 : ℤ) ^ (i : ℕ) • ·)
      ((valueAt_of c z (b := DirCx.facetOf e h i) (DirCx.card_erase_orderEmb e h i)).trans
        (congrArg c (face_faceMap e.1 h i (DirCx.card_erase_orderEmb e h i) z).symm))⟩

/-- The functor on the oriental that belongs to a simplex of `X`. -/
noncomputable def classifyAt (z : X.obj (op ⟨m⟩)) : oriental m ⟶ EM A n :=
  (EM_homEquiv (DirCx.simplex_good m) A n).symm (cocycleOn hc z)

theorem classifyAt_atom (z : X.obj (op ⟨m⟩)) (b : (DirCx.simplex m).B)
    (h : (DirCx.simplex m).dim b = n) :
    EM.value (classifyAt hc z) (DirCx.atom (DirCx.simplex_good m) b) = valueAt c z b :=
  congrFun (congrArg Subtype.val
    ((EM_homEquiv (DirCx.simplex_good m) A n).apply_symm_apply (cocycleOn hc z))) ⟨b, h⟩

/-- Functors on an oriental with values in `EM A n` agree if they agree on the atoms of
dimension `n`. -/
theorem oriental_hom_ext {F G : oriental m ⟶ EM A n}
    (h : ∀ b, (DirCx.simplex m).dim b = n → EM.value F (DirCx.atom (DirCx.simplex_good m) b) =
      EM.value G (DirCx.atom (DirCx.simplex_good m) b)) : F = G :=
  (EM_homEquiv (DirCx.simplex_good m) A n).injective (Subtype.ext (funext fun b => h b.1 b.2))

theorem valueAt_map {k : ℕ} (c : X.obj (op ⟨n⟩) → A)
    (α : SemiSimplexCategory.mk k ⟶ SemiSimplexCategory.mk m) (z : X.obj (op ⟨m⟩))
    (b : (DirCx.simplex k).B) (h : b.1.card = n + 1) :
    valueAt c (X.map α.op z) b =
      valueAt c z ((DirCx.simplexIncl (SemiSimplexCategory.homEquiv α)).toFun b) := by
  have h' : ((DirCx.simplexIncl (SemiSimplexCategory.homEquiv α)).toFun b).1.card = n + 1 :=
    (Finset.card_map _).trans h
  rw [valueAt_of c _ h, valueAt_of c z h', map_map]
  refine congrArg (fun γ : SemiSimplexCategory.mk n ⟶ SemiSimplexCategory.mk m =>
    c (X.map γ.op z)) (eq_faceMap h' fun x => ?_)
  rw [vert_comp, vert_faceMap]
  exact Finset.mem_map_of_mem (SemiSimplexCategory.homEquiv α).toEmbedding
    (b.1.orderEmbOfFin_mem h x)

theorem classifyAt_map {k : ℕ} (α : SemiSimplexCategory.mk k ⟶ SemiSimplexCategory.mk m)
    (z : X.obj (op ⟨m⟩)) : classifyAt hc (X.map α.op z) =
      orientalMap (SemiSimplexCategory.homEquiv α) ≫ classifyAt hc z := by
  refine oriental_hom_ext fun b hb => ?_
  have h₁ : EM.value (orientalMap (SemiSimplexCategory.homEquiv α) ≫ classifyAt hc z)
      (DirCx.atom (DirCx.simplex_good k) b) = EM.value (classifyAt hc z)
        (DirCx.atom (DirCx.simplex_good m)
          ((DirCx.simplexIncl (SemiSimplexCategory.homEquiv α)).toFun b)) :=
    congrArg (EM.value (classifyAt hc z))
      ((DirCx.simplexIncl (SemiSimplexCategory.homEquiv α)).functor_atom _ _ b)
  rw [h₁, classifyAt_atom hc _ b hb, classifyAt_atom hc z _
    (((DirCx.simplexIncl (SemiSimplexCategory.homEquiv α)).dim_eq b).trans hb)]
  exact valueAt_map c α z b (card_of_dim hb)

variable (c) in
/-- **A cocycle of degree `n` on `X` as a map from `X` to the nerve of `EM A n`.** -/
noncomputable def classify : X ⟶ orientals.op ⋙ yoneda.obj (EM A n) :=
  homMk (fun k z => classifyAt (m := k.len) hc z)
    (fun k l β _ z => classifyAt_map (m := k.len) (k := l.len) hc β z)

theorem classify_app (z : X.obj (op ⟨m⟩)) :
    (classify c hc).app (op ⟨m⟩) z = classifyAt hc z := rfl

end Classify

/-! ### The class of degree `n` on the nerve of `EM A n` -/

section Fundamental

variable (A : Type) [AddCommGroup A] (n : ℕ)

/-- The element of the top arrow of an `n`-simplex. -/
def fundamental (s : (orientals.op ⋙ yoneda.obj (EM A n)).obj (op ⟨n⟩)) : A :=
  EM.value (C := oriental n) s (top n)

theorem top_eq : top n = DirCx.atom (DirCx.simplex_good n) (DirCx.whole n) :=
  (DirCx.atom_simplexOn _ _).symm

theorem orderEmb_univ {k : ℕ} (h : (Finset.univ : Finset (Fin k)).card = k) (i : Fin k) :
    (Finset.univ : Finset (Fin k)).orderEmbOfFin h i = i :=
  (congrArg (fun e : Fin k ↪o Fin k => e i) (Finset.orderEmbOfFin_unique' h
    (f := RelEmbedding.refl (· ≤ ·)) fun x => Finset.mem_univ x)).symm

theorem map_coface_whole (i : Fin (n + 2)) :
    (DirCx.simplexIncl (SemiSimplexCategory.homEquiv (coface i))).toFun (DirCx.whole n) =
      DirCx.facetOf (DirCx.whole (n + 1)) (DirCx.card_whole (n + 1)) i := by
  refine Subtype.ext (Finset.ext fun x => ?_)
  have h : (Finset.univ : Finset (Fin (n + 2))).card = n + 2 := DirCx.card_whole (n + 1)
  change x ∈ Finset.univ.map (SemiSimplexCategory.homEquiv (coface i)).toEmbedding ↔
    x ∈ Finset.univ.erase ((Finset.univ : Finset (Fin (n + 2))).orderEmbOfFin h i)
  rw [orderEmb_univ h i]
  constructor
  · intro hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
    exact Finset.mem_erase.2
      ⟨fun e => Fin.succAbove_ne i y ((vert_coface i y).symm.trans e), Finset.mem_univ _⟩
  · intro hx
    obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.1 hx).1
    exact Finset.mem_map.2 ⟨y, Finset.mem_univ y, (vert_coface i y).trans hy⟩

/-- The top arrow of a facet of the oriental. -/
theorem orientalMap_coface_top (i : Fin (n + 2)) :
    (orientalMap (SemiSimplexCategory.homEquiv (coface i))).toFun (top n) =
      DirCx.atom (DirCx.simplex_good (n + 1))
        (DirCx.facetOf (DirCx.whole (n + 1)) (DirCx.card_whole (n + 1)) i) := by
  rw [top_eq, ← map_coface_whole]
  exact (DirCx.simplexIncl (SemiSimplexCategory.homEquiv (coface i))).functor_atom _ _ _

variable {A n} in
/-- The alternating sum of the elements of a functor on the facets is zero. -/
theorem sum_facets (F : oriental (n + 1) ⟶ EM A n) :
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • EM.value F (DirCx.atom (DirCx.simplex_good (n + 1))
      (DirCx.facetOf (DirCx.whole (n + 1)) (DirCx.card_whole (n + 1)) i)) = 0 :=
  (DirCx.sum_d_simplex (DirCx.whole (n + 1)) (DirCx.card_whole (n + 1))
    (fun b => EM.value F (DirCx.atom (DirCx.simplex_good (n + 1)) b))).symm.trans
      (DirCx.onAtoms_cocycle (hK := DirCx.simplex_good (n + 1)) F (DirCx.whole (n + 1))
        (congrArg (· - 1) (DirCx.card_whole (n + 1))))

/-- **The class of degree `n` is a cocycle.** -/
theorem δ_fundamental : δ n (fundamental A n) = 0 := by
  funext s
  rw [δ_apply]
  exact (Finset.sum_congr rfl fun (i : Fin (n + 2)) _ => congrArg ((-1 : ℤ) ^ (i : ℕ) • ·)
    (congrArg (EM.value (C := oriental (n + 1)) s) (orientalMap_coface_top n i))).trans
      (sum_facets (A := A) (n := n) s)

variable {A n} {X : SSSet} {c : X.obj (op ⟨n⟩) → A} (hc : δ n c = 0)

/-- **The class of degree `n`, pulled back along the map of the cocycle `c`, is `c`.** -/
theorem fundamental_classify (z : X.obj (op ⟨n⟩)) :
    fundamental A n ((classify c hc).app (op ⟨n⟩) z) = c z := by
  have h₁ : X.map (faceMap (DirCx.whole n).1 (DirCx.card_whole n)).op z = z := by
    rw [← eq_faceMap (β := 𝟙 (SemiSimplexCategory.mk n)) (DirCx.card_whole n)
      (fun x => Finset.mem_univ _), map_op_id]
  exact (congrArg (EM.value (classifyAt hc z)) (top_eq n)).trans
    ((classifyAt_atom hc z (DirCx.whole n) (congrArg (· - 1) (DirCx.card_whole n))).trans
      ((valueAt_of c z (DirCx.card_whole n)).trans (congrArg c h₁)))

end Fundamental

end SSSet

end HenryConjecture641.Lib
