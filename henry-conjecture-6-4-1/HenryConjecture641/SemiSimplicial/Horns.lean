/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.SemiSimplicial.Lifting

/-!
# Filling facets in a Kan complex

* `Kan.fill_ge`: in a Kan complex a compatible family of facets, given for all places from `J ≥ 1`
  on, is the family of facets of a simplex. (For `J = 1` it is a horn. That every proper part of a
  boundary can be filled is standard, see J. P. May, *Simplicial objects in algebraic topology*.)
* `Kan.exists_cone`, `Kan.cone_step`: one may insert a new vertex at the place `J`, compatibly
  with leaving out any vertex from the place `J` on.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory Opposite

namespace HenryConjecture641.Lib

namespace SSSet

/-! ## Faces of faces -/

theorem coface_comp {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j) :
    coface i ≫ coface j.succ = coface j ≫ coface i.castSucc := by
  apply SemiSimplexCategory.toSimplexCategory.map_injective
  rw [Functor.map_comp, Functor.map_comp]
  exact SimplexCategory.δ_comp_δ h

theorem face_face (X : SSSet) {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j)
    (x : X.obj (op ⟨n + 2⟩)) :
    X.face i (X.face j.succ x) = X.face j (X.face i.castSucc x) := by
  unfold face
  rw [← map_op_comp, ← map_op_comp, coface_comp h]

theorem app_face {X Y : SSSet} (f : X ⟶ Y) {n : ℕ} (i : Fin (n + 2)) (x : X.obj (op ⟨n + 1⟩)) :
    f.app (op ⟨n⟩) (X.face i x) = Y.face i (f.app (op ⟨n + 1⟩) x) :=
  NatTrans.naturality_apply f (coface i).op x

/-- A face that leaves out the vertex `i` lies in the facet opposite to `i`. -/
theorem exists_factor {k : SemiSimplexCategory} {n : ℕ} (α : k ⟶ ⟨n + 1⟩) (i : Fin (n + 2))
    (h : ∀ x, vert α x ≠ i) : ∃ a : k ⟶ ⟨n⟩, a ≫ coface i = α := by
  choose g hg using fun x => Fin.exists_succAbove_eq (h x)
  have hm : StrictMono g := fun x y hxy => by
    rw [← (Fin.strictMono_succAbove i).lt_iff_lt, hg, hg]
    exact vert_strictMono α hxy
  refine ⟨SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono g hm), ?_⟩
  apply hom_ext_vert
  intro x
  rw [vert_comp, vert_coface, ← hg x]
  exact congrArg i.succAbove (congrArg (fun e : Fin (k.len + 1) ↪o Fin (n + 1) => e x)
    (SemiSimplexCategory.homEquiv.apply_symm_apply (OrderEmbedding.ofStrictMono g hm)))

/-- What two facets have in common. -/
theorem exists_common {k : SemiSimplexCategory} {n : ℕ} {a b : k ⟶ ⟨n + 1⟩} {i l : Fin (n + 2)}
    (h : i ≤ l) (e : a ≫ coface i.castSucc = b ≫ coface l.succ) :
    ∃ c : k ⟶ ⟨n⟩, a = c ≫ coface l ∧ b = c ≫ coface i := by
  have ha : ∀ x, vert a x ≠ l := by
    intro x hx
    have e1 : vert (a ≫ coface i.castSucc) x = l.succ := by
      rw [vert_comp, vert_coface, hx, Fin.succAbove_of_le_castSucc]
      exact Fin.castSucc_le_castSucc_iff.2 h
    rw [e, vert_comp, vert_coface] at e1
    exact Fin.succAbove_ne _ _ e1
  obtain ⟨c, rfl⟩ := exists_factor a l ha
  refine ⟨c, rfl, ?_⟩
  rw [← cancel_mono (coface l.succ), ← e, Category.assoc, Category.assoc, coface_comp h]

/-! ## Compatible families of facets -/

/-- The simplices `x i`, for `i` in `J`, agree where the facets opposite to these `i` meet. -/
def Compat (X : SSSet) {n : ℕ} (J : Set (Fin (n + 2))) (x : Fin (n + 2) → X.obj (op ⟨n⟩)) :
    Prop :=
  ∀ i ∈ J, ∀ l ∈ J, ∀ (k : SemiSimplexCategory) (a b : k ⟶ ⟨n⟩),
    a ≫ coface i = b ≫ coface l → X.map a.op (x i) = X.map b.op (x l)

theorem compat_of_faces {X : SSSet} {n J : ℕ} {x : Fin (n + 3) → X.obj (op ⟨n + 1⟩)}
    (h : ∀ i l : Fin (n + 2), J ≤ i.val → i ≤ l →
      X.face l (x i.castSucc) = X.face i (x l.succ)) :
    X.Compat {i | J ≤ i.val} x := by
  have key : ∀ i l : Fin (n + 3), J ≤ i.val → i < l → ∀ (k : SemiSimplexCategory)
      (a b : k ⟶ ⟨n + 1⟩), a ≫ coface i = b ≫ coface l →
        X.map a.op (x i) = X.map b.op (x l) := by
    intro i l hi hlt k a b e
    have hlt' : i.val < l.val := hlt
    obtain ⟨i, rfl⟩ : ∃ i' : Fin (n + 2), i'.castSucc = i := ⟨⟨i.val, by omega⟩, rfl⟩
    obtain ⟨l, rfl⟩ : ∃ l' : Fin (n + 2), l'.succ = l :=
      ⟨⟨l.val - 1, by omega⟩, Fin.ext (by simp only [Fin.val_succ]; omega)⟩
    have hil : i ≤ l := by
      simp only [Fin.val_castSucc, Fin.val_succ] at hlt'
      exact Fin.le_def.2 (by omega)
    obtain ⟨c, rfl, rfl⟩ := exists_common hil e
    rw [map_op_comp, map_op_comp]
    exact congrArg _ (h i l hi hil)
  intro i hi l hl k a b e
  rcases lt_trichotomy i l with hlt | rfl | hlt
  · exact key i l hi hlt k a b e
  · rw [(cancel_mono (coface i)).1 e]
  · exact (key l i hl hlt k b a e.symm).symm

theorem Compat.face_eq {X : SSSet} {n : ℕ} {J : Set (Fin (n + 3))}
    {x : Fin (n + 3) → X.obj (op ⟨n + 1⟩)} (hx : X.Compat J x) {i l : Fin (n + 2)} (h : i ≤ l)
    (hi : i.castSucc ∈ J) (hl : l.succ ∈ J) :
    X.face l (x i.castSucc) = X.face i (x l.succ) :=
  hx _ hi _ hl _ (coface l) (coface i) (coface_comp h).symm

/-- A compatible family of facets is a map from the union of these facets. -/
theorem Compat.exists_glue {X : SSSet} {n : ℕ} {J : Set (Fin (n + 2))}
    {x : Fin (n + 2) → X.obj (op ⟨n⟩)} (hx : X.Compat J x) :
    ∃ t : (avoiding (n + 1) J).toFunctor ⟶ X,
      ∀ (k : SemiSimplexCategory) (α : (avoiding (n + 1) J).toFunctor.obj (op k)), ∀ i ∈ J,
        ∀ a : k ⟶ ⟨n⟩, a ≫ coface i = α.1 → t.app (op k) α = X.map a.op (x i) := by
  have key : ∀ (k : SemiSimplexCategory) (α : (avoiding (n + 1) J).toFunctor.obj (op k)),
      ∃ y : X.obj (op k), ∀ i ∈ J, ∀ a : k ⟶ ⟨n⟩, a ≫ coface i = α.1 →
        y = X.map a.op (x i) := by
    rintro k ⟨α, i, hi, h⟩
    obtain ⟨a, ha⟩ := exists_factor (k := k) α i h
    exact ⟨X.map a.op (x i), fun l hl b hb => hx i hi l hl k a b (ha.trans hb.symm)⟩
  choose t ht using key
  refine ⟨homMk (B := (avoiding (n + 1) J).toFunctor) t (fun k l β _ α => ?_),
    fun k α i hi a ha => ht k α i hi a ha⟩
  obtain ⟨α, i, hi, h⟩ := α
  obtain ⟨a, ha⟩ := exists_factor (k := k) α i h
  rw [ht k ⟨α, i, hi, h⟩ i hi a ha, ← map_op_comp]
  exact ht l _ i hi (β ≫ a) (((Category.assoc _ _ _).trans (congrArg (β ≫ ·) ha)).trans
    ((toFunctor_map_val (avoiding (n + 1) J) β.op ⟨α, i, hi, h⟩).trans (simplex_map β.op α)).symm)

/-- Horn filling for families of facets. -/
theorem Kan.fill_horn {X : SSSet} (hX : Kan X) {n : ℕ} (k : Fin (n + 2))
    {x : Fin (n + 2) → X.obj (op ⟨n⟩)} (hx : X.Compat {i | i ≠ k} x) :
    ∃ v : X.obj (op ⟨n + 1⟩), ∀ i, i ≠ k → X.face i v = x i := by
  obtain ⟨t, ht⟩ := hx.exists_glue
  obtain ⟨g, hg⟩ := hX n k t
  refine ⟨yonedaEquiv g, fun i hi => ?_⟩
  have hc : ∀ y, vert (coface i) y ≠ i := fun y => by
    rw [vert_coface]
    exact Fin.succAbove_ne _ _
  unfold face
  rw [map_yonedaEquiv]
  let z : {α : SemiSimplexCategory.mk n ⟶ SemiSimplexCategory.mk (n + 1) //
      ∃ l, l ≠ k ∧ ∀ x, vert α x ≠ l} := ⟨coface i, i, hi, hc⟩
  refine Eq.trans (app_congr hg (op ⟨n⟩) z) ?_
  refine (ht ⟨n⟩ z i hi (𝟙 _) (Category.id_comp _)).trans ?_
  rw [map_op_id]

/-- **Filling part of a boundary.** Facets given for all places from `J` on, where `J ≥ 1`. -/
theorem Kan.fill_ge {X : SSSet} (hX : Kan X) {J : ℕ} (hJ : 1 ≤ J) :
    ∀ (n : ℕ) (x : Fin (n + 2) → X.obj (op ⟨n⟩)), J ≤ n + 1 → X.Compat {i | J ≤ i.val} x →
      ∃ v : X.obj (op ⟨n + 1⟩), ∀ i, J ≤ i.val → X.face i v = x i := by
  induction J, hJ using Nat.le_induction with
  | base =>
    intro n x _ hx
    have pos : ∀ i : Fin (n + 2), i ≠ 0 → 1 ≤ i.val := fun i hi =>
      Nat.one_le_iff_ne_zero.2 fun h => hi (Fin.ext h)
    obtain ⟨v, hv⟩ := hX.fill_horn (x := x) 0
      (fun i hi l hl k a b e => hx i (pos i hi) l (pos l hl) k a b e)
    refine ⟨v, fun i hi => hv i ?_⟩
    rintro rfl
    exact absurd hi (by simp)
  | succ J hJ ih =>
    intro n x hn hx
    obtain _ | m := n
    · omega
    have hj : J < m + 2 := by omega
    obtain ⟨w, hw⟩ := ih m (fun i => X.face ⟨J, hj⟩ (x i.succ)) (by omega) (by
      intro i hi l hl k a b e
      have hi' : (⟨J, hj⟩ : Fin (m + 2)) ≤ i := hi
      have hl' : (⟨J, hj⟩ : Fin (m + 2)) ≤ l := hl
      have e' := hx i.succ (Nat.succ_le_succ hi) l.succ (Nat.succ_le_succ hl) k
        (a ≫ coface ⟨J, hj⟩) (b ≫ coface ⟨J, hj⟩) (by
          rw [Category.assoc, Category.assoc, coface_comp hi', coface_comp hl',
            ← Category.assoc, ← Category.assoc, e])
      rw [map_op_comp, map_op_comp] at e'
      exact e')
    obtain ⟨y, y1, y2⟩ : ∃ y : Fin (m + 3) → X.obj (op ⟨m + 1⟩),
        (∀ i, i.val = J → y i = w) ∧ ∀ i, i.val ≠ J → y i = x i :=
      ⟨fun i => if i.val = J then w else x i, fun i hi => ite_eq_left hi,
        fun i hi => ite_eq_right hi⟩
    obtain ⟨v, hv⟩ := ih (m + 1) y (by omega) (by
      apply compat_of_faces
      intro i l hi hil
      have hil' : i.val ≤ l.val := hil
      have hi' : J ≤ i.val := hi
      rw [y2 l.succ (by simp only [Fin.val_succ]; omega)]
      by_cases h2 : i.val = J
      · obtain rfl : i = ⟨J, hj⟩ := Fin.ext h2
        rw [y1 (Fin.castSucc ⟨J, hj⟩) rfl]
        exact hw l hil'
      · rw [y2 i.castSucc h2]
        refine hx.face_eq hil ?_ ?_
        · change J + 1 ≤ i.val
          omega
        · change J + 1 ≤ l.val + 1
          omega)
    refine ⟨v, fun i hi => ?_⟩
    rw [hv i (by omega), y2 i (by omega)]

/-! ## Inserting a vertex -/

/-- `C` inserts a vertex at the place `J`: leaving it out gives back the old simplex, and it goes
together with leaving out other vertices from the place `J` on. -/
structure IsCone (X : SSSet) (J : ℕ) {m : ℕ} (C : X.obj (op ⟨m⟩) → X.obj (op ⟨m + 1⟩)) :
    Prop where
  face_eq : ∀ (z : X.obj (op ⟨m⟩)) (i : Fin (m + 2)), i.val = J → X.face i (C z) = z
  comm : ∀ (u : X.obj (op ⟨m + 1⟩)) (i l : Fin (m + 1)), J ≤ i.val → i ≤ l →
    X.face i.succ (C (X.face l.succ u)) = X.face l.succ (C (X.face i.castSucc u))

/-- A new vertex behind all the others. -/
theorem Kan.cone_base {X : SSSet} (hX : Kan X) (m : ℕ) :
    ∃ C : X.obj (op ⟨m⟩) → X.obj (op ⟨m + 1⟩), X.IsCone (m + 1) C := by
  have key : ∀ z : X.obj (op ⟨m⟩), ∃ v : X.obj (op ⟨m + 1⟩),
      ∀ i : Fin (m + 2), m + 1 ≤ i.val → X.face i v = z := by
    intro z
    refine hX.fill_ge (Nat.le_add_left 1 m) m (fun _ => z) le_rfl ?_
    intro i hi l hl k a b e
    have hi' : m + 1 ≤ i.val := hi
    have hl' : m + 1 ≤ l.val := hl
    obtain rfl : i = l := Fin.ext (by omega)
    rw [(cancel_mono (coface i)).1 e]
  choose C hC using key
  refine ⟨C, ⟨fun z i hi => hC z i hi.ge, fun u i l hi _ => ?_⟩⟩
  omega

/-- From dimension `m` to dimension `m + 1`. -/
theorem Kan.cone_step {X : SSSet} (hX : Kan X) {J m : ℕ} (hJ : 1 ≤ J) (hm : J ≤ m + 1)
    {C : X.obj (op ⟨m⟩) → X.obj (op ⟨m + 1⟩)} (hC : X.IsCone J C) :
    ∃ C' : X.obj (op ⟨m + 1⟩) → X.obj (op ⟨m + 2⟩), X.IsCone J C' ∧
      ∀ (u : X.obj (op ⟨m + 1⟩)) (i : Fin (m + 2)), J ≤ i.val →
        X.face i.succ (C' u) = C (X.face i u) := by
  have key : ∀ u : X.obj (op ⟨m + 1⟩), ∃ v : X.obj (op ⟨m + 2⟩),
      (∀ i : Fin (m + 3), i.val = J → X.face i v = u) ∧
        ∀ i : Fin (m + 2), J ≤ i.val → X.face i.succ v = C (X.face i u) := by
    intro u
    obtain ⟨y, y1, y2⟩ : ∃ y : Fin (m + 3) → X.obj (op ⟨m + 1⟩),
        (∀ i, i.val ≤ J → y i = u) ∧
          ∀ i : Fin (m + 2), J ≤ i.val → y i.succ = C (X.face i u) :=
      ⟨fun i => if i.val ≤ J then u else C (X.face ⟨i.val - 1, by omega⟩ u),
        fun i hi => ite_eq_left hi, fun i hi => ite_eq_right (by simp only [Fin.val_succ]; omega)⟩
    obtain ⟨v, hv⟩ := hX.fill_ge hJ (m + 1) y (by omega) (by
      apply compat_of_faces
      intro i l hi hil
      have hil' : i.val ≤ l.val := hil
      rw [y2 l (by omega)]
      by_cases h : i.val = J
      · rw [y1 i.castSucc h.le, hC.face_eq _ i h]
      · obtain ⟨i, rfl⟩ : ∃ i' : Fin (m + 1), i'.succ = i :=
          ⟨⟨i.val - 1, by omega⟩, Fin.ext (by simp only [Fin.val_succ]; omega)⟩
        obtain ⟨l, rfl⟩ : ∃ l' : Fin (m + 1), l'.succ = l :=
          ⟨⟨l.val - 1, by omega⟩, Fin.ext (by simp only [Fin.val_succ] at hil' ⊢; omega)⟩
        simp only [Fin.val_succ] at hi h hil'
        have hi' : J ≤ i.val := by omega
        have e : y i.succ.castSucc = C (X.face i.castSucc u) := y2 i.castSucc hi'
        rw [e]
        exact (hC.comm u i l hi' (Fin.le_def.2 (by omega))).symm)
    exact ⟨v, fun i hi => (hv i hi.ge).trans (y1 i hi.le),
      fun i hi => (hv i.succ (by simp only [Fin.val_succ]; omega)).trans (y2 i hi)⟩
  choose C' h1 h2 using key
  refine ⟨C', ⟨h1, fun u i l hi hil => ?_⟩, h2⟩
  have hil' : i.val ≤ l.val := hil
  rw [h2 _ i hi, h2 _ l (by omega), face_face X hil]

theorem Kan.exists_cone {X : SSSet} (hX : Kan X) (j m : ℕ) (hm : j ≤ m) :
    ∃ C : X.obj (op ⟨m⟩) → X.obj (op ⟨m + 1⟩), X.IsCone (j + 1) C := by
  induction m, hm using Nat.le_induction with
  | base => exact hX.cone_base j
  | succ m hm ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨C', hC', -⟩ := hX.cone_step (Nat.le_add_left 1 j) (by omega) hC
    exact ⟨C', hC'⟩

end SSSet

end HenryConjecture641.Lib
