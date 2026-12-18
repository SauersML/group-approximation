/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Poly.Dim

/-!
# Categories from a separating family of maps

Let `Y` be a type with operations, and let `ev i : Y → D i` be maps to categories without identities
that are compatible with the operations, keep the dimension and separate the elements of `Y`. Then
all rules hold in `Y`, because they hold in each `D i` (`NUCat.Family.cat`), and the maps are
functors (`NUCat.Family.evHom`). The index type may lie in a larger universe than the categories.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

universe u w

namespace NUCat

/-- Operations on `Y` and a separating family of maps to categories, compatible with them. -/
structure Family {ι : Type w} (D : ι → NUCat.{u}) (Y : Type u) where
  ev : ∀ i, Y → (D i).carrier
  sep : ∀ {x y}, (∀ i, ev i x = ev i y) → x = y
  bd : Bool → Nat → Y → Y
  ev_bd : ∀ i e k x, ev i (bd e k x) = (D i).str.bd e k (ev i x)
  comp : ∀ k x y, bd true k x = bd false k y → Y
  ev_comp : ∀ i k x y h h', ev i (comp k x y h) = (D i).str.comp k (ev i x) (ev i y) h'
  /-- one of the indices -/
  base : ι
  dim_eq : ∀ i x, (D i).dim (ev i x) = (D base).dim (ev base x)

namespace Family

variable {ι : Type w} {D : ι → NUCat.{u}} {Y : Type u} (F : Family D Y)

/-- What fits together in `Y` fits together in each category. -/
theorem ev_match {k : Nat} {x y : Y} (h : F.bd true k x = F.bd false k y) (i : ι) :
    (D i).str.tgt k (F.ev i x) = (D i).str.src k (F.ev i y) :=
  (F.ev_bd i true k x).symm.trans ((congrArg (F.ev i) h).trans (F.ev_bd i false k y))

theorem ev_comp_eq {k : Nat} {x y : Y} (h : F.bd true k x = F.bd false k y) (i : ι)
    {a b : (D i).carrier} (hx : F.ev i x = a) (hy : F.ev i y = b) :
    ∃ h', F.ev i (F.comp k x y h) = (D i).str.comp k a b h' := by
  subst hx
  subst hy
  exact ⟨F.ev_match h i, F.ev_comp i k x y h _⟩

theorem comp_congr {k : Nat} {x x' y y' : Y} (hx : x = x') (hy : y = y')
    (h : F.bd true k x = F.bd false k y) (h' : F.bd true k x' = F.bd false k y') :
    F.comp k x y h = F.comp k x' y' h' := by
  subst hx
  subst hy
  rfl

/-! ## The rules -/

theorem bd_bd_lt (e e' : Bool) {a b : Nat} (x : Y) (h : a < b) :
    F.bd e a (F.bd e' b x) = F.bd e a x :=
  F.sep fun i => (F.ev_bd i e a _).trans
    ((congrArg ((D i).str.bd e a) (F.ev_bd i e' b x)).trans
      (((D i).str.bd_bd_lt e e' _ h).trans (F.ev_bd i e a x).symm))

theorem bd_bd_ge (e e' : Bool) {a b : Nat} (x : Y) (h : b ≤ a) :
    F.bd e a (F.bd e' b x) = F.bd e' b x :=
  F.sep fun i => (F.ev_bd i e a _).trans
    ((congrArg ((D i).str.bd e a) (F.ev_bd i e' b x)).trans
      (((D i).str.bd_bd_ge e e' _ h).trans (F.ev_bd i e' b x).symm))

theorem bd_dim (e : Bool) (x : Y) : F.bd e ((D F.base).dim (F.ev F.base x)) x = x :=
  F.sep fun i => (F.ev_bd i e _ x).trans ((D i).bd_of_le e (Nat.le_of_eq (F.dim_eq i x)))

theorem src_comp {k : Nat} {x y : Y} (h : F.bd true k x = F.bd false k y) :
    F.bd false k (F.comp k x y h) = F.bd false k x :=
  F.sep fun i => (F.ev_bd i false k _).trans
    ((congrArg ((D i).str.bd false k) (F.ev_comp i k x y h (F.ev_match h i))).trans
      (((D i).str.src_comp k _ _ (F.ev_match h i)).trans (F.ev_bd i false k x).symm))

theorem tgt_comp {k : Nat} {x y : Y} (h : F.bd true k x = F.bd false k y) :
    F.bd true k (F.comp k x y h) = F.bd true k y :=
  F.sep fun i => (F.ev_bd i true k _).trans
    ((congrArg ((D i).str.bd true k) (F.ev_comp i k x y h (F.ev_match h i))).trans
      (((D i).str.tgt_comp k _ _ (F.ev_match h i)).trans (F.ev_bd i true k y).symm))

theorem src_comp_self {k : Nat} {x : Y} (h : F.bd true k (F.bd false k x) = F.bd false k x) :
    F.comp k (F.bd false k x) x h = x :=
  F.sep fun i => (F.ev_comp i k _ _ h (F.ev_match h i)).trans
    (InfCat.comp_eq_right (F.ev_match h i) (F.ev_bd i false k x))

theorem comp_tgt_self {k : Nat} {x : Y} (h : F.bd true k x = F.bd false k (F.bd true k x)) :
    F.comp k x (F.bd true k x) h = x :=
  F.sep fun i => (F.ev_comp i k _ _ h (F.ev_match h i)).trans
    (InfCat.comp_eq_left (F.ev_match h i) (F.ev_bd i true k x))

theorem bd_comp_gt (e : Bool) {a k : Nat} {x y : Y} (h : F.bd true a x = F.bd false a y)
    (hk : a < k) : ∃ h', F.bd e k (F.comp a x y h) = F.comp a (F.bd e k x) (F.bd e k y) h' := by
  have h' : F.bd true a (F.bd e k x) = F.bd false a (F.bd e k y) :=
    (F.bd_bd_lt true e x hk).trans (h.trans (F.bd_bd_lt false e y hk).symm)
  refine ⟨h', F.sep fun i => ?_⟩
  obtain ⟨h₁, e₁⟩ := F.ev_comp_eq h i rfl rfl
  obtain ⟨_, e₂⟩ := F.ev_comp_eq h' i (F.ev_bd i e k x) (F.ev_bd i e k y)
  obtain ⟨_, e₃⟩ := (D i).str.bd_comp_gt e (F.ev i x) (F.ev i y) h₁ hk
  exact (F.ev_bd i e k _).trans
    ((congrArg ((D i).str.bd e k) e₁).trans (e₃.trans e₂.symm))

theorem assoc {k : Nat} {x y z : Y} (h₁ : F.bd true k y = F.bd false k z)
    (h₂ : F.bd true k x = F.bd false k (F.comp k y z h₁)) :
    ∃ h₃ h₄, F.comp k x (F.comp k y z h₁) h₂ = F.comp k (F.comp k x y h₃) z h₄ := by
  have h₃ : F.bd true k x = F.bd false k y := h₂.trans (F.src_comp h₁)
  have h₄ : F.bd true k (F.comp k x y h₃) = F.bd false k z := (F.tgt_comp h₃).trans h₁
  refine ⟨h₃, h₄, F.sep fun i => ?_⟩
  obtain ⟨a₁, e₁⟩ := F.ev_comp_eq h₁ i rfl rfl
  obtain ⟨a₂, e₂⟩ := F.ev_comp_eq h₂ i rfl e₁
  obtain ⟨_, e₃⟩ := F.ev_comp_eq h₃ i rfl rfl
  obtain ⟨_, e₄⟩ := F.ev_comp_eq h₄ i e₃ rfl
  obtain ⟨_, _, e₅⟩ := (D i).str.assoc k _ _ _ a₁ a₂
  exact e₂.trans (e₅.trans e₄.symm)

theorem interchange {a b : Nat} {x y z v : Y} (h₁ : F.bd true a x = F.bd false a y)
    (h₂ : F.bd true a z = F.bd false a v)
    (h₃ : F.bd true b (F.comp a x y h₁) = F.bd false b (F.comp a z v h₂)) (hb : b < a) :
    ∃ h₄ h₅ h₆, F.comp b (F.comp a x y h₁) (F.comp a z v h₂) h₃ =
      F.comp a (F.comp b x z h₄) (F.comp b y v h₅) h₆ := by
  -- all ends in dimension `b` agree
  have t₁ : F.bd true b x = F.bd true b y := (F.bd_bd_lt true true x hb).symm.trans
    ((congrArg (F.bd true b) h₁).trans (F.bd_bd_lt true false y hb))
  have t₂ : F.bd true b (F.comp a x y h₁) = F.bd true b y :=
    (F.bd_bd_lt true true _ hb).symm.trans
      ((congrArg (F.bd true b) (F.tgt_comp h₁)).trans (F.bd_bd_lt true true y hb))
  have t₃ : F.bd false b (F.comp a z v h₂) = F.bd false b z :=
    (F.bd_bd_lt false false _ hb).symm.trans
      ((congrArg (F.bd false b) (F.src_comp h₂)).trans (F.bd_bd_lt false false z hb))
  have t₄ : F.bd false b z = F.bd false b v := (F.bd_bd_lt false true z hb).symm.trans
    ((congrArg (F.bd false b) h₂).trans (F.bd_bd_lt false false v hb))
  have t₅ : F.bd true b y = F.bd false b z := t₂.symm.trans (h₃.trans t₃)
  have h₄ : F.bd true b x = F.bd false b z := t₁.trans t₅
  have h₅ : F.bd true b y = F.bd false b v := t₅.trans t₄
  have h₆ : F.bd true a (F.comp b x z h₄) = F.bd false a (F.comp b y v h₅) := by
    obtain ⟨a₁, e₁⟩ := F.bd_comp_gt true h₄ hb
    obtain ⟨a₂, e₂⟩ := F.bd_comp_gt false h₅ hb
    exact e₁.trans ((F.comp_congr h₁ h₂ a₁ a₂).trans e₂.symm)
  refine ⟨h₄, h₅, h₆, F.sep fun i => ?_⟩
  obtain ⟨a₁, e₁⟩ := F.ev_comp_eq h₁ i rfl rfl
  obtain ⟨a₂, e₂⟩ := F.ev_comp_eq h₂ i rfl rfl
  obtain ⟨a₃, e₃⟩ := F.ev_comp_eq h₃ i e₁ e₂
  obtain ⟨_, e₄⟩ := F.ev_comp_eq h₄ i rfl rfl
  obtain ⟨_, e₅⟩ := F.ev_comp_eq h₅ i rfl rfl
  obtain ⟨_, e₆⟩ := F.ev_comp_eq h₆ i e₄ e₅
  obtain ⟨_, _, _, e₇⟩ := (D i).str.interchange _ _ _ _ a₁ a₂ a₃ hb
  exact e₃.trans (e₇.trans e₆.symm)

/-! ## The category -/

/-- The operations of `Y` form a strict infinity-category. -/
def str : InfCat Y where
  src := F.bd false
  tgt := F.bd true
  comp := F.comp
  exists_dim x := ⟨_, F.bd_dim false x, F.bd_dim true x⟩
  src_src_lt x h := F.bd_bd_lt false false x h
  src_tgt_lt x h := F.bd_bd_lt false true x h
  tgt_src_lt x h := F.bd_bd_lt true false x h
  tgt_tgt_lt x h := F.bd_bd_lt true true x h
  src_src_ge x h := F.bd_bd_ge false false x h
  src_tgt_ge x h := F.bd_bd_ge false true x h
  tgt_src_ge x h := F.bd_bd_ge true false x h
  tgt_tgt_ge x h := F.bd_bd_ge true true x h
  src_comp_self _ _ h := F.src_comp_self h
  comp_tgt_self _ _ h := F.comp_tgt_self h
  src_comp _ _ _ h := F.src_comp h
  tgt_comp _ _ _ h := F.tgt_comp h
  src_comp_gt _ _ h hk := F.bd_comp_gt false h hk
  tgt_comp_gt _ _ h hk := F.bd_comp_gt true h hk
  assoc _ _ _ _ h₁ h₂ := F.assoc h₁ h₂
  assoc' _ _ _ _ h₃ h₄ := by
    have h₁ := (F.tgt_comp h₃).symm.trans h₄
    have h₂ := h₃.trans (F.src_comp h₁).symm
    obtain ⟨_, _, e⟩ := F.assoc h₁ h₂
    exact ⟨h₁, h₂, e.symm⟩
  interchange _ _ _ _ h₁ h₂ h₃ hk := F.interchange h₁ h₂ h₃ hk

theorem str_isDim : F.str.IsDim fun x => (D F.base).dim (F.ev F.base x) where
  src k x := (congrArg (D F.base).dim (F.ev_bd F.base false k x)).trans
    ((D F.base).dim_bd false k _)
  tgt k x := (congrArg (D F.base).dim (F.ev_bd F.base true k x)).trans
    ((D F.base).dim_bd true k _)
  comp k x y h := (congrArg (D F.base).dim
    (F.ev_comp F.base k x y h (F.ev_match h F.base))).trans ((D F.base).dim_comp k _ _ _)
  src_top x := F.bd_dim false x

/-- `Y` as a category without identities. -/
def cat : NUCat.{u} where
  carrier := Y
  str := F.str
  nonUnital := F.str_isDim.nonUnital

theorem cat_bd (e : Bool) (k : Nat) (x : Y) : F.cat.str.bd e k x = F.bd e k x :=
  match e with
  | false => rfl
  | true => rfl

theorem cat_dim (i : ι) (x : Y) : F.cat.dim x = (D i).dim (F.ev i x) :=
  (dim_eq_iff.2 (F.str_isDim.hasDim_iff.2 rfl)).trans (F.dim_eq i x).symm

/-- The maps of the family are functors. -/
def evHom (i : ι) : Hom F.cat (D i) :=
  Hom.ofBd (F.ev i) (fun e k x => (congrArg (F.ev i) (F.cat_bd e k x)).trans (F.ev_bd i e k x))
    (fun k x y h h' => F.ev_comp i k x y h h') fun x => (F.cat_dim i x).symm

theorem evHom_toFun (i : ι) (x : Y) : (F.evHom i).toFun x = F.ev i x := rfl

/-- A map to `Y` is a functor if it is one in each place. -/
def lift {A : NUCat.{u}} (f : ∀ i, Hom A (D i)) (g : A.carrier → Y)
    (hg : ∀ i a, F.ev i (g a) = (f i).toFun a) : Hom A F.cat :=
  Hom.ofBd g
    (fun e k a => F.sep fun i => (hg i _).trans (((f i).map_bd e k a).trans
      ((congrArg ((D i).str.bd e k) (hg i a).symm).trans ((F.evHom i).map_bd e k (g a)).symm)))
    (fun k a b h h' => F.sep fun i => by
      obtain ⟨_, e₁⟩ := (f i).map_comp k a b h
      obtain ⟨_, e₂⟩ := F.ev_comp_eq h' i (hg i a) (hg i b)
      exact (hg i _).trans (e₁.trans e₂.symm))
    fun a => (F.cat_dim F.base (g a)).trans
      ((congrArg (D F.base).dim (hg F.base a)).trans ((f F.base).dim_map a))

/-- Two elements are parallel if they are parallel in each place. -/
theorem parallel_of {m : Nat} {x y : Y}
    (h : ∀ i, (D i).Parallel m (F.ev i x) (F.ev i y)) : F.cat.Parallel m x y := by
  refine ⟨dim_eq_iff.1 ((F.cat_dim F.base x).trans (dim_eq_iff.2 (h F.base).1)),
    dim_eq_iff.1 ((F.cat_dim F.base y).trans (dim_eq_iff.2 (h F.base).2.1)), fun j hj => ⟨?_, ?_⟩⟩
  · exact F.sep fun i => (F.ev_bd i false j x).trans
      (((h i).2.2 j hj).1.trans (F.ev_bd i false j y).symm)
  · exact F.sep fun i => (F.ev_bd i true j x).trans
      (((h i).2.2 j hj).2.trans (F.ev_bd i true j y).symm)

/-- An element fills a sphere if it does so in each place. -/
theorem fills_of {n : Nat} {σ : F.cat.Sphere n} {x : Y}
    (h : ∀ i, (D i).Fills n (σ.map (F.evHom i)) (F.ev i x)) : F.cat.Fills n σ x := by
  cases n with
  | zero => exact dim_eq_iff.1 ((F.cat_dim F.base x).trans (dim_eq_iff.2 (h F.base)))
  | succ m =>
    refine ⟨dim_eq_iff.1 ((F.cat_dim F.base x).trans (dim_eq_iff.2 (h F.base).1)), ?_, ?_⟩
    · exact F.sep fun i => (F.ev_bd i false m x).trans (h i).2.1
    · exact F.sep fun i => (F.ev_bd i true m x).trans (h i).2.2

end Family

end NUCat

end HenryConjecture641.Lib
