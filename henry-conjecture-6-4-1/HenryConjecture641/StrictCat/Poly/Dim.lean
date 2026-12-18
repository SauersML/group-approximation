/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Cat

/-!
# Ends, dimension, and the arrows below a dimension

Tools for strict infinity-categories without identities (S. Henry, arXiv:1711.00744, A.5).

* `InfCat.bd`: source and target as one map, so that rules for both are proved once.
* `InfCat.IsDim`: a function with the rules of the dimension is the dimension, and then the category
  has no identities (`InfCat.IsDim.nonUnital`).
* `NUCat.dim`: the dimension of an arrow.
* `NUCat.below C n`: the category of the arrows of dimension below `n`.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

universe u

/-! ## Both ends at once -/

namespace InfCat

variable {X : Type u} (C : InfCat X)

/-- The source for `false`, the target for `true`. -/
def bd : Bool → Nat → X → X
  | false => C.src
  | true => C.tgt

theorem bd_bd_lt (e e' : Bool) {n m : Nat} (x : X) (h : n < m) :
    C.bd e n (C.bd e' m x) = C.bd e n x :=
  match e, e' with
  | false, false => C.src_src_lt x h
  | false, true => C.src_tgt_lt x h
  | true, false => C.tgt_src_lt x h
  | true, true => C.tgt_tgt_lt x h

theorem bd_bd_ge (e e' : Bool) {n m : Nat} (x : X) (h : m ≤ n) :
    C.bd e n (C.bd e' m x) = C.bd e' m x :=
  match e, e' with
  | false, false => C.src_src_ge x h
  | false, true => C.src_tgt_ge x h
  | true, false => C.tgt_src_ge x h
  | true, true => C.tgt_tgt_ge x h

theorem bd_bd_self (e : Bool) {n m : Nat} (x : X) (h : n ≤ m) :
    C.bd e n (C.bd e m x) = C.bd e n x := by
  rcases Nat.lt_or_eq_of_le h with h' | rfl
  · exact C.bd_bd_lt e e x h'
  · exact C.bd_bd_ge e e x (Nat.le_refl _)

theorem bd_comp_gt (e : Bool) {n k : Nat} (x y : X) (h : C.tgt n x = C.src n y) (hk : n < k) :
    ∃ h', C.bd e k (C.comp n x y h) = C.comp n (C.bd e k x) (C.bd e k y) h' :=
  match e with
  | false => C.src_comp_gt x y h hk
  | true => C.tgt_comp_gt x y h hk

variable {C}

/-- Equal arrows have equal composites. -/
theorem comp_congr {k : Nat} {x x' y y' : X} (hx : x = x') (hy : y = y')
    (h : C.tgt k x = C.src k y) (h' : C.tgt k x' = C.src k y') :
    C.comp k x y h = C.comp k x' y' h' := by
  subst hx
  subst hy
  rfl

theorem comp_eq_left {k : Nat} {x y : X} (h : C.tgt k x = C.src k y) (e : y = C.tgt k x) :
    C.comp k x y h = x := by
  subst e
  exact C.comp_tgt_self k x h

theorem comp_eq_right {k : Nat} {x y : X} (h : C.tgt k x = C.src k y) (e : x = C.src k y) :
    C.comp k x y h = y := by
  subst e
  exact C.src_comp_self k y h

/-- The sources of a composite in the direction `k` up to dimension `k`. -/
theorem src_comp_le {j k : Nat} (hj : j ≤ k) (x y : X) (h : C.tgt k x = C.src k y) :
    C.src j (C.comp k x y h) = C.src j x := by
  rcases Nat.lt_or_eq_of_le hj with hj' | rfl
  · exact (C.src_src_lt _ hj').symm.trans
      ((congrArg (C.src j) (C.src_comp k x y h)).trans (C.src_src_lt x hj'))
  · exact C.src_comp _ x y h

/-- The targets of a composite in the direction `k` up to dimension `k`. -/
theorem tgt_comp_le {j k : Nat} (hj : j ≤ k) (x y : X) (h : C.tgt k x = C.src k y) :
    C.tgt j (C.comp k x y h) = C.tgt j y := by
  rcases Nat.lt_or_eq_of_le hj with hj' | rfl
  · exact (C.tgt_tgt_lt _ hj').symm.trans
      ((congrArg (C.tgt j) (C.tgt_comp k x y h)).trans (C.tgt_tgt_lt y hj'))
  · exact C.tgt_comp _ x y h

/-! ## Functions that behave like the dimension -/

variable (C) in
/-- `d` has the rules of the dimension in a category without identities. -/
structure IsDim (d : X → Nat) : Prop where
  src : ∀ k x, d (C.src k x) = min k (d x)
  tgt : ∀ k x, d (C.tgt k x) = min k (d x)
  comp : ∀ k x y h, d (C.comp k x y h) = max (d x) (d y)
  src_top : ∀ x, C.src (d x) x = x

theorem IsDim.hasDim_iff {d : X → Nat} (h : C.IsDim d) {n : Nat} {x : X} :
    C.HasDim n x ↔ d x = n := by
  have hx : C.HasDim (d x) x := ⟨h.src_top x, fun m hm e => by
    have e' := h.src m x
    rw [e] at e'
    omega⟩
  constructor
  · exact fun h' => hx.unique h'
  · intro e
    rw [← e]
    exact hx

theorem IsDim.nonUnital {d : X → Nat} (h : C.IsDim d) : C.NonUnital where
  src_dim n m x hx hn := by
    have h₁ := h.hasDim_iff.1 hx
    have h₂ := h.src n x
    exact h.hasDim_iff.2 (by omega)
  tgt_dim n m x hx hn := by
    have h₁ := h.hasDim_iff.1 hx
    have h₂ := h.tgt n x
    exact h.hasDim_iff.2 (by omega)
  comp_dim k n m x y e hx hy := by
    have h₁ := h.hasDim_iff.1 hx
    have h₂ := h.hasDim_iff.1 hy
    have h₃ := h.comp k x y e
    exact h.hasDim_iff.2 (by omega)

end InfCat

/-! ## The dimension of an arrow -/

namespace NUCat

variable (C : NUCat.{u}) {D : NUCat.{u}}

/-- The dimension of an arrow. -/
noncomputable def dim (x : C.carrier) : Nat := (C.str.exists_hasDim x).choose

theorem hasDim_dim (x : C.carrier) : C.str.HasDim (C.dim x) x :=
  (C.str.exists_hasDim x).choose_spec

variable {C} in
theorem dim_eq_iff {n : Nat} {x : C.carrier} : C.dim x = n ↔ C.str.HasDim n x := by
  constructor
  · intro e
    rw [← e]
    exact C.hasDim_dim x
  · exact fun h => (C.hasDim_dim x).unique h

theorem src_of_le {k : Nat} {x : C.carrier} (h : C.dim x ≤ k) : C.str.src k x = x :=
  (C.hasDim_dim x).src_ge h

theorem tgt_of_le {k : Nat} {x : C.carrier} (h : C.dim x ≤ k) : C.str.tgt k x = x :=
  (C.hasDim_dim x).tgt_ge h

theorem bd_of_le (e : Bool) {k : Nat} {x : C.carrier} (h : C.dim x ≤ k) : C.str.bd e k x = x :=
  match e with
  | false => C.src_of_le h
  | true => C.tgt_of_le h

theorem dim_bd (e : Bool) (k : Nat) (x : C.carrier) : C.dim (C.str.bd e k x) = min k (C.dim x) := by
  rcases Nat.lt_or_ge k (C.dim x) with h | h
  · have h₁ : C.str.HasDim k (C.str.bd e k x) :=
      match e with
      | false => C.nonUnital.src_dim k _ x (C.hasDim_dim x) h
      | true => C.nonUnital.tgt_dim k _ x (C.hasDim_dim x) h
    have h₂ := dim_eq_iff.2 h₁
    omega
  · have h₂ := congrArg C.dim (C.bd_of_le e h)
    omega

theorem dim_comp (k : Nat) (x y : C.carrier) (h : C.str.tgt k x = C.str.src k y) :
    C.dim (C.str.comp k x y h) = max (C.dim x) (C.dim y) :=
  dim_eq_iff.2 (C.nonUnital.comp_dim k _ _ x y h (C.hasDim_dim x) (C.hasDim_dim y))

theorem isDim : C.str.IsDim C.dim where
  src k x := C.dim_bd false k x
  tgt k x := C.dim_bd true k x
  comp k x y h := C.dim_comp k x y h
  src_top x := (C.hasDim_dim x).1

theorem dim_bd_le (e : Bool) (k : Nat) (x : C.carrier) : C.dim (C.str.bd e k x) ≤ C.dim x := by
  have h := C.dim_bd e k x
  omega

variable {C} in
theorem dim_comp_le {n k : Nat} {x y : C.carrier} {h : C.str.tgt k x = C.str.src k y}
    (hx : C.dim x ≤ n) (hy : C.dim y ≤ n) : C.dim (C.str.comp k x y h) ≤ n := by
  have h₁ := C.dim_comp k x y h
  omega

/-! ## Functors -/

namespace Hom

variable {C} (f : Hom C D)

theorem dim_map (x : C.carrier) : D.dim (f.toFun x) = C.dim x :=
  dim_eq_iff.2 (f.map_dim _ x (C.hasDim_dim x))

theorem map_bd (e : Bool) (k : Nat) (x : C.carrier) :
    f.toFun (C.str.bd e k x) = D.str.bd e k (f.toFun x) :=
  match e with
  | false => f.map_src k x
  | true => f.map_tgt k x

/-- A functor from its values, with both ends in one rule. -/
def ofBd (g : C.carrier → D.carrier)
    (hb : ∀ e k x, g (C.str.bd e k x) = D.str.bd e k (g x))
    (hc : ∀ k x y h h', g (C.str.comp k x y h) = D.str.comp k (g x) (g y) h')
    (hd : ∀ x, D.dim (g x) = C.dim x) : Hom C D where
  toFun := g
  map_src k x := hb false k x
  map_tgt k x := hb true k x
  map_comp k x y h :=
    ⟨(hb true k x).symm.trans ((congrArg g h).trans (hb false k y)), hc k x y h _⟩
  map_dim _ x h := dim_eq_iff.1 ((hd x).trans (dim_eq_iff.2 h))

end Hom

/-! ## The arrows below a dimension -/

/-- The arrows of dimension below `n`. They are closed under composition, because the dimension of
a composite is the larger of the two. -/
def below (n : Nat) : NUCat.{u} where
  carrier := {x : C.carrier // C.dim x < n}
  str := C.str.restrict (fun x => C.dim x < n)
    (fun k x h => Nat.lt_of_le_of_lt (C.dim_bd_le false k x) h)
    (fun k x h => Nat.lt_of_le_of_lt (C.dim_bd_le true k x) h)
    (fun k x y h hx hy =>
      Nat.lt_of_le_of_lt (Nat.le_of_eq (C.dim_comp k x y h)) (Nat.max_lt.2 ⟨hx, hy⟩))
  nonUnital := C.nonUnital.restrict

variable {n : Nat}

variable {C} in
theorem below_hasDim {m : Nat} {x : (C.below n).carrier} :
    (C.below n).str.HasDim m x ↔ C.str.HasDim m x.1 :=
  ⟨fun h => ⟨congrArg Subtype.val h.1, fun k hk e => h.2 k hk (Subtype.ext e)⟩,
   fun h => ⟨Subtype.ext h.1, fun k hk e => h.2 k hk (congrArg Subtype.val e)⟩⟩

theorem below_dim (x : (C.below n).carrier) : (C.below n).dim x = C.dim x.1 :=
  dim_eq_iff.2 (below_hasDim.2 (C.hasDim_dim x.1))

theorem below_bd (e : Bool) (k : Nat) (x : (C.below n).carrier) :
    ((C.below n).str.bd e k x).1 = C.str.bd e k x.1 :=
  match e with
  | false => rfl
  | true => rfl

/-- The inclusion of the arrows below `n`. -/
def belowι (n : Nat) : Hom (C.below n) C where
  toFun x := x.1
  map_src _ _ := rfl
  map_tgt _ _ := rfl
  map_comp _ _ _ h := ⟨congrArg Subtype.val h, rfl⟩
  map_dim _ _ h := below_hasDim.1 h

/-- The arrows below `n` are among those below a larger number. -/
def belowLE {n m : Nat} (h : n ≤ m) : Hom (C.below n) (C.below m) where
  toFun x := ⟨x.1, Nat.lt_of_lt_of_le x.2 h⟩
  map_src _ _ := rfl
  map_tgt _ _ := rfl
  map_comp _ _ _ h' := by
    have e := congrArg Subtype.val h'
    exact ⟨Subtype.ext e, rfl⟩
  map_dim _ _ h' := by
    have e := below_hasDim.1 h'
    exact below_hasDim.2 e

variable {C} in
/-- A functor on the arrows below `n`. -/
def Hom.below (f : Hom C D) (n : Nat) : Hom (C.below n) (D.below n) where
  toFun x := ⟨f.toFun x.1, Nat.lt_of_le_of_lt (Nat.le_of_eq (f.dim_map x.1)) x.2⟩
  map_src k x := Subtype.ext (f.map_src k x.1)
  map_tgt k x := Subtype.ext (f.map_tgt k x.1)
  map_comp k x y h := by
    obtain ⟨a, e⟩ := f.map_comp k x.1 y.1 (congrArg Subtype.val h)
    exact ⟨Subtype.ext a, Subtype.ext e⟩
  map_dim m x h := below_hasDim.2 (f.map_dim m x.1 (below_hasDim.1 h))

/-- An end in a dimension below `n`, as an arrow below `n`. -/
def lowBd {j : Nat} (hj : j < n) (e : Bool) (x : C.carrier) : (C.below n).carrier :=
  ⟨C.str.bd e j x, Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_of_eq (C.dim_bd e j x)) (Nat.min_le_left _ _)) hj⟩

/-- The end in dimension `n`, as an arrow below `n + 1`. -/
def lowEnd (n : Nat) (e : Bool) (x : C.carrier) : (C.below (n + 1)).carrier :=
  ⟨C.str.bd e n x, Nat.lt_succ_of_le
    (Nat.le_trans (Nat.le_of_eq (C.dim_bd e n x)) (Nat.min_le_left _ _))⟩

end NUCat

end HenryConjecture641.Lib
