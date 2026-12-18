/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.Defs

/-!
# Positive polygraphs, with and without identities: the statement

S. Henry defines positive polygraphs inside the strict infinity-categories with identities
(arXiv:1807.02627, 2.2.1 and 2.2.4): the free category is built by adding generators dimension by
dimension, and the source and the target of each generator of dimension `n + 1` have dimension `n`.
`Defs.lean` builds the free category inside the categories without identities instead.
`PositivePolygraphsAgree` says that this gives the same objects and the same maps. It is stated in
arXiv:1711.00744, A.5, without proof. This file has definitions only; the proof is in `Agree.lean`.

In the one-sorted definition of a category an arrow is the same as its identities, so both kinds of
category are structures `InfCat` on a set of arrows, and "the same" can be said literally.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641

universe u

namespace InfCat

variable {X Y : Type u}

/-- The arrows of dimension less than `n`, with identities: those that are their own source in some
dimension below `n`. -/
def Below (C : InfCat X) (n : ℕ) : Type u := {x : X // ∃ m, m < n ∧ C.src m x = x}

/-- A functor to `D` that is defined on the arrows of `C` of dimension less than `n`. It may take an
arrow to one of smaller dimension, that is, to an identity. -/
@[ext] structure HomBelow (C : InfCat X) (D : InfCat Y) (n : ℕ) where
  toFun : C.Below n → Y
  map_src : ∀ k x y, y.1 = C.src k x.1 → toFun y = D.src k (toFun x)
  map_tgt : ∀ k x y, y.1 = C.tgt k x.1 → toFun y = D.tgt k (toFun x)
  map_comp : ∀ k x y z h, z.1 = C.comp k x.1 y.1 h →
    ∃ h', toFun z = D.comp k (toFun x) (toFun y) h'

/-- `y` is an arrow of `D` of dimension at most `n` whose ends are the images of the ends of `x`. -/
def HomBelow.Fits {C : InfCat X} {D : InfCat Y} {n : ℕ} (F : HomBelow C D n) (x : X) (y : Y) :
    Prop :=
  D.src n y = y ∧ ∀ (k : ℕ) (z : C.Below n), k < n →
    (z.1 = C.src k x → D.src k y = F.toFun z) ∧ (z.1 = C.tgt k x → D.tgt k y = F.toFun z)

/-- `C` is the free category with identities on a polygraph with the set `gen` of generators,
arXiv:1807.02627, 2.2.1; the universal property is printed in arXiv:1711.00744, 1.2.1. The same
words as in `NUCat.IsPolygraph`, for all categories `E` and all functors. -/
def IsPolygraph (C : InfCat X) (gen : X → Prop) : Prop :=
  ∀ (n : ℕ) (Y : Type u) (E : InfCat Y) (F : HomBelow C E n)
    (v : ∀ x, gen x → C.HasDim n x → Y), (∀ x hx hd, F.Fits x (v x hx hd)) →
    ∃! F' : HomBelow C E (n + 1),
      (∀ (x : C.Below n) (y : C.Below (n + 1)), y.1 = x.1 → F'.toFun y = F.toFun x) ∧
      ∀ (x : C.Below (n + 1)) hx hd, F'.toFun x = v x.1 hx hd

/-- A polygraph is positive if the source and the target of each generator of dimension `n + 1` have
dimension `n`, arXiv:1807.02627, 2.2.4. -/
def IsPositive (C : InfCat X) (gen : X → Prop) : Prop :=
  ∀ n x, gen x → C.HasDim (n + 1) x → C.HasDim n (C.src n x) ∧ C.HasDim n (C.tgt n x)

end InfCat

/-- **The two definitions of positive polygraphs agree**, in the universe of the category P+ that is
used in the conjecture. -/
structure PositivePolygraphsAgree : Prop where
  /-- The objects: a category with identities is free on a positive polygraph if and only if it
  satisfies the rules of a category without identities and is free as such. -/
  objects : ∀ (X : Type) (C : InfCat X) (gen : X → Prop),
    (C.IsPolygraph gen ∧ C.IsPositive gen) ↔
      ∃ h₁ h₂ h₃, NUCat.IsPolygraph ⟨X, C, h₁, h₂, h₃⟩ gen
  /-- The maps: a functor that takes generators to generators of the same dimension keeps the
  dimension of every arrow. -/
  maps : ∀ (P Q : Polygraph.{0}) (f : P.cat.carrier → Q.cat.carrier),
    (∀ n x, f (P.cat.str.src n x) = Q.cat.str.src n (f x)) →
    (∀ n x, f (P.cat.str.tgt n x) = Q.cat.str.tgt n (f x)) →
    (∀ n x y h, ∃ h', f (P.cat.str.comp n x y h) = Q.cat.str.comp n (f x) (f y) h') →
    (∀ n x, P.gen x → P.cat.str.HasDim n x → Q.gen (f x) ∧ Q.cat.str.HasDim n (f x)) →
    ∀ n x, P.cat.str.HasDim n x → Q.cat.str.HasDim n (f x)

end HenryConjecture641
