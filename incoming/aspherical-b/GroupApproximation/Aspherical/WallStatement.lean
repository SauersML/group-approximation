import Mathlib

/-!
# Gluing a space along a wall: the statements

A *wall* in a space `X` is a closed copy of a space `W` with an open strip `W × ℝ` around it.  Cut
`X` open along the wall.  What do the pieces say about `X`?  This file states four answers; it
proves none of them.  They are known (van Kampen; J. H. C. Whitehead's theorem that gluing
aspherical spaces along an aspherical subspace gives an aspherical space, if fundamental groups
inject), but not in this form in Mathlib.

*Transports.*  A transport on `X` with values in a group `G` gives every path an element of `G`,
multiplicative, and the same for homotopic paths.  So it is a functor from the fundamental groupoid
to `G`.  It needs no base point and no connected spaces.  It is *faithful* if only contractible
loops get `1`, and *full* if between any two points every element of `G` occurs.  A full and
faithful transport is an isomorphism of the fundamental group with `G`.

1. `GluesOverCover`: transports on the sets of an open cover that agree on overlaps come from
   exactly one transport on `X`.  This is van Kampen's theorem without base points.
2. `ExtendsOverWall`, `UniqueOverWall`: a transport on the complement of the wall extends over the
   wall as soon as one says which element belongs to crossing it, with one condition for every path
   in the wall.
3. `FaithfulOverWall`: if the transport is full and faithful off the wall, and `G` has the universal
   property of an HNN extension, then the extended transport is faithful.  No trees and no normal
   forms are used: the proof is `UniqueOverWall`, applied to the group of loops itself.
4. `AsphericalOverWall`: if the wall and its complement are aspherical, and the loops of the wall
   and of the complement inject, then `X` is aspherical.

*Aspherical* means here (`IsAsph`): a covering in which all loops contract has no homology in
positive degrees.  For a space that has such a covering, this and the theorem of Hurewicz give that
all higher homotopy groups vanish.  For a space without one it says nothing.

*Why 4 is short.*  Let `E → X` be a covering in which all loops contract.  The part over the
complement and the part over the strip are again such coverings, because loops inject.  So they have
no homology in positive degrees, and Mayer-Vietoris gives `H_i(E) = 0` for `i ≥ 2`.  And
`H_1(E) = 0`, because all loops contract.
-/

namespace GroupApproximation.Aspherical

open Topology CategoryTheory
open scoped unitInterval

/-! ## Transports -/

/-- An element of `G` for every path, multiplicative and invariant under homotopies with fixed
ends. -/
@[ext]
structure Transport (X : Type*) [TopologicalSpace X] (G : Type*) [Group G] where
  hol : ∀ {x y : X}, Path x y → G
  hol_trans : ∀ {x y z : X} (p : Path x y) (q : Path y z), hol (p.trans q) = hol p * hol q
  hol_congr : ∀ {x y : X} {p q : Path x y}, p.Homotopic q → hol p = hol q

namespace Transport

variable {X Y G H : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G] [Group H]

/-- The transport of the image paths. -/
def comap (T : Transport X G) (f : C(Y, X)) : Transport Y G where
  hol p := T.hol (p.map f.continuous)
  hol_trans p q :=
    (congrArg (fun r ↦ T.hol r) (Path.map_trans p q f.continuous)).trans (T.hol_trans _ _)
  hol_congr h := T.hol_congr (h.map f)

/-- The same transport, seen in another group. -/
def push (T : Transport X G) (f : G →* H) : Transport X H where
  hol p := f (T.hol p)
  hol_trans p q := (congrArg f (T.hol_trans p q)).trans (map_mul f _ _)
  hol_congr h := congrArg f (T.hol_congr h)

/-- Only contractible loops get `1`. -/
def Faithful (T : Transport X G) : Prop :=
  ∀ (x : X) (p : Path x x), T.hol p = 1 → p.Homotopic (Path.refl x)

/-- Between any two points every element of the group occurs. -/
def Full (T : Transport X G) : Prop :=
  ∀ (x y : X) (g : G), ∃ p : Path x y, T.hol p = g

end Transport

/-- A path that stays in `S`, as a path in the subspace `S`. -/
def within {X : Type*} [TopologicalSpace X] {S : Set X} {x y : X} (p : Path x y)
    (h : ∀ t, p t ∈ S) :
    Path (⟨x, by have h0 := h 0; rwa [p.source] at h0⟩ : S)
      ⟨y, by have h1 := h 1; rwa [p.target] at h1⟩ where
  toFun t := ⟨p t, h t⟩
  continuous_toFun := p.continuous.subtype_mk h
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

/-! ## Walls -/

/-- A closed copy of `W` in `X` with an open strip `W × ℝ` around it.  The copy is
`strip (W × {0})`.  It need not separate `X`, and `W` need not be connected. -/
structure Wall (X W : Type*) [TopologicalSpace X] [TopologicalSpace W] where
  strip : W × ℝ → X
  isOpenEmbedding : IsOpenEmbedding strip
  isClosed_middle : IsClosed (strip '' {q | q.2 = 0})

namespace Wall

variable {X W : Type*} [TopologicalSpace X] [TopologicalSpace W] (w : Wall X W)

/-- The complement of the wall. -/
def rest : Set X := (w.strip '' {q | q.2 = 0})ᶜ

theorem strip_mem_rest (v : W) {s : ℝ} (hs : s ≠ 0) : w.strip (v, s) ∈ w.rest := by
  change w.strip (v, s) ∉ w.strip '' {q | q.2 = 0}
  rintro ⟨q, hq, h⟩
  have h' : q = (v, s) := w.isOpenEmbedding.injective h
  subst h'
  exact hs hq

/-- The parallel copy of the wall at height `s ≠ 0`, in the complement. -/
def side {s : ℝ} (hs : s ≠ 0) : C(W, w.rest) where
  toFun v := ⟨w.strip (v, s), w.strip_mem_rest v hs⟩
  continuous_toFun :=
    (w.isOpenEmbedding.continuous.comp (by fun_prop : Continuous fun v : W ↦ (v, s))).subtype_mk _

/-- The parallel copy just before the wall. -/
def before : C(W, w.rest) := w.side (s := -1) (by norm_num)

/-- The parallel copy just behind the wall. -/
def after : C(W, w.rest) := w.side (s := 1) one_ne_zero

/-- The inclusion of the complement. -/
def incl : C(w.rest, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The straight path through the wall at `v`. -/
def cross (v : W) : Path (w.incl (w.before v)) (w.incl (w.after v)) where
  toFun t := w.strip (v, 2 * (t : ℝ) - 1)
  continuous_toFun := w.isOpenEmbedding.continuous.comp (by fun_prop)
  source' := by
    change w.strip (v, 2 * ((0 : I) : ℝ) - 1) = w.strip (v, -1)
    norm_num
  target' := by
    change w.strip (v, 2 * ((1 : I) : ℝ) - 1) = w.strip (v, 1)
    norm_num

end Wall

/-! ## Van Kampen -/

/-- **Van Kampen without base points.**  Transports on the sets of an open cover that agree on
overlaps come from exactly one transport on the whole space. -/
def GluesOverCover.{u, v, w} : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (G : Type v) [Group G] (ι : Type w) (U : ι → Set X),
    (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) → ∀ T : ∀ i, Transport (U i) G,
      (∀ (i j : ι) (x y : X) (p : Path x y) (hi : ∀ t, p t ∈ U i) (hj : ∀ t, p t ∈ U j),
        (T i).hol (within p hi) = (T j).hol (within p hj)) →
      ∃! T' : Transport X G, ∀ i, T'.comap ⟨Subtype.val, continuous_subtype_val⟩ = T i

/-- **A transport extends over a wall.**  `c v` is the element for crossing the wall at `v`.  The
condition says that the two ways around a square through the wall agree. -/
def ExtendsOverWall.{u, v} : Prop :=
  ∀ (X W : Type u) [TopologicalSpace X] [TopologicalSpace W] (G : Type v) [Group G]
    (w : Wall X W) (T₀ : Transport w.rest G) (c : W → G),
    (∀ (v v' : W) (p : Path v v'), T₀.hol (p.map w.before.continuous) * c v' =
      c v * T₀.hol (p.map w.after.continuous)) →
    ∃ T : Transport X G, T.comap w.incl = T₀ ∧ ∀ v, T.hol (w.cross v) = c v

/-- **The extension is unique**, for paths that begin and end off the wall. -/
def UniqueOverWall.{u, v} : Prop :=
  ∀ (X W : Type u) [TopologicalSpace X] [TopologicalSpace W] (G : Type v) [Group G]
    (w : Wall X W) (T T' : Transport X G), T.comap w.incl = T'.comap w.incl →
    (∀ v, T.hol (w.cross v) = T'.hol (w.cross v)) →
    ∀ (x y : w.rest) (p : Path (w.incl x) (w.incl y)), T.hol p = T'.hol p

/-- **The extension is faithful.**  Off the wall the transport `T₀` is full and faithful, with values
in `G₀`.  The group `G` with `ι : G₀ → G` and the element of one crossing has the universal property
of the HNN extension: a homomorphism of `G₀` and an element `s` that satisfy the relations of the
loops of the wall extend to `G`. -/
def FaithfulOverWall.{u, v} : Prop :=
  ∀ (X W : Type u) [TopologicalSpace X] [TopologicalSpace W] [PathConnectedSpace W]
    (G₀ G : Type v) [Group G₀] [Group G] (w : Wall X W) (v₀ : W) (T₀ : Transport w.rest G₀)
    (ι : G₀ →* G) (T : Transport X G), T₀.Full → T₀.Faithful → T.comap w.incl = T₀.push ι →
    (∀ (H : Type u) [Group H] (f : G₀ →* H) (s : H),
      (∀ p : Path v₀ v₀, f (T₀.hol (p.map w.before.continuous)) * s =
        s * f (T₀.hol (p.map w.after.continuous))) →
      ∃ F : G →* H, F.comp ι = f ∧ F (T.hol (w.cross v₀)) = s) →
    T.Faithful

/-! ## Asphericity -/

/-- Every loop in `E` is contractible, at every point.  `E` need not be connected. -/
def LoopsContract (E : Type*) [TopologicalSpace E] : Prop :=
  ∀ (e : E) (p : Path e e), p.Homotopic (Path.refl e)

/-- A map is injective on loops, at every point. -/
def InjectiveOnLoops {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) : Prop :=
  ∀ (x : X) (p : Path x x), (p.map f.continuous).Homotopic (Path.refl (f x)) →
    p.Homotopic (Path.refl x)

/-- Every covering in which all loops contract has no homology in positive degrees.  The homology is
that of `HopfDegreeOne.Statement`, written out. -/
def IsAsph (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (E : Type) [TopologicalSpace E] (q : E → X), IsCoveringMap q → LoopsContract E → ∀ i : ℕ,
    Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (i + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))

/-- **The wall lemma.**  If a wall and its complement are aspherical, and loops of the complement
inject into `X` and loops of the wall into the complement, then `X` is aspherical. -/
def AsphericalOverWall : Prop :=
  ∀ (X W : Type) [TopologicalSpace X] [TopologicalSpace W] (w : Wall X W),
    IsAsph W → IsAsph w.rest → InjectiveOnLoops w.incl → InjectiveOnLoops w.after → IsAsph X

end GroupApproximation.Aspherical

