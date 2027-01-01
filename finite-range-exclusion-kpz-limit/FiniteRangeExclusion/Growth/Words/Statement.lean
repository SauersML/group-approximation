/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Normed.Group.Basic

/-!
# Words of single flips on paths with steps `+1` and `-1`: definitions and statements

Sites are elements of `V`, a commutative group with a marked element `1`; the neighbours of `y` are
`y - 1` and `y + 1`. So `V = ℤ` is the line and `V = ZMod N` is the ring of `N` sites. A height
profile is a function `h : V → ℤ`; it is a path if neighbouring heights differ by exactly one.

This file has the definitions and, as propositions, the five statements of this piece:

* `ConnectionStatement`: a short word of single rings in a window takes one flip to any other flip
  with the same surroundings, for the lower and the upper path at once;
* `ChainStatement`: two ordered paths are joined by flips upwards, and the site `y` is used exactly
  `(g y - h y) / 2` times; so at distance at most two all sites are different;
* `EnergyStatement`: for such paths the squared difference of a function is at most the number of
  sites times the sum of its squared differences over single flips;
* `OscStatement`: the oscillation of a function is at most the sum of its differences over all flips;
* `SeparationStatement`: if `h ≤ g` differ somewhere in the closed window, a short word takes `h` to
  the lower path of any given flip in the class of `h`, and takes `g` to the upper path or above it.

There is no probability here. The words and the bounds do not depend on `V`.
-/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Words

section Defs

variable {V : Type*} [AddCommGroupWithOne V]

/-- A path: neighbouring heights differ by exactly one. -/
def IsPath (h : V → ℤ) : Prop :=
  ∀ y, h (y + 1) = h y + 1 ∨ h (y + 1) = h y - 1

/-- `y` is a local minimum of `h`: both neighbours are higher by one. -/
abbrev IsMinAt (h : V → ℤ) (y : V) : Prop :=
  h (y - 1) = h y + 1 ∧ h (y + 1) = h y + 1

/-- `y` is a local maximum of `h`: both neighbours are lower by one. -/
abbrev IsMaxAt (h : V → ℤ) (y : V) : Prop :=
  h (y - 1) = h y - 1 ∧ h (y + 1) = h y - 1

/-- The closed window of `m + 2` sites fits into `V`: the numbers `0, ..., m + 1` are different in
`V`. This always holds for `V = ℤ`, and for `V = ZMod N` if `m + 2 ≤ N`. -/
def Fits (V : Type*) [AddCommGroupWithOne V] (m : ℕ) : Prop :=
  ∀ i j : ℕ, i ≤ m + 1 → j ≤ m + 1 → (i : V) = (j : V) → i = j

/-- `h` has steps `±1` on the closed window `x, x + 1, ..., x + m + 1`. -/
def PathOn (x : V) (m : ℕ) (h : V → ℤ) : Prop :=
  ∀ i : ℕ, i < m + 1 →
    h (x + ((i + 1 : ℕ) : V)) = h (x + (i : V)) + 1 ∨
      h (x + ((i + 1 : ℕ) : V)) = h (x + (i : V)) - 1

variable [DecidableEq V]

/-- The window `x + 1, ..., x + m`. -/
def window (x : V) (m : ℕ) : Finset V :=
  (Finset.range m).image fun k : ℕ => x + ((k + 1 : ℕ) : V)

/-- An up-ring at `y`: if `y` is a minimum it rises by two, otherwise nothing happens. -/
def upRing (y : V) (h : V → ℤ) : V → ℤ :=
  if IsMinAt h y then Function.update h y (h y + 2) else h

/-- A down-ring at `y`: if `y` is a maximum it falls by two, otherwise nothing happens. -/
def downRing (y : V) (h : V → ℤ) : V → ℤ :=
  if IsMaxAt h y then Function.update h y (h y - 2) else h

/-- A single ring: `(y, true)` is an up-ring at `y`, `(y, false)` a down-ring at `y`. -/
def singleRing : V × Bool → (V → ℤ) → V → ℤ
  | (y, true) => upRing y
  | (y, false) => downRing y

/-- Run a word of single rings; the first letter of the list rings first. -/
def runWord (w : List (V × Bool)) (h : V → ℤ) : V → ℤ :=
  w.foldl (fun g r => singleRing r g) h

/-- `(a, b)` is a flip at `y`: `y` is a minimum of `a`, and `b` is `a` with `y` two higher. -/
def IsFlip (y : V) (a b : V → ℤ) : Prop :=
  IsMinAt a y ∧ b = Function.update a y (a y + 2)

/-- `FlipChain h l g`: from `h` one gets to `g` by flips upwards at the sites of the list `l`, in
this order. -/
inductive FlipChain : (V → ℤ) → List V → (V → ℤ) → Prop
  | nil (h : V → ℤ) : FlipChain h [] h
  | cons {h h' g : V → ℤ} {y : V} {l : List V} :
      IsFlip y h h' → FlipChain h' l g → FlipChain h (y :: l) g

/-- The set `E(o)`: all flips at a site of `W` between two paths that agree with `o` outside `W`. -/
def flips (W : Finset V) (o : V → ℤ) : Set ((V → ℤ) × (V → ℤ)) :=
  {e | IsPath e.1 ∧ (∀ z, z ∉ W → e.1 z = o z) ∧ ∃ y ∈ W, IsFlip y e.1 e.2}

/-- `D_y G(h) = G(h with y up) - G(h with y down)` if `y` is a local extremum of `h`, else `0`. -/
def siteDiff {E : Type*} [AddGroup E] (y : V) (G : (V → ℤ) → E) (h : V → ℤ) : E :=
  if IsMinAt h y then G (Function.update h y (h y + 2)) - G h
  else if IsMaxAt h y then G h - G (Function.update h y (h y - 2))
  else 0

end Defs

section Statements

variable (V : Type*) [AddCommGroupWithOne V] [DecidableEq V]

/-- **Connection.** Two flips `(a, b)` and `(a', b')` in a window of `m` sites with the same
surroundings: a word of at most `m ^ 2 + 4 * m` single rings at sites of the window takes `a` to `a'`
and `b` to `b'`. -/
def ConnectionStatement : Prop :=
  ∀ (m : ℕ) (x y y' : V) (a b a' b' : V → ℤ), Fits V m →
    IsPath a → IsPath a' → y ∈ window x m → y' ∈ window x m → IsFlip y a b → IsFlip y' a' b' →
    (∀ z, z ∉ window x m → a z = a' z) →
    ∃ w : List (V × Bool), w.length ≤ m ^ 2 + 4 * m ∧ (∀ r ∈ w, r.1 ∈ window x m) ∧
      runWord w a = a' ∧ runWord w b = b'

/-- **Chains.** Two ordered paths of the same parity that agree outside a finite set are joined by
flips upwards, and the site `y` is used exactly `(g y - h y) / 2` times. -/
def ChainStatement : Prop :=
  ∀ (B : Finset V) (h g : V → ℤ), IsPath h → IsPath g → (∀ y, h y ≤ g y) →
    (∀ y, Even (g y - h y)) → (∀ y, y ∉ B → h y = g y) →
    ∃ l : List V, FlipChain h l g ∧ ∀ y, 2 * (l.count y : ℤ) = g y - h y

/-- **Paths at distance at most two.** If `h ≤ g ≤ h + 2` agree outside `B`, then
`‖G g - G h‖ ^ 2 ≤ |B| * ∑ y ∈ B, ∑ f ∈ C, ‖D_y G f‖ ^ 2` for every finite set `C` of profiles that
contains all paths that agree with `h` outside `B`. -/
def EnergyStatement : Prop :=
  ∀ (E : Type) [SeminormedAddCommGroup E] (G : (V → ℤ) → E) (B : Finset V) (C : Finset (V → ℤ))
    (h g : V → ℤ), IsPath h → IsPath g → (∀ y, h y ≤ g y) → (∀ y, g y ≤ h y + 2) →
    (∀ y, Even (g y - h y)) → (∀ y, y ∉ B → h y = g y) →
    (∀ f, IsPath f → (∀ y, y ∉ B → f y = h y) → f ∈ C) →
    ‖G g - G h‖ ^ 2 ≤ (B.card : ℝ) * ∑ y ∈ B, ∑ f ∈ C, ‖siteDiff y G f‖ ^ 2

/-- **Oscillation.** For two paths of the same parity that agree with `o` outside `W`, the difference
of `G` is at most the sum of `‖D_e G‖` over the flips `e` in `E(o)`. -/
def OscStatement : Prop :=
  ∀ (E : Type) [SeminormedAddCommGroup E] (G : (V → ℤ) → E) (W : Finset V) (o : V → ℤ)
    (F : Finset ((V → ℤ) × (V → ℤ))) (h g : V → ℤ), flips W o ⊆ F → IsPath h → IsPath g →
    (∀ y, Even (g y - h y)) → (∀ y, y ∉ W → h y = o y) → (∀ y, y ∉ W → g y = o y) →
    ‖G g - G h‖ ≤ ∑ e ∈ F, ‖G e.2 - G e.1‖

/-- **Numbers.** In a window of `m` sites at most `2 ^ m` paths have given surroundings, and there are
at most `m * 2 ^ m` flips. -/
def CountStatement : Prop :=
  ∀ (m : ℕ) (x : V) (o : V → ℤ), Fits V m →
    {f : V → ℤ | IsPath f ∧ ∀ z, z ∉ window x m → f z = o z}.Finite ∧
    {f : V → ℤ | IsPath f ∧ ∀ z, z ∉ window x m → f z = o z}.ncard ≤ 2 ^ m ∧
    (flips (window x m) o).Finite ∧ (flips (window x m) o).ncard ≤ m * 2 ^ m

/-- **Separation.** Let `h ≤ g` have the same parity and differ somewhere in the closed window. Let
`(a, b)` be a flip at a site of the window, where `a` has the same ends as `h`. Then a word of at most
`(m + 2) ^ 2` single rings at sites of the window takes `h` to `a`, and takes `g` to a path that is at
least `b`, everything on the closed window. Nothing is assumed outside the closed window. -/
def SeparationStatement : Prop :=
  ∀ (m : ℕ) (x y : V) (h g a b : V → ℤ), Fits V m → PathOn x m h → PathOn x m g → PathOn x m a →
    (∀ i : ℕ, i ≤ m + 1 → h (x + (i : V)) ≤ g (x + (i : V))) → Even (g x - h x) →
    (∃ i : ℕ, i ≤ m + 1 ∧ h (x + (i : V)) ≠ g (x + (i : V))) →
    a x = h x → a (x + ((m + 1 : ℕ) : V)) = h (x + ((m + 1 : ℕ) : V)) →
    y ∈ window x m → IsFlip y a b →
    ∃ w : List (V × Bool), w.length ≤ (m + 2) ^ 2 ∧ (∀ r ∈ w, r.1 ∈ window x m) ∧
      (∀ i : ℕ, i ≤ m + 1 → runWord w h (x + (i : V)) = a (x + (i : V))) ∧
      (∀ i : ℕ, i ≤ m + 1 → b (x + (i : V)) ≤ runWord w g (x + (i : V)))

end Statements

end FiniteRangeExclusion.Growth.Words
