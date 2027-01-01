/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Quiet.Statement
public import FiniteRangeExclusion.Growth.Rings.Defs

/-!
# Local comparison: the model and the statements

A height function grows by the rings of Poisson clocks (`Growth.Rings`).  A *flip* is a pair of
height functions that differ by `2` at one site.  Two flips in the same window, with the same
heights outside it, are compared: in a short time `δ` the rings can lead from the first flip to the
second, so the increment of the later mean of an increasing function over the second flip is at most
a constant times the increment over the first, plus a remainder that is small in the mean.

The sites are the points of an arbitrary finite graph; an interval and a ring of sites are the two
cases that are used.  The measure `ν` on height functions is given by weights.  Only this is asked
of it: on a block of sites it is uniform up to a factor, given the heights outside, and the moves
outside the block let its density grow at most at a constant rate.

* `block`: the sites that can be reached from the window through sites touched by a ring.  The sites
  next to the block are not touched, so inside and outside do not see each other.
* `GoodPart`: the comparison, with the remainder `rest`.
* `RestBound`: the bound for the remainder, for blocks on which the measure is uniform.
* `OneTime`: both together, for the product of the two sums over flips that bounds a covariance.

These are definitions of propositions, not theorems.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace FiniteRangeExclusion.Growth.Compare

open Growth.Quiet

variable {V Ω I ι : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Fintype ι]

/-! ### Heights, flips, and rings that act locally -/

/-- `ht h x` is the height of `h` at the site `x`.  At neighbouring sites heights differ by one, at
each site all heights have the same parity, all heights may be raised by two, and so may the height
at a local minimum. -/
structure IsHeights (adj : V → V → Prop) (ht : Ω → V → ℤ) : Prop where
  symm : ∀ x y, adj x y → adj y x
  inj : Function.Injective ht
  step : ∀ h x y, adj x y → |ht h x - ht h y| = 1
  parity : ∀ h g x, Even (ht h x - ht g x)
  raise : ∀ h z, (∀ y, adj z y → ht h y = ht h z + 1) →
    ∃ g, ht g = Function.update (ht h) z (ht h z + 2)
  shift : ∀ h, ∃ g, ∀ y, ht g y = ht h y + 2

/-- The clock `i` changes heights in the finite set `supp i` only, and the new heights there depend
on the old ones in `supp i` and at the neighbours of `supp i` only.  The set `supp i` is connected
and not empty, and the moves keep the order and commute with raising everything by two.  Rates are
nonnegative. -/
structure IsLocal (adj : V → V → Prop) (ht : Ω → V → ℤ) (R : Rings Ω I) (supp : I → Finset V) :
    Prop where
  nonneg : R.Nonneg
  nonempty : ∀ i, (supp i).Nonempty
  conn : ∀ i (S : Finset V), (∃ x ∈ supp i, x ∈ S) →
    (∀ x ∈ supp i, x ∈ S → ∀ y ∈ supp i, adj x y → y ∈ S) → supp i ⊆ S
  off : ∀ i h y, y ∉ supp i → ht (R.move i h) y = ht h y
  loc : ∀ i h g, (∀ y, (y ∈ supp i ∨ ∃ x ∈ supp i, adj x y) → ht h y = ht g y) →
    ∀ y ∈ supp i, ht (R.move i h) y = ht (R.move i g) y
  mono : ∀ i h g, ht h ≤ ht g → ht (R.move i h) ≤ ht (R.move i g)
  shift : ∀ i h g, (∀ y, ht g y = ht h y + 2) → ∀ y, ht (R.move i g) y = ht (R.move i h) y + 2

/-- A flip: `hi` is `lo` with the height at `site` raised by two. -/
@[ext]
structure Flip (ht : Ω → V → ℤ) where
  site : V
  lo : Ω
  hi : Ω
  raise : ht hi = Function.update (ht lo) site (ht lo site + 2)

/-- `h` and `g` have the same heights outside `B`. -/
def AgreeOff (ht : Ω → V → ℤ) (B : Finset V) (h g : Ω) : Prop :=
  ∀ y, y ∉ B → ht h y = ht g y

/-- The increment of `G` over a flip, as a nonnegative number. -/
noncomputable def Flip.jump {ht : Ω → V → ℤ} (e : Flip ht) (G : Ω → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (G e.hi - G e.lo)

open Classical in
/-- The sum over the flips at the sites of `W` that agree with `h` outside `W`. -/
noncomputable def winSum (ht : Ω → V → ℤ) (W : Finset V) (h : Ω) (φ : Flip ht → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' e : Flip ht, if e.site ∈ W ∧ AgreeOff ht W h e.lo then φ e else 0

/-- The sum over the flips at the sites of `S` of the product of the increments of `F` and `G`.  If
`ν` gives both ends of a flip the same weight, this is half the sum over the sites `y` in `S` of the
integrals of `D_y F * D_y G`. -/
noncomputable def energy (ht : Ω → V → ℤ) (ν : Ω → ℝ≥0∞) (S : Finset V) (F G : Ω → ℝ) : ℝ≥0∞ :=
  ∑' e : Flip ht, if e.site ∈ S then ν e.lo * (e.jump F * e.jump G) else 0

/-! ### The block and the remainder -/

/-- The mean number of rings of each clock up to the time `δ`. -/
noncomputable def hits (R : Rings Ω I) (δ : ℝ) (i : I) : NNReal :=
  Real.toNNReal (δ * R.rate i)

/-- The mean over the rings up to the time `δ`. -/
noncomputable def mean (R : Rings Ω I) (δ : ℝ) (φ : List I → ℝ≥0∞) : ℝ≥0∞ :=
  ringMean (hits R δ) φ

/-- A ring of the list `l` can change the height at `y`. -/
def Touched (supp : I → Finset V) (l : List I) (y : V) : Prop :=
  ∃ i ∈ l, y ∈ supp i

open Classical in
/-- The sites that are reached from `W` through touched sites. -/
noncomputable def block (adj : V → V → Prop) (supp : I → Finset V) (W : Finset V) (l : List I) :
    Finset V :=
  Finset.univ.filter fun y ↦
    ∃ x ∈ W, Relation.ReflTransGen (fun a b ↦ adj a b ∧ Touched supp l b) x y

/-- The block has at most `K` sites, and at most `K` rings act inside it. -/
def Good (adj : V → V → Prop) (supp : I → Finset V) (K : ℕ) (W : Finset V) (l : List I) : Prop :=
  (block adj supp W l).card ≤ K ∧
    (l.filter fun i ↦ supp i ⊆ block adj supp W l).length ≤ K

/-- The increment of `G` between the two height functions that the rings `l` make of a flip. -/
noncomputable def gap {ht : Ω → V → ℤ} (R : Rings Ω I) (G : Ω → ℝ) (e : Flip ht) (l : List I) :
    ℝ≥0∞ :=
  ENNReal.ofReal (G (R.run e.hi l) - G (R.run e.lo l))

open Classical in
/-- The part of the mean of `gap` that belongs to rings that are not good and whose block has the
property `adm`. -/
noncomputable def rest {ht : Ω → V → ℤ} (adj : V → V → Prop) (supp : I → Finset V)
    (R : Rings Ω I) (δ : ℝ) (K : ℕ) (adm : Finset V → Prop) (W : Finset V) (G : Ω → ℝ)
    (e : Flip ht) : ℝ≥0∞ :=
  mean R δ fun l ↦
    if adm (block adj supp W l) ∧ ¬ Good adj supp K W l then gap R G e l else 0

/-! ### What is asked of the windows and of the measure -/

/-- For two flips in the window `W` with the same surroundings, at most `n₁` rings inside `W`, each
of a clock with rate at least `q / δ`, lead from the first to the second. -/
def Connects (ht : Ω → V → ℤ) (R : Rings Ω I) (supp : I → Finset V) (δ q : ℝ) (n₁ : ℕ)
    (W : Finset V) : Prop :=
  ∀ e e' : Flip ht, e.site ∈ W → e'.site ∈ W → AgreeOff ht W e.lo e'.lo →
    ∃ l : List I, l.length ≤ n₁ ∧ (∀ i ∈ l, supp i ⊆ W ∧ q ≤ δ * R.rate i) ∧
      R.run e.lo l = e'.lo ∧ R.run e.hi l = e'.hi

open Classical in
/-- There are at most `M` flips in a window with given surroundings.  And if a flip is given, the
height functions with the surroundings of this flip, summed over all windows that contain its site,
weigh at most `L` times as much as the flip. -/
structure FewFlips (ht : Ω → V → ℤ) (W : ι → Finset V) (ν : Ω → ℝ≥0∞) (M L : ℕ) : Prop where
  count : ∀ x h, winSum ht (W x) h (fun _ ↦ 1) ≤ M
  classes : ∀ e : Flip ht,
    (∑ x, if e.site ∈ W x then ∑' h, (if AgreeOff ht (W x) h e.lo then ν h else 0) else 0) ≤
      L * ν e.lo

/-- The clock `i` changes nothing in `B` or next to `B`. -/
def Outer (adj : V → V → Prop) (supp : I → Finset V) (B : Finset V) (i : I) : Prop :=
  ∀ y ∈ supp i, y ∉ B ∧ ∀ x ∈ B, ¬ adj x y

open Classical in
/-- For the blocks with the property `adm`: the measure is uniform on the block up to a factor,
where `N n` stands for the number of ways to fill a block of `n` sites; and the moves outside the
block let the density grow at most at the rate `C`. -/
structure BlockMeasure (adj : V → V → Prop) (ht : Ω → V → ℤ) (R : Rings Ω I) (supp : I → Finset V)
    (adm : Finset V → Prop) (ν : Ω → ℝ≥0∞) (N : ℕ → ℝ≥0∞) (C : ℝ) : Prop where
  uniform : ∀ B, adm B → ∀ φ : Ω → ℝ≥0∞,
    ∑' h, ν h * ∑' g, (if AgreeOff ht B h g then φ g else 0) ≤ N B.card * ∑' g, ν g * φ g
  growth : ∀ B, adm B → ∀ φ : Ω → ℝ≥0∞,
    ∑' h, ν h * ∑ i,
        (if Outer adj supp B i then ENNReal.ofReal (R.rate i) * φ (R.move i h) else 0) ≤
      ENNReal.ofReal ((∑ i, if Outer adj supp B i then R.rate i else 0) + C) * ∑' h, ν h * φ h

open Classical in
/-- Long blocks and blocks with many rings are rare: the bound that comes from the tails of the
number of touched sites and from the Poisson law of the number of rings. -/
def SmallTail (adj : V → V → Prop) (R : Rings Ω I) (supp : I → Finset V) (adm : Finset V → Prop)
    (W : ι → Finset V) (δ : ℝ) (N : ℕ → ℝ≥0∞) (K : ℕ) (η : ℝ≥0∞) : Prop :=
  ∀ y : V, ∑ x, mean R δ (fun l ↦
    if (adm (block adj supp (W x) l) ∧ ¬ Good adj supp K (W x) l) ∧ y ∈ block adj supp (W x) l then
      (block adj supp (W x) l).card * N (block adj supp (W x) l).card else 0) ≤ η

/-- An increasing function with values in `[0, 1]`. -/
structure UnitMono (ht : Ω → V → ℤ) (G : Ω → ℝ) : Prop where
  mono : ∀ h g, ht h ≤ ht g → G h ≤ G g
  nonneg : ∀ h, 0 ≤ G h
  le_one : ∀ h, G h ≤ 1

/-! ### The statements -/

/-- **The good part.**  Two flips in the window with the same surroundings are comparable after the
time `δ`, up to the remainder of the second one. -/
def GoodPart (adj : V → V → Prop) (ht : Ω → V → ℤ) (R : Rings Ω I) (supp : I → Finset V) : Prop :=
  ∀ (δ q : ℝ) (n₁ K : ℕ) (W : Finset V), 0 ≤ δ → 0 < q → q ≤ 1 →
    Connects ht R supp δ q n₁ W → ∀ G, UnitMono ht G → ∀ e e' : Flip ht,
      e.site ∈ W → e'.site ∈ W → AgreeOff ht W e.lo e'.lo →
      e'.jump (R.semi δ G) ≤ ENNReal.ofReal (((K + n₁ : ℕ) / q) ^ n₁) * e.jump (R.semi δ G) +
        rest adj supp R δ K (fun _ ↦ True) W G e'

/-- **The rest.**  Summed over all windows, the squares of the remainders that belong to admissible
blocks are at most a small multiple of the energy of `G`.  All admissible blocks lie in `S`. -/
def RestBound (adj : V → V → Prop) (ht : Ω → V → ℤ) (R : Rings Ω I) (supp : I → Finset V)
    (adm : Finset V → Prop) (W : ι → Finset V) (S : Finset V) (ν : Ω → ℝ≥0∞) : Prop :=
  ∀ (δ C : ℝ) (K M L : ℕ) (N : ℕ → ℝ≥0∞) (η : ℝ≥0∞), 0 ≤ δ → 0 ≤ C → (∀ B, adm B → B ⊆ S) →
    FewFlips ht W ν M L → BlockMeasure adj ht R supp adm ν N C →
    SmallTail adj R supp adm W δ N K η → ∀ G, UnitMono ht G →
      ∑ x, ∑' h, ν h * winSum ht (W x) h (fun e ↦ rest adj supp R δ K adm (W x) G e ^ 2) ≤
        M * ENNReal.ofReal (Real.exp (δ * C)) * η * energy ht ν S G G

/-- **One time.**  The product of the sums of the increments of `F` and of `e^(δ R) G` over the
flips in a window bounds the covariance of the two functions in the window.  Summed over the windows
it is at most a constant times the energy between the two, up to a small multiple of the energies of
`F` and of `G`, and up to `M * ε`, where `ε` bounds the part that belongs to blocks that are not
admissible. -/
def OneTime (adj : V → V → Prop) (ht : Ω → V → ℤ) (R : Rings Ω I) (supp : I → Finset V)
    (adm : Finset V → Prop) (W : ι → Finset V) (S : Finset V) (ν : Ω → ℝ≥0∞) : Prop :=
  ∀ (δ q C τ : ℝ) (n₁ K M L : ℕ) (N : ℕ → ℝ≥0∞) (ε : ℝ≥0∞),
    0 ≤ δ → 0 < q → q ≤ 1 → 0 ≤ C → 0 < τ → (∀ x, W x ⊆ S) → (∀ B, adm B → B ⊆ S) →
    (∀ x, Connects ht R supp δ q n₁ (W x)) → FewFlips ht W ν M L →
    BlockMeasure adj ht R supp adm ν N C →
    SmallTail adj R supp adm W δ N K (ENNReal.ofReal (τ ^ 2)) →
    ∀ F G, UnitMono ht F → UnitMono ht G →
      (∑ x, ∑' h, ν h * winSum ht (W x) h
        (fun e ↦ rest adj supp R δ K (fun B ↦ ¬ adm B) (W x) G e) ≤ ε) →
      ∑ x, ∑' h, ν h * (winSum ht (W x) h (fun e ↦ e.jump F) *
          winSum ht (W x) h (fun e ↦ e.jump (R.semi δ G))) ≤
        M * L * ENNReal.ofReal (((K + n₁ : ℕ) / q) ^ n₁) * energy ht ν S F (R.semi δ G) +
          ENNReal.ofReal τ * M * (L * energy ht ν S F F +
            M * ENNReal.ofReal (Real.exp (δ * C)) * energy ht ν S G G) + M * ε

end FiniteRangeExclusion.Growth.Compare
