/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subsemigroup.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.NAry

/-!
# Kourovka Notebook, Problem 10.12

E. I. Khukhro and V. D. Mazurov (eds.), *Unsolved Problems in Group Theory. The Kourovka
Notebook*, arXiv:1401.0300v52 (14 December 2026), Problem 10.12, posed by R. I. Grigorchuk:

> Does there exist a finitely generated semigroup `S` with cancellation having non-exponential
> growth and such that its group of left quotients `G = S⁻¹S` (which exists) is a group of
> exponential growth?

`AnswerYes` says that the answer is yes. This file only states it; it is not proved here.

## How the words of the question are read

* **Semigroup with cancellation**: a type `S` with an associative product that is cancellative on
  both sides (`IsCancelMul`). It is not required to have an identity.
* **Finitely generated**: a finite set `T ⊆ S` generates `S` as a semigroup.
* **Growth**: `growth T n` is the number of elements that are products of at least one and at most
  `n` elements of `T`. The set `ball T n` that is counted is a `Finset`, so it is finite by
  construction and its `card` is the true number of its elements.
* **Non-exponential growth**: `log (growth T n) / n → 0`, that is, for nonempty `T`, the `n`-th
  root of `growth T n` tends to `1`. (The theorem excludes the empty `T`, since `G` contains `1`.)
  The limit always exists, because `growth T n + 1` is submultiplicative in `n`, so this is exactly
  the negation of exponential growth as defined below.
* **Group of left quotients `G = S⁻¹S`**: a group `G` with an injective map `i : S → G` that
  respects products, such that every element of `G` is `(i s)⁻¹ * i t` with `s, t ∈ S`.
* **Group of exponential growth**: `log (growth U n) / n` is at least a constant `c > 0` for all
  large `n`, where `U` consists of the images of the elements of `T` and their inverses. The
  statement also says that the images of `T` generate `G` as a group.

## Remarks

* Both growth conditions are stated for one finite generating set, the same `T` for `S` and for
  `G`. Neither depends on this choice. For `S`: if `T` and `T'` are finite sets that generate `S`
  as a semigroup, then every element of `T'` is a product of at most `k` elements of `T` for some
  `k`, so `growth T' n ≤ growth T (k * n)`, and the same with `T` and `T'` exchanged. For `G` the
  same argument applies to finite generating sets together with their inverses, since such a set
  generates `G` as a semigroup.
* The empty product is not counted. In a group it is `x * x⁻¹`, so for `n ≥ 2` and nonempty `U`
  this changes nothing; in general it changes the number by at most one.
* The second sentence of Problem 10.12, about a problem in Wagon's book *The Banach-Tarski
  Paradox*, is not addressed.
-/

@[expose] public section

-- BEGIN SHARED BLOCK

set_option autoImplicit false

namespace Kourovka1012

open scoped Classical in
/-- The elements of the semigroup `S` that are products of at least one and at most `n` elements
of `T`: none for `n = 0`, and for `n + 1` the elements of `T` and all `x * t` with `x` in the set
for `n` and `t ∈ T`. -/
noncomputable def ball {S : Type} [Semigroup S] (T : Finset S) : ℕ → Finset S
  | 0 => ∅
  | n + 1 => T ∪ Finset.image₂ (fun x t => x * t) (ball T n) T

/-- The growth function: the number of elements that are products of at least one and at most `n`
elements of `T`. -/
noncomputable def growth {S : Type} [Semigroup S] (T : Finset S) (n : ℕ) : ℕ :=
  (ball T n).card

/-- The growth with respect to `T` is not exponential: `log (growth T n) / n` tends to `0`. -/
def HasSubexponentialGrowth {S : Type} [Semigroup S] (T : Finset S) : Prop :=
  Filter.Tendsto (fun n : ℕ => Real.log (growth T n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0)

/-- The growth with respect to `T` is exponential: `log (growth T n) / n` is at least a positive
constant for all large `n`. -/
def HasExponentialGrowth {S : Type} [Semigroup S] (T : Finset S) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → c ≤ Real.log (growth T n : ℝ) / (n : ℝ)

/-- `G` is the group of left quotients `S⁻¹S` of `S`, by the map `i`: the map `i` is injective and
respects products, and every element of `G` is `(i s)⁻¹ * i t` with `s, t ∈ S`. -/
def IsGroupOfLeftQuotients {S G : Type} [Semigroup S] [Group G] (i : S →ₙ* G) : Prop :=
  Function.Injective i ∧ ∀ g : G, ∃ s t : S, g = (i s)⁻¹ * i t

open scoped Classical in
/-- The images in `G` of the elements of `T`, and their inverses. -/
noncomputable def imagesAndInverses {S G : Type} [Semigroup S] [Group G] (i : S →ₙ* G)
    (T : Finset S) : Finset G :=
  T.image (fun t => i t) ∪ T.image (fun t => (i t)⁻¹)

-- END SHARED BLOCK

/-- The statement that the answer to Problem 10.12 is yes. There is a semigroup `S` with
cancellation, generated by a finite set `T` and of non-exponential growth, whose group of left
quotients `G = S⁻¹S` is a finitely generated group of exponential growth. -/
def AnswerYes : Prop :=
    ∃ (S : Type) (_ : Semigroup S) (_ : IsCancelMul S) (T : Finset S)
      (G : Type) (_ : Group G) (i : S →ₙ* G),
      Subsemigroup.closure (T : Set S) = ⊤ ∧
      HasSubexponentialGrowth T ∧
      IsGroupOfLeftQuotients i ∧
      Subgroup.closure (i '' (T : Set S)) = ⊤ ∧
      HasExponentialGrowth (imagesAndInverses i T)

end Kourovka1012
