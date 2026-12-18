/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.SemiSimplicial.Columns
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.LinearCombination

/-!
# The cup product on the nerve of a partially ordered set, in degree 3 + 3

Cochains modulo 2 on the strictly increasing chains of a partially ordered set. If two cocycles of
degree 3 are changed by coboundaries, then their cup product changes by a coboundary
(`Chains.exists_cup_eq`). This is the product rule for the formula of Alexander and Whitney, here
only in the degrees 2 + 3 and 3 + 2 that are needed, with all faces written out.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

namespace Chains

variable {P : Type*}

/-- The cup product of a cochain of degree 2 and a cochain of degree 3. -/
def cup23 (a : (Fin 3 → P) → ZMod 2) (y : (Fin 4 → P) → ZMod 2) (t : Fin 6 → P) : ZMod 2 :=
  a (t ∘ ![0, 1, 2]) * y (t ∘ ![2, 3, 4, 5])

/-- The cup product of a cochain of degree 3 and a cochain of degree 2. -/
def cup32 (x : (Fin 4 → P) → ZMod 2) (b : (Fin 3 → P) → ZMod 2) (t : Fin 6 → P) : ZMod 2 :=
  x (t ∘ ![0, 1, 2, 3]) * b (t ∘ ![3, 4, 5])

theorem comp_comp_eq {l m n : ℕ} (h : (Fin m → P) → ZMod 2) (t : Fin l → P) {f : Fin n → Fin l}
    {g : Fin m → Fin n} {e : Fin m → Fin l} (he : f ∘ g = e) : h ((t ∘ f) ∘ g) = h (t ∘ e) := by
  subst he
  rfl

theorem cup23_eq (a : (Fin 3 → P) → ZMod 2) (y : (Fin 4 → P) → ZMod 2) (t : Fin 7 → P)
    {f : Fin 6 → Fin 7} {e : Fin 3 → Fin 7} {e' : Fin 4 → Fin 7} (h : f ∘ ![0, 1, 2] = e)
    (h' : f ∘ ![2, 3, 4, 5] = e') : cup23 a y (t ∘ f) = a (t ∘ e) * y (t ∘ e') := by
  subst h h'
  rfl

theorem cup32_eq (x : (Fin 4 → P) → ZMod 2) (b : (Fin 3 → P) → ZMod 2) (t : Fin 7 → P)
    {f : Fin 6 → Fin 7} {e : Fin 4 → Fin 7} {e' : Fin 3 → Fin 7} (h : f ∘ ![0, 1, 2, 3] = e)
    (h' : f ∘ ![3, 4, 5] = e') : cup32 x b (t ∘ f) = x (t ∘ e) * b (t ∘ e') := by
  subst h h'
  rfl

/-- The product rule in degree 2 + 3, if the second factor is a cocycle. -/
theorem sum_cup23 (a : (Fin 3 → P) → ZMod 2) (y : (Fin 4 → P) → ZMod 2) (t : Fin 7 → P)
    (hy : ∑ i : Fin 5, y ((t ∘ ![2, 3, 4, 5, 6]) ∘ i.succAbove) = 0) :
    ∑ i : Fin 7, cup23 a y (t ∘ i.succAbove) =
      (∑ i : Fin 4, a ((t ∘ ![0, 1, 2, 3]) ∘ i.succAbove)) * y (t ∘ ![3, 4, 5, 6]) := by
  have c₀ : cup23 a y (t ∘ (0 : Fin 7).succAbove) = a (t ∘ ![1, 2, 3]) * y (t ∘ ![3, 4, 5, 6]) :=
    cup23_eq a y t (by decide) (by decide)
  have c₁ : cup23 a y (t ∘ (1 : Fin 7).succAbove) = a (t ∘ ![0, 2, 3]) * y (t ∘ ![3, 4, 5, 6]) :=
    cup23_eq a y t (by decide) (by decide)
  have c₂ : cup23 a y (t ∘ (2 : Fin 7).succAbove) = a (t ∘ ![0, 1, 3]) * y (t ∘ ![3, 4, 5, 6]) :=
    cup23_eq a y t (by decide) (by decide)
  have c₃ : cup23 a y (t ∘ (3 : Fin 7).succAbove) = a (t ∘ ![0, 1, 2]) * y (t ∘ ![2, 4, 5, 6]) :=
    cup23_eq a y t (by decide) (by decide)
  have c₄ : cup23 a y (t ∘ (4 : Fin 7).succAbove) = a (t ∘ ![0, 1, 2]) * y (t ∘ ![2, 3, 5, 6]) :=
    cup23_eq a y t (by decide) (by decide)
  have c₅ : cup23 a y (t ∘ (5 : Fin 7).succAbove) = a (t ∘ ![0, 1, 2]) * y (t ∘ ![2, 3, 4, 6]) :=
    cup23_eq a y t (by decide) (by decide)
  have c₆ : cup23 a y (t ∘ (6 : Fin 7).succAbove) = a (t ∘ ![0, 1, 2]) * y (t ∘ ![2, 3, 4, 5]) :=
    cup23_eq a y t (by decide) (by decide)
  have a₀ : a ((t ∘ ![0, 1, 2, 3]) ∘ (0 : Fin 4).succAbove) = a (t ∘ ![1, 2, 3]) :=
    comp_comp_eq a t (by decide)
  have a₁ : a ((t ∘ ![0, 1, 2, 3]) ∘ (1 : Fin 4).succAbove) = a (t ∘ ![0, 2, 3]) :=
    comp_comp_eq a t (by decide)
  have a₂ : a ((t ∘ ![0, 1, 2, 3]) ∘ (2 : Fin 4).succAbove) = a (t ∘ ![0, 1, 3]) :=
    comp_comp_eq a t (by decide)
  have a₃ : a ((t ∘ ![0, 1, 2, 3]) ∘ (3 : Fin 4).succAbove) = a (t ∘ ![0, 1, 2]) :=
    comp_comp_eq a t (by decide)
  have y₀ : y ((t ∘ ![2, 3, 4, 5, 6]) ∘ (0 : Fin 5).succAbove) = y (t ∘ ![3, 4, 5, 6]) :=
    comp_comp_eq y t (by decide)
  have y₁ : y ((t ∘ ![2, 3, 4, 5, 6]) ∘ (1 : Fin 5).succAbove) = y (t ∘ ![2, 4, 5, 6]) :=
    comp_comp_eq y t (by decide)
  have y₂ : y ((t ∘ ![2, 3, 4, 5, 6]) ∘ (2 : Fin 5).succAbove) = y (t ∘ ![2, 3, 5, 6]) :=
    comp_comp_eq y t (by decide)
  have y₃ : y ((t ∘ ![2, 3, 4, 5, 6]) ∘ (3 : Fin 5).succAbove) = y (t ∘ ![2, 3, 4, 6]) :=
    comp_comp_eq y t (by decide)
  have y₄ : y ((t ∘ ![2, 3, 4, 5, 6]) ∘ (4 : Fin 5).succAbove) = y (t ∘ ![2, 3, 4, 5]) :=
    comp_comp_eq y t (by decide)
  have two : (2 : ZMod 2) = 0 := CharTwo.two_eq_zero
  rw [Fin.sum_univ_five, y₀, y₁, y₂, y₃, y₄] at hy
  rw [Fin.sum_univ_seven, Fin.sum_univ_four, c₀, c₁, c₂, c₃, c₄, c₅, c₆, a₀, a₁, a₂, a₃]
  linear_combination a (t ∘ ![0, 1, 2]) * hy -
    a (t ∘ ![0, 1, 2]) * y (t ∘ ![3, 4, 5, 6]) * two

/-- The product rule in degree 3 + 2, if the first factor is a cocycle. -/
theorem sum_cup32 (x : (Fin 4 → P) → ZMod 2) (b : (Fin 3 → P) → ZMod 2) (t : Fin 7 → P)
    (hx : ∑ i : Fin 5, x ((t ∘ ![0, 1, 2, 3, 4]) ∘ i.succAbove) = 0) :
    ∑ i : Fin 7, cup32 x b (t ∘ i.succAbove) =
      x (t ∘ ![0, 1, 2, 3]) * ∑ i : Fin 4, b ((t ∘ ![3, 4, 5, 6]) ∘ i.succAbove) := by
  have c₀ : cup32 x b (t ∘ (0 : Fin 7).succAbove) = x (t ∘ ![1, 2, 3, 4]) * b (t ∘ ![4, 5, 6]) :=
    cup32_eq x b t (by decide) (by decide)
  have c₁ : cup32 x b (t ∘ (1 : Fin 7).succAbove) = x (t ∘ ![0, 2, 3, 4]) * b (t ∘ ![4, 5, 6]) :=
    cup32_eq x b t (by decide) (by decide)
  have c₂ : cup32 x b (t ∘ (2 : Fin 7).succAbove) = x (t ∘ ![0, 1, 3, 4]) * b (t ∘ ![4, 5, 6]) :=
    cup32_eq x b t (by decide) (by decide)
  have c₃ : cup32 x b (t ∘ (3 : Fin 7).succAbove) = x (t ∘ ![0, 1, 2, 4]) * b (t ∘ ![4, 5, 6]) :=
    cup32_eq x b t (by decide) (by decide)
  have c₄ : cup32 x b (t ∘ (4 : Fin 7).succAbove) = x (t ∘ ![0, 1, 2, 3]) * b (t ∘ ![3, 5, 6]) :=
    cup32_eq x b t (by decide) (by decide)
  have c₅ : cup32 x b (t ∘ (5 : Fin 7).succAbove) = x (t ∘ ![0, 1, 2, 3]) * b (t ∘ ![3, 4, 6]) :=
    cup32_eq x b t (by decide) (by decide)
  have c₆ : cup32 x b (t ∘ (6 : Fin 7).succAbove) = x (t ∘ ![0, 1, 2, 3]) * b (t ∘ ![3, 4, 5]) :=
    cup32_eq x b t (by decide) (by decide)
  have b₀ : b ((t ∘ ![3, 4, 5, 6]) ∘ (0 : Fin 4).succAbove) = b (t ∘ ![4, 5, 6]) :=
    comp_comp_eq b t (by decide)
  have b₁ : b ((t ∘ ![3, 4, 5, 6]) ∘ (1 : Fin 4).succAbove) = b (t ∘ ![3, 5, 6]) :=
    comp_comp_eq b t (by decide)
  have b₂ : b ((t ∘ ![3, 4, 5, 6]) ∘ (2 : Fin 4).succAbove) = b (t ∘ ![3, 4, 6]) :=
    comp_comp_eq b t (by decide)
  have b₃ : b ((t ∘ ![3, 4, 5, 6]) ∘ (3 : Fin 4).succAbove) = b (t ∘ ![3, 4, 5]) :=
    comp_comp_eq b t (by decide)
  have x₀ : x ((t ∘ ![0, 1, 2, 3, 4]) ∘ (0 : Fin 5).succAbove) = x (t ∘ ![1, 2, 3, 4]) :=
    comp_comp_eq x t (by decide)
  have x₁ : x ((t ∘ ![0, 1, 2, 3, 4]) ∘ (1 : Fin 5).succAbove) = x (t ∘ ![0, 2, 3, 4]) :=
    comp_comp_eq x t (by decide)
  have x₂ : x ((t ∘ ![0, 1, 2, 3, 4]) ∘ (2 : Fin 5).succAbove) = x (t ∘ ![0, 1, 3, 4]) :=
    comp_comp_eq x t (by decide)
  have x₃ : x ((t ∘ ![0, 1, 2, 3, 4]) ∘ (3 : Fin 5).succAbove) = x (t ∘ ![0, 1, 2, 4]) :=
    comp_comp_eq x t (by decide)
  have x₄ : x ((t ∘ ![0, 1, 2, 3, 4]) ∘ (4 : Fin 5).succAbove) = x (t ∘ ![0, 1, 2, 3]) :=
    comp_comp_eq x t (by decide)
  have two : (2 : ZMod 2) = 0 := CharTwo.two_eq_zero
  rw [Fin.sum_univ_five, x₀, x₁, x₂, x₃, x₄] at hx
  rw [Fin.sum_univ_seven, Fin.sum_univ_four, c₀, c₁, c₂, c₃, c₄, c₅, c₆, b₀, b₁, b₂, b₃]
  linear_combination b (t ∘ ![4, 5, 6]) * hx -
    x (t ∘ ![0, 1, 2, 3]) * b (t ∘ ![4, 5, 6]) * two

/-! ## Changing both factors -/

theorem strictMono_front : StrictMono (![0, 1, 2, 3] : Fin 4 → Fin 7) := fun i j h =>
  (by decide : ∀ i j : Fin 4, i < j →
    (![0, 1, 2, 3] : Fin 4 → Fin 7) i < (![0, 1, 2, 3] : Fin 4 → Fin 7) j) i j h

theorem strictMono_back : StrictMono (![3, 4, 5, 6] : Fin 4 → Fin 7) := fun i j h =>
  (by decide : ∀ i j : Fin 4, i < j →
    (![3, 4, 5, 6] : Fin 4 → Fin 7) i < (![3, 4, 5, 6] : Fin 4 → Fin 7) j) i j h

theorem strictMono_front' : StrictMono (![0, 1, 2, 3, 4] : Fin 5 → Fin 7) := fun i j h =>
  (by decide : ∀ i j : Fin 5, i < j →
    (![0, 1, 2, 3, 4] : Fin 5 → Fin 7) i < (![0, 1, 2, 3, 4] : Fin 5 → Fin 7) j) i j h

theorem strictMono_back' : StrictMono (![2, 3, 4, 5, 6] : Fin 5 → Fin 7) := fun i j h =>
  (by decide : ∀ i j : Fin 5, i < j →
    (![2, 3, 4, 5, 6] : Fin 5 → Fin 7) i < (![2, 3, 4, 5, 6] : Fin 5 → Fin 7) j) i j h

/-- **The cup product of two classes of degree 3 is well defined**, for cochains on the strictly
increasing chains: if `x`, `y` differ from the cocycles `X`, `Y` by coboundaries and the product of
`X` and `Y` is a coboundary, then so is the product of `x` and `y`. -/
theorem exists_cup_eq [PartialOrder P] {x X y Y : (Fin 4 → P) → ZMod 2}
    {a b : (Fin 3 → P) → ZMod 2} {W : (Fin 6 → P) → ZMod 2}
    (hX : ∀ t : Fin 5 → P, StrictMono t → ∑ i : Fin 5, X (t ∘ i.succAbove) = 0)
    (hY : ∀ t : Fin 5 → P, StrictMono t → ∑ i : Fin 5, Y (t ∘ i.succAbove) = 0)
    (ha : ∀ t : Fin 4 → P, StrictMono t → x t + X t = ∑ i : Fin 4, a (t ∘ i.succAbove))
    (hb : ∀ t : Fin 4 → P, StrictMono t → y t + Y t = ∑ i : Fin 4, b (t ∘ i.succAbove))
    (hW : ∀ t : Fin 7 → P, StrictMono t →
      X (t ∘ ![0, 1, 2, 3]) * Y (t ∘ ![3, 4, 5, 6]) = ∑ i : Fin 7, W (t ∘ i.succAbove)) :
    ∃ w : (Fin 6 → P) → ZMod 2, ∀ t : Fin 7 → P, StrictMono t →
      x (t ∘ ![0, 1, 2, 3]) * y (t ∘ ![3, 4, 5, 6]) = ∑ i : Fin 7, w (t ∘ i.succAbove) := by
  have hx : ∀ t : Fin 5 → P, StrictMono t → ∑ i : Fin 5, x (t ∘ i.succAbove) = 0 := by
    intro t ht
    have e : ∑ i : Fin 5, (x (t ∘ i.succAbove) + X (t ∘ i.succAbove)) = 0 :=
      (Finset.sum_congr rfl fun i _ => ha _ (ht.comp (Fin.strictMono_succAbove i))).trans
        (Columns.sum_sum_succAbove (k := 2) a t)
    rw [Finset.sum_add_distrib, hX t ht, add_zero] at e
    exact e
  refine ⟨fun t => W t + cup23 a Y t + cup32 x b t, fun t ht => ?_⟩
  have two : (2 : ZMod 2) = 0 := CharTwo.two_eq_zero
  simp only [Finset.sum_add_distrib]
  rw [← hW t ht, sum_cup23 a Y t (hY _ (ht.comp strictMono_back')),
    sum_cup32 x b t (hx _ (ht.comp strictMono_front')), ← ha _ (ht.comp strictMono_front),
    ← hb _ (ht.comp strictMono_back)]
  linear_combination -(X (t ∘ ![0, 1, 2, 3]) * Y (t ∘ ![3, 4, 5, 6]) +
    x (t ∘ ![0, 1, 2, 3]) * Y (t ∘ ![3, 4, 5, 6])) * two

end Chains

end HenryConjecture641.Lib
