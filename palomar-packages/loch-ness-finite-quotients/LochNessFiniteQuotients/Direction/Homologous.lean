/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.SurfaceGroup.InnerGroup

/-!
# The circle and the loop have the same image in every commutative group

The `n`-th circle bounds, together with the small loop around the point `p`, a compact piece of the
surface. So `circleGen n` and `loop` have the same image under every homomorphism to a commutative
group (`map_circleGen`). The proof below does not use the surface: it counts letters.

An element of `surfaceGroup` is a product of an even number of letters. Under a homomorphism `η` to
a commutative group its value is a product `f i₁ * g i₂ * f i₃ * g i₄ * ⋯` over its letters
(`exists_alternating`). The word of `circleGen n` is a list of `2 n + 1` letters, twice. The length
is odd, and so every letter `i` of the list gives `f i * g i`. This is `1` for the half turns, and
`η loop` for the parabolic letter, which occurs once.
-/

@[expose] public section

set_option autoImplicit false

namespace LochNessFiniteQuotients.PingPong

/-! ### Alternating products -/

section Alternating

variable {ι A : Type*} [CommGroup A]

/-- The product `f i₁ * g i₂ * f i₃ * g i₄ * ⋯` over a list. -/
def altProd : (ι → A) → (ι → A) → List ι → A
  | _, _, [] => 1
  | f, g, i :: l => f i * altProd g f l

theorem altProd_cons (f g : ι → A) (i : ι) (l : List ι) :
    altProd f g (i :: l) = f i * altProd g f l := rfl

theorem altProd_mul (f g : ι → A) (l : List ι) :
    altProd f g l * altProd g f l = (l.map fun i => f i * g i).prod := by
  induction l with
  | nil => exact one_mul 1
  | cons i l ih =>
    have h : ((i :: l).map fun i => f i * g i).prod =
        f i * g i * (l.map fun i => f i * g i).prod := by
      rw [List.map_cons, List.prod_cons]
    rw [h, ← ih, altProd_cons, altProd_cons, mul_mul_mul_comm, mul_comm (altProd g f l)]

theorem altProd_append (f g : ι → A) (l l' : List ι) :
    (Even l.length → altProd f g (l ++ l') = altProd f g l * altProd f g l') ∧
      (¬ Even l.length → altProd f g (l ++ l') = altProd f g l * altProd g f l') := by
  induction l generalizing f g with
  | nil => exact ⟨fun _ => (one_mul _).symm, fun h => (h ⟨0, rfl⟩).elim⟩
  | cons i l ih =>
    have h1 : altProd f g (i :: l ++ l') = f i * altProd g f (l ++ l') := rfl
    have h2 : Even (i :: l).length ↔ ¬ Even l.length := by
      rw [List.length_cons, Nat.even_add_one]
    rw [h1, h2, not_not, altProd_cons]
    exact ⟨fun h => by rw [(ih g f).2 h, mul_assoc], fun h => by rw [(ih g f).1 h, mul_assoc]⟩

end Alternating

/-! ### The value of a homomorphism -/

variable {A : Type*} [CommGroup A]

/-- A homomorphism to a commutative group is an alternating product over the letters. -/
theorem exists_alternating (η : surfaceGroup →* A) : ∃ f g : Letter → A,
    (∀ l h, η (evenElt l h) = altProd f g l) ∧
      (∀ j h, f (.turn j h) * g (.turn j h) = 1) ∧ f .par * g .par = η loop := by
  have two : ∀ i j : Letter, Even [i, j].length := fun _ _ => ⟨1, rfl⟩
  have h0 : (1 : ℤ) ≠ 0 := one_ne_zero
  -- `y` is a letter with square `1`
  obtain ⟨y, hy⟩ : ∃ y : Letter, letterMap y * letterMap y = 1 :=
    ⟨.turn 1 h0, halfTurn_mul_self _⟩
  have pair : ∀ i j : Letter, evenElt [i, j] (two i j) =
      evenElt [i, y] (two i y) * evenElt [y, j] (two y j) := by
    intro i j
    apply Subtype.ext
    change letterMap i * (letterMap j * 1) =
      letterMap i * (letterMap y * 1) * (letterMap y * (letterMap j * 1))
    rw [mul_one (letterMap j), mul_one (letterMap y), mul_assoc (letterMap i),
      ← mul_assoc (letterMap y), hy, one_mul]
  obtain ⟨f, hf⟩ : ∃ f : Letter → A, ∀ i, f i = η (evenElt [i, y] (two i y)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Letter → A, ∀ i, g i = η (evenElt [y, i] (two y i)) :=
    ⟨_, fun _ => rfl⟩
  have hfg : ∀ i j, f i * g j = η (evenElt [i, j] (two i j)) := fun i j => by
    rw [hf, hg, ← map_mul, ← pair]
  refine ⟨f, g, ?_, fun j h => ?_, (hfg _ _).trans rfl⟩
  · intro l h
    refine even_list_induction (p := fun l => ∀ h : Even l.length,
      η (evenElt l h) = altProd f g l) ?_ ?_ l h h
    · intro h
      have e : evenElt [] h = 1 := Subtype.ext rfl
      rw [e, map_one]
      rfl
    · intro i j l hl ih h
      have h1 : evenElt (i :: j :: l) h = evenElt [i, j] (two i j) * evenElt l hl :=
        Subtype.ext (wordProd_append letters [i, j] l)
      rw [h1, map_mul, ih hl, ← hfg, altProd_cons, altProd_cons, mul_assoc]
  · have e : evenElt [.turn j h, .turn j h] (two _ _) = 1 := by
      apply Subtype.ext
      change letterMap (.turn j h) * (letterMap (.turn j h) * 1) = 1
      rw [mul_one]
      exact halfTurn_mul_self _
    rw [hfg, e, map_one]

/-- **The circle and the loop have the same image in every commutative group.** -/
theorem map_circleGen (η : surfaceGroup →* A) (n : ℕ) : η (circleGen n) = η loop := by
  obtain ⟨f, g, h1, h2, h3⟩ := exists_alternating η
  have key : ∀ k : ℕ, (k : ℤ) ≤ 2 * n + 1 → ∃ l : List Letter, l.length = k ∧
      wordProd letters l = prods n k ∧
        (l.map fun i => f i * g i).prod = if (k : ℤ) ≤ n then 1 else η loop := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], rfl, ?_, ?_⟩
      · rw [Nat.cast_zero]
        exact (intProd_zero _).symm
      · rw [ite_eq_left (by omega)]
        rfl
    | succ k ih =>
      intro hk
      obtain ⟨l, l1, l2, l3⟩ := ih (by omega)
      have h : prods n ((k : ℤ) + 1) = prods n k * letterMap (along n k) := intProd_succ _ _
      have e : (k : ℤ) % (2 * n + 1) = k := Int.emod_eq_of_lt (by omega) (by omega)
      have e1 : along n k = lett (k - n) := by
        unfold along
        rw [e]
      have e2 : ((l ++ [along n k]).map fun i => f i * g i).prod =
          (if (k : ℤ) ≤ n then 1 else η loop) * (f (lett (k - n)) * g (lett (k - n))) := by
        rw [List.map_append, List.prod_append, l3, List.map_singleton, List.prod_singleton, e1]
      refine ⟨l ++ [along n k], ?_, ?_, e2.trans ?_⟩
      · rw [List.length_append, l1, List.length_singleton]
      · rw [wordProd_append, l2, wordProd_cons, wordProd_nil, mul_one, Nat.cast_succ, h]
        rfl
      · by_cases h0 : (k : ℤ) - n = 0
        · have i1 : (k : ℤ) ≤ n := by omega
          have i2 : ¬ ((k + 1 : ℕ) : ℤ) ≤ n := by omega
          rw [lett_of_eq h0, ite_eq_left i1, ite_eq_right i2, one_mul]
          exact h3
        · rw [lett_of_ne h0, h2, mul_one]
          by_cases h5 : (k : ℤ) ≤ n
          · have i2 : ((k + 1 : ℕ) : ℤ) ≤ n := by omega
            rw [ite_eq_left h5, ite_eq_left i2]
          · have i2 : ¬ ((k + 1 : ℕ) : ℤ) ≤ n := by omega
            rw [ite_eq_right h5, ite_eq_right i2]
  obtain ⟨l, l1, l2, l3⟩ := key (2 * n + 1) (by omega)
  have i1 : ¬ ((2 * n + 1 : ℕ) : ℤ) ≤ n := by omega
  rw [ite_eq_right i1] at l3
  have e : ((2 * n + 1 : ℕ) : ℤ) = 2 * n + 1 := by omega
  have he : Even (l ++ l).length := ⟨l.length, by rw [List.length_append]⟩
  have ho : ¬ Even l.length := by
    rw [l1]
    rintro ⟨r, hr⟩
    omega
  have h4 : circleGen n = evenElt (l ++ l) he := by
    apply Subtype.ext
    change axisElt n * axisElt n = wordProd letters (l ++ l)
    rw [wordProd_append, l2, e]
    rfl
  rw [h4, h1, (altProd_append f g l l).2 ho, altProd_mul, l3]

end LochNessFiniteQuotients.PingPong
