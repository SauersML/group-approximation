/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Domination.NormalForm

/-!
# Two facts on reduced words in a free product

`RetractGroups.lean` needs them for the group `G ∗ ℤ`.

* `mem_factor_of_conj`: if `f` conjugates an element `≠ 1` of a factor into the same factor, then
  `f` lies in this factor.
* `exists_conj_not_commute`: if there are at least two factors and every factor has at least three
  elements, then two elements `≠ 1` of the free product have conjugates that do not commute.  So
  two normal subgroups that commute with each other are not both nontrivial.

Both are proved by comparing the first letters of two reduced words of the same element.
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination.MutualRetracts

open Monoid Monoid.CoprodI

universe u v

section Words

variable {ι : Type u} {M : ι → Type v} [∀ i, Group (M i)]

/-- Two reduced words of the same element begin in the same factor. -/
theorem first_eq {i j i' j' : ι} (w : NeWord M i j) (w' : NeWord M i' j')
    (h : w.prod = w'.prod) : i = i' := by
  classical
  have h1 : w.toWord = w'.toWord := Word.equiv.symm.injective h
  have h2 : w.toList.head? = w'.toList.head? := congrArg (fun a : Word M ↦ a.toList.head?) h1
  rw [NeWord.toList_head?, NeWord.toList_head?] at h2
  exact congrArg Sigma.fst (Option.some.inj h2)

/-- Every element `≠ 1` has a nonempty reduced word. -/
theorem exists_neWord {a : CoprodI M} (ha : a ≠ 1) :
    ∃ (i j : ι) (w : NeWord M i j), w.prod = a := by
  classical
  have hne : Word.equiv a ≠ Word.empty := by
    intro h
    apply ha
    calc a = Word.equiv.symm (Word.equiv a) := (Word.equiv.symm_apply_apply a).symm
      _ = Word.equiv.symm Word.empty := by rw [h]
      _ = 1 := Word.prod_empty
  obtain ⟨i, j, w, hw⟩ := NeWord.of_word (Word.equiv a) hne
  refine ⟨i, j, w, ?_⟩
  calc w.prod = Word.equiv.symm w.toWord := rfl
    _ = Word.equiv.symm (Word.equiv a) := by rw [hw]
    _ = a := Word.equiv.symm_apply_apply a

/-- Split off the last letter of a reduced word. -/
theorem exists_snoc {i j : ι} (w : NeWord M i j) :
    (∃ (_ : i = j) (x : M i), w.prod = of x) ∨
      ∃ (k : ι) (v : NeWord M i k) (x : M j), k ≠ j ∧ w.prod = v.prod * of x := by
  induction w with
  | singleton x hx => exact Or.inl ⟨rfl, x, NeWord.prod_singleton x hx⟩
  | append w₁ hne w₂ _ ih₂ =>
    right
    rcases ih₂ with ⟨rfl, x, hx⟩ | ⟨k, v, x, hk, hv⟩
    · exact ⟨_, w₁, x, hne, by rw [NeWord.append_prod, hx]⟩
    · exact ⟨k, .append w₁ hne v, x, hk, by
        rw [NeWord.append_prod, NeWord.append_prod, hv, mul_assoc]⟩

/-- Split off the first letter of a reduced word. -/
theorem exists_cons {i j : ι} (w : NeWord M i j) :
    (∃ (_ : i = j) (x : M i), w.prod = of x) ∨
      ∃ (k : ι) (x : M i) (v : NeWord M k j), i ≠ k ∧ w.prod = of x * v.prod := by
  induction w with
  | singleton x hx => exact Or.inl ⟨rfl, x, NeWord.prod_singleton x hx⟩
  | append w₁ hne w₂ ih₁ _ =>
    right
    rcases ih₁ with ⟨rfl, x, hx⟩ | ⟨k, x, v, hk, hv⟩
    · exact ⟨_, x, w₂, hne, by rw [NeWord.append_prod, hx]⟩
    · exact ⟨k, x, .append v hne w₂, hk, by
        rw [NeWord.append_prod, NeWord.append_prod, hv, mul_assoc]⟩

/-- Multiplication on the right by an element of another factor than the first one does not change
the first factor. -/
theorem exists_mul_of {i j k : ι} (w : NeWord M i j) (x : M k) (h : i ≠ k) :
    ∃ (l : ι) (v : NeWord M i l), v.prod = w.prod * of x := by
  by_cases hx : x = 1
  · exact ⟨j, w, by rw [hx, map_one, mul_one]⟩
  by_cases hjk : j = k
  · subst hjk
    rcases exists_snoc w with ⟨hij, _, _⟩ | ⟨l, v, y, hl, hv⟩
    · exact absurd hij h
    · by_cases hyx : y * x = 1
      · exact ⟨l, v, by rw [hv, mul_assoc, ← map_mul, hyx, map_one, mul_one]⟩
      · exact ⟨j, .append v hl (.singleton (y * x) hyx), by
          rw [NeWord.append_prod, NeWord.prod_singleton, map_mul, hv, mul_assoc]⟩
  · exact ⟨k, .append w hjk (.singleton x hx), by
      rw [NeWord.append_prod, NeWord.prod_singleton]⟩

/-- If `f` conjugates an element `≠ 1` of a factor into the same factor, then `f` lies in this
factor. -/
theorem mem_factor_of_conj {k : ι} (f : CoprodI M) (x y : M k) (hx : (of x : CoprodI M) ≠ 1)
    (h : f * of y = of x * f) : ∃ m : M k, f = of m := by
  have key : ∀ (i j : ι) (v : NeWord M i j) (m : M k), i ≠ k → f = of m * v.prod → False := by
    intro i j v m hik hf
    have hz : m⁻¹ * x * m ≠ 1 := by
      intro hz
      apply hx
      have hx1 : x = 1 := by
        calc x = m * (m⁻¹ * x * m) * m⁻¹ := by group
          _ = 1 := by rw [hz]; group
      rw [hx1, map_one]
    obtain ⟨l, u, hu⟩ := exists_mul_of v y hik
    have h1 : u.prod = (NeWord.append (.singleton (m⁻¹ * x * m) hz) hik.symm v).prod := by
      rw [hu, NeWord.append_prod, NeWord.prod_singleton, map_mul, map_mul, map_inv]
      rw [hf] at h
      calc v.prod * of y = (of m)⁻¹ * (of m * v.prod * of y) := by group
        _ = (of m)⁻¹ * (of x * (of m * v.prod)) := by rw [h]
        _ = (of m)⁻¹ * of x * of m * v.prod := by group
    exact hik (first_eq u _ h1)
  by_cases hf : f = 1
  · exact ⟨1, by rw [hf, map_one]⟩
  obtain ⟨i, j, w, hw⟩ := exists_neWord hf
  by_cases hik : i = k
  · subst hik
    rcases exists_cons w with ⟨_, m, hm⟩ | ⟨l, m, v, hl, hv⟩
    · exact ⟨m, by rw [← hw, hm]⟩
    · exact (key l j v m hl.symm (by rw [← hw, hv])).elim
  · exact (key i j w 1 hik (by rw [map_one, one_mul, hw])).elim

/-- If every factor has at least three elements, then every element `≠ 1` has, for every `k`, a
conjugate whose reduced word begins and ends in the factor `k`. -/
theorem exists_conj_word (hM : ∀ (i : ι) (a : M i), ∃ z : M i, z ≠ 1 ∧ z * a ≠ 1)
    {i j : ι} (w : NeWord M i j) (k : ι) :
    ∃ (c : CoprodI M) (v : NeWord M k k), v.prod = c * w.prod * c⁻¹ := by
  have step : ∃ (c : CoprodI M) (v : NeWord M i i), v.prod = c * w.prod * c⁻¹ := by
    by_cases hij : i = j
    · subst hij
      exact ⟨1, w, by rw [one_mul, inv_one, mul_one]⟩
    · obtain ⟨z, hz, hzw⟩ := hM i w.head
      refine ⟨of z, .append (w.mulHead z hzw) (Ne.symm hij)
        (.singleton z⁻¹ (inv_ne_one.mpr hz)), ?_⟩
      rw [NeWord.append_prod, NeWord.mulHead_prod, NeWord.prod_singleton, map_inv]
  obtain ⟨c, v, hv⟩ := step
  by_cases hik : i = k
  · subst hik
    exact ⟨c, v, hv⟩
  · obtain ⟨z, hz, _⟩ := hM k 1
    refine ⟨of z * c, .append (.append (.singleton z hz) (Ne.symm hik) v) hik
      (.singleton z⁻¹ (inv_ne_one.mpr hz)), ?_⟩
    rw [NeWord.append_prod, NeWord.append_prod, NeWord.prod_singleton, NeWord.prod_singleton, hv,
      map_inv]
    group

/-- If every factor has at least three elements and there are two factors, then two elements `≠ 1`
have conjugates that do not commute. -/
theorem exists_conj_not_commute (hM : ∀ (i : ι) (a : M i), ∃ z : M i, z ≠ 1 ∧ z * a ≠ 1)
    {k l : ι} (hkl : k ≠ l) {a b : CoprodI M} (ha : a ≠ 1) (hb : b ≠ 1) :
    ∃ c d : CoprodI M, (c * a * c⁻¹) * (d * b * d⁻¹) ≠ (d * b * d⁻¹) * (c * a * c⁻¹) := by
  obtain ⟨i, j, w, rfl⟩ := exists_neWord ha
  obtain ⟨i', j', w', rfl⟩ := exists_neWord hb
  obtain ⟨c, v, hv⟩ := exists_conj_word hM w k
  obtain ⟨d, v', hv'⟩ := exists_conj_word hM w' l
  refine ⟨c, d, fun h ↦ hkl (first_eq (.append v hkl v') (.append v' hkl.symm v) ?_)⟩
  rw [NeWord.append_prod, NeWord.append_prod, hv, hv']
  exact h

/-- Two different elements `≠ 1` are enough for the hypothesis on the factors. -/
theorem exists_ne_one_mul_ne_one {k : ι} (p q : M k) (hp : (of p : CoprodI M) ≠ 1)
    (hq : (of q : CoprodI M) ≠ 1) (hpq : (of p : CoprodI M) ≠ of q) (a : M k) :
    ∃ z : M k, z ≠ 1 ∧ z * a ≠ 1 := by
  by_cases h : p * a = 1
  · refine ⟨q, fun h' ↦ hq (by rw [h', map_one]), fun h' ↦ hpq ?_⟩
    rw [eq_inv_of_mul_eq_one_left h, eq_inv_of_mul_eq_one_left h']
  · exact ⟨p, fun h' ↦ hp (by rw [h', map_one]), h⟩

end Words

/-! ## The free product `G ∗ ℤ` -/

section Binary

open BinaryCoprodNormalForm

variable {G : Type u} [Group G]

theorem toIndexed_injective : Function.Injective (toIndexed G) :=
  (binaryEquivIndexed G).injective

theorem fromIndexed_toIndexed (f : Monoid.Coprod G (Multiplicative ℤ)) :
    fromIndexed G (toIndexed G f) = f :=
  DFunLike.congr_fun (fromIndexed_comp_toIndexed G) f

theorem toIndexed_fromIndexed (f : CoprodI (factor G)) :
    toIndexed G (fromIndexed G f) = f :=
  DFunLike.congr_fun (toIndexed_comp_fromIndexed G) f

theorem toIndexed_ne_one {f : Monoid.Coprod G (Multiplicative ℤ)} (hf : f ≠ 1) :
    toIndexed G f ≠ 1 := fun h ↦ hf (toIndexed_injective (h.trans (map_one (toIndexed G)).symm))

/-- If `f` conjugates an element `≠ 1` of `G` into `G`, then `f` lies in `G`. -/
theorem mem_inl_of_conj {f : Monoid.Coprod G (Multiplicative ℤ)} {x y : G} (hx : x ≠ 1)
    (h : f * Monoid.Coprod.inl y = Monoid.Coprod.inl x * f) :
    ∃ m : G, f = Monoid.Coprod.inl m := by
  have h' := congrArg (toIndexed G) h
  rw [map_mul, map_mul, toIndexed_inl, toIndexed_inl] at h'
  have hx' : toIndexed G (Monoid.Coprod.inl x) ≠ 1 :=
    toIndexed_ne_one fun h1 ↦ hx (Monoid.Coprod.inl_injective (h1.trans (map_one _).symm))
  rw [toIndexed_inl] at hx'
  obtain ⟨m, hm⟩ := mem_factor_of_conj _ _ _ hx' h'
  exact ⟨m, (fromIndexed_toIndexed f).symm.trans
    ((congrArg (fromIndexed G) hm).trans (fromIndexed_of_false G m))⟩

/-- If `f` conjugates an element `≠ 1` of `ℤ` into `ℤ`, then `f` lies in `ℤ`. -/
theorem mem_inr_of_conj {f : Monoid.Coprod G (Multiplicative ℤ)} {x y : Multiplicative ℤ}
    (hx : x ≠ 1) (h : f * Monoid.Coprod.inr y = Monoid.Coprod.inr x * f) :
    ∃ m : Multiplicative ℤ, f = Monoid.Coprod.inr m := by
  have h' := congrArg (toIndexed G) h
  rw [map_mul, map_mul, toIndexed_inr, toIndexed_inr] at h'
  have hx' : toIndexed G (Monoid.Coprod.inr x) ≠ 1 :=
    toIndexed_ne_one fun h1 ↦ hx (Monoid.Coprod.inr_injective (h1.trans (map_one _).symm))
  rw [toIndexed_inr] at hx'
  obtain ⟨m, hm⟩ := mem_factor_of_conj _ _ _ hx' h'
  exact ⟨_, (fromIndexed_toIndexed f).symm.trans
    ((congrArg (fromIndexed G) hm).trans (fromIndexed_of_true G m))⟩

/-- If `G` has at least three elements, then two elements `≠ 1` of `G ∗ ℤ` have conjugates that do
not commute. -/
theorem exists_conj_not_commute_coprod {x y : G} (hx : x ≠ 1) (hy : y ≠ 1) (hxy : x ≠ y)
    {a b : Monoid.Coprod G (Multiplicative ℤ)} (ha : a ≠ 1) (hb : b ≠ 1) :
    ∃ c d : Monoid.Coprod G (Multiplicative ℤ),
      (c * a * c⁻¹) * (d * b * d⁻¹) ≠ (d * b * d⁻¹) * (c * a * c⁻¹) := by
  have hG : ∀ {p q : G}, p ≠ q →
      toIndexed G (Monoid.Coprod.inl p) ≠ toIndexed G (Monoid.Coprod.inl q) :=
    fun hpq h ↦ hpq (Monoid.Coprod.inl_injective (toIndexed_injective h))
  have hZ : ∀ {p q : Multiplicative ℤ}, p ≠ q →
      toIndexed G (Monoid.Coprod.inr p) ≠ toIndexed G (Monoid.Coprod.inr q) :=
    fun hpq h ↦ hpq (Monoid.Coprod.inr_injective (toIndexed_injective h))
  have hM : ∀ (i : Bool) (e : factor G i), ∃ z : factor G i, z ≠ 1 ∧ z * e ≠ 1 := by
    intro i
    cases i with
    | false =>
      refine exists_ne_one_mul_ne_one (M := factor G) (k := false) x y ?_ ?_ ?_
      · have := hG hx
        rwa [map_one, map_one, toIndexed_inl] at this
      · have := hG hy
        rwa [map_one, map_one, toIndexed_inl] at this
      · have := hG hxy
        rwa [toIndexed_inl, toIndexed_inl] at this
    | true =>
      have h1 : (Multiplicative.ofAdd (1 : ℤ)) ≠ 1 := by decide
      have h2 : (Multiplicative.ofAdd (2 : ℤ)) ≠ 1 := by decide
      have h12 : Multiplicative.ofAdd (1 : ℤ) ≠ Multiplicative.ofAdd (2 : ℤ) := by decide
      have hinr : (Monoid.Coprod.inr (1 : Multiplicative ℤ) :
          Monoid.Coprod G (Multiplicative ℤ)) = 1 := map_one Monoid.Coprod.inr
      refine exists_ne_one_mul_ne_one (M := factor G) (k := true)
        (MulEquiv.ulift.symm (Multiplicative.ofAdd (1 : ℤ)))
        (MulEquiv.ulift.symm (Multiplicative.ofAdd (2 : ℤ))) ?_ ?_ ?_
      · have h := hZ h1
        rw [hinr, map_one (toIndexed G), toIndexed_inr] at h
        exact h
      · have h := hZ h2
        rw [hinr, map_one (toIndexed G), toIndexed_inr] at h
        exact h
      · have := hZ h12
        rwa [toIndexed_inr, toIndexed_inr] at this
  obtain ⟨c, d, hcd⟩ := exists_conj_not_commute hM (k := false) (l := true) (by decide)
    (toIndexed_ne_one ha) (toIndexed_ne_one hb)
  refine ⟨fromIndexed G c, fromIndexed G d, fun h ↦ hcd ?_⟩
  have h' := congrArg (toIndexed G) h
  simpa only [map_mul, map_inv, toIndexed_fromIndexed] using h'

end Binary

end BorsukMutualDomination.MutualRetracts
