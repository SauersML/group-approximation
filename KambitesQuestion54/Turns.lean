/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KambitesQuestion54.Mostly
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# No height function grows along both shears

Let `s`, `r` be two elements of a group such that `z = s²` commutes with `r`, `z² = 1` and `r³ = 1`. Put `u = s r` and
`l = z s r²`. In `SL₂(ℤ)` such elements are `s = (0 -1; 1 0)`, `r = (0 1; -1 -1)`, `z = -1`, and then
`u = (1 1; 0 1)`, `l = (1 0; 1 1)` are the two elementary shears.

Suppose that the group almost acts on a finite set by permutations `σ g`, and that `h` is a function with natural
values such that `h v < h (σ u v)` and `h v < h (σ l v)` at all but a small proportion of the points. This is
impossible (`one_le_of_growth`): the proportion is not small.

*Proof.* For a good point `v` let `H g` be the larger one of the values of `h` at `σ g v` and at `σ (z g) v`.
The growth along `u` and `l` says that `H (s r^(j+1))` and `H (s r^(j-1))` are larger than `H (r^j)`, with `j` modulo 3.
Let `t g` be the sign of `H (s g) - H g`.

* `t 1 + t r + t r² ≥ 1`: if `t (r^j)` is not `1`, then `H (r^j)` is larger than the other two values
  `H (r^(j-1))` and `H (r^(j+1))`, and this happens for at most one `j`.
* `t 1 + t s = 0`, because `s² = z` and `H (z g) = H g`.

The sum over all points `v` is the same for `t 1`, `t r`, `t r²` and `t s`, since the `σ g` are permutations. By the
second statement it is about `0`, by the first one it is at least about a third of the number of points.
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace KambitesQuestion54

/-- The sign of `b - a`. -/
def sgn (a b : ℕ) : ℤ :=
  if a < b then 1 else if b < a then -1 else 0

theorem sgn_add_sgn (a b : ℕ) : sgn a b + sgn b a = 0 := by
  unfold sgn
  split_ifs <;> omega

theorem neg_one_le_sgn (a b : ℕ) : -1 ≤ sgn a b := by
  unfold sgn
  split_ifs <;> omega

theorem sgn_le_one (a b : ℕ) : sgn a b ≤ 1 := by
  unfold sgn
  split_ifs <;> omega

/-- If each of three numbers `n i` is larger than the numbers `m j` with `j ≠ i`, then the signs of `n i - m i`
have a positive sum. -/
theorem one_le_sum_sgn {m₀ m₁ m₂ n₀ n₁ n₂ : ℕ} (h01 : m₀ < n₁) (h02 : m₀ < n₂) (h10 : m₁ < n₀)
    (h12 : m₁ < n₂) (h20 : m₂ < n₀) (h21 : m₂ < n₁) :
    1 ≤ sgn m₀ n₀ + sgn m₁ n₁ + sgn m₂ n₂ := by
  unfold sgn
  split_ifs <;> omega

theorem max_lt_of {a b c : ℕ} (h : a < c) (h' : b < c) : max a b < c := by
  rcases le_total a b with h1 | h1
  · rw [max_eq_right h1]
    exact h'
  · rw [max_eq_left h1]
    exact h

section Words

variable {G : Type*} [Group G] {s r z u l : G}

/-- The products of the two shears with the six elements `r^j` and `z r^j`. -/
theorem shear_words (hz : s * s = z) (hzz : z * z = 1) (hr : r * (r * r) = 1) (hrz : r * z = z * r)
    (hu : u = s * r) (hl : l = z * (s * (r * r))) :
    (u * 1 = s * r ∧ u * z = z * (s * r) ∧ u * r = s * (r * r) ∧ u * (z * r) = z * (s * (r * r)) ∧
      u * (r * r) = s ∧ u * (z * (r * r)) = z * s) ∧
    (l * 1 = z * (s * (r * r)) ∧ l * z = s * (r * r) ∧ l * r = z * s ∧ l * (z * r) = s ∧
      l * (r * r) = z * (s * r) ∧ l * (z * (r * r)) = s * r) := by
  have hsz : s * z = z * s := by rw [← hz, mul_assoc]
  have hsz' : ∀ x, s * (z * x) = z * (s * x) := fun x => by rw [← mul_assoc, hsz, mul_assoc]
  have hrz' : ∀ x, r * (z * x) = z * (r * x) := fun x => by rw [← mul_assoc, hrz, mul_assoc]
  have hzz' : ∀ x, z * (z * x) = x := fun x => by rw [← mul_assoc, hzz, one_mul]
  have hr' : ∀ x, r * (r * (r * x)) = x := fun x => by
    rw [← mul_assoc r r x, ← mul_assoc r (r * r) x, hr, one_mul]
  rw [hu, hl]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp only [mul_assoc, mul_one, hrz, hrz', hsz, hsz', hzz, hzz', hr, hr']

end Words

variable {V : Type*} [Fintype V]

/-- **No height function grows along both shears.** See the text at the top of this file. -/
theorem one_le_of_growth [Nonempty V] {G : Type*} [Group G] {s r z u l : G} (hz : s * s = z)
    (hzz : z * z = 1) (hr : r * (r * r) = 1) (hrz : r * z = z * r) (hu : u = s * r)
    (hl : l = z * (s * (r * r))) (σ : G → Perm V) (h : V → ℕ) {δ η : ℝ} (F : Finset G)
    (hF : ∀ g ∈ [1, r, r * r, z, z * r, z * (r * r), s, z * s, u, l], g ∈ F)
    (hmul : Mostly δ fun v => ∀ a ∈ F, ∀ b ∈ F, σ a (σ b v) = σ (a * b) v)
    (hgu : Mostly η fun v => h v < h (σ u v)) (hgl : Mostly η fun v => h v < h (σ l v)) :
    1 ≤ 7 * (δ + 12 * η) := by
  classical
  have f1 : (1 : G) ∈ F := hF _ (by simp)
  have fr : r ∈ F := hF _ (by simp)
  have frr : r * r ∈ F := hF _ (by simp)
  have fz : z ∈ F := hF _ (by simp)
  have fzr : z * r ∈ F := hF _ (by simp)
  have fzrr : z * (r * r) ∈ F := hF _ (by simp)
  have fs : s ∈ F := hF _ (by simp)
  have fzs : z * s ∈ F := hF _ (by simp)
  have fu : u ∈ F := hF _ (by simp)
  have fl : l ∈ F := hF _ (by simp)
  obtain ⟨⟨u1, u2, u3, u4, u5, u6⟩, l1, l2, l3, l4, l5, l6⟩ := shear_words hz hzz hr hrz hu hl
  have hzss : z * s * s = 1 := by rw [mul_assoc, hz, hzz]
  -- the sign that is averaged
  obtain ⟨S, hS⟩ : ∃ S : V → ℤ, ∀ v,
      S v = sgn (max (h v) (h (σ z v))) (max (h (σ s v)) (h (σ (z * s) v))) :=
    ⟨fun v => sgn (max (h v) (h (σ z v))) (max (h (σ s v)) (h (σ (z * s) v))), fun _ => rfl⟩
  have hSlow : ∀ v, -1 ≤ S v := fun v => by
    rw [hS]
    exact neg_one_le_sgn _ _
  have hShigh : ∀ v, S v ≤ 1 := fun v => by
    rw [hS]
    exact sgn_le_one _ _
  -- the good points
  have hp : Mostly (η + η) fun v => h v < h (σ u v) ∧ h v < h (σ l v) := hgu.and hgl
  have hgood := hmul.and ((hp.comp_perm (σ 1)).and ((hp.comp_perm (σ z)).and ((hp.comp_perm (σ r)).and
    ((hp.comp_perm (σ (z * r))).and ((hp.comp_perm (σ (r * r))).and
      (hp.comp_perm (σ (z * (r * r)))))))))
  obtain ⟨Q, hQ⟩ : ∃ Q : V → Prop, ∀ v, Q v ↔
      1 ≤ S (σ 1 v) + S (σ r v) + S (σ (r * r) v) ∧ S (σ 1 v) + S (σ s v) = 0 :=
    ⟨fun v => 1 ≤ S (σ 1 v) + S (σ r v) + S (σ (r * r) v) ∧ S (σ 1 v) + S (σ s v) = 0,
      fun _ => Iff.rfl⟩
  have hmost : Mostly (δ + 12 * η) Q := by
    refine (hgood.weaken (le_of_eq (by ring))).mono ?_
    rintro v ⟨m, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩, a6, b6⟩
    rw [m u fu 1 f1, u1] at a1
    rw [m u fu z fz, u2] at a2
    rw [m u fu r fr, u3] at a3
    rw [m u fu (z * r) fzr, u4] at a4
    rw [m u fu (r * r) frr, u5] at a5
    rw [m u fu (z * (r * r)) fzrr, u6] at a6
    rw [m l fl 1 f1, l1] at b1
    rw [m l fl z fz, l2] at b2
    rw [m l fl r fr, l3] at b3
    rw [m l fl (z * r) fzr, l4] at b4
    rw [m l fl (r * r) frr, l5] at b5
    rw [m l fl (z * (r * r)) fzrr, l6] at b6
    have s1 : S (σ 1 v) = sgn (max (h (σ 1 v)) (h (σ z v))) (max (h (σ s v)) (h (σ (z * s) v))) := by
      rw [hS, m z fz 1 f1, m s fs 1 f1, m (z * s) fzs 1 f1, mul_one, mul_one, mul_one]
    have sr : S (σ r v) = sgn (max (h (σ r v)) (h (σ (z * r) v)))
        (max (h (σ (s * r) v)) (h (σ (z * (s * r)) v))) := by
      rw [hS, m z fz r fr, m s fs r fr, m (z * s) fzs r fr, mul_assoc z s r]
    have srr : S (σ (r * r) v) = sgn (max (h (σ (r * r) v)) (h (σ (z * (r * r)) v)))
        (max (h (σ (s * (r * r)) v)) (h (σ (z * (s * (r * r))) v))) := by
      rw [hS, m z fz (r * r) frr, m s fs (r * r) frr, m (z * s) fzs (r * r) frr, mul_assoc z s (r * r)]
    have ss : S (σ s v) = sgn (max (h (σ s v)) (h (σ (z * s) v))) (max (h (σ 1 v)) (h (σ z v))) := by
      rw [hS, m z fz s fs, m s fs s fs, m (z * s) fzs s fs, hzss, hz, max_comm (h (σ z v)) (h (σ 1 v))]
    refine (hQ v).mpr ⟨?_, ?_⟩
    · rw [s1, sr, srr]
      exact one_le_sum_sgn
        (max_lt_of (lt_max_of_lt_left a1) (lt_max_of_lt_right a2))
        (max_lt_of (lt_max_of_lt_right b1) (lt_max_of_lt_left b2))
        (max_lt_of (lt_max_of_lt_right b3) (lt_max_of_lt_left b4))
        (max_lt_of (lt_max_of_lt_left a3) (lt_max_of_lt_right a4))
        (max_lt_of (lt_max_of_lt_left a5) (lt_max_of_lt_right a6))
        (max_lt_of (lt_max_of_lt_right b5) (lt_max_of_lt_left b6))
    · rw [s1, ss]
      exact sgn_add_sgn _ _
  -- the sum over all points
  obtain ⟨E, hE⟩ := exists_finset fun v => ¬ Q v
  obtain ⟨e, he⟩ : ∃ e : V → ℤ, ∀ v, e v = if v ∈ E then 1 else 0 := ⟨_, fun _ => rfl⟩
  have hsum : ∑ v, e v = E.card := by
    have h1 : (∑ v : V, (if v ∈ E then 1 else 0) : ℤ) = ((Finset.univ.filter fun v => v ∈ E).card : ℤ) :=
      Finset.sum_boole _ _
    have h2 : (Finset.univ.filter fun v => v ∈ E) = E :=
      Finset.ext fun v => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ v))
    rw [Finset.sum_congr rfl fun v _ => he v, h1, h2]
  have hA : ∀ g : G, ∑ v, S (σ g v) = ∑ v, S v := fun g => Equiv.sum_comp (σ g) S
  have hX : ∑ v : V, (1 : ℤ) ≤ ∑ v : V, (S (σ 1 v) + S (σ r v) + S (σ (r * r) v) + 4 * e v) := by
    refine Finset.sum_le_sum fun v _ => ?_
    rw [he v]
    by_cases hv : v ∈ E
    · rw [ite_eq_left hv]
      have h1 := hSlow (σ 1 v)
      have h2 := hSlow (σ r v)
      have h3 := hSlow (σ (r * r) v)
      linarith
    · rw [ite_eq_right hv]
      have h1 := ((hQ v).mp (not_not.mp fun hn => hv ((hE v).mpr hn))).1
      linarith
  have hY : ∑ v : V, (S (σ 1 v) + S (σ s v)) ≤ ∑ v : V, 2 * e v := by
    refine Finset.sum_le_sum fun v _ => ?_
    rw [he v]
    by_cases hv : v ∈ E
    · rw [ite_eq_left hv]
      have h1 := hShigh (σ 1 v)
      have h2 := hShigh (σ s v)
      linarith
    · rw [ite_eq_right hv]
      have h1 := ((hQ v).mp (not_not.mp fun hn => hv ((hE v).mpr hn))).2
      linarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hA, hA, hA,
    ← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hX
  rw [Finset.sum_add_distrib, hA, hA, ← Finset.mul_sum, hsum] at hY
  have h7 : (Fintype.card V : ℤ) ≤ 7 * E.card := by linarith
  have h7' : (Fintype.card V : ℝ) ≤ 7 * E.card := by exact_mod_cast h7
  have hEcard : (E.card : ℝ) ≤ (δ + 12 * η) * Fintype.card V := (Mostly.iff_card hE).mp hmost
  have hV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  refine le_of_mul_le_mul_right ?_ hV
  linarith

end KambitesQuestion54
