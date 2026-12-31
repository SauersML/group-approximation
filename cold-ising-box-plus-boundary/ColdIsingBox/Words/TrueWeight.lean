/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.MarkovChain.Semigroup

/-!
# From the true weight to the free words

Section 6 of the paper on surfaces passes from the law of the true step, which carries the factor
of the square, to the law of the free words with quiet ends. These are the three steps of that
passage which do not depend on the model:

* `variance_le_of_replace`: **quiet ends for free**. If a kernel `M` which lands in `Q` has an
  image with density at most `B`, then the variance under `π` is bounded by the energy of `M` and
  the variance under `π` conditioned on `Q`.
* `variance_le_of_typical`: the conditioned law is compared with the reference law on a set of
  typical states.
* `pow_le_choose_mul`: the most likely value of a binomial law has probability at least
  `1 / (n + 1)`, the only fact about binomial coefficients that estimate (10) needs.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov

namespace ColdIsing.Words

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The law `π` conditioned on the set `Q`. -/
noncomputable def condLaw (π : Ω → ℝ) (Q : Finset Ω) (x : Ω) : ℝ :=
  if x ∈ Q then π x / ∑ y ∈ Q, π y else 0

theorem condLaw_isProbability {π : Ω → ℝ} (hπ : IsProbability π) {Q : Finset Ω}
    (hQ : 0 < ∑ y ∈ Q, π y) : IsProbability (condLaw π Q) := by
  constructor
  · intro x
    unfold condLaw
    split_ifs
    · exact div_nonneg (hπ.nonneg x) hQ.le
    · exact le_rfl
  · unfold condLaw
    rw [sum_ite_mem, univ_inter, ← sum_div, div_self hQ.ne']

/-- **Quiet ends for free.** -/
theorem variance_le_of_replace {π : Ω → ℝ} (hπ : IsProbability π) {M : Ω → Ω → ℝ}
    (hM : ∀ x y, 0 ≤ M x y) (hM1 : ∀ x, ∑ y, M x y = 1) {Q : Finset Ω}
    (hMQ : ∀ x y, y ∉ Q → M x y = 0) (hQ : 0 < ∑ y ∈ Q, π y) {B : ℝ} (hB : 0 ≤ B)
    (hMB : ∀ y, ∑ x, π x * M x y ≤ B * π y) (g : Ω → ℝ) :
    variance π g ≤ 2 * (∑ x, ∑ y, π x * M x y * (g x - g y) ^ 2)
      + 2 * B * variance (condLaw π Q) g := by
  set m := mean (condLaw π Q) g with hm
  set Z := ∑ y ∈ Q, π y with hZ
  have Z1 : Z ≤ 1 := by
    rw [hZ, ← hπ.sum_eq_one]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ ↦ hπ.nonneg x
  have v0 : 0 ≤ variance (condLaw π Q) g := by
    unfold variance
    exact sum_nonneg fun x _ ↦
      mul_nonneg ((condLaw_isProbability hπ hQ).nonneg x) (sq_nonneg _)
  have inQ : ∑ y ∈ Q, π y * (g y - m) ^ 2 = Z * variance (condLaw π Q) g := by
    have e : variance (condLaw π Q) g = ∑ y ∈ Q, π y / Z * (g y - m) ^ 2 := by
      unfold variance
      rw [← hm]
      unfold condLaw
      simp only [ite_mul, zero_mul]
      rw [sum_ite_mem, univ_inter]
    rw [e, mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    field_simp
  have pt : ∀ x, π x * (g x - m) ^ 2 ≤
      2 * (∑ y, π x * M x y * (g x - g y) ^ 2) + 2 * ∑ y, π x * M x y * (g y - m) ^ 2 := by
    intro x
    have e : π x * (g x - m) ^ 2 = ∑ y, π x * M x y * (g x - m) ^ 2 := by
      rw [← sum_mul, ← mul_sum, hM1, mul_one]
    rw [e, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ ↦ ?_
    have w : 0 ≤ π x * M x y := mul_nonneg (hπ.nonneg x) (hM x y)
    have s : (g x - m) ^ 2 ≤ 2 * (g x - g y) ^ 2 + 2 * (g y - m) ^ 2 := by
      nlinarith [sq_nonneg (g x - g y - (g y - m))]
    have := mul_le_mul_of_nonneg_left s w
    linarith
  have second : ∑ x, ∑ y, π x * M x y * (g y - m) ^ 2 ≤ B * variance (condLaw π Q) g := by
    rw [sum_comm]
    have le : ∀ y, ∑ x, π x * M x y * (g y - m) ^ 2 ≤
        if y ∈ Q then B * (π y * (g y - m) ^ 2) else 0 := by
      intro y
      rw [← sum_mul]
      split_ifs with c
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hMB y) (sq_nonneg _)
      · rw [sum_eq_zero fun x _ ↦ by rw [hMQ x y c, mul_zero], zero_mul]
    refine (sum_le_sum fun y _ ↦ le y).trans ?_
    rw [sum_ite_mem, univ_inter, ← mul_sum, inQ]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left v0 Z1) hB
  refine (variance_le_sum hπ g m).trans ?_
  refine (sum_le_sum fun x _ ↦ pt x).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  linarith

/-- **The typical states.** If `ν` has density at most `B` with respect to `P` on `G`, then its
variance is bounded by the variance under `P` of the function cut off outside `G`, and by the mass
of the complement of `G`. -/
theorem variance_le_of_typical {ν P : Ω → ℝ} (hν : IsProbability ν) (hP : IsProbability P)
    (G : Finset Ω) {B : ℝ} (hB : 0 ≤ B) (h : ∀ x ∈ G, ν x ≤ B * P x) (g : Ω → ℝ) (lo hi : ℝ)
    (hg : ∀ x, lo ≤ g x ∧ g x ≤ hi) :
    variance ν g ≤ B * variance P (fun x ↦ if x ∈ G then g x else lo)
      + (∑ x ∈ Gᶜ, ν x) * (hi - lo) ^ 2 := by
  set f : Ω → ℝ := fun x ↦ if x ∈ G then g x else lo with hf
  set m := mean P f with hm
  have ne : Nonempty Ω := by
    by_contra c
    rw [not_nonempty_iff] at c
    have := hP.sum_eq_one
    rw [Fintype.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨x₀⟩ := ne
  have lohi : lo ≤ hi := (hg x₀).1.trans (hg x₀).2
  have fb : ∀ x, lo ≤ f x ∧ f x ≤ hi := by
    intro x
    rw [hf]
    dsimp only
    split_ifs
    · exact hg x
    · exact ⟨le_rfl, lohi⟩
  have mb : lo ≤ m ∧ m ≤ hi := by
    have e : ∀ c : ℝ, ∑ x, P x * c = c := fun c ↦ by rw [← sum_mul, hP.sum_eq_one, one_mul]
    rw [hm]
    unfold mean
    exact ⟨(e lo).symm.le.trans (sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (fb x).1 (hP.nonneg x)),
      (sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (fb x).2 (hP.nonneg x)).trans (e hi).le⟩
  refine (variance_le_sum hν g m).trans ?_
  rw [← sum_add_sum_compl G]
  refine add_le_add ?_ ?_
  · have v : variance P f = ∑ x, P x * (f x - m) ^ 2 := rfl
    rw [v, mul_sum]
    refine (sum_le_sum fun x hx ↦ ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ G) fun x _ _ ↦
        mul_nonneg hB (mul_nonneg (hP.nonneg x) (sq_nonneg _)))
    have e : f x = g x := if_pos hx
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h x hx) (sq_nonneg _)
  · rw [sum_mul]
    refine sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (hν.nonneg x)
    refine sq_le_sq' ?_ ?_ <;> linarith [(hg x).1, (hg x).2, mb.1, mb.2]

/-- **The most likely value of a binomial law** has probability at least `1 / (n + 1)`. -/
theorem pow_le_choose_mul (n k : ℕ) (hk : k ≤ n) :
    n ^ n ≤ (n + 1) * (n.choose k * k ^ k * (n - k) ^ (n - k)) := by
  set T : ℕ → ℕ := fun j ↦ n.choose j * k ^ j * (n - k) ^ (n - j) with hT
  have step : ∀ j, j < n → T (j + 1) * ((j + 1) * (n - k)) = T j * ((n - j) * k) := by
    intro j hj
    have c := Nat.choose_succ_right_eq n j
    have e : n - j = (n - (j + 1)) + 1 := by omega
    have p : (n - k) ^ (n - j) = (n - k) ^ (n - (j + 1)) * (n - k) := by
      conv_lhs => rw [e]
      rw [pow_succ]
    simp only [hT]
    rw [p, pow_succ]
    calc n.choose (j + 1) * (k ^ j * k) * (n - k) ^ (n - (j + 1)) * ((j + 1) * (n - k))
        = (n.choose (j + 1) * (j + 1)) * (k ^ j * k) * ((n - k) ^ (n - (j + 1)) * (n - k)) := by
          ring
      _ = (n.choose j * (n - j)) * (k ^ j * k) * ((n - k) ^ (n - (j + 1)) * (n - k)) := by rw [c]
      _ = n.choose j * k ^ j * ((n - k) ^ (n - (j + 1)) * (n - k)) * ((n - j) * k) := by ring
  have up : ∀ d j, j + d = k → T j ≤ T k := by
    intro d
    induction d with
    | zero =>
      intro j h
      rw [show j = k by omega]
    | succ d ih =>
      intro j h
      refine le_trans ?_ (ih (j + 1) (by omega))
      have pos : 0 < (n - j) * k := Nat.mul_pos (by omega) (by omega)
      refine Nat.le_of_mul_le_mul_right ?_ pos
      rw [← step j (by omega)]
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul (show j + 1 ≤ k by omega)
        (show n - k ≤ n - j by omega)).trans (Nat.mul_comm _ _).le)
  have down : ∀ j, k ≤ j → j ≤ n → T j ≤ T k := by
    intro j h
    induction j, h using Nat.le_induction with
    | base => exact fun _ ↦ le_rfl
    | succ j h ih =>
      intro hj
      refine le_trans ?_ (ih (by omega))
      have pos : 0 < (j + 1) * (n - k) := Nat.mul_pos (by omega) (by omega)
      refine Nat.le_of_mul_le_mul_right ?_ pos
      rw [step j (by omega)]
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul (show n - j ≤ n - k by omega)
        (show k ≤ j + 1 by omega)).trans (Nat.mul_comm _ _).le)
  have all : ∀ j ∈ range (n + 1), T j ≤ T k := by
    intro j hj
    rw [mem_range] at hj
    rcases le_total j k with h | h
    · exact up (k - j) j (by omega)
    · exact down j h (by omega)
  have sum : n ^ n = ∑ j ∈ range (n + 1), T j := by
    have b := add_pow k (n - k) n
    rw [Nat.add_sub_cancel' hk] at b
    rw [b]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [hT, Nat.cast_id]
    ring
  rw [sum]
  refine (sum_le_card_nsmul _ _ _ all).trans ?_
  rw [card_range, smul_eq_mul]

end ColdIsing.Words
