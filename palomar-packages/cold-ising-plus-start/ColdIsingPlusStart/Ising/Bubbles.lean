/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Contours
public import ColdIsingPlusStart.MarkovChain.BirthDeath

/-!
# The bubbles of the cold Ising model relax fast, in every dimension `d ≥ 2`

The setting is that of `ColdIsingPlusStart.Ising.Contours`: the sites of the finite set `Λ` are
free, the spins outside are those of `η`, and a configuration is `spins η W` with `W ⊆ Λ`.  Its
probability `prob β η Λ W` is proportional to `exp (-β * cost η Λ W)`.

Let `U ⊆ Λ`.  The configurations that contain all components of `spins η U`, and besides them only
contours far from these, are the `symmDiff U V` with `V ∈ farSets η Λ U`.  `massOf`, `meanOf` and
`varOf` are the probability of this event, the mean of a function on it, and its variance on it
multiplied by the probability.  If `spins η U` has no bubbles, this is the event that `spins η U`
is the interface.

* `coldFrom d`: the estimates hold for `β ≥ coldFrom d = log (128 * d ^ 2)`.
* `sum_long_le`, `card_short_le`, `sum_touch_le`: sums over contours.
* `varOf_le`: the contours can be removed one at a time.  This is a Poincaré inequality for the
  gas of contours, with a constant that does not depend on `Λ`.
* `mass_contour_le`: a given contour has probability at most `exp (-β * #Γ)`.
* `card_bdry_le`, `exists_peeling`: a set of sites can be built up site by site in such a way that
  the boundary of each part has at most twice as many plaquettes as the boundary of the whole set.
* `sum_flip_le`: so flipping a set `V` costs at most `4 * #Λ * exp (2 * β * #∂V)` times the energy.
* `sum_varOf_le`: the variances, summed over a family of sets `U`, are bounded by the energy.
* `sum_varOf_interfaces_le`: the mean of the conditional variance, given the interface.
* `variance_le_of_no_interface`: the whole variance, if the boundary condition is constant.

## What is known

`variance_le_of_no_interface` is a weak Poincaré inequality.  If `n` is a large multiple of the
logarithm of the number of sites, the constant is a power of this number and the error is small.
For `d = 2` such an inequality is due to S. Ganguly and R. Gheissari, *Polynomial mixing for 2D
Ising with plus boundary conditions*, arXiv:2611.31180, Lemma 3.2.  They prove it at every
temperature below the critical one and for every finite domain, with blocks whose sides are of
order `log N` and a bound for their relaxation by the cut-width.  Here the proof uses contours
instead.  It works in every dimension `d ≥ 2`, but only for large `β`.
-/

@[expose] public section

set_option autoImplicit false

namespace Bubbles

open LinkedSets Contours

variable {d : ℕ}

/-! ## 1. Sums over contours -/

section Sums

/-- The inverse temperature from which on the contours are rare enough. -/
noncomputable def coldFrom (d : ℕ) : ℝ :=
  Real.log (128 * (d : ℝ) ^ 2)

theorem exp_neg_coldFrom (hd : 1 ≤ d) : Real.exp (-coldFrom d) = (128 * (d : ℝ) ^ 2)⁻¹ := by
  have h₁ : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have h₂ : (0 : ℝ) < 128 * (d : ℝ) ^ 2 := mul_pos (by norm_num) (pow_pos h₁ 2)
  unfold coldFrom
  rw [Real.exp_neg, Real.exp_log h₂]

theorem coldFrom_nonneg (hd : 1 ≤ d) : 0 ≤ coldFrom d := by
  have h₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h₂ : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ h₁
  exact Real.log_nonneg (by linarith)

theorem small_const (hd : 1 ≤ d) : (d : ℝ) * (32 * (d : ℝ) ^ 2)⁻¹ ≤ 1 / 32 := by
  have h₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h₂ : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have h₃ : (0 : ℝ) < 32 * (d : ℝ) ^ 2 := by nlinarith
  rw [← div_eq_mul_inv, div_le_iff₀ h₃]
  linarith

theorem inv_pos_const (hd : 1 ≤ d) : (0 : ℝ) < (32 * (d : ℝ) ^ 2)⁻¹ := by
  have h₁ : (0 : ℝ) < d := Nat.cast_pos.2 hd
  exact inv_pos.2 (mul_pos (by norm_num) (pow_pos h₁ 2))

/-- The connected sets of plaquettes through a given one, each with its weight times its size. -/
theorem sum_through_le (hd : 1 ≤ d) {β : ℝ} (hβ : coldFrom d ≤ β) {S : Finset (Finset (Bond d))}
    (hS : ∀ Γ ∈ S, Linked near Γ) (b : Bond d) :
    ∑ Γ ∈ S.filter (fun Γ ↦ b ∈ Γ), (Γ.card : ℝ) * Real.exp (-β * Γ.card) ≤
      (32 * (d : ℝ) ^ 2)⁻¹ := by
  classical
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (32 * (d : ℝ) ^ 2)⁻¹ := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 2 * Real.exp (-β) := ⟨_, rfl⟩
  have hy0 : 0 < y := by
    rw [hy]
    exact inv_pos_const hd
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact mul_nonneg zero_le_two (Real.exp_pos _).le
  have hy1 : y * (32 * (d : ℝ) ^ 2) = 1 := by
    rw [hy]
    exact inv_mul_cancel₀ (inv_pos.1 (inv_pos_const hd)).ne'
  have hxy : x ≤ y / 2 := by
    have h₁ : Real.exp (-β) ≤ (128 * (d : ℝ) ^ 2)⁻¹ := by
      rw [← exp_neg_coldFrom hd]
      exact Real.exp_le_exp.2 (neg_le_neg hβ)
    have h₂ : (128 * (d : ℝ) ^ 2)⁻¹ = y / 4 := by
      refine inv_eq_of_mul_eq_one_right ?_
      linarith
    rw [h₂] at h₁
    rw [hx]
    linarith
  have hpow : (1 + y) ^ (8 * d) ≤ 2 := by
    have h₁ : 1 + y ≤ Real.exp y := by
      rw [add_comm]
      exact Real.add_one_le_exp y
    have h₂ : ((8 * d : ℕ) : ℝ) * y ≤ Real.log 2 := by
      have h₃ := mul_le_mul_of_nonneg_left hdd hy0.le
      have h₄ := Real.log_two_gt_d9
      have h₅ : (1 : ℝ) / 4 ≤ 0.6931471803 := by norm_num
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith
    calc (1 + y) ^ (8 * d) ≤ Real.exp y ^ (8 * d) :=
          pow_le_pow_left₀ (by linarith) h₁ _
      _ = Real.exp (((8 * d : ℕ) : ℝ) * y) := (Real.exp_natCast_mul (8 * d) y).symm
      _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h₂
      _ = 2 := Real.exp_log two_pos
  have hsum := sum_linked_le (nb := near (d := d)) (Δ := 8 * d) hx0 hy0.le
    (by
      have h₁ : x * (1 + y) ^ (8 * d) ≤ y / 2 * 2 :=
        mul_le_mul hxy hpow (pow_nonneg (by linarith) _) (by linarith)
      linarith)
    card_near_le (S.biUnion id) b
  rw [← hy]
  refine le_trans ?_ hsum
  refine le_trans (Finset.sum_le_sum (g := fun Γ : Finset (Bond d) ↦ x ^ Γ.card) fun Γ _ ↦ ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (fun Γ hΓ ↦ ?_) fun Γ _ _ ↦ pow_nonneg hx0 _)
  · have h₀ : Γ.card < 2 ^ Γ.card := Nat.lt_two_pow_self
    have h₁ : (Γ.card : ℝ) ≤ 2 ^ Γ.card := by exact_mod_cast h₀.le
    have h₂ : Real.exp (-β * Γ.card) = Real.exp (-β) ^ Γ.card := by
      rw [mul_comm, Real.exp_natCast_mul]
    have h₃ : (Γ.card : ℝ) * Real.exp (-β * Γ.card) ≤ x ^ Γ.card := by
      rw [h₂, hx, mul_pow]
      exact mul_le_mul_of_nonneg_right h₁ (pow_nonneg (Real.exp_pos _).le _)
    exact h₃
  · have h := Finset.mem_filter.1 hΓ
    exact Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 (Finset.subset_biUnion_of_mem id h.1), h.2, hS Γ h.1⟩

/-- The same for sets with more than `n` plaquettes. -/
theorem sum_long_through_le (hd : 1 ≤ d) {β : ℝ} (hβ : coldFrom d ≤ β)
    {S : Finset (Finset (Bond d))} (hS : ∀ Γ ∈ S, Linked near Γ) {n : ℕ}
    (hn : ∀ Γ ∈ S, n < Γ.card) (b : Bond d) :
    ∑ Γ ∈ S.filter (fun Γ ↦ b ∈ Γ), Real.exp (-β * Γ.card) ≤
      Real.exp (-(β - coldFrom d) * n) * (32 * (d : ℝ) ^ 2)⁻¹ := by
  refine le_trans ?_
    (mul_le_mul_of_nonneg_left (sum_through_le hd le_rfl hS b) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun Γ hΓ ↦ ?_
  have h := hn Γ (Finset.mem_filter.1 hΓ).1
  have h₀ : 1 ≤ Γ.card := by omega
  have h₁ : (1 : ℝ) ≤ Γ.card := Nat.one_le_cast.2 h₀
  have h₂ : (n : ℝ) ≤ Γ.card := by exact_mod_cast h.le
  have h₃ : Real.exp (-β * Γ.card) ≤
      Real.exp (-(β - coldFrom d) * n) * Real.exp (-coldFrom d * Γ.card) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h₄ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.2 hβ)
    linarith
  refine h₃.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  exact le_mul_of_one_le_left (Real.exp_pos _).le h₁

/-- If each set of the family contains one of the plaquettes in `T`, the sum can be taken over the
sets through each of these. -/
theorem sum_le_sum_places {S : Finset (Finset (Bond d))} {T : Finset (Bond d)}
    {h : Finset (Bond d) → ℝ} (h0 : ∀ Γ ∈ S, 0 ≤ h Γ) (hT : ∀ Γ ∈ S, ∃ b ∈ T, b ∈ Γ) :
    ∑ Γ ∈ S, h Γ ≤ ∑ b ∈ T, ∑ Γ ∈ S.filter (fun Γ ↦ b ∈ Γ), h Γ := by
  have e : ∑ b ∈ T, ∑ Γ ∈ S.filter (fun Γ ↦ b ∈ Γ), h Γ =
      ∑ Γ ∈ S, ∑ b ∈ T, if b ∈ Γ then h Γ else 0 := by
    calc ∑ b ∈ T, ∑ Γ ∈ S.filter (fun Γ ↦ b ∈ Γ), h Γ
        = ∑ b ∈ T, ∑ Γ ∈ S, if b ∈ Γ then h Γ else 0 :=
          Finset.sum_congr rfl fun b _ ↦ Finset.sum_filter _ _
      _ = ∑ Γ ∈ S, ∑ b ∈ T, if b ∈ Γ then h Γ else 0 := Finset.sum_comm
  rw [e]
  refine Finset.sum_le_sum fun Γ hΓ ↦ ?_
  obtain ⟨b, hb, hbΓ⟩ := hT Γ hΓ
  have h₁ : ∀ c ∈ T, 0 ≤ if c ∈ Γ then h Γ else 0 := by
    intro c _
    split_ifs
    · exact h0 Γ hΓ
    · exact le_rfl
  have h₂ := Finset.single_le_sum h₁ hb
  rwa [ite_eq_left hbΓ] at h₂

theorem card_touching_le (V : Finset (Site d)) : (touching V).card ≤ 2 * d * V.card := by
  unfold touching
  refine (Finset.card_biUnion_le_card_mul V _ (2 * d) fun v _ ↦ ?_).trans
    (le_of_eq (mul_comm _ _))
  refine (Finset.card_biUnion_le_card_mul _ _ 2 fun i _ ↦ Finset.card_le_two).trans
    (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin, mul_comm]

theorem bdry_subset_touching {V Λ : Finset (Site d)} (h : V ⊆ Λ) : bdry V ⊆ touching Λ :=
  fun _ hb ↦ mem_touching.2 ((mem_or_mem hb).imp (fun h' ↦ h h') fun h' ↦ h h')

theorem contour_subset {Λ : Finset (Site d)} {Γ : Finset (Bond d)} (h : Γ ∈ contours Λ) :
    Γ ⊆ touching Λ := by
  obtain ⟨⟨V, hV, e⟩, _⟩ := mem_contours.1 h
  rw [← e]
  exact bdry_subset_touching hV

/-- A sum over places in `Λ`. -/
theorem places_le (hd : 1 ≤ d) (Λ : Finset (Site d)) {q : ℝ} (hq : 0 ≤ q) :
    ((touching Λ).card : ℝ) * (q * (32 * (d : ℝ) ^ 2)⁻¹) ≤ Λ.card * q / 16 := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (32 * (d : ℝ) ^ 2)⁻¹ := ⟨_, rfl⟩
  have h₁ : ((touching Λ).card : ℝ) ≤ 2 * d * Λ.card := by exact_mod_cast card_touching_le Λ
  have h₂ := small_const hd
  have h₃ := (inv_pos_const hd).le
  rw [← hy] at h₂ h₃ ⊢
  have h₄ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hq h₃)
  have h₅ := mul_le_mul_of_nonneg_left h₂
    (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg (α := ℝ) Λ.card)) hq)
  calc ((touching Λ).card : ℝ) * (q * y) ≤ 2 * d * Λ.card * (q * y) := h₄
    _ = 2 * Λ.card * q * (d * y) := by ring
    _ ≤ 2 * Λ.card * q * (1 / 32) := h₅
    _ = Λ.card * q / 16 := by ring

/-- **Long contours are rare.** -/
theorem sum_long_le (hd : 1 ≤ d) {β : ℝ} (hβ : coldFrom d ≤ β) (Λ : Finset (Site d)) (n : ℕ) :
    ∑ Γ ∈ (contours Λ).filter (fun Γ ↦ n < Γ.card), Real.exp (-β * Γ.card) ≤
      Λ.card * Real.exp (-(β - coldFrom d) * n) / 16 := by
  obtain ⟨S, hS⟩ : ∃ S, S = (contours Λ).filter fun Γ ↦ n < Γ.card := ⟨_, rfl⟩
  have hSc : ∀ Γ ∈ S, Γ ∈ contours Λ ∧ n < Γ.card := by
    intro Γ hΓ
    rw [hS] at hΓ
    exact Finset.mem_filter.1 hΓ
  have h₁ : ∑ Γ ∈ S, Real.exp (-β * Γ.card) ≤
      ∑ b ∈ touching Λ, ∑ Γ ∈ S.filter (fun Γ ↦ b ∈ Γ), Real.exp (-β * Γ.card) := by
    refine sum_le_sum_places (h := fun Γ ↦ Real.exp (-β * Γ.card))
      (fun _ _ ↦ (Real.exp_pos _).le) fun Γ hΓ ↦ ?_
    obtain ⟨b, hb⟩ := (mem_contours.1 (hSc Γ hΓ).1).2.1
    exact ⟨b, contour_subset (hSc Γ hΓ).1 hb, hb⟩
  have h₂ : ∀ b ∈ touching Λ, ∑ Γ ∈ S.filter (fun Γ ↦ b ∈ Γ), Real.exp (-β * Γ.card) ≤
      Real.exp (-(β - coldFrom d) * n) * (32 * (d : ℝ) ^ 2)⁻¹ := fun b _ ↦
    sum_long_through_le hd hβ (fun Γ hΓ ↦ (mem_contours.1 (hSc Γ hΓ).1).2.2)
      (fun Γ hΓ ↦ (hSc Γ hΓ).2) b
  rw [← hS]
  refine (h₁.trans (Finset.sum_le_sum h₂)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact places_le hd Λ (Real.exp_pos _).le

/-- **There are not many short contours.** -/
theorem card_short_le (hd : 1 ≤ d) (Λ : Finset (Site d)) (n : ℕ) :
    (((contours Λ).filter fun Γ ↦ Γ.card ≤ n).card : ℝ) ≤
      Λ.card * Real.exp (coldFrom d * n) / 16 := by
  obtain ⟨S, hS⟩ : ∃ S, S = (contours Λ).filter fun Γ ↦ Γ.card ≤ n := ⟨_, rfl⟩
  have hSc : ∀ Γ ∈ S, Γ ∈ contours Λ ∧ Γ.card ≤ n := by
    intro Γ hΓ
    rw [hS] at hΓ
    exact Finset.mem_filter.1 hΓ
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Real.exp (coldFrom d * n) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [hq]
    exact (Real.exp_pos _).le
  have h₁ : ∀ Γ ∈ S, (1 : ℝ) ≤ q * ((Γ.card : ℝ) * Real.exp (-coldFrom d * Γ.card)) := by
    intro Γ hΓ
    have h₂ : (1 : ℝ) ≤ Γ.card :=
      Nat.one_le_cast.2 (Finset.one_le_card.2 (mem_contours.1 (hSc Γ hΓ).1).2.1)
    have h₃ : (Γ.card : ℝ) ≤ n := Nat.cast_le.2 (hSc Γ hΓ).2
    have h₄ : 1 ≤ q * Real.exp (-coldFrom d * Γ.card) := by
      rw [hq, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have h₅ := mul_le_mul_of_nonneg_left h₃ (coldFrom_nonneg hd)
      linarith
    calc (1 : ℝ) ≤ Γ.card * (q * Real.exp (-coldFrom d * Γ.card)) :=
          one_le_mul_of_one_le_of_one_le h₂ h₄
      _ = q * ((Γ.card : ℝ) * Real.exp (-coldFrom d * Γ.card)) := by ring
  have h₂ : (S.card : ℝ) ≤
      ∑ Γ ∈ S, q * ((Γ.card : ℝ) * Real.exp (-coldFrom d * Γ.card)) := by
    have h₃ : (S.card : ℝ) = ∑ _Γ ∈ S, (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h₃]
    exact Finset.sum_le_sum h₁
  have h₃ : ∑ Γ ∈ S, q * ((Γ.card : ℝ) * Real.exp (-coldFrom d * Γ.card)) ≤
      ∑ b ∈ touching Λ, ∑ Γ ∈ S.filter (fun Γ ↦ b ∈ Γ),
        q * ((Γ.card : ℝ) * Real.exp (-coldFrom d * Γ.card)) := by
    refine sum_le_sum_places (h := fun Γ ↦ q * ((Γ.card : ℝ) * Real.exp (-coldFrom d * Γ.card)))
      (fun _ _ ↦ mul_nonneg hq0 (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le))
      fun Γ hΓ ↦ ?_
    obtain ⟨b, hb⟩ := (mem_contours.1 (hSc Γ hΓ).1).2.1
    exact ⟨b, contour_subset (hSc Γ hΓ).1 hb, hb⟩
  have h₄ : ∀ b ∈ touching Λ, ∑ Γ ∈ S.filter (fun Γ ↦ b ∈ Γ),
      q * ((Γ.card : ℝ) * Real.exp (-coldFrom d * Γ.card)) ≤ q * (32 * (d : ℝ) ^ 2)⁻¹ := by
    intro b _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_through_le hd le_rfl
      (fun Γ hΓ ↦ (mem_contours.1 (hSc Γ hΓ).1).2.2) b) hq0
  rw [← hS, ← hq]
  refine (h₂.trans (h₃.trans (Finset.sum_le_sum h₄))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact places_le hd Λ hq0

/-- **The contours that touch a given set of plaquettes**, each with its weight times its size. -/
theorem sum_touch_le (hd : 1 ≤ d) {β : ℝ} (hβ : coldFrom d ≤ β) {S : Finset (Finset (Bond d))}
    (hS : ∀ Γ ∈ S, Linked near Γ) (A : Finset (Bond d)) :
    ∑ Γ ∈ S.filter (fun Γ ↦ Touch A Γ), (Γ.card : ℝ) * Real.exp (-β * Γ.card) ≤
      A.card / (4 * d) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have h₁ : ∑ Γ ∈ S.filter (fun Γ ↦ Touch A Γ), (Γ.card : ℝ) * Real.exp (-β * Γ.card) ≤
      ∑ b ∈ A.biUnion near, ∑ Γ ∈ (S.filter fun Γ ↦ Touch A Γ).filter (fun Γ ↦ b ∈ Γ),
        (Γ.card : ℝ) * Real.exp (-β * Γ.card) := by
    refine sum_le_sum_places (h := fun Γ ↦ (Γ.card : ℝ) * Real.exp (-β * Γ.card))
      (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) fun Γ hΓ ↦ ?_
    obtain ⟨a, ha, b, hb, hab⟩ := (Finset.mem_filter.1 hΓ).2
    exact ⟨b, Finset.mem_biUnion.2 ⟨a, ha, hab⟩, hb⟩
  have h₂ : ∀ b ∈ A.biUnion near, ∑ Γ ∈ (S.filter fun Γ ↦ Touch A Γ).filter (fun Γ ↦ b ∈ Γ),
      (Γ.card : ℝ) * Real.exp (-β * Γ.card) ≤ (32 * (d : ℝ) ^ 2)⁻¹ := fun b _ ↦
    sum_through_le hd hβ (fun Γ hΓ ↦ hS Γ (Finset.mem_filter.1 hΓ).1) b
  refine (h₁.trans (Finset.sum_le_sum h₂)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h₃ : ((A.biUnion near).card : ℝ) ≤ A.card * (8 * d) := by
    exact_mod_cast Finset.card_biUnion_le_card_mul A near (8 * d) fun a _ ↦ card_near_le a
  refine (mul_le_mul_of_nonneg_right h₃ (inv_pos_const hd).le).trans (le_of_eq ?_)
  have h₄ : 32 * (d : ℝ) ^ 2 ≠ 0 := (mul_pos (by norm_num) (pow_pos hd0 2)).ne'
  have h₅ : 4 * (d : ℝ) ≠ 0 := (mul_pos (by norm_num) hd0).ne'
  rw [← div_eq_mul_inv, div_eq_div_iff h₄ h₅]
  ring

end Sums

/-! ## 2. The components of a boundary -/

section Components

/-- The contours of the set `V`: the components of its boundary. -/
noncomputable def comps (V : Finset (Site d)) : Finset (Finset (Bond d)) :=
  parts near (bdry V)

theorem biUnion_comps (V : Finset (Site d)) : (comps V).biUnion id = bdry V :=
  biUnion_parts near_symm (bdry V)

theorem comps_injective (hd : 1 ≤ d) {V W : Finset (Site d)} (h : comps V = comps W) : V = W := by
  refine bdry_injective hd ?_
  rw [← biUnion_comps V, ← biUnion_comps W, h]

theorem subset_bdry {V : Finset (Site d)} {Γ : Finset (Bond d)} (h : Γ ∈ comps V) : Γ ⊆ bdry V :=
  (mem_parts.1 h).1

theorem nonempty_of_comps {V : Finset (Site d)} {Γ : Finset (Bond d)} (h : Γ ∈ comps V) :
    Γ.Nonempty :=
  (mem_parts.1 h).2.1

theorem far_comps {g : Bond d → ZMod 2} {V : Finset (Site d)} (hV : Far g (bdry V))
    {Γ : Finset (Bond d)} (h : Γ ∈ comps V) : Far g Γ :=
  fun a ha ↦ hV a (subset_bdry h ha)

theorem comps_apart {V : Finset (Site d)} {Γ Γ' : Finset (Bond d)} (h : Γ ∈ comps V)
    (h' : Γ' ∈ comps V) (hne : Γ ≠ Γ') : ¬ Touch Γ Γ' :=
  not_touch.2 (parts_apart near_symm h h' hne)

theorem touch_self (hd : 2 ≤ d) {Γ : Finset (Bond d)} (h : Γ.Nonempty) : Touch Γ Γ := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, ha, a, ha, near_refl hd a⟩

theorem card_bdry (hd : 2 ≤ d) (V : Finset (Site d)) :
    (bdry V).card = ∑ Γ ∈ comps V, Γ.card := by
  have h₁ : ((comps V).biUnion id).card = ∑ Γ ∈ comps V, Γ.card := by
    refine Finset.card_biUnion fun A hA B hB hne ↦ Finset.disjoint_left.2 fun b hb hb' ↦ ?_
    exact comps_apart (Finset.mem_coe.1 hA) (Finset.mem_coe.1 hB) hne
      ⟨b, hb, b, hb', near_refl hd b⟩
  rwa [biUnion_comps] at h₁

theorem symmDiff_subset {U V Λ : Finset (Site d)} (hU : U ⊆ Λ) (hV : V ⊆ Λ) :
    symmDiff U V ⊆ Λ := by
  intro x hx
  rcases Finset.mem_symmDiff.1 hx with h | h
  · exact hU h.1
  · exact hV h.1

theorem bdry_symmDiff (V W : Finset (Site d)) :
    bdry (symmDiff V W) = symmDiff (bdry V) (bdry W) := by
  refine ext_ind fun b ↦ ?_
  rw [ind_symmDiff, ind_bdry, ind_bdry, ind_bdry]
  unfold bd
  rw [ind_symmDiff, ind_symmDiff]
  ring

theorem bdry_empty : bdry (∅ : Finset (Site d)) = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hb ↦
    (mem_or_mem hb).elim (Finset.notMem_empty _) (Finset.notMem_empty _)

/-- **Each family of contours that do not touch is the set of the contours of some `V`.** -/
theorem exists_family (hd : 2 ≤ d) {η : Site d → ZMod 2} {Λ : Finset (Site d)}
    (hΛ : Escapes η Λ) {g : Bond d → ZMod 2} {X : Finset (Finset (Bond d))}
    (hX : ∀ Γ ∈ X, Γ ∈ contours Λ ∧ Far g Γ)
    (hc : ∀ Γ ∈ X, ∀ Γ' ∈ X, Γ ≠ Γ' → ¬ Touch Γ Γ') :
    ∃ V : Finset (Site d), V ⊆ Λ ∧ Far g (bdry V) ∧ comps V = X := by
  have hparts : parts near (X.biUnion id) = X :=
    parts_biUnion near_symm (near_refl hd) X (fun A hA ↦ (mem_contours.1 (hX A hA).1).2)
      fun A hA B hB hne ↦ not_touch.1 (hc A hA B hB hne)
  have hclosed : Closed (ind (X.biUnion id)) := by
    refine closed_iff_parts.2 fun A hA ↦ ?_
    rw [hparts] at hA
    obtain ⟨⟨W, _, hW⟩, _⟩ := mem_contours.1 (hX A hA).1
    rw [← hW]
    exact closed_bdry W
  obtain ⟨V, hV⟩ := exists_filling hd hclosed
  refine ⟨V, subset_of_touch hΛ fun b hb ↦ ?_, fun a ha ↦ ?_, ?_⟩
  · rw [hV] at hb
    obtain ⟨A, hA, hbA⟩ := Finset.mem_biUnion.1 hb
    obtain ⟨⟨W, hWΛ, hW⟩, _⟩ := mem_contours.1 (hX A hA).1
    have hbA' : b ∈ bdry W := by
      rw [hW]
      exact hbA
    exact (mem_or_mem hbA').imp (fun h' ↦ hWΛ h') fun h' ↦ Or.inl (hWΛ h')
  · rw [hV] at ha
    obtain ⟨A, hA, haA⟩ := Finset.mem_biUnion.1 ha
    exact (hX A hA).2 a haA
  · unfold comps
    rw [hV]
    exact hparts

open scoped Classical in
/-- The set of sites inside the contour `Γ`. -/
noncomputable def fill (Γ : Finset (Bond d)) : Finset (Site d) :=
  if h : ∃ V : Finset (Site d), bdry V = Γ then h.choose else ∅

theorem fill_bdry (hd : 1 ≤ d) (V : Finset (Site d)) : fill (bdry V) = V := by
  have h : ∃ W : Finset (Site d), bdry W = bdry V := ⟨V, rfl⟩
  unfold fill
  rw [dite_eq_left h]
  exact bdry_injective hd h.choose_spec

theorem bdry_fill (hd : 1 ≤ d) {Λ : Finset (Site d)} {Γ : Finset (Bond d)}
    (h : Γ ∈ contours Λ) : bdry (fill Γ) = Γ ∧ fill Γ ⊆ Λ := by
  obtain ⟨⟨V, hV, e⟩, _⟩ := mem_contours.1 h
  rw [← e, fill_bdry hd V]
  exact ⟨rfl, hV⟩

variable {η : Site d → ZMod 2} {Λ : Finset (Site d)}

theorem comps_subset (hd : 2 ≤ d) (hΛ : Escapes η Λ) {V : Finset (Site d)} (hV : V ⊆ Λ) :
    comps V ⊆ contours Λ :=
  parts_subset_contours hd hΛ hV

/-- **Flipping the inside of a contour removes this contour** and changes no other one. -/
theorem remove (hd : 2 ≤ d) (hΛ : Escapes η Λ) {V : Finset (Site d)} (hV : V ⊆ Λ)
    {Γ : Finset (Bond d)} (hΓ : Γ ∈ comps V) :
    bdry (symmDiff V (fill Γ)) = bdry V \ Γ ∧
      comps (symmDiff V (fill Γ)) = (comps V).erase Γ ∧ symmDiff V (fill Γ) ⊆ Λ := by
  have hr := near_refl hd
  have hsub : Γ ⊆ bdry V := subset_bdry hΓ
  obtain ⟨hf, hfΛ⟩ := bdry_fill (one_le_two.trans hd) (comps_subset hd hΛ hV hΓ)
  have e₁ : bdry (symmDiff V (fill Γ)) = bdry V \ Γ := by
    rw [bdry_symmDiff, hf]
    exact symmDiff_of_ge hsub
  have e₂ : ((comps V).erase Γ).biUnion id = bdry V \ Γ := by
    refine Finset.ext fun b ↦ ?_
    rw [Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨A, hA, hbA⟩
      have hA' := Finset.mem_erase.1 hA
      exact ⟨subset_bdry hA'.2 hbA, fun hbΓ ↦
        parts_apart near_symm hA'.2 hΓ hA'.1 b hbA b hbΓ (hr b)⟩
    · rintro ⟨hb, hbΓ⟩
      obtain ⟨A, hA, hbA⟩ := exists_part near_symm hb
      refine ⟨A, Finset.mem_erase.2 ⟨fun e ↦ hbΓ ?_, hA⟩, hbA⟩
      rw [← e]
      exact hbA
  refine ⟨e₁, ?_, symmDiff_subset hV hfΛ⟩
  have e₃ : parts near (((comps V).erase Γ).biUnion id) = (comps V).erase Γ :=
    parts_biUnion near_symm hr _
      (fun A hA ↦ ⟨(mem_parts.1 (Finset.mem_of_mem_erase hA)).2.1,
        (mem_parts.1 (Finset.mem_of_mem_erase hA)).2.2.1⟩)
      fun A hA B hB hne ↦
        parts_apart near_symm (Finset.mem_of_mem_erase hA) (Finset.mem_of_mem_erase hB) hne
  rw [e₂, ← e₁] at e₃
  exact e₃

theorem card_remove (hd : 2 ≤ d) (hΛ : Escapes η Λ) {V : Finset (Site d)} (hV : V ⊆ Λ)
    {Γ : Finset (Bond d)} (hΓ : Γ ∈ comps V) :
    (bdry V).card = Γ.card + (bdry (symmDiff V (fill Γ))).card := by
  rw [(remove hd hΛ hV hΓ).1, add_comm]
  exact (Finset.card_sdiff_add_card_eq_card (subset_bdry hΓ)).symm

end Components

/-! ## 3. Probabilities -/

section Probability

/-- The probability of the configuration `spins η W`. -/
noncomputable def prob (β : ℝ) (η : Site d → ZMod 2) (Λ W : Finset (Site d)) : ℝ :=
  Real.exp (-β * cost η Λ W) / ∑ W' ∈ Λ.powerset, Real.exp (-β * cost η Λ W')

variable {β : ℝ} {η : Site d → ZMod 2} {Λ : Finset (Site d)}

theorem partition_pos : 0 < ∑ W ∈ Λ.powerset, Real.exp (-β * cost η Λ W) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨∅, Finset.empty_mem_powerset Λ⟩

theorem prob_pos (W : Finset (Site d)) : 0 < prob β η Λ W :=
  div_pos (Real.exp_pos _) partition_pos

theorem sum_prob : ∑ W ∈ Λ.powerset, prob β η Λ W = 1 := by
  unfold prob
  rw [← Finset.sum_div]
  exact div_self partition_pos.ne'

open scoped Classical in
/-- The sets whose boundary is far from all plaquettes of `spins η U`. -/
noncomputable def farSets (η : Site d → ZMod 2) (Λ U : Finset (Site d)) :
    Finset (Finset (Site d)) :=
  Λ.powerset.filter fun V ↦ Far (bd (spins η U)) (bdry V)

open scoped Classical in
theorem mem_farSets {U V : Finset (Site d)} :
    V ∈ farSets η Λ U ↔ V ⊆ Λ ∧ Far (bd (spins η U)) (bdry V) := by
  unfold farSets
  rw [Finset.mem_filter, Finset.mem_powerset]

theorem empty_mem_farSets (U : Finset (Site d)) : ∅ ∈ farSets η Λ U := by
  refine mem_farSets.2 ⟨Finset.empty_subset Λ, fun a ha ↦ ?_⟩
  rw [bdry_empty] at ha
  exact absurd ha (Finset.notMem_empty a)

/-- The probability that a configuration consists of the components of `spins η U` and of contours
far from them. -/
noncomputable def massOf (β : ℝ) (η : Site d → ZMod 2) (Λ U : Finset (Site d)) : ℝ :=
  ∑ V ∈ farSets η Λ U, prob β η Λ (symmDiff U V)

/-- The mean of `f` on this event. -/
noncomputable def meanOf (β : ℝ) (η : Site d → ZMod 2) (Λ : Finset (Site d))
    (f : Finset (Site d) → ℝ) (U : Finset (Site d)) : ℝ :=
  (∑ V ∈ farSets η Λ U, prob β η Λ (symmDiff U V) * f (symmDiff U V)) / massOf β η Λ U

/-- The variance of `f` on this event, multiplied by the probability of the event. -/
noncomputable def varOf (β : ℝ) (η : Site d → ZMod 2) (Λ : Finset (Site d))
    (f : Finset (Site d) → ℝ) (U : Finset (Site d)) : ℝ :=
  ∑ V ∈ farSets η Λ U, prob β η Λ (symmDiff U V) * (f (symmDiff U V) - meanOf β η Λ f U) ^ 2

theorem massOf_pos (U : Finset (Site d)) : 0 < massOf β η Λ U :=
  Finset.sum_pos (fun _ _ ↦ prob_pos _) ⟨∅, empty_mem_farSets U⟩

theorem varOf_nonneg (f : Finset (Site d) → ℝ) (U : Finset (Site d)) : 0 ≤ varOf β η Λ f U :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (prob_pos _).le (sq_nonneg _)

/-- A set far from `spins η U` adds the weight of its boundary. -/
theorem prob_symmDiff (hd : 2 ≤ d) {U V : Finset (Site d)} (hV : V ∈ farSets η Λ U) :
    prob β η Λ (symmDiff U V) = prob β η Λ U * Real.exp (-β * (bdry V).card) := by
  have h := mem_farSets.1 hV
  unfold prob
  rw [cost_symmDiff hd h.1 h.2, Nat.cast_add, mul_add, Real.exp_add]
  ring

theorem remove_mem (hd : 2 ≤ d) (hΛ : Escapes η Λ) {U V : Finset (Site d)}
    (hV : V ∈ farSets η Λ U) {Γ : Finset (Bond d)} (hΓ : Γ ∈ comps V) :
    symmDiff V (fill Γ) ∈ farSets η Λ U := by
  have h := mem_farSets.1 hV
  have h' := remove hd hΛ h.1 hΓ
  refine mem_farSets.2 ⟨h'.2.2, fun a ha ↦ h.2 a ?_⟩
  rw [h'.1] at ha
  exact (Finset.mem_sdiff.1 ha).1

/-- The mean is the constant from which a function has the smallest mean square distance. -/
theorem sum_sub_mean_le {α : Type*} (s : Finset α) (p g : α → ℝ) (hs : 0 < ∑ x ∈ s, p x) (c : ℝ) :
    ∑ x ∈ s, p x * (g x - (∑ x ∈ s, p x * g x) / ∑ x ∈ s, p x) ^ 2 ≤
      ∑ x ∈ s, p x * (g x - c) ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (∑ x ∈ s, p x * g x) / ∑ x ∈ s, p x := ⟨_, rfl⟩
  have h₁ : ∑ x ∈ s, p x * g x = m * ∑ x ∈ s, p x := by
    rw [hm, div_mul_cancel₀ _ hs.ne']
  have h₂ : ∑ x ∈ s, p x * (g x - c) ^ 2 = ∑ x ∈ s, p x * (g x - m) ^ 2 +
      (2 * (m - c) * ∑ x ∈ s, p x * g x - (m ^ 2 - c ^ 2) * ∑ x ∈ s, p x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have h₃ := mul_nonneg hs.le (sq_nonneg (m - c))
  rw [← hm, h₂, h₁]
  linarith

theorem varOf_le_sum (f : Finset (Site d) → ℝ) (U : Finset (Site d)) (c : ℝ) :
    varOf β η Λ f U ≤
      ∑ V ∈ farSets η Λ U, prob β η Λ (symmDiff U V) * (f (symmDiff U V) - c) ^ 2 :=
  sum_sub_mean_le (farSets η Λ U) (fun V ↦ prob β η Λ (symmDiff U V)) (fun V ↦ f (symmDiff U V))
    (massOf_pos U) c

/-- **A given contour has probability at most `exp (-β * #Γ)`.** -/
theorem mass_contour_le (hd : 2 ≤ d) (hΛ : Escapes η Λ) (U : Finset (Site d))
    (Γ : Finset (Bond d)) :
    ∑ V ∈ (farSets η Λ U).filter (fun V ↦ Γ ∈ comps V), prob β η Λ (symmDiff U V) ≤
      Real.exp (-β * Γ.card) * massOf β η Λ U := by
  have h₁ : ∀ V ∈ (farSets η Λ U).filter (fun V ↦ Γ ∈ comps V), prob β η Λ (symmDiff U V) =
      Real.exp (-β * Γ.card) * prob β η Λ (symmDiff U (symmDiff V (fill Γ))) := by
    intro V hV
    have hV' := Finset.mem_filter.1 hV
    rw [prob_symmDiff hd hV'.1, prob_symmDiff hd (remove_mem hd hΛ hV'.1 hV'.2),
      card_remove hd hΛ (mem_farSets.1 hV'.1).1 hV'.2, Nat.cast_add, mul_add, Real.exp_add]
    ring
  rw [Finset.sum_congr rfl h₁, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hinj : Set.InjOn (fun V : Finset (Site d) ↦ symmDiff V (fill Γ))
      ((farSets η Λ U).filter fun V ↦ Γ ∈ comps V) := by
    intro V _ W _ e
    have e' : symmDiff V (fill Γ) = symmDiff W (fill Γ) := e
    rw [← symmDiff_twice V (fill Γ), e', symmDiff_twice]
  rw [← Finset.sum_image (f := fun V : Finset (Site d) ↦ prob β η Λ (symmDiff U V)) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun W hW ↦ ?_) fun _ _ _ ↦ (prob_pos _).le
  obtain ⟨V, hV, e⟩ := Finset.mem_image.1 hW
  have hV' := Finset.mem_filter.1 hV
  rw [← e]
  exact remove_mem hd hΛ hV'.1 hV'.2

/-- The mean number of the contours with more than `n` plaquettes. -/
theorem mass_long_le (hd : 2 ≤ d) (hβ : coldFrom d ≤ β) (hΛ : Escapes η Λ)
    (U : Finset (Site d)) (n : ℕ) :
    ∑ V ∈ farSets η Λ U, prob β η Λ (symmDiff U V) *
        (((comps V).filter fun Γ ↦ n < Γ.card).card : ℝ) ≤
      massOf β η Λ U * (Λ.card * Real.exp (-(β - coldFrom d) * n) / 16) := by
  have h₁ : ∀ V ∈ farSets η Λ U, prob β η Λ (symmDiff U V) *
      (((comps V).filter fun Γ ↦ n < Γ.card).card : ℝ) =
        ∑ Γ ∈ (contours Λ).filter (fun Γ ↦ n < Γ.card),
          if Γ ∈ comps V then prob β η Λ (symmDiff U V) else 0 := by
    intro V hV
    have e : ((contours Λ).filter fun Γ ↦ n < Γ.card).filter (fun Γ ↦ Γ ∈ comps V) =
        (comps V).filter fun Γ ↦ n < Γ.card := by
      refine Finset.ext fun Γ ↦ ?_
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦
        ⟨⟨comps_subset hd hΛ (mem_farSets.1 hV).1 h.1, h.2⟩, h.1⟩⟩
    rw [← Finset.sum_filter, e, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h₂ : ∀ Γ ∈ (contours Λ).filter (fun Γ ↦ n < Γ.card),
      ∑ V ∈ farSets η Λ U, (if Γ ∈ comps V then prob β η Λ (symmDiff U V) else 0) ≤
        massOf β η Λ U * Real.exp (-β * Γ.card) := by
    intro Γ _
    rw [← Finset.sum_filter, mul_comm]
    exact mass_contour_le hd hΛ U Γ
  calc ∑ V ∈ farSets η Λ U, prob β η Λ (symmDiff U V) *
        (((comps V).filter fun Γ ↦ n < Γ.card).card : ℝ)
      = ∑ V ∈ farSets η Λ U, ∑ Γ ∈ (contours Λ).filter (fun Γ ↦ n < Γ.card),
          if Γ ∈ comps V then prob β η Λ (symmDiff U V) else 0 := Finset.sum_congr rfl h₁
    _ = ∑ Γ ∈ (contours Λ).filter (fun Γ ↦ n < Γ.card), ∑ V ∈ farSets η Λ U,
          if Γ ∈ comps V then prob β η Λ (symmDiff U V) else 0 := Finset.sum_comm
    _ ≤ ∑ Γ ∈ (contours Λ).filter (fun Γ ↦ n < Γ.card),
          massOf β η Λ U * Real.exp (-β * Γ.card) := Finset.sum_le_sum h₂
    _ = massOf β η Λ U * ∑ Γ ∈ (contours Λ).filter (fun Γ ↦ n < Γ.card),
          Real.exp (-β * Γ.card) := (Finset.mul_sum _ _ _).symm
    _ ≤ massOf β η Λ U * (Λ.card * Real.exp (-(β - coldFrom d) * n) / 16) :=
        mul_le_mul_of_nonneg_left (sum_long_le (one_le_two.trans hd) hβ Λ n) (massOf_pos U).le

end Probability

/-! ## 4. The contours can be removed one at a time -/

section Removal

variable {β : ℝ} {η : Site d → ZMod 2} {Λ : Finset (Site d)}

/-- **A Poincaré inequality for the gas of contours.**  The contours are the objects of a birth and
death process: each one vanishes at rate one, and new ones appear with their weights as rates.  An
additional contour `Γ` prevents only the contours that touch it, and these have a small total
weight. -/
theorem varOf_le (hd : 2 ≤ d) (hβ : coldFrom d ≤ β) (hΛ : Escapes η Λ)
    (f : Finset (Site d) → ℝ) (U : Finset (Site d)) :
    varOf β η Λ f U ≤ 2 * ∑ V ∈ farSets η Λ U, ∑ Γ ∈ comps V, prob β η Λ (symmDiff U V) *
      (f (symmDiff U V) - f (symmDiff U (symmDiff V (fill Γ)))) ^ 2 := by
  classical
  have hd1 : 1 ≤ d := one_le_two.trans hd
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  -- the contours that may occur
  obtain ⟨C, hC⟩ : ∃ C : Finset (Finset (Bond d)), ∀ Γ, Γ ∈ C ↔
      Γ ∈ contours Λ ∧ Far (bd (spins η U)) Γ :=
    ⟨(contours Λ).filter fun Γ ↦ Far (bd (spins η U)) Γ, fun _ ↦ Finset.mem_filter⟩
  have hcC : ∀ V ∈ farSets η Λ U, comps V ⊆ C := fun V hV Γ hΓ ↦
    (hC Γ).2 ⟨comps_subset hd hΛ (mem_farSets.1 hV).1 hΓ, far_comps (mem_farSets.1 hV).2 hΓ⟩
  -- the contours of a state, as elements of the type of the contours
  obtain ⟨P, hP⟩ : ∃ P : {V // V ∈ farSets η Λ U} → Finset {Γ // Γ ∈ C},
      ∀ x a, a ∈ P x ↔ a.1 ∈ comps x.1 :=
    ⟨fun x ↦ Finset.univ.filter fun a ↦ a.1 ∈ comps x.1, fun x a ↦ by simp⟩
  obtain ⟨n, hn⟩ : ∃ n : {V // V ∈ farSets η Λ U} → {Γ // Γ ∈ C} → ℕ,
      ∀ x, n x = FiniteMarkov.ind (P x) := ⟨fun x ↦ FiniteMarkov.ind (P x), fun _ ↦ rfl⟩
  have hn1 : ∀ x a, a.1 ∈ comps x.1 → n x a = 1 := by
    intro x a ha
    rw [hn x]
    exact ite_eq_left ((hP x a).2 ha)
  have hn0 : ∀ x a, a.1 ∉ comps x.1 → n x a = 0 := by
    intro x a ha
    rw [hn x]
    exact ite_eq_right fun h ↦ ha ((hP x a).1 h)
  have hstep : ∀ x y a, n x = n y + Pi.single a 1 ↔
      a.1 ∉ comps y.1 ∧ comps x.1 = insert a.1 (comps y.1) := by
    intro x y a
    rw [hn, hn, FiniteMarkov.ind_eq_iff, hP]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ Finset.ext fun Γ ↦ ?_, fun h ↦ Finset.ext fun c ↦ ?_⟩
    · rw [Finset.mem_insert]
      constructor
      · intro hΓ
        have h₁ : (⟨Γ, hcC _ x.2 hΓ⟩ : {Γ // Γ ∈ C}) ∈ P x := (hP _ _).2 hΓ
        rw [h] at h₁
        rcases Finset.mem_insert.1 h₁ with e | h₂
        · exact Or.inl (congrArg Subtype.val e)
        · exact Or.inr ((hP _ _).1 h₂)
      · rintro (e | hΓ)
        · have h₁ : a ∈ P x := by
            rw [h]
            exact Finset.mem_insert_self _ _
          rw [e]
          exact (hP _ _).1 h₁
        · have h₁ : (⟨Γ, hcC _ y.2 hΓ⟩ : {Γ // Γ ∈ C}) ∈ P x := by
            rw [h]
            exact Finset.mem_insert_of_mem ((hP _ _).2 hΓ)
          exact (hP _ _).1 h₁
    · rw [hP, h, Finset.mem_insert, Finset.mem_insert, hP, Subtype.ext_iff]
  have hinj : Function.Injective n := by
    intro x y h
    rw [hn, hn] at h
    have h₁ : P x = P y := FiniteMarkov.ind_injective h
    refine Subtype.ext (comps_injective hd1 (Finset.ext fun Γ ↦ ⟨fun hΓ ↦ ?_, fun hΓ ↦ ?_⟩))
    · have h₂ : (⟨Γ, hcC _ x.2 hΓ⟩ : {Γ // Γ ∈ C}) ∈ P x := (hP _ _).2 hΓ
      rw [h₁] at h₂
      exact (hP _ _).1 h₂
    · have h₂ : (⟨Γ, hcC _ y.2 hΓ⟩ : {Γ // Γ ∈ C}) ∈ P y := (hP _ _).2 hΓ
      rw [← h₁] at h₂
      exact (hP _ _).1 h₂
  -- removing a contour
  have hrem : ∀ x a, a.1 ∈ comps x.1 → ∃ y : {V // V ∈ farSets η Λ U},
      y.1 = symmDiff x.1 (fill a.1) ∧ n x = n y + Pi.single a 1 := by
    intro x a ha
    refine ⟨⟨symmDiff x.1 (fill a.1), remove_mem hd hΛ x.2 ha⟩, rfl, (hstep _ _ _).2 ?_⟩
    have h₁ : comps (symmDiff x.1 (fill a.1)) = (comps x.1).erase a.1 :=
      (remove hd hΛ (mem_farSets.1 x.2).1 ha).2.1
    have h₂ : a.1 ∉ comps (symmDiff x.1 (fill a.1)) ∧
        comps x.1 = insert a.1 (comps (symmDiff x.1 (fill a.1))) := by
      rw [h₁]
      exact ⟨Finset.notMem_erase _ _, (Finset.insert_erase ha).symm⟩
    exact h₂
  have hdown : ∀ x a, n x a ≠ 0 → ∃ y, n x = n y + Pi.single a 1 := by
    intro x a ha
    have ha' : a.1 ∈ comps x.1 := by
      by_contra h
      exact ha (hn0 x a h)
    obtain ⟨y, _, hy⟩ := hrem x a ha'
    exact ⟨y, hy⟩
  -- the probability, the rates and the sizes
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = massOf β η Λ U := ⟨_, rfl⟩
  have hM0 : 0 < M := by
    rw [hM]
    exact massOf_pos U
  obtain ⟨μ, hμ⟩ : ∃ μ : {V // V ∈ farSets η Λ U} → ℝ,
      ∀ x, μ x = prob β η Λ (symmDiff U x.1) / M := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : {V // V ∈ farSets η Λ U} → ℝ, ∀ x, F x = f (symmDiff U x.1) :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : {V // V ∈ farSets η Λ U} → {Γ // Γ ∈ C} → ℝ, ∀ y a, r y a =
      if a.1 ∉ comps y.1 ∧ ∀ Γ ∈ comps y.1, ¬ Touch a.1 Γ then Real.exp (-β * a.1.card) else 0 :=
    ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨size, hsz⟩ : ∃ size : {Γ // Γ ∈ C} → ℝ, ∀ a, size a = a.1.card := ⟨_, fun _ ↦ rfl⟩
  have hμ0 : ∀ x, 0 < μ x := by
    intro x
    rw [hμ x]
    exact div_pos (prob_pos _) hM0
  have hμ1 : FiniteMarkov.IsProbability μ := by
    refine ⟨fun x ↦ (hμ0 x).le, ?_⟩
    have h₁ : ∑ x : {V // V ∈ farSets η Λ U}, prob β η Λ (symmDiff U x.1) / M =
        ∑ V ∈ farSets η Λ U, prob β η Λ (symmDiff U V) / M :=
      Finset.sum_coe_sort (farSets η Λ U) fun V ↦ prob β η Λ (symmDiff U V) / M
    rw [Finset.sum_congr rfl fun x _ ↦ hμ x, h₁, ← Finset.sum_div, hM]
    exact div_self (massOf_pos U).ne'
  have hadd : ∀ x y : {V // V ∈ farSets η Λ U}, ∀ Γ, Γ ∉ comps y.1 →
      comps x.1 = insert Γ (comps y.1) →
      prob β η Λ (symmDiff U x.1) = prob β η Λ (symmDiff U y.1) * Real.exp (-β * Γ.card) := by
    intro x y Γ hΓ hx
    rw [prob_symmDiff hd x.2, prob_symmDiff hd y.2, card_bdry hd x.1, card_bdry hd y.1, hx,
      Finset.sum_insert hΓ, Nat.cast_add, mul_add, Real.exp_add]
    ring
  have hrev : ∀ x y a, n x = n y + Pi.single a 1 → μ y * r y a = μ x * n x a := by
    intro x y a hxy
    obtain ⟨ha, hx⟩ := (hstep x y a).1 hxy
    have hax : a.1 ∈ comps x.1 := by
      rw [hx]
      exact Finset.mem_insert_self _ _
    have h₁ : r y a = Real.exp (-β * a.1.card) := by
      rw [hr y a]
      refine ite_eq_left ⟨ha, fun Γ hΓ ↦ comps_apart hax ?_ fun e ↦ ha ?_⟩
      · rw [hx]
        exact Finset.mem_insert_of_mem hΓ
      · rw [e]
        exact hΓ
    rw [h₁, hn1 x a hax, hμ, hμ, hadd x y a.1 ha hx, Nat.cast_one]
    ring
  have hr0 : ∀ y a, (∀ x, n x ≠ n y + Pi.single a 1) → r y a = 0 := by
    intro y a h
    rw [hr y a]
    refine ite_eq_right ?_
    rintro ⟨ha, hat⟩
    obtain ⟨V, hVΛ, hVfar, hV⟩ := exists_family hd hΛ (g := bd (spins η U))
      (X := insert a.1 (comps y.1))
      (fun Γ hΓ ↦ by
        rcases Finset.mem_insert.1 hΓ with e | hΓ'
        · rw [e]
          exact (hC _).1 a.2
        · exact (hC _).1 (hcC _ y.2 hΓ'))
      (fun Γ hΓ Γ' hΓ' hne ↦ by
        rcases Finset.mem_insert.1 hΓ with e | h₁
        · rcases Finset.mem_insert.1 hΓ' with e' | h₁'
          · exact absurd (e.trans e'.symm) hne
          · rw [e]
            exact hat Γ' h₁'
        · rcases Finset.mem_insert.1 hΓ' with e' | h₁'
          · rw [e']
            exact fun ht ↦ hat Γ h₁ (touch_symm _ _ ht)
          · exact comps_apart h₁ h₁' hne)
    exact h ⟨V, mem_farSets.2 ⟨hVΛ, hVfar⟩⟩ ((hstep _ _ _).2 ⟨ha, hV⟩)
  have hsize : ∀ a, 0 < size a := by
    intro a
    rw [hsz a]
    exact Nat.cast_pos.2 (Finset.card_pos.2 (mem_contours.1 ((hC _).1 a.2).1).2.1)
  -- an additional contour changes the rates only little
  have hκ : ∀ x y b, n x = n y + Pi.single b 1 →
      ∑ a, size a * |r x a - r y a| ≤ (1 - 1 / 2) * size b := by
    intro x y b hxy
    obtain ⟨_, hx⟩ := (hstep x y b).1 hxy
    have hbne : b.1.Nonempty := (mem_contours.1 ((hC _).1 b.2).1).2.1
    have h₁ : ∀ a : {Γ // Γ ∈ C}, size a * |r x a - r y a| ≤
        if Touch b.1 a.1 then (a.1.card : ℝ) * Real.exp (-β * a.1.card) else 0 := by
      intro a
      have hbound : ∀ z, 0 ≤ r z a ∧ r z a ≤ Real.exp (-β * a.1.card) := by
        intro z
        rw [hr z a]
        split_ifs
        · exact ⟨(Real.exp_pos _).le, le_rfl⟩
        · exact ⟨le_rfl, (Real.exp_pos _).le⟩
      obtain ⟨hx₁, hx₂⟩ := hbound x
      obtain ⟨hy₁, hy₂⟩ := hbound y
      rw [hsz a]
      by_cases ht : Touch b.1 a.1
      · rw [ite_eq_left ht]
        refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (Nat.cast_nonneg _)
        · linarith
        · linarith
      · rw [ite_eq_right ht]
        have hne : a.1 ≠ b.1 := by
          intro e
          rw [e] at ht
          exact ht (touch_self hd hbne)
        have e : r x a = r y a := by
          rw [hr x a, hr y a]
          refine if_congr ?_ rfl rfl
          rw [hx]
          constructor
          · rintro ⟨h₂, h₃⟩
            exact ⟨fun h ↦ h₂ (Finset.mem_insert_of_mem h), fun Γ hΓ ↦
              h₃ Γ (Finset.mem_insert_of_mem hΓ)⟩
          · rintro ⟨h₂, h₃⟩
            refine ⟨fun h ↦ (Finset.mem_insert.1 h).elim hne h₂, fun Γ hΓ ↦ ?_⟩
            rcases Finset.mem_insert.1 hΓ with e' | hΓ'
            · rw [e']
              exact fun h ↦ ht (touch_symm _ _ h)
            · exact h₃ Γ hΓ'
        rw [e, sub_self, abs_zero, mul_zero]
    have h₂ : ∑ a : {Γ // Γ ∈ C},
        (if Touch b.1 a.1 then (a.1.card : ℝ) * Real.exp (-β * a.1.card) else 0) =
          ∑ Γ ∈ C.filter (fun Γ ↦ Touch b.1 Γ), (Γ.card : ℝ) * Real.exp (-β * Γ.card) := by
      rw [Finset.sum_filter]
      exact Finset.sum_coe_sort C fun Γ ↦
        if Touch b.1 Γ then (Γ.card : ℝ) * Real.exp (-β * Γ.card) else 0
    have h₃ := sum_touch_le hd1 hβ (S := C)
      (fun Γ hΓ ↦ (mem_contours.1 ((hC Γ).1 hΓ).1).2.2) b.1
    have h₄ : (b.1.card : ℝ) / (4 * d) ≤ (1 - 1 / 2) * b.1.card := by
      have h₅ := mul_nonneg (Nat.cast_nonneg (α := ℝ) b.1.card) (sub_nonneg.2 hd0)
      have h₆ := Nat.cast_nonneg (α := ℝ) b.1.card
      rw [div_le_iff₀ (by linarith)]
      linarith
    rw [hsz b]
    refine (Finset.sum_le_sum fun a _ ↦ h₁ a).trans ?_
    rw [h₂]
    exact h₃.trans h₄
  have key := FiniteMarkov.variance_le_of_birthDeath hinj hdown hμ1 hμ0 hrev hr0 hsize hκ F
  -- the energy of the birth and death process
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ V ∈ farSets η Λ U, ∑ Γ ∈ comps V, prob β η Λ (symmDiff U V) *
    (f (symmDiff U V) - f (symmDiff U (symmDiff V (fill Γ)))) ^ 2 := ⟨_, rfl⟩
  have hright : 1 / 2 * FiniteMarkov.variance μ F ≤ ∑ x : {V // V ∈ farSets η Λ U},
      ∑ a : {Γ // Γ ∈ C}, if a.1 ∈ comps x.1 then prob β η Λ (symmDiff U x.1) *
        (f (symmDiff U x.1) - f (symmDiff U (symmDiff x.1 (fill a.1)))) ^ 2 / M else 0 := by
    refine key.trans (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun a _ ↦ ?_)
    by_cases ha : a.1 ∈ comps x.1
    · rw [ite_eq_left ha]
      obtain ⟨y₀, hy₀, hxy₀⟩ := hrem x a ha
      rw [Finset.sum_eq_single y₀]
      · rw [ite_eq_left hxy₀, hn1 x a ha, hμ, hF, hF, hy₀, Nat.cast_one]
        refine le_of_eq ?_
        ring
      · intro y _ hy
        rw [ite_eq_right]
        intro hxy
        exact hy (hinj (add_right_cancel (hxy.symm.trans hxy₀)))
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right ha]
      refine le_of_eq (Finset.sum_eq_zero fun y _ ↦ ?_)
      rw [ite_eq_right]
      intro hxy
      refine ha ?_
      rw [((hstep x y a).1 hxy).2]
      exact Finset.mem_insert_self _ _
  have hsum : ∑ x : {V // V ∈ farSets η Λ U}, ∑ a : {Γ // Γ ∈ C},
      (if a.1 ∈ comps x.1 then prob β η Λ (symmDiff U x.1) *
        (f (symmDiff U x.1) - f (symmDiff U (symmDiff x.1 (fill a.1)))) ^ 2 / M else 0) =
          S / M := by
    have h₁ : ∀ V ∈ farSets η Λ U, ∑ a : {Γ // Γ ∈ C}, (if a.1 ∈ comps V then
        prob β η Λ (symmDiff U V) * (f (symmDiff U V) -
          f (symmDiff U (symmDiff V (fill a.1)))) ^ 2 / M else 0) =
        (∑ Γ ∈ comps V, prob β η Λ (symmDiff U V) *
          (f (symmDiff U V) - f (symmDiff U (symmDiff V (fill Γ)))) ^ 2) / M := by
      intro V hV
      have h₂ : ∑ a : {Γ // Γ ∈ C}, (if a.1 ∈ comps V then prob β η Λ (symmDiff U V) *
          (f (symmDiff U V) - f (symmDiff U (symmDiff V (fill a.1)))) ^ 2 / M else 0) =
          ∑ Γ ∈ C, if Γ ∈ comps V then prob β η Λ (symmDiff U V) *
            (f (symmDiff U V) - f (symmDiff U (symmDiff V (fill Γ)))) ^ 2 / M else 0 :=
        Finset.sum_coe_sort C fun Γ ↦ if Γ ∈ comps V then prob β η Λ (symmDiff U V) *
          (f (symmDiff U V) - f (symmDiff U (symmDiff V (fill Γ)))) ^ 2 / M else 0
      rw [h₂, Finset.sum_ite_mem, Finset.inter_eq_right.2 (hcC V hV), Finset.sum_div]
    have h₃ : ∑ x : {V // V ∈ farSets η Λ U}, ∑ a : {Γ // Γ ∈ C},
        (if a.1 ∈ comps x.1 then prob β η Λ (symmDiff U x.1) *
          (f (symmDiff U x.1) - f (symmDiff U (symmDiff x.1 (fill a.1)))) ^ 2 / M else 0) =
        ∑ V ∈ farSets η Λ U, ∑ a : {Γ // Γ ∈ C}, if a.1 ∈ comps V then
          prob β η Λ (symmDiff U V) * (f (symmDiff U V) -
            f (symmDiff U (symmDiff V (fill a.1)))) ^ 2 / M else 0 :=
      Finset.sum_coe_sort (farSets η Λ U) fun V ↦ ∑ a : {Γ // Γ ∈ C}, if a.1 ∈ comps V then
        prob β η Λ (symmDiff U V) * (f (symmDiff U V) -
          f (symmDiff U (symmDiff V (fill a.1)))) ^ 2 / M else 0
    rw [h₃, Finset.sum_congr rfl h₁, ← Finset.sum_div, hS]
  -- the variance
  have hmean : FiniteMarkov.mean μ F = meanOf β η Λ f U := by
    have h₁ : ∑ x : {V // V ∈ farSets η Λ U}, prob β η Λ (symmDiff U x.1) *
        f (symmDiff U x.1) / M = ∑ V ∈ farSets η Λ U, prob β η Λ (symmDiff U V) *
          f (symmDiff U V) / M :=
      Finset.sum_coe_sort (farSets η Λ U) fun V ↦
        prob β η Λ (symmDiff U V) * f (symmDiff U V) / M
    unfold FiniteMarkov.mean meanOf
    rw [← hM, Finset.sum_div, ← h₁]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hμ, hF]
    ring
  have hvar : FiniteMarkov.variance μ F = varOf β η Λ f U / M := by
    have h₁ : ∑ x : {V // V ∈ farSets η Λ U}, prob β η Λ (symmDiff U x.1) *
        (f (symmDiff U x.1) - meanOf β η Λ f U) ^ 2 / M =
          ∑ V ∈ farSets η Λ U, prob β η Λ (symmDiff U V) *
            (f (symmDiff U V) - meanOf β η Λ f U) ^ 2 / M :=
      Finset.sum_coe_sort (farSets η Λ U) fun V ↦
        prob β η Λ (symmDiff U V) * (f (symmDiff U V) - meanOf β η Λ f U) ^ 2 / M
    unfold FiniteMarkov.variance varOf
    rw [hmean, Finset.sum_div, ← h₁]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hμ, hF]
    ring
  rw [hsum, hvar] at hright
  have h₁ := mul_le_mul_of_nonneg_right hright hM0.le
  rw [mul_assoc, div_mul_cancel₀ _ hM0.ne', div_mul_cancel₀ _ hM0.ne'] at h₁
  rw [← hS]
  linarith

/-- **Only short contours have to be removed.**  The contours with more than `n` plaquettes cost an
error. -/
theorem varOf_le_cut (hd : 2 ≤ d) (hβ : coldFrom d ≤ β) (hΛ : Escapes η Λ)
    {f : Finset (Site d) → ℝ} {a b : ℝ} (hf : ∀ W ⊆ Λ, a ≤ f W ∧ f W ≤ b)
    {U : Finset (Site d)} (hU : U ⊆ Λ) (n : ℕ) :
    varOf β η Λ f U ≤ 4 * ∑ V ∈ farSets η Λ U, ∑ Γ ∈ (comps V).filter (fun Γ ↦ Γ.card ≤ n),
        prob β η Λ (symmDiff U V) *
          (f (symmDiff U V) - f (symmDiff U (symmDiff V (fill Γ)))) ^ 2 +
      massOf β η Λ U * (Λ.card * Real.exp (-(β - coldFrom d) * n)) * (b - a) ^ 2 := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset (Site d) → ℝ,
      ∀ V, T V = (((comps V).filter fun Γ ↦ n < Γ.card).card : ℝ) := ⟨_, fun _ ↦ rfl⟩
  have hT0 : ∀ V, 0 ≤ T V := by
    intro V
    rw [hT V]
    exact Nat.cast_nonneg _
  have hT1 : ∀ V, (∃ Γ ∈ comps V, n < Γ.card) → 1 ≤ T V := by
    rintro V ⟨Γ, hΓ, h⟩
    have h₁ : 0 < ((comps V).filter fun Γ ↦ n < Γ.card).card :=
      Finset.card_pos.2 ⟨Γ, Finset.mem_filter.2 ⟨hΓ, h⟩⟩
    rw [hT V]
    exact Nat.one_le_cast.2 h₁
  have hUV : ∀ V ∈ farSets η Λ U, symmDiff U V ⊆ Λ := fun V hV ↦
    symmDiff_subset hU (mem_farSets.1 hV).1
  -- the function `k` is constant on the configurations with a long contour
  obtain ⟨k, hk⟩ : ∃ k : Finset (Site d) → ℝ,
      ∀ W, k W = if ∃ Γ ∈ comps (symmDiff U W), n < Γ.card then a else f W := ⟨_, fun _ ↦ rfl⟩
  have hkgood : ∀ V, (¬ ∃ Γ ∈ comps V, n < Γ.card) → k (symmDiff U V) = f (symmDiff U V) := by
    intro V h
    rw [hk]
    refine ite_eq_right ?_
    rwa [symmDiff_symmDiff_cancel_left]
  have hkbad : ∀ V, (∃ Γ ∈ comps V, n < Γ.card) → k (symmDiff U V) = a := by
    intro V h
    rw [hk]
    refine ite_eq_left ?_
    rwa [symmDiff_symmDiff_cancel_left]
  have hkb : ∀ V ∈ farSets η Λ U, a ≤ k (symmDiff U V) ∧ k (symmDiff U V) ≤ b := by
    intro V hV
    have h₁ := hf _ (hUV V hV)
    by_cases h : ∃ Γ ∈ comps V, n < Γ.card
    · rw [hkbad V h]
      exact ⟨le_rfl, h₁.1.trans h₁.2⟩
    · rw [hkgood V h]
      exact h₁
  have hsq : ∀ x y : ℝ, a ≤ x ∧ x ≤ b → a ≤ y ∧ y ≤ b → (x - y) ^ 2 ≤ (b - a) ^ 2 := by
    intro x y hx hy
    exact sq_le_sq' (by linarith [hx.1, hy.2]) (by linarith [hx.2, hy.1])
  -- `f` and `k` differ only on configurations with a long contour
  have h₁ : varOf β η Λ f U ≤ 2 * varOf β η Λ k U +
      2 * ∑ V ∈ farSets η Λ U, prob β η Λ (symmDiff U V) * T V * (b - a) ^ 2 := by
    refine (varOf_le_sum f U (meanOf β η Λ k U)).trans ?_
    unfold varOf
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun V hV ↦ ?_
    have hp := (prob_pos (β := β) (η := η) (Λ := Λ) (symmDiff U V)).le
    by_cases h : ∃ Γ ∈ comps V, n < Γ.card
    · have h₂ : (f (symmDiff U V) - k (symmDiff U V)) ^ 2 ≤ T V * (b - a) ^ 2 :=
        (hsq _ _ (hf _ (hUV V hV)) (hkb V hV)).trans
          (le_mul_of_one_le_left (sq_nonneg _) (hT1 V h))
      have h₃ : (f (symmDiff U V) - meanOf β η Λ k U) ^ 2 ≤
          2 * (k (symmDiff U V) - meanOf β η Λ k U) ^ 2 + 2 * (T V * (b - a) ^ 2) := by
        have h₄ := sq_nonneg (f (symmDiff U V) - k (symmDiff U V) -
          (k (symmDiff U V) - meanOf β η Λ k U))
        nlinarith [h₂, h₄]
      have h₅ := mul_le_mul_of_nonneg_left h₃ hp
      linarith
    · rw [hkgood V h]
      have h₂ := mul_nonneg hp (sq_nonneg (f (symmDiff U V) - meanOf β η Λ k U))
      have h₃ := mul_nonneg (mul_nonneg hp (hT0 V)) (sq_nonneg (b - a))
      linarith
  -- removing one contour changes `k` only little
  have h₂ : ∑ V ∈ farSets η Λ U, ∑ Γ ∈ comps V, prob β η Λ (symmDiff U V) *
      (k (symmDiff U V) - k (symmDiff U (symmDiff V (fill Γ)))) ^ 2 ≤
      ∑ V ∈ farSets η Λ U, ∑ Γ ∈ (comps V).filter (fun Γ ↦ Γ.card ≤ n),
        prob β η Λ (symmDiff U V) *
          (f (symmDiff U V) - f (symmDiff U (symmDiff V (fill Γ)))) ^ 2 +
        ∑ V ∈ farSets η Λ U, prob β η Λ (symmDiff U V) * T V * (b - a) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun V hV ↦ ?_
    have hp := (prob_pos (β := β) (η := η) (Λ := Λ) (symmDiff U V)).le
    have h₃ : prob β η Λ (symmDiff U V) * T V * (b - a) ^ 2 =
        ∑ Γ ∈ comps V, if n < Γ.card then prob β η Λ (symmDiff U V) * (b - a) ^ 2 else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hT V]
      ring
    rw [h₃, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun Γ hΓ ↦ ?_
    have hV' := remove_mem hd hΛ hV hΓ
    have hc := (remove hd hΛ (mem_farSets.1 hV).1 hΓ).2.1
    by_cases hn : n < Γ.card
    · rw [ite_eq_right (not_le.2 hn), ite_eq_left hn, zero_add]
      exact mul_le_mul_of_nonneg_left (hsq _ _ (hkb V hV) (hkb _ hV')) hp
    · rw [ite_eq_left (not_lt.1 hn), ite_eq_right hn, add_zero]
      by_cases h : ∃ Γ' ∈ comps V, n < Γ'.card
      · obtain ⟨Γ', hΓ', h'⟩ := h
        have hne : Γ' ≠ Γ := by
          intro e
          rw [e] at h'
          exact hn h'
        have hmem : Γ' ∈ comps (symmDiff V (fill Γ)) := by
          rw [hc]
          exact Finset.mem_erase.2 ⟨hne, hΓ'⟩
        rw [hkbad V ⟨Γ', hΓ', h'⟩, hkbad _ ⟨Γ', hmem, h'⟩, sub_self]
        have h₄ := mul_nonneg hp
          (sq_nonneg (f (symmDiff U V) - f (symmDiff U (symmDiff V (fill Γ)))))
        have h₅ : prob β η Λ (symmDiff U V) * (0 : ℝ) ^ 2 = 0 := by ring
        rw [h₅]
        exact h₄
      · have h' : ¬ ∃ Γ' ∈ comps (symmDiff V (fill Γ)), n < Γ'.card := by
          rintro ⟨Γ', hΓ', h''⟩
          rw [hc] at hΓ'
          exact h ⟨Γ', Finset.mem_of_mem_erase hΓ', h''⟩
        rw [hkgood V h, hkgood _ h']
  -- the mean number of long contours
  have h₃ : ∑ V ∈ farSets η Λ U, prob β η Λ (symmDiff U V) * T V * (b - a) ^ 2 ≤
      massOf β η Λ U * (Λ.card * Real.exp (-(β - coldFrom d) * n) / 16) * (b - a) ^ 2 := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun V _ ↦ ?_)) (mass_long_le hd hβ hΛ U n)
    rw [hT V]
  have h₄ := varOf_le hd hβ hΛ k U
  have h₅ : 0 ≤ massOf β η Λ U * (Λ.card * Real.exp (-(β - coldFrom d) * n)) * (b - a) ^ 2 :=
    mul_nonneg (mul_nonneg (massOf_pos U).le
      (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)) (sq_nonneg _)
  have h₆ : massOf β η Λ U * (Λ.card * Real.exp (-(β - coldFrom d) * n) / 16) * (b - a) ^ 2 =
      massOf β η Λ U * (Λ.card * Real.exp (-(β - coldFrom d) * n)) * (b - a) ^ 2 / 16 := by ring
  rw [h₆] at h₃
  linarith

end Removal

/-! ## 5. Building up a set site by site -/

section Peeling

/-- `V'` is a part of `V` and contains with a site also the sites of `V` below it, in the order
given by all coordinates. -/
def Lower (V' V : Finset (Site d)) : Prop :=
  V' ⊆ V ∧ ∀ u ∈ V, ∀ u' ∈ V', u ≤ u' → u ∈ V'

theorem single_one_nonneg (i : Fin d) : (0 : Site d) ≤ Pi.single i 1 := by
  intro j
  rw [Pi.single_apply]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- A line that starts in `V` leaves `V`. -/
theorem exists_exit {V : Finset (Site d)} {u : Site d} (hu : u ∈ V) (i : Fin d) :
    ∃ k : ℕ, (u + (Pi.single i (k : ℤ) : Site d), i) ∈ bdry V := by
  by_contra hcon
  rw [not_exists] at hcon
  obtain ⟨R, _, hR⟩ := exists_bound V
  obtain ⟨n, hn⟩ := exists_large R (u i)
  have h₁ : ind V u = ind V (u + (Pi.single i (n : ℤ) : Site d)) := by
    refine const_line (φ := ind V) (k := i) (x := u) (fun m ↦ eq_of_add_eq_zero ?_) n
    by_contra h
    exact hcon m (mem_bdry.2 h)
  have h₂ : u + (Pi.single i (n : ℤ) : Site d) ∉ V := by
    intro h
    have h₃ := (le_abs_self _).trans (hR _ h i)
    rw [add_single_same] at h₃
    exact absurd hn (not_lt.2 h₃)
  rw [ind_of_mem hu, ind_of_notMem h₂] at h₁
  exact one_ne h₁

/-- **The boundary of a lower part has at most twice as many plaquettes as the boundary of the whole
set.**  A plaquette between the lower part and the rest is followed, on the line through it, by a
plaquette in the boundary of the whole set, and each line meets only one such plaquette. -/
theorem card_bdry_le {V V' : Finset (Site d)} (h : Lower V' V) :
    (bdry V').card ≤ 2 * (bdry V).card := by
  classical
  obtain ⟨hsub, hlow⟩ := h
  have hB : ∀ b ∈ bdry V' \ bdry V, b.1 ∈ V' ∧ b.1 + (Pi.single b.2 1 : Site d) ∈ V ∧
      b.1 + (Pi.single b.2 1 : Site d) ∉ V' := by
    intro b hb
    have hb' := Finset.mem_sdiff.1 hb
    have h₁ : bd (ind V') b ≠ 0 := mem_bdry.1 hb'.1
    have h₂ : ind V b.1 = ind V (b.1 + (Pi.single b.2 1 : Site d)) := by
      refine eq_of_add_eq_zero ?_
      by_contra h₃
      exact hb'.2 (mem_bdry.2 h₃)
    have h₃ : ¬ (b.1 ∈ V' ∧ b.1 + (Pi.single b.2 1 : Site d) ∈ V') := by
      rintro ⟨h₄, h₅⟩
      refine h₁ ?_
      unfold bd
      rw [ind_of_mem h₄, ind_of_mem h₅]
      decide
    have h₄ : b.1 ∈ V' := by
      rcases mem_or_mem hb'.1 with h₄ | h₄
      · exact h₄
      · have h₅ : ind V b.1 ≠ 0 := by
          rw [h₂]
          exact ind_ne_zero.2 (hsub h₄)
        exact hlow _ (ind_ne_zero.1 h₅) _ h₄ (le_add_of_nonneg_right (single_one_nonneg b.2))
    have h₅ : ind V (b.1 + (Pi.single b.2 1 : Site d)) ≠ 0 := by
      rw [← h₂]
      exact ind_ne_zero.2 (hsub h₄)
    exact ⟨h₄, ind_ne_zero.1 h₅, fun h₆ ↦ h₃ ⟨h₄, h₆⟩⟩
  have hk : ∀ b : Bond d, ∃ k : ℕ, b ∈ bdry V' \ bdry V →
      (b.1 + (Pi.single b.2 1 : Site d) + (Pi.single b.2 (k : ℤ) : Site d), b.2) ∈ bdry V := by
    intro b
    by_cases hb : b ∈ bdry V' \ bdry V
    · obtain ⟨k, hk⟩ := exists_exit (hB b hb).2.1 b.2
      exact ⟨k, fun _ ↦ hk⟩
    · exact ⟨0, fun h' ↦ absurd h' hb⟩
  choose k hk using hk
  have key : ∀ b ∈ bdry V' \ bdry V, ∀ b' ∈ bdry V' \ bdry V, b.2 = b'.2 →
      b.1 + (Pi.single b.2 1 : Site d) + (Pi.single b.2 (k b : ℤ) : Site d) =
        b'.1 + (Pi.single b'.2 1 : Site d) + (Pi.single b'.2 (k b' : ℤ) : Site d) →
      k b' ≤ k b := by
    intro b hb b' hb' h₁ h₂
    by_contra h₃
    refine (hB b' hb').2.2 (hlow _ (hB b' hb').2.1 _ (hB b hb).1 fun j ↦ ?_)
    have h₄ := congrFun h₂ j
    rw [← h₁] at h₄ ⊢
    by_cases hj : j = b.2
    · rw [hj] at h₄ ⊢
      rw [add_single_same, add_single_same, add_single_same, add_single_same] at h₄
      rw [add_single_same]
      have h₅ : b'.1 b.2 + 1 ≤ b.1 b.2 := by omega
      exact h₅
    · rw [add_single_ne _ hj, add_single_ne _ hj, add_single_ne _ hj, add_single_ne _ hj] at h₄
      rw [add_single_ne _ hj]
      exact h₄.ge
  have hcard : (bdry V' \ bdry V).card ≤ (bdry V).card := by
    refine Finset.card_le_card_of_injOn (fun b ↦
      (b.1 + (Pi.single b.2 1 : Site d) + (Pi.single b.2 (k b : ℤ) : Site d), b.2))
      (fun b hb ↦ Finset.mem_coe.2 (hk b (Finset.mem_coe.1 hb))) ?_
    intro b hb b' hb' e
    have h₁ : b.2 = b'.2 := (Prod.ext_iff.1 e).2
    have h₂ : b.1 + (Pi.single b.2 1 : Site d) + (Pi.single b.2 (k b : ℤ) : Site d) =
        b'.1 + (Pi.single b'.2 1 : Site d) + (Pi.single b'.2 (k b' : ℤ) : Site d) :=
      congrArg Prod.fst e
    have h₃ := key b (Finset.mem_coe.1 hb) b' (Finset.mem_coe.1 hb') h₁ h₂
    have h₄ := key b' (Finset.mem_coe.1 hb') b (Finset.mem_coe.1 hb) h₁.symm h₂.symm
    have h₅ : k b = k b' := le_antisymm h₄ h₃
    rw [h₁, h₅] at h₂
    exact Prod.ext (add_right_cancel (add_right_cancel h₂)) h₁
  have h₁ : (bdry V').card ≤ (bdry V' \ bdry V).card + (bdry V).card :=
    Finset.card_le_card_sdiff_add_card
  omega

/-- **The sites of `V` can be ordered in such a way that each beginning is a lower part.** -/
theorem exists_peeling (m : ℕ) : ∀ V : Finset (Site d), V.card = m → ∃ v : ℕ → Site d,
    (Finset.range m).image v = V ∧ Set.InjOn v (Finset.range m) ∧
      ∀ j ≤ m, Lower ((Finset.range j).image v) V := by
  classical
  induction m with
  | zero =>
    intro V hV
    rw [Finset.card_eq_zero] at hV
    refine ⟨fun _ ↦ 0, ?_, fun a ha ↦ ?_, fun j hj ↦ ?_⟩
    · rw [hV, Finset.range_zero, Finset.image_empty]
    · exact absurd (Finset.mem_range.1 (Finset.mem_coe.1 ha)) (Nat.not_lt_zero a)
    · rw [Nat.le_zero.1 hj, hV, Finset.range_zero, Finset.image_empty]
      exact ⟨Finset.Subset.refl _, fun u hu ↦ absurd hu (Finset.notMem_empty u)⟩
  | succ m ih =>
    intro V hV
    have hne : V.Nonempty := Finset.card_pos.1 (by omega)
    -- the last site has the largest sum of coordinates
    obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image V (fun x ↦ ∑ j, x j) hne
    have hxmax : ∀ u ∈ V, x ≤ u → u = x := by
      intro u hu hxu
      by_contra hcon
      have h₁ : ∑ j, x j < ∑ j, u j := by
        obtain ⟨j, hj⟩ := Function.ne_iff.1 hcon
        exact Finset.sum_lt_sum (fun i _ ↦ hxu i)
          ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hxu j) (Ne.symm hj)⟩
      exact absurd (hmax u hu) (not_le.2 h₁)
    have hcard : (V.erase x).card = m := by
      have h₁ := Finset.card_erase_of_mem hx
      omega
    obtain ⟨v₀, hv₀, _, hlow⟩ := ih (V.erase x) hcard
    obtain ⟨v, hv⟩ : ∃ v : ℕ → Site d, ∀ j, v j = if j < m then v₀ j else x := ⟨_, fun _ ↦ rfl⟩
    have himg : ∀ j ≤ m, (Finset.range j).image v = (Finset.range j).image v₀ := by
      intro j hj
      refine Finset.image_congr fun i hi ↦ ?_
      have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
      rw [hv, ite_eq_left (hi'.trans_le hj)]
    have hlast : v m = x := by
      rw [hv, ite_eq_right (lt_irrefl m)]
    have hfull : (Finset.range (m + 1)).image v = V := by
      rw [Finset.range_add_one, Finset.image_insert, hlast, himg m le_rfl, hv₀,
        Finset.insert_erase hx]
    refine ⟨v, hfull, ?_, fun j hj ↦ ?_⟩
    · refine Finset.card_image_iff.1 ?_
      rw [hfull, hV, Finset.card_range]
    · rcases Nat.lt_or_ge m j with h | h
      · have hj' : j = m + 1 := by omega
        rw [hj', hfull]
        exact ⟨Finset.Subset.refl _, fun u hu _ _ _ ↦ hu⟩
      · rw [himg j h]
        obtain ⟨h₁, h₂⟩ := hlow j h
        refine ⟨h₁.trans (Finset.erase_subset x V), fun u hu u' hu' huu' ↦ ?_⟩
        by_cases hux : u = x
        · rw [hux] at huu'
          exact absurd (hxmax u' (Finset.mem_of_mem_erase (h₁ hu')) huu')
            (Finset.ne_of_mem_erase (h₁ hu'))
        · exact h₂ u (Finset.mem_erase.2 ⟨hux, hu⟩) u' hu' huu'

end Peeling

/-! ## 6. Flipping a set costs energy -/

section Flip

variable {β : ℝ} {η : Site d → ZMod 2} {Λ : Finset (Site d)}

/-- One summand of the energy: the flip of the spin at `v` in the configuration `W`. -/
noncomputable def flipTerm (β : ℝ) (η : Site d → ZMod 2) (Λ : Finset (Site d))
    (f : Finset (Site d) → ℝ) (W : Finset (Site d)) (v : Site d) : ℝ :=
  prob β η Λ W * prob β η Λ (symmDiff W {v}) / (prob β η Λ W + prob β η Λ (symmDiff W {v})) *
    (f W - f (symmDiff W {v})) ^ 2

/-- The energy of the dynamics in which each spin is drawn anew at rate one: the sum over the sites
of the mean conditional variance of `f`, given all other spins. -/
noncomputable def flipEnergy (β : ℝ) (η : Site d → ZMod 2) (Λ : Finset (Site d))
    (f : Finset (Site d) → ℝ) : ℝ :=
  (∑ W ∈ Λ.powerset, ∑ v ∈ Λ, flipTerm β η Λ f W v) / 2

theorem flipTerm_nonneg (f : Finset (Site d) → ℝ) (W : Finset (Site d)) (v : Site d) :
    0 ≤ flipTerm β η Λ f W v :=
  mul_nonneg (div_nonneg (mul_nonneg (prob_pos _).le (prob_pos _).le)
    (add_pos (prob_pos _) (prob_pos _)).le) (sq_nonneg _)

theorem flipEnergy_nonneg (f : Finset (Site d) → ℝ) : 0 ≤ flipEnergy β η Λ f :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ flipTerm_nonneg _ _ _)
    zero_le_two

theorem le_harmonic {q x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h₁ : q ≤ x) (h₂ : q ≤ y) :
    q ≤ 2 * (x * y / (x + y)) := by
  have h₃ := mul_le_mul_of_nonneg_right h₁ hy.le
  have h₄ := mul_le_mul_of_nonneg_right h₂ hx.le
  rw [mul_div_assoc', le_div_iff₀ (add_pos hx hy)]
  linarith

theorem cost_symmDiff_le (W V : Finset (Site d)) :
    cost η Λ (symmDiff W V) ≤ cost η Λ W + (bdry V).card := by
  classical
  have hsub : ((touching Λ).filter fun b ↦ bd (spins η (symmDiff W V)) b ≠ 0) ⊆
      ((touching Λ).filter fun b ↦ bd (spins η W) b ≠ 0) ∪ bdry V := by
    intro b hb
    have hb' := Finset.mem_filter.1 hb
    rw [Finset.mem_union, Finset.mem_filter]
    by_cases hbV : b ∈ bdry V
    · exact Or.inr hbV
    · have h := hb'.2
      rw [← spins_spins, bd_spins, ind_of_notMem hbV, add_zero] at h
      exact Or.inl ⟨hb'.1, h⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

theorem prob_le (hβ : 0 ≤ β) (W V : Finset (Site d)) :
    prob β η Λ W ≤ Real.exp (β * (bdry V).card) * prob β η Λ (symmDiff W V) := by
  have h₁ : (cost η Λ (symmDiff W V) : ℝ) ≤ cost η Λ W + (bdry V).card := by
    exact_mod_cast cost_symmDiff_le W V
  have h₂ : Real.exp (-β * cost η Λ W) ≤
      Real.exp (β * (bdry V).card) * Real.exp (-β * cost η Λ (symmDiff W V)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h₃ := mul_le_mul_of_nonneg_left h₁ hβ
    linarith
  unfold prob
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₂ (inv_nonneg.2 partition_pos.le)

/-- Flipping a fixed set permutes the configurations. -/
theorem sum_powerset_symmDiff {S : Finset (Site d)} (hS : S ⊆ Λ) (G : Finset (Site d) → ℝ) :
    ∑ W ∈ Λ.powerset, G (symmDiff W S) = ∑ W ∈ Λ.powerset, G W := by
  have h : ∀ W ∈ Λ.powerset, symmDiff W S ∈ Λ.powerset := fun W hW ↦
    Finset.mem_powerset.2 (symmDiff_subset (Finset.mem_powerset.1 hW) hS)
  exact Finset.sum_nbij' (fun W ↦ symmDiff W S) (fun W ↦ symmDiff W S) h h
    (fun W _ ↦ symmDiff_twice W S) (fun W _ ↦ symmDiff_twice W S) fun _ _ ↦ rfl

/-- **Flipping the set `V` site by site.**  The configurations on the way are at most
`exp (2 * β * #∂V)` times less likely than the first one, and the first one is known from any of
them. -/
theorem sum_flip_le (hβ : 0 ≤ β) {V : Finset (Site d)} (hV : V ⊆ Λ) (f : Finset (Site d) → ℝ) :
    ∑ W ∈ Λ.powerset, prob β η Λ W * (f W - f (symmDiff W V)) ^ 2 ≤
      4 * Λ.card * Real.exp (2 * β * (bdry V).card) * flipEnergy β η Λ f := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, V.card = m := ⟨_, rfl⟩
  obtain ⟨v, hv, hinj, hlow⟩ := exists_peeling m V hm
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Finset (Site d), ∀ j, S j = (Finset.range j).image v :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Real.exp (2 * β * (bdry V).card) := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    rw [hD]
    exact Real.exp_pos _
  have hS0 : S 0 = ∅ := by
    rw [hS, Finset.range_zero, Finset.image_empty]
  have hSm : S m = V := by
    rw [hS, hv]
  have hSV : ∀ j ≤ m, S j ⊆ V := by
    intro j hj
    rw [hS]
    exact (hlow j hj).1
  have hstep : ∀ j < m, S (j + 1) = symmDiff (S j) {v j} := by
    intro j hj
    have h₁ : v j ∉ S j := by
      rw [hS]
      intro h
      obtain ⟨i, hi, e⟩ := Finset.mem_image.1 h
      have hi' := Finset.mem_range.1 hi
      have h₂ : i = j := hinj (Finset.mem_coe.2 (Finset.mem_range.2 (hi'.trans hj)))
        (Finset.mem_coe.2 (Finset.mem_range.2 hj)) e
      omega
    have h₂ : S (j + 1) = insert (v j) (S j) := by
      rw [hS, hS, Finset.range_add_one, Finset.image_insert]
    refine Finset.ext fun x ↦ ?_
    rw [h₂, Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
    constructor
    · rintro (e | h)
      · refine Or.inr ⟨e, ?_⟩
        rw [e]
        exact h₁
      · refine Or.inl ⟨h, fun e ↦ h₁ ?_⟩
        rw [← e]
        exact h
    · rintro (h | h)
      · exact Or.inr h.1
      · exact Or.inl h.1
  -- the weights on the way
  have hweight : ∀ j ≤ m, ∀ W, prob β η Λ W ≤ D * prob β η Λ (symmDiff W (S j)) := by
    intro j hj W
    refine (prob_le hβ W (S j)).trans (mul_le_mul_of_nonneg_right ?_ (prob_pos _).le)
    rw [hD]
    refine Real.exp_le_exp.2 ?_
    have h₁ : ((bdry (S j)).card : ℝ) ≤ 2 * (bdry V).card := by
      have h₂ := hlow j hj
      rw [← hS j] at h₂
      exact_mod_cast card_bdry_le h₂
    have h₃ := mul_le_mul_of_nonneg_left h₁ hβ
    linarith
  have hterm : ∀ W, ∀ j < m, prob β η Λ W *
      (f (symmDiff W (S j)) - f (symmDiff W (S (j + 1)))) ^ 2 ≤
        2 * D * flipTerm β η Λ f (symmDiff W (S j)) (v j) := by
    intro W j hj
    have e : symmDiff W (S (j + 1)) = symmDiff (symmDiff W (S j)) {v j} := by
      rw [hstep j hj, symmDiff_assoc]
    have h₁ := hweight j hj.le W
    have h₂ := hweight (j + 1) hj W
    rw [e] at h₂ ⊢
    unfold flipTerm
    have hx := prob_pos (β := β) (η := η) (Λ := Λ) (symmDiff W (S j))
    have hy := prob_pos (β := β) (η := η) (Λ := Λ) (symmDiff (symmDiff W (S j)) {v j})
    have h₃ : prob β η Λ W / D ≤ 2 * (prob β η Λ (symmDiff W (S j)) *
        prob β η Λ (symmDiff (symmDiff W (S j)) {v j}) / (prob β η Λ (symmDiff W (S j)) +
          prob β η Λ (symmDiff (symmDiff W (S j)) {v j}))) := by
      refine le_harmonic hx hy ?_ ?_
      · rw [div_le_iff₀ hD0, mul_comm]
        exact h₁
      · rw [div_le_iff₀ hD0, mul_comm]
        exact h₂
    rw [div_le_iff₀ hD0] at h₃
    have h₄ := mul_le_mul_of_nonneg_right h₃
      (sq_nonneg (f (symmDiff W (S j)) - f (symmDiff (symmDiff W (S j)) {v j})))
    refine h₄.trans (le_of_eq ?_)
    ring
  -- one configuration
  have hpath : ∀ W, prob β η Λ W * (f W - f (symmDiff W V)) ^ 2 ≤
      ∑ j ∈ Finset.range m, 2 * D * m * flipTerm β η Λ f (symmDiff W (S j)) (v j) := by
    intro W
    have h₁ : f W - f (symmDiff W V) = ∑ j ∈ Finset.range m,
        (f (symmDiff W (S j)) - f (symmDiff W (S (j + 1)))) := by
      have e : symmDiff W (S 0) = W := by
        rw [hS0]
        exact symmDiff_bot W
      have h := Finset.sum_range_sub' (fun j ↦ f (symmDiff W (S j))) m
      calc f W - f (symmDiff W V) = f (symmDiff W (S 0)) - f (symmDiff W (S m)) := by
            rw [e, hSm]
        _ = _ := h.symm
    have h₂ : (∑ j ∈ Finset.range m, (f (symmDiff W (S j)) - f (symmDiff W (S (j + 1))))) ^ 2 ≤
        m * ∑ j ∈ Finset.range m,
          (f (symmDiff W (S j)) - f (symmDiff W (S (j + 1)))) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.range m)
        (f := fun j ↦ f (symmDiff W (S j)) - f (symmDiff W (S (j + 1))))
      rwa [Finset.card_range] at h
    rw [h₁]
    refine (mul_le_mul_of_nonneg_left h₂ (prob_pos _).le).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have h₃ := mul_le_mul_of_nonneg_left (hterm W j (Finset.mem_range.1 hj))
      (Nat.cast_nonneg (α := ℝ) m)
    linarith
  -- all configurations: the first one is known from the one on the way
  have hall : ∀ j ∈ Finset.range m, ∑ W ∈ Λ.powerset, 2 * D * m *
      flipTerm β η Λ f (symmDiff W (S j)) (v j) =
        2 * D * m * ∑ W ∈ Λ.powerset, flipTerm β η Λ f W (v j) := by
    intro j hj
    rw [← Finset.mul_sum]
    refine congrArg (fun x ↦ 2 * D * m * x) ?_
    exact sum_powerset_symmDiff ((hSV j (Finset.mem_range.1 hj).le).trans hV)
      fun W ↦ flipTerm β η Λ f W (v j)
  have hsites : ∑ j ∈ Finset.range m, ∑ W ∈ Λ.powerset, flipTerm β η Λ f W (v j) ≤
      2 * flipEnergy β η Λ f := by
    have h₁ : ∑ x ∈ (Finset.range m).image v, ∑ W ∈ Λ.powerset, flipTerm β η Λ f W x =
        ∑ j ∈ Finset.range m, ∑ W ∈ Λ.powerset, flipTerm β η Λ f W (v j) :=
      Finset.sum_image hinj
    have h₂ : 2 * flipEnergy β η Λ f = ∑ x ∈ Λ, ∑ W ∈ Λ.powerset, flipTerm β η Λ f W x := by
      unfold flipEnergy
      rw [mul_div_cancel₀ _ two_ne_zero]
      exact Finset.sum_comm
    rw [← h₁, hv, h₂]
    exact Finset.sum_le_sum_of_subset_of_nonneg hV fun _ _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ flipTerm_nonneg _ _ _
  have hmΛ : (m : ℝ) ≤ Λ.card := by
    rw [← hm]
    exact_mod_cast Finset.card_le_card hV
  have hE := flipEnergy_nonneg (β := β) (η := η) (Λ := Λ) f
  calc ∑ W ∈ Λ.powerset, prob β η Λ W * (f W - f (symmDiff W V)) ^ 2
      ≤ ∑ W ∈ Λ.powerset, ∑ j ∈ Finset.range m,
          2 * D * m * flipTerm β η Λ f (symmDiff W (S j)) (v j) :=
        Finset.sum_le_sum fun W _ ↦ hpath W
    _ = ∑ j ∈ Finset.range m, ∑ W ∈ Λ.powerset,
          2 * D * m * flipTerm β η Λ f (symmDiff W (S j)) (v j) := Finset.sum_comm
    _ = 2 * D * m * ∑ j ∈ Finset.range m, ∑ W ∈ Λ.powerset, flipTerm β η Λ f W (v j) := by
        rw [Finset.sum_congr rfl hall, ← Finset.mul_sum]
    _ ≤ 2 * D * m * (2 * flipEnergy β η Λ f) :=
        mul_le_mul_of_nonneg_left hsites
          (mul_nonneg (mul_nonneg zero_le_two hD0.le) (Nat.cast_nonneg _))
    _ = m * (4 * D * flipEnergy β η Λ f) := by ring
    _ ≤ Λ.card * (4 * D * flipEnergy β η Λ f) :=
        mul_le_mul_of_nonneg_right hmΛ
          (mul_nonneg (mul_nonneg zero_le_four hD0.le) hE)
    _ = 4 * Λ.card * Real.exp (2 * β * (bdry V).card) * flipEnergy β η Λ f := by
        rw [hD]
        ring

/-- **Removing or adding any short contour** costs at most a factor
`(#Λ) ^ 2 / 4 * exp (3 * β * n)`. -/
theorem sum_short_le (hd : 1 ≤ d) (hβ : coldFrom d ≤ β) (n : ℕ) (f : Finset (Site d) → ℝ) :
    ∑ W ∈ Λ.powerset, ∑ Γ ∈ (contours Λ).filter (fun Γ ↦ Γ.card ≤ n),
        prob β η Λ W * (f W - f (symmDiff W (fill Γ))) ^ 2 ≤
      (Λ.card : ℝ) ^ 2 / 4 * Real.exp (3 * β * n) * flipEnergy β η Λ f := by
  have hβ0 : 0 ≤ β := (coldFrom_nonneg hd).trans hβ
  have hE := flipEnergy_nonneg (β := β) (η := η) (Λ := Λ) f
  have hL := Nat.cast_nonneg (α := ℝ) Λ.card
  rw [Finset.sum_comm]
  have h₁ : ∀ Γ ∈ (contours Λ).filter (fun Γ ↦ Γ.card ≤ n), ∑ W ∈ Λ.powerset,
      prob β η Λ W * (f W - f (symmDiff W (fill Γ))) ^ 2 ≤
        4 * Λ.card * Real.exp (2 * β * n) * flipEnergy β η Λ f := by
    intro Γ hΓ
    have hΓ' := Finset.mem_filter.1 hΓ
    obtain ⟨e, hfΛ⟩ := bdry_fill hd hΓ'.1
    refine (sum_flip_le hβ0 hfΛ f).trans ?_
    rw [e]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (mul_nonneg zero_le_four hL)) hE
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two hβ0)
    exact_mod_cast hΓ'.2
  refine (Finset.sum_le_sum h₁).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h₂ : (((contours Λ).filter fun Γ ↦ Γ.card ≤ n).card : ℝ) ≤
      Λ.card * Real.exp (β * n) / 16 := by
    refine (card_short_le hd Λ n).trans ?_
    have h₃ : Real.exp (coldFrom d * n) ≤ Real.exp (β * n) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg _))
    have h₄ := mul_le_mul_of_nonneg_left h₃ hL
    linarith
  have h₃ : 0 ≤ 4 * Λ.card * Real.exp (2 * β * n) * flipEnergy β η Λ f :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_four hL) (Real.exp_pos _).le) hE
  refine (mul_le_mul_of_nonneg_right h₂ h₃).trans (le_of_eq ?_)
  have h₄ : Real.exp (3 * β * n) = Real.exp (β * n) * Real.exp (2 * β * n) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h₄]
  ring

end Flip

/-! ## 7. The variances for many sets at once -/

section Many

variable {β : ℝ} {η : Site d → ZMod 2} {Λ : Finset (Site d)}

/-- The configuration `W` contains `spins η U`: it arises from it by adding contours far from it. -/
def Carries (η : Site d → ZMod 2) (W U : Finset (Site d)) : Prop :=
  Far (bd (spins η U)) (bdry (symmDiff U W))

open scoped Classical in
/-- The configurations that contain `spins η U`, listed as subsets of `Λ`. -/
theorem sum_farSets {U : Finset (Site d)} (hU : U ⊆ Λ) (G : Finset (Site d) → ℝ) :
    ∑ V ∈ farSets η Λ U, G (symmDiff U V) =
      ∑ W ∈ Λ.powerset.filter (fun W ↦ Carries η W U), G W := by
  refine Finset.sum_nbij' (fun V ↦ symmDiff U V) (fun W ↦ symmDiff U W) (fun V hV ↦ ?_)
    (fun W hW ↦ ?_) (fun V _ ↦ ?_) (fun W _ ↦ ?_) fun _ _ ↦ rfl
  · have hV' := mem_farSets.1 hV
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (symmDiff_subset hU hV'.1), ?_⟩
    unfold Carries
    rw [symmDiff_symmDiff_cancel_left]
    exact hV'.2
  · have hW' := Finset.mem_filter.1 hW
    exact mem_farSets.2 ⟨symmDiff_subset hU (Finset.mem_powerset.1 hW'.1), hW'.2⟩
  · exact symmDiff_symmDiff_cancel_left U V
  · exact symmDiff_symmDiff_cancel_left U W

open scoped Classical in
/-- If each configuration contains at most `N` of the `spins η (U i)`, then the sums over the
configurations that contain them are together at most `N` times the whole sum. -/
theorem sum_carries_le {ι : Type*} (s : Finset ι) {U : ι → Finset (Site d)}
    (hU : ∀ i ∈ s, U i ⊆ Λ) {N : ℕ}
    (hN : ∀ W ⊆ Λ, (s.filter fun i ↦ Carries η W (U i)).card ≤ N)
    {G : Finset (Site d) → ℝ} (hG : ∀ W ⊆ Λ, 0 ≤ G W) :
    ∑ i ∈ s, ∑ V ∈ farSets η Λ (U i), G (symmDiff (U i) V) ≤ N * ∑ W ∈ Λ.powerset, G W := by
  calc ∑ i ∈ s, ∑ V ∈ farSets η Λ (U i), G (symmDiff (U i) V)
      = ∑ i ∈ s, ∑ W ∈ Λ.powerset, if Carries η W (U i) then G W else 0 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [sum_farSets (hU i hi) G, Finset.sum_filter]
    _ = ∑ W ∈ Λ.powerset, ∑ i ∈ s, if Carries η W (U i) then G W else 0 := Finset.sum_comm
    _ ≤ ∑ W ∈ Λ.powerset, N * G W := by
        refine Finset.sum_le_sum fun W hW ↦ ?_
        have hW' := Finset.mem_powerset.1 hW
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hN W hW')) (hG W hW')
    _ = N * ∑ W ∈ Λ.powerset, G W := (Finset.mul_sum _ _ _).symm

open scoped Classical in
/-- The probabilities of the events, summed over the family. -/
theorem sum_massOf_le {ι : Type*} (s : Finset ι) {U : ι → Finset (Site d)}
    (hU : ∀ i ∈ s, U i ⊆ Λ) {N : ℕ}
    (hN : ∀ W ⊆ Λ, (s.filter fun i ↦ Carries η W (U i)).card ≤ N) :
    ∑ i ∈ s, massOf β η Λ (U i) ≤ N := by
  have h := sum_carries_le s hU hN (G := prob β η Λ) fun W _ ↦ (prob_pos W).le
  rw [sum_prob, mul_one] at h
  exact h

open scoped Classical in
/-- **The variances of a family.**  Let each configuration contain at most `N` of the
`spins η (U i)`.  Then the sum of the variances is bounded by the energy, with an error for the
contours with more than `n` plaquettes. -/
theorem sum_varOf_le (hd : 2 ≤ d) (hβ : coldFrom d ≤ β) (hΛ : Escapes η Λ)
    {f : Finset (Site d) → ℝ} {a b : ℝ} (hf : ∀ W ⊆ Λ, a ≤ f W ∧ f W ≤ b)
    {ι : Type*} (s : Finset ι) {U : ι → Finset (Site d)} (hU : ∀ i ∈ s, U i ⊆ Λ) {N : ℕ}
    (hN : ∀ W ⊆ Λ, (s.filter fun i ↦ Carries η W (U i)).card ≤ N) (n : ℕ) :
    ∑ i ∈ s, varOf β η Λ f (U i) ≤
      N * ((Λ.card : ℝ) ^ 2 * Real.exp (3 * β * n) * flipEnergy β η Λ f +
        Λ.card * Real.exp (-(β - coldFrom d) * n) * (b - a) ^ 2) := by
  have hd1 : 1 ≤ d := one_le_two.trans hd
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Λ.card * Real.exp (-(β - coldFrom d) * n) * (b - a) ^ 2 :=
    ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [hq]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (sq_nonneg _)
  obtain ⟨G, hG⟩ : ∃ G : Finset (Site d) → ℝ, ∀ W, G W =
      ∑ Γ ∈ (contours Λ).filter (fun Γ ↦ Γ.card ≤ n),
        prob β η Λ W * (f W - f (symmDiff W (fill Γ))) ^ 2 := ⟨_, fun _ ↦ rfl⟩
  have hG0 : ∀ W ⊆ Λ, 0 ≤ G W := by
    intro W _
    rw [hG W]
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (prob_pos _).le (sq_nonneg _)
  -- one set
  have h₁ : ∀ i ∈ s, varOf β η Λ f (U i) ≤
      4 * ∑ V ∈ farSets η Λ (U i), G (symmDiff (U i) V) + q * massOf β η Λ (U i) := by
    intro i hi
    refine (varOf_le_cut hd hβ hΛ hf (hU i hi) n).trans ?_
    have h₂ : ∑ V ∈ farSets η Λ (U i), ∑ Γ ∈ (comps V).filter (fun Γ ↦ Γ.card ≤ n),
        prob β η Λ (symmDiff (U i) V) *
          (f (symmDiff (U i) V) - f (symmDiff (U i) (symmDiff V (fill Γ)))) ^ 2 ≤
        ∑ V ∈ farSets η Λ (U i), G (symmDiff (U i) V) := by
      refine Finset.sum_le_sum fun V hV ↦ ?_
      rw [hG]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun Γ _ ↦ ?_))
        (Finset.sum_le_sum_of_subset_of_nonneg (fun Γ hΓ ↦ ?_) fun Γ _ _ ↦
          mul_nonneg (prob_pos _).le (sq_nonneg _))
      · rw [symmDiff_assoc]
      · have hΓ' := Finset.mem_filter.1 hΓ
        exact Finset.mem_filter.2 ⟨comps_subset hd hΛ (mem_farSets.1 hV).1 hΓ'.1, hΓ'.2⟩
    rw [hq]
    linarith
  -- all sets
  have h₂ := sum_carries_le s hU hN hG0
  have h₃ := sum_massOf_le (β := β) s hU hN
  have h₄ : ∑ W ∈ Λ.powerset, G W ≤
      (Λ.card : ℝ) ^ 2 / 4 * Real.exp (3 * β * n) * flipEnergy β η Λ f := by
    rw [Finset.sum_congr rfl fun W _ ↦ hG W]
    exact sum_short_le hd1 hβ n f
  have h₅ := mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α := ℝ) N)
  have h₆ := mul_le_mul_of_nonneg_left h₃ hq0
  refine (Finset.sum_le_sum h₁).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hq]
  linarith

/-- A configuration contains only one interface. -/
theorem interface_unique (hd : 2 ≤ d) {U U' W : Finset (Site d)}
    (hU : NoBubble (bd (spins η U))) (hU' : NoBubble (bd (spins η U')))
    (h : Carries η W U) (h' : Carries η W U') : U = U' := by
  have hs : ∀ X : Finset (Site d), spins (spins η X) (symmDiff X W) = spins η W := by
    intro X
    rw [spins_spins, symmDiff_symmDiff_cancel_left]
  have h₁ : bdry (symmDiff U W) ⊆ bdry (symmDiff U' W) := by
    refine isolated_subset hd hU' h' ?_
    rw [hs U', ← hs U]
    exact (far_iff hd).1 h
  have h₂ : bdry (symmDiff U' W) ⊆ bdry (symmDiff U W) := by
    refine isolated_subset hd hU h ?_
    rw [hs U, ← hs U']
    exact (far_iff hd).1 h'
  have e : symmDiff U W = symmDiff U' W :=
    bdry_injective (one_le_two.trans hd) (h₁.antisymm h₂)
  rw [← symmDiff_twice U W, e, symmDiff_twice]

open scoped Classical in
/-- **The bubbles relax for a given interface.**  The left side is the mean of the conditional
variance of `f`, given the interface. -/
theorem sum_varOf_interfaces_le (hd : 2 ≤ d) (hβ : coldFrom d ≤ β) (hΛ : Escapes η Λ)
    {f : Finset (Site d) → ℝ} {a b : ℝ} (hf : ∀ W ⊆ Λ, a ≤ f W ∧ f W ≤ b) (n : ℕ) :
    ∑ U ∈ Λ.powerset.filter (fun U ↦ NoBubble (bd (spins η U))), varOf β η Λ f U ≤
      (Λ.card : ℝ) ^ 2 * Real.exp (3 * β * n) * flipEnergy β η Λ f +
        Λ.card * Real.exp (-(β - coldFrom d) * n) * (b - a) ^ 2 := by
  have h := sum_varOf_le (U := fun U ↦ U) (N := 1) hd hβ hΛ hf
    (Λ.powerset.filter fun U ↦ NoBubble (bd (spins η U)))
    (fun U hU ↦ Finset.mem_powerset.1 (Finset.mem_filter.1 hU).1)
    (fun W _ ↦ Finset.card_le_one.2 fun U hU U' hU' ↦ interface_unique hd
      (Finset.mem_filter.1 (Finset.mem_filter.1 hU).1).2
      (Finset.mem_filter.1 (Finset.mem_filter.1 hU').1).2
      (Finset.mem_filter.1 hU).2 (Finset.mem_filter.1 hU').2) n
  rwa [Nat.cast_one, one_mul] at h

/-- **Without an interface.**  If the boundary condition has no plaquettes, for instance if it is
constant, the variance of every function is bounded by its energy. -/
theorem variance_le_of_no_interface (hd : 2 ≤ d) (hβ : coldFrom d ≤ β) (hΛ : Escapes η Λ)
    (hη : ∀ b, bd η b = 0) {f : Finset (Site d) → ℝ} {a b : ℝ}
    (hf : ∀ W ⊆ Λ, a ≤ f W ∧ f W ≤ b) (n : ℕ) :
    ∑ W ∈ Λ.powerset, prob β η Λ W * (f W - ∑ W' ∈ Λ.powerset, prob β η Λ W' * f W') ^ 2 ≤
      (Λ.card : ℝ) ^ 2 * Real.exp (3 * β * n) * flipEnergy β η Λ f +
        Λ.card * Real.exp (-(β - coldFrom d) * n) * (b - a) ^ 2 := by
  classical
  have hb : ∀ b, bd (spins η ∅) b = 0 := by
    intro b
    rw [bd_spins, hη b, bdry_empty, ind_of_notMem (Finset.notMem_empty b), add_zero]
  have hfar : farSets η Λ ∅ = Λ.powerset := by
    refine Finset.ext fun V ↦ ?_
    rw [mem_farSets, Finset.mem_powerset]
    exact and_iff_left fun _ _ b _ ↦ hb b
  have he : ∀ V : Finset (Site d), symmDiff ∅ V = V := by
    intro V
    refine Finset.ext fun x ↦ ?_
    rw [Finset.mem_symmDiff]
    exact ⟨fun h ↦ h.elim (fun h' ↦ absurd h'.1 (Finset.notMem_empty x)) fun h' ↦ h'.1,
      fun h ↦ Or.inr ⟨h, Finset.notMem_empty x⟩⟩
  have hmass : massOf β η Λ ∅ = 1 := by
    have h₁ : ∀ V ∈ Λ.powerset, prob β η Λ (symmDiff ∅ V) = prob β η Λ V := fun V _ ↦ by
      rw [he V]
    unfold massOf
    rw [hfar, Finset.sum_congr rfl h₁, sum_prob]
  have hmean : meanOf β η Λ f ∅ = ∑ W' ∈ Λ.powerset, prob β η Λ W' * f W' := by
    unfold meanOf
    rw [hmass, div_one, hfar]
    exact Finset.sum_congr rfl fun V _ ↦ by rw [he V]
  have hvar : varOf β η Λ f ∅ = ∑ W ∈ Λ.powerset, prob β η Λ W *
      (f W - ∑ W' ∈ Λ.powerset, prob β η Λ W' * f W') ^ 2 := by
    unfold varOf
    rw [hmean, hfar]
    exact Finset.sum_congr rfl fun V _ ↦ by rw [he V]
  have h := sum_varOf_le (U := fun _ : Unit ↦ (∅ : Finset (Site d))) (N := 1) hd hβ hΛ hf
    Finset.univ (fun _ _ ↦ Finset.empty_subset Λ)
    (fun W _ ↦ (Finset.card_le_univ _).trans (le_of_eq Fintype.card_unit)) n
  rw [Nat.cast_one, one_mul, Finset.univ_unique, Finset.sum_singleton, hvar] at h
  exact h

end Many

end Bubbles
