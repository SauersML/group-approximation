/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import FullDeckCutoff.Upper
public import FullDeckCutoff.HeatComparison
public import FullDeckCutoff.ProductGap

/-!
# Cutoff for the whole deck on products

`products_cutoff` from the two explicit bounds, and the two examples: the hypercube and the Hamming graphs.

The upper bound rests on two inequalities of others, both proved in this library: the octopus inequality of
P. Caputo, T. M. Liggett and T. Richthammer, and the comparison with the heat kernel of one card of J. Hermon,
G. Kozma and J. Salez, which is in `HeatComparison`.
-/

@[expose] public section


set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter Topology
open Matrix
open Equiv (Perm)

namespace FullDeckCutoff

noncomputable section

lemma HasCutoffAt.congr {d : ℕ → ℝ → ℝ} {t t' : ℕ → ℝ} (h : HasCutoffAt d t)
    (ht : ∀ᶠ n in atTop, t n = t' n) : HasCutoffAt d t' := by
  intro δ h0 h1
  refine ⟨(h δ h0 h1).1.congr' ?_, (h δ h0 h1).2.congr' ?_⟩
  · filter_upwards [ht] with n hn; rw [hn]
  · filter_upwards [ht] with n hn; rw [hn]

/-! ### Limits -/

/-- `log (2 n ℓ) (√n + 1)` is much smaller than `n`. -/
lemma tendsto_log_mul_sqrt_div (ℓ : ℕ) :
    Tendsto (fun n : ℕ => Real.log (2 * n * ℓ) * ((Nat.sqrt n + 1 : ℕ) : ℝ) / n) atTop (𝓝 0) := by
  set C : ℝ := 8 * (2 * ℓ : ℝ) ^ (1 / 4 : ℝ) with hC
  have hC0 : 0 ≤ C := by positivity
  have hlim : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using h1.const_mul C
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards with n
    refine div_nonneg (mul_nonneg ?_ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have h1 : (2 * n * ℓ : ℝ) = ((2 * n * ℓ : ℕ) : ℝ) := by push_cast; ring
    rw [h1]
    exact Real.log_natCast_nonneg _
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hlog : Real.log (2 * n * ℓ) ≤ 4 * ((2 * ℓ : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
      have h1 := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 2 * n * ℓ)
        (by norm_num : (0 : ℝ) < 1 / 4)
      have h2 : (2 * n * ℓ : ℝ) = 2 * ℓ * n := by ring
      rw [h2, Real.mul_rpow (by positivity) hn0.le] at h1
      rw [h2]
      linarith
    have hsqrt : ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have h1 : (Nat.sqrt n : ℝ) ≤ √n := Real.nat_sqrt_le_real_sqrt
      have h2 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn)
      push_cast; linarith
    rw [div_le_iff₀ hn0]
    have h3 : (n : ℝ) ^ (-(1 / 4 : ℝ)) * n = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
      norm_num
    calc Real.log (2 * n * ℓ) * ((Nat.sqrt n + 1 : ℕ) : ℝ)
        ≤ 4 * ((2 * ℓ : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) * (2 * (n : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul hlog hsqrt (Nat.cast_nonneg _) (by positivity)
      _ = C * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := by rw [hC]; ring
      _ = C * (n : ℝ) ^ (-(1 / 4 : ℝ)) * n := by rw [← h3]; ring

/-- A power of `n` times a decaying exponential. -/
lemma tendsto_pow_mul_exp_neg {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Tendsto (fun n : ℕ => 3 * (n * a) ^ 4 * Real.exp (-(c * n))) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc)
  have h2 := h1.const_mul (3 * (a / c) ^ 4)
  rw [mul_zero] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply]
  field_simp

/-! ### The theorem -/

/-- **Cutoff for the whole deck on products.** For each `n` take `n` connected networks with between `2` and `ℓ` places
each and arbitrary symmetric rates; they may change with `n` in any way. Then the deck on their product has cutoff in
total variation, from every start, at half the relaxation time of one card times the logarithm of the number of cards. -/
theorem products_cutoff
    (ℓ : ℕ) (V : ∀ n, Fin n → Type) [∀ n i, Fintype (V n i)] [∀ n i, DecidableEq (V n i)]
    (w : ∀ n i, V n i → V n i → ℝ) (hw : ∀ n i, IsNetwork (w n i))
    (h2 : ∀ n i, 2 ≤ Fintype.card (V n i)) (hℓ : ∀ n i, Fintype.card (V n i) ≤ ℓ)
    (σ : ∀ n, Perm (∀ i, V n i)) :
    HasCutoffAt (fun n t => deckDistance (productRates (w n)) t (σ n))
      (fun n => relaxationTime (productRates (w n)) * Real.log (Fintype.card (∀ i, V n i)) / 2) := by
  intro δ hδ0 hδ1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have htime : ∀ n, relaxationTime (productRates (w n)) * Real.log (Fintype.card (∀ i, V n i)) / 2 =
      Real.log (Fintype.card (∀ i, V n i)) / (2 * spectralGap (productRates (w n))) := by
    intro n; rw [relaxationTime]; ring
  simp only [htime]
  have hnet : ∀ n, IsNetwork (productRates (w n)) := fun n => productRates_isNetwork (hw n)
  -- the number of places
  have hcard : ∀ n, (2 : ℝ) ^ n ≤ (Fintype.card (∀ i, V n i) : ℝ) := by
    intro n
    rw [Fintype.card_pi, Nat.cast_prod]
    calc (2 : ℝ) ^ n = ∏ _i : Fin n, (2 : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => by exact_mod_cast h2 n i
  have hcard2 : ∀ n, 1 ≤ n → 2 ≤ Fintype.card (∀ i, V n i) := by
    intro n hn
    have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    exact_mod_cast h1.trans (hcard n)
  have hlogcard : ∀ n : ℕ, n * Real.log 2 ≤ Real.log (Fintype.card (∀ i, V n i)) := by
    intro n
    have h1 := Real.log_le_log (by positivity) (hcard n)
    rwa [Real.log_pow] at h1
  have hgap0 : ∀ n, 1 ≤ n → 0 < spectralGap (productRates (w n)) := fun n hn =>
    ((hnet n).exists_gap_eigenfunction (hcard2 n hn)).1
  constructor
  · -- before the time
    have hlim : Tendsto (fun n : ℕ => 1 - 32 * (ℓ : ℝ) ^ 2 * Real.exp (-(δ * Real.log 2 * n))) atTop
        (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => Real.exp (-(δ * Real.log 2 * n))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (mul_pos hδ0 hlog2))
      simpa using (h1.const_mul (32 * (ℓ : ℝ) ^ 2)).const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      refine le_trans ?_ (le_deckDistance_product (hw n) (hcard2 n hn) (ℓ := ℓ)
        (fun i => by exact_mod_cast hℓ n i) hδ1 (σ n))
      have h1 : Real.exp (-(δ * Real.log (Fintype.card (∀ i, V n i)))) ≤
          Real.exp (-(δ * Real.log 2 * n)) := by
        refine Real.exp_le_exp.2 ?_
        have h3 := mul_le_mul_of_nonneg_left (hlogcard n) hδ0.le
        linarith
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 32 * (ℓ : ℝ) ^ 2)
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      refine deckDistance_le_one (hnet n).nonneg (mul_nonneg (by linarith) (div_nonneg ?_ ?_)) (σ n)
      · exact Real.log_natCast_nonneg _
      · have := hgap0 n hn; positivity
  · -- after the time
    obtain ⟨p, hp⟩ := exists_nat_ge (Real.log (2 * ℓ) / (δ / 8))
    have hp' : Real.log (2 * ℓ) ≤ ((p + 1 : ℕ) : ℝ) * (δ / 8) := by
      rw [div_le_iff₀ (by positivity)] at hp
      push_cast
      nlinarith
    set κ : ℝ := (δ ^ 2 / 128) ^ (4 * (p + 1)) with hκ
    have hκ0 : 0 < κ := by positivity
    set E : ℕ → ℝ := fun n => 3 * (n * (ℓ : ℝ)) ^ 4 * Real.exp (-(3 * δ / 8 * Real.log 2 * n)) with hE
    have hElim : Tendsto E atTop (𝓝 0) := tendsto_pow_mul_exp_neg (by positivity) ℓ
    have hFlim : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hlim : Tendsto (fun n : ℕ => (1 / 2) * √(Real.exp (E n) + Real.exp (-(n : ℝ)) - 1)) atTop
        (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => Real.exp (E n) + Real.exp (-(n : ℝ)) - 1) atTop (𝓝 0) := by
        have h3 := ((Real.continuous_exp.tendsto 0).comp hElim).add hFlim
        simpa using h3.sub_const 1
      have h3 := ((Real.continuous_sqrt.tendsto 0).comp h1).const_mul (1 / 2)
      simpa using h3
    -- the two conditions on `n`
    have hcond : ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
        Real.log (2 * n * ℓ) * ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ c * n := by
      intro c hc
      filter_upwards [(tendsto_log_mul_sqrt_div ℓ).eventually_mem (isOpen_Iio.mem_nhds hc), eventually_ge_atTop 1]
        with n h1 hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      exact ((div_lt_iff₀ hn0).1 h1).le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards with n using deckDistance_nonneg _ _ _
    · filter_upwards [eventually_ge_atTop 2,
        hcond (Real.log 2 / (8 * (Real.log ℓ + 1))) (div_pos hlog2 (by
          have := Real.log_natCast_nonneg ℓ; positivity)),
        hcond (δ * κ * Real.log 2 / 20) (by positivity)] with n hn h3 h4
      have hn1 : 1 ≤ n := by omega
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hℓ2 : 2 ≤ ℓ := (h2 n ⟨0, hn1⟩).trans (hℓ n ⟨0, hn1⟩)
      have hℓ2' : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ2
      have hlogℓ : 0 ≤ Real.log ℓ := Real.log_natCast_nonneg ℓ
      have hlg0 : 0 ≤ Real.log (2 * n * ℓ) := by
        refine Real.log_nonneg ?_
        have h5 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        nlinarith
      set m : ℕ := Nat.sqrt n + 1 with hm
      have hm1 : (1 : ℝ) ≤ m := by rw [hm]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt n)]
      have hmm : n ≤ m * m := by
        have h5 := Nat.lt_succ_sqrt' n
        rw [pow_two] at h5
        exact h5.le
      have hmn : m ≤ n := Nat.sqrt_lt_self (by omega)
      have hg := gapAtLeast_spectralGap (hnet n).symm (hnet n).nonneg
      have hNe : ∀ i, Nonempty (V n i) := fun i => (hw n i).connected.nonempty
      have hsmall : 8 * Real.log (2 * n * ℓ) * (m * Real.log ℓ) ≤ n * Real.log 2 := by
        have h5 : Real.log (2 * n * ℓ) * m * (8 * (Real.log ℓ + 1)) ≤ n * Real.log 2 := by
          have h6 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 8 * (Real.log ℓ + 1))
          refine h6.trans (le_of_eq ?_)
          field_simp
        have h7 : 0 ≤ Real.log (2 * n * ℓ) * m := by positivity
        nlinarith
      have hlarge : 4 * Real.log (2 * n * ℓ) * (4 * m + 1) ≤ δ * κ * (n * Real.log 2) := by
        have h5 : 4 * Real.log (2 * n * ℓ) * (4 * m + 1) ≤ 20 * (Real.log (2 * n * ℓ) * m) := by
          nlinarith
        linarith
      have h5 := returnTrace_product_le (fun _ _ _ _ hs h0 => heatComparison hs h0) (hnet n) (ℓ := ℓ) (by omega) (hgap0 n hn1) hg
        (fun i => ⟨hw n i, gapAtLeast_factor hg i, hℓ n i⟩) (h2 n) hδ0 hδ1 (p := p + 1) (m := m)
        (by omega) hp' hmm hmn hsmall hlarge
      have h6 : 3 * ((n : ℝ) * ℓ) ^ 4 * Real.exp (-(3 * δ / 8) * (n * Real.log 2)) = E n := by
        simp only [hE]; congr 2; ring
      rw [h6] at h5
      refine (deckDistance_le _ _ (σ n)).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
      linarith

/-! ### Hamming graphs and the hypercube -/

section Hamming

variable {A : Type} [Fintype A] [DecidableEq A]

/-- The complete graph on the alphabet. -/
def letterRates (A : Type) [DecidableEq A] (a b : A) : ℝ := if a = b then 0 else 1

omit [Fintype A] in
lemma hammingRates_eq (n : ℕ) : hammingRates A n = productRates fun _ : Fin n => letterRates A := by
  funext x y
  rw [hammingRates, productRates]
  by_cases h : hammingDist x y = 1
  · rw [if_pos h]
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h
    have h1 : ∀ j, x j ≠ y j ↔ j = i := fun j => by
      have h2 := Finset.ext_iff.1 hi j
      simpa using h2
    rw [Finset.sum_eq_single i]
    · rw [if_pos fun j hj => not_not.1 fun h2 => hj ((h1 j).1 h2), letterRates, if_neg ((h1 i).2 rfl)]
    · intro j _ hj
      rw [letterRates, if_pos (not_not.1 fun h2 => hj ((h1 j).1 h2)), ite_self]
    · intro h2; exact absurd (Finset.mem_univ i) h2
  · rw [if_neg h]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    split_ifs with h1
    · rw [letterRates, if_pos]
      by_contra h2
      apply h
      refine Finset.card_eq_one.2 ⟨i, ?_⟩
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h3 => not_not.1 fun h4 => h3 (h1 j h4), fun h3 => by rw [h3]; exact h2⟩
    · rfl

omit [Fintype A] in
lemma letterRates_isNetwork (hA : Nonempty A) : IsNetwork (letterRates A) where
  symm := fun a b => by simp only [letterRates, eq_comm]
  nonneg := fun a b => by rw [letterRates]; split_ifs <;> norm_num
  connected := by
    have h1 : (SimpleGraph.fromRel fun a b : A => 0 < letterRates A a b) = ⊤ := by
      ext a b
      rw [SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
      constructor
      · exact fun h => h.1
      · intro h
        exact ⟨h, Or.inl (by rw [letterRates, if_neg h]; exact one_pos)⟩
    rw [h1]
    exact SimpleGraph.connected_top

/-- The only nonzero eigenvalue of the complete graph is the number of places. -/
lemma letterRates_eigenvalue {f : A → ℝ} {μ : ℝ} (hf : f ≠ 0) (hμ : μ ≠ 0)
    (h : lapMatrix (letterRates A) *ᵥ f = μ • f) : μ = Fintype.card A := by
  have h1 : ∀ a, (lapMatrix (letterRates A) *ᵥ f) a = Fintype.card A * f a - ∑ b, f b := by
    intro a
    have h2 : ∀ b, letterRates A a b * (f a - f b) = f a - f b := by
      intro b
      rw [letterRates]
      split_ifs with h3
      · rw [h3]; ring
      · ring
    rw [lapMatrix_mulVec]
    simp only [h2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ∑ b, f b = 0 := by
    have h3 : ∑ a, (lapMatrix (letterRates A) *ᵥ f) a = 0 := by
      simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, sub_self]
    rw [h] at h3
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h3
    exact (mul_eq_zero.1 h3).resolve_left hμ
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hf
  have h3 := h1 a
  rw [h, h2, sub_zero, Pi.smul_apply, smul_eq_mul] at h3
  exact mul_right_cancel₀ ha h3

/-- The gap of the Hamming graph is the number of letters. -/
lemma spectralGap_hammingRates (hA : 2 ≤ Fintype.card A) {n : ℕ} (hn : 1 ≤ n) :
    spectralGap (hammingRates A n) = Fintype.card A := by
  have hNe : Nonempty A := Fintype.card_pos_iff.1 (by omega)
  have hw : ∀ _i : Fin n, IsNetwork (letterRates A) := fun _ => letterRates_isNetwork hNe
  have hnet := productRates_isNetwork hw
  have hcard : 2 ≤ Fintype.card (Fin n → A) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    calc 2 ≤ Fintype.card A := hA
      _ = Fintype.card A ^ 1 := (pow_one _).symm
      _ ≤ Fintype.card A ^ n := Nat.pow_le_pow_right (by omega) hn
  rw [hammingRates_eq]
  obtain ⟨h0, f, hf, h⟩ := hnet.exists_gap_eigenfunction hcard
  obtain ⟨i, φ, hφ, h1⟩ := exists_factor_eigenfunction hw h0.ne'
    (fun i => gapAtLeast_factor (gapAtLeast_spectralGap hnet.symm hnet.nonneg) i) hf h
  exact letterRates_eigenvalue hφ h0.ne' h1

/-- **Hamming graphs.** For a fixed alphabet with `q ≥ 2` letters the deck of `q ^ n` cards on the words of length `n` has
cutoff at the time `n log q / (2 q)`. -/
theorem hamming_cutoff
    (hA : 2 ≤ Fintype.card A) (σ : ∀ n, Perm (Fin n → A)) :
    HasCutoffAt (fun n t => deckDistance (hammingRates A n) t (σ n))
      (fun n => n * Real.log (Fintype.card A) / (2 * Fintype.card A)) := by
  have hNe : Nonempty A := Fintype.card_pos_iff.1 (by omega)
  have h1 := products_cutoff (Fintype.card A) (fun _ _ => A) (fun _ _ => letterRates A)
    (fun _ _ => letterRates_isNetwork hNe) (fun _ _ => hA) (fun _ _ => le_rfl) σ
  simp only [← hammingRates_eq] at h1
  refine h1.congr ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [relaxationTime, spectralGap_hammingRates hA hn, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Real.log_pow]
  ring

/-- **The hypercube.** The deck of `2 ^ n` cards on the hypercube has cutoff at the time `n log 2 / 4`. -/
theorem hypercube_cutoff
    (σ : ∀ n, Perm (Fin n → Bool)) :
    HasCutoffAt (fun n t => deckDistance (hammingRates Bool n) t (σ n))
      (fun n => n * Real.log 2 / 4) := by
  have h1 := hamming_cutoff (A := Bool) (by rw [Fintype.card_bool]) σ
  refine h1.congr (Eventually.of_forall fun n => ?_)
  rw [Fintype.card_bool]
  norm_num

end Hamming

end

end FullDeckCutoff
