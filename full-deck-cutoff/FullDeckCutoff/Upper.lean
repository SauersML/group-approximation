/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FullDeckCutoff.LowLayers
public import FullDeckCutoff.SmallSets
public import FullDeckCutoff.RowsColumns

/-!
# The upper bound for a product of networks

* `complete_le_of_heat`: a network whose heat kernel at time `t` is at least half of the uniform value everywhere has at
  least the energy of the complete graph, divided by `2 N t`.
* `returnTrace_le_four`: the deck on such a network has a return trace of at most `4` at the time `4 t log N`.
* `returnTrace_product_le`: an explicit bound for the return trace of a product of `n` networks at the time
  `(1 + δ) log N / (2 g)`, under two conditions that hold for all large `n`.

The inequality `HeatComparison` is an argument here; it is proved in its own file.
-/

@[expose] public section


set_option autoImplicit false

open Matrix
open Equiv (Perm swap)

namespace FullDeckCutoff

noncomputable section

universe u

/-! ### Comparison with the complete graph -/

section Mix

variable {V : Type u} [Fintype V] [DecidableEq V] {w : V → V → ℝ}

lemma complete_le_of_heat (hH : HeatComparison w) {t : ℝ} (ht : 0 ≤ t)
    (hmix : ∀ x y, 1 / (2 * (Fintype.card V : ℝ)) ≤ cardHeat w t x y) (f : Perm V → ℝ) :
    1 / (2 * (Fintype.card V : ℝ)) * (f ⬝ᵥ (complete V *ᵥ f)) ≤ t * (f ⬝ᵥ (deckLap w *ᵥ f)) := by
  set c : ℝ := 1 / (2 * (Fintype.card V : ℝ)) with hc
  have h1 := deckLap_energy_mono (w := fun _ _ : V => c * 1) (w' := fun x y => cardHeat w t x y)
    (fun x y _ => by rw [mul_one]; exact hmix x y) f
  have h2 : deckLap (fun _ _ : V => c * 1) = c • complete V := deckLap_smul c fun _ _ : V => (1 : ℝ)
  rw [h2, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
  exact h1.trans (hH t ht f)

/-- The eigenvalues of `L` on the pure functions of `k ≤ N / 2` cards. -/
lemma pure_eigenvalue_ge (hH : HeatComparison w) {t : ℝ} (ht : 0 < t)
    (hmix : ∀ x y, 1 / (2 * (Fintype.card V : ℝ)) ≤ cardHeat w t x y) {S : Finset V}
    (hS : 2 * S.card ≤ Fintype.card V) {f : Perm V → ℝ} {ν : ℝ} (hf : f ∈ pure S) (h1 : f ⬝ᵥ f = 1)
    (hν : deckLap w *ᵥ f = ν • f) : (S.card : ℝ) / (4 * t) ≤ ν := by
  have h2 := complete_le_of_heat hH ht.le hmix f
  have h3 := complete_energy_pure hf
  rw [h1, mul_one] at h3
  rw [hν, dotProduct_smul, h1, smul_eq_mul, mul_one] at h2
  have hSN : 2 * (S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast hS
  rcases Nat.eq_zero_or_pos S.card with h0 | h0
  · rw [h0] at h3 ⊢
    have h4 : 0 ≤ t * ν := by
      refine le_trans (mul_nonneg (by positivity) ?_) h2
      simpa using h3
    have h5 : 0 ≤ ν := nonneg_of_mul_nonneg_right h4 ht
    simpa using h5
  · have hk : (1 : ℝ) ≤ S.card := by exact_mod_cast h0
    have hN : (0 : ℝ) < Fintype.card V := by linarith
    have h4 : (S.card : ℝ) * (Fintype.card V / 2) ≤ f ⬝ᵥ (complete V *ᵥ f) :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) h3
    have h5 : (S.card : ℝ) / 4 ≤ t * ν := by
      refine le_trans (le_of_eq ?_)
        ((mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 1 / (2 * (Fintype.card V : ℝ)))).trans h2)
      field_simp
      ring
    rw [div_le_iff₀ (by positivity)]
    linarith

/-- The eigenvalues of `L` on the high layers. -/
lemma high_eigenvalue_ge [Nonempty V] (hH : HeatComparison w) {t : ℝ} (ht : 0 < t)
    (hmix : ∀ x y, 1 / (2 * (Fintype.card V : ℝ)) ≤ cardHeat w t x y) {K : ℕ}
    {f : Perm V → ℝ} {ν : ℝ} (hf : f ∈ highLayers V K) (h1 : f ⬝ᵥ f = 1)
    (hν : deckLap w *ᵥ f = ν • f) :
    min ((K : ℝ) + 1) ((Fintype.card V : ℝ) / 2) / (4 * t) ≤ ν := by
  have h2 := complete_le_of_heat hH ht.le hmix f
  have h3 := complete_energy_high (Fintype.card V) V rfl K f hf
  rw [h1, mul_one] at h3
  rw [hν, dotProduct_smul, h1, smul_eq_mul, mul_one] at h2
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h5 : min ((K : ℝ) + 1) ((Fintype.card V : ℝ) / 2) / 4 ≤ t * ν := by
    refine le_trans (le_of_eq ?_)
      ((mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 / (2 * (Fintype.card V : ℝ)))).trans h2)
    field_simp
    ring
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- An orthonormal family of eigenvectors contributes at most the whole trace. -/
lemma sum_exp_le_returnTrace (w : V → V → ℝ) (T : ℝ) {n : ℕ} {v : Fin n → Perm V → ℝ} {ν : Fin n → ℝ}
    (hv : IsEigenFamily (deckLap w) v ν) : ∑ j, Real.exp (-(2 * T) * ν j) ≤ returnTrace w T := by
  obtain ⟨p, e, μ, he, hes⟩ := exists_eigenFamily_top (deckLap_isSymm w)
  have h1 : IsEigenFamily (-(2 * T) • deckLap w) e fun j => -(2 * T) * μ j :=
    ⟨he.orth, fun j => by rw [Matrix.smul_mulVec, he.eig, smul_smul]⟩
  have h2 : returnTrace w T = ∑ j, Real.exp (-(2 * T) * μ j) := trace_exp_eq_sum h1 hes
  rw [h2]
  exact sum_le_sum_of_mem_span (deckLap_isSymm w) hv he.eig (fun j => hes (v j))
    (φ := fun t => Real.exp (-(2 * T) * t)) fun t => (Real.exp_pos _).le

/-- The number of orthonormal functions in `pure S`. -/
lemma card_family_pure_le {S : Finset V} {n : ℕ} {v : Fin n → Perm V → ℝ}
    (hv : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0) (hS : ∀ j, v j ∈ pure S) :
    (n : ℝ) ≤ (Fintype.card V : ℝ) ^ S.card := by
  have h1 : ∀ i j, lift S (v i) ⬝ᵥ lift S (v j) = if i = j then 1 else 0 := fun i j => by
    rw [lift_dotProduct _ (mem_pure.1 (hS j)).1, hv]
  have h2 := (linearIndependent_of_orth (e := fun j => lift S (v j)) h1).fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_coe] at h2
  exact_mod_cast h2

/-- The number of orthonormal functions of the deck. -/
lemma card_family_le {n : ℕ} {v : Fin n → Perm V → ℝ}
    (hv : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0) :
    (n : ℝ) ≤ (Fintype.card V : ℝ) ^ Fintype.card V := by
  have h2 := (linearIndependent_of_orth hv).fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_perm] at h2
  exact_mod_cast h2.trans (Nat.factorial_le_pow _)

/-- If every entry of the heat kernel at time `t` is at least half of the uniform value, then the return trace is at most
`4` from the time `4 t log N` on. -/
theorem returnTrace_le_four [Nonempty V] (hH : HeatComparison w) {t : ℝ} (ht : 0 < t)
    (hmix : ∀ x y, 1 / (2 * (Fintype.card V : ℝ)) ≤ cardHeat w t x y) {T : ℝ}
    (hT : 4 * t * Real.log (Fintype.card V) ≤ T) : returnTrace w T ≤ 4 := by
  set N : ℝ := (Fintype.card V : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hN0 : 0 < N := zero_lt_one.trans_le hN1
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hT0 : 0 ≤ T := le_trans (by positivity) hT
  -- an eigenvalue `≥ a / (4 t)` contributes at most `N ^ (- 2 a)`
  have hexp : ∀ {a ν : ℝ}, 0 ≤ a → a / (4 * t) ≤ ν →
      Real.exp (-(2 * T) * ν) ≤ Real.exp (-(2 * a * Real.log N)) := by
    intro a ν ha hν
    refine Real.exp_le_exp.2 ?_
    have h1 : 2 * a * Real.log N ≤ 2 * T * (a / (4 * t)) := by
      calc 2 * a * Real.log N = 2 * (4 * t * Real.log N) * (a / (4 * t)) := by field_simp
        _ ≤ 2 * T * (a / (4 * t)) := by gcongr
    have h2 : 2 * T * (a / (4 * t)) ≤ 2 * T * ν := by gcongr
    linarith
  have hpow : ∀ k : ℕ, Real.exp (-(2 * k * Real.log N)) = (N⁻¹) ^ k * (N⁻¹) ^ k := by
    intro k
    rw [← pow_add, ← Real.exp_log (inv_pos.2 hN0), ← Real.exp_nat_mul, Real.log_inv]
    congr 1
    push_cast; ring
  have h := returnTrace_le_layers w T (Fintype.card V / 2) (b := N⁻¹) (C := 1) (by positivity) ?_ ?_
  · refine h.trans ?_
    rw [← hN, mul_inv_cancel₀ hN0.ne']
    have h1 := Real.exp_one_lt_d9
    linarith
  · intro S hS n v ν hv hvS
    have h1 : ∀ j, Real.exp (-(2 * T) * ν j) ≤ (N⁻¹) ^ S.card * (N⁻¹) ^ S.card := by
      intro j
      rw [← hpow]
      refine hexp (Nat.cast_nonneg _) ?_
      exact pure_eigenvalue_ge hH ht hmix (by omega) (hvS j) (by rw [hv.orth, if_pos rfl]) (hv.eig j)
    calc ∑ j, Real.exp (-(2 * T) * ν j) ≤ ∑ _j : Fin n, (N⁻¹) ^ S.card * (N⁻¹) ^ S.card :=
          Finset.sum_le_sum fun j _ => h1 j
      _ = n * ((N⁻¹) ^ S.card * (N⁻¹) ^ S.card) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ N ^ S.card * ((N⁻¹) ^ S.card * (N⁻¹) ^ S.card) :=
          mul_le_mul_of_nonneg_right (card_family_pure_le hv.orth hvS) (by positivity)
      _ = (N⁻¹) ^ S.card := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hN0.ne', one_pow, one_mul]
  · intro n v ν hv hvK
    have hmin : min (((Fintype.card V / 2 : ℕ) : ℝ) + 1) (N / 2) = N / 2 := by
      refine min_eq_right ?_
      have h1 : Fintype.card V ≤ 2 * (Fintype.card V / 2 + 1) := by omega
      have h2 : N ≤ 2 * (((Fintype.card V / 2 : ℕ) : ℝ) + 1) := by rw [hN]; exact_mod_cast h1
      linarith
    have h1 : ∀ j, Real.exp (-(2 * T) * ν j) ≤ (N ^ Fintype.card V)⁻¹ := by
      intro j
      have h2 := high_eigenvalue_ge hH ht hmix (hvK j) (by rw [hv.orth, if_pos rfl]) (hv.eig j)
      rw [← hN, hmin] at h2
      refine (hexp (by positivity) h2).trans (le_of_eq ?_)
      rw [← Real.exp_log (pow_pos hN0 (Fintype.card V)), ← Real.exp_neg, Real.log_pow]
      congr 1
      rw [← hN]; ring
    calc ∑ j, Real.exp (-(2 * T) * ν j) ≤ ∑ _j : Fin n, (N ^ Fintype.card V)⁻¹ :=
          Finset.sum_le_sum fun j _ => h1 j
      _ = n * (N ^ Fintype.card V)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ N ^ Fintype.card V * (N ^ Fintype.card V)⁻¹ :=
          mul_le_mul_of_nonneg_right (card_family_le hv.orth) (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)

/-- The high layers. Their eigenvalues are at least `κ N / (4 t)`, and between the times `T` and `(1 + δ) T` this beats the
bound `e ^ M` for the whole return trace. -/
lemma sum_exp_high_le [Nonempty V] (hH : HeatComparison w) {t : ℝ} (ht : 0 < t)
    (hmix : ∀ x y, 1 / (2 * (Fintype.card V : ℝ)) ≤ cardHeat w t x y) {κ : ℝ} (hκ : κ ≤ 1 / 2) {K : ℕ}
    (hK : κ * Fintype.card V ≤ (K : ℝ) + 1) {δ T M Y : ℝ} (hδ : 0 ≤ δ) (hT : 0 ≤ T)
    (hlog : Real.log (returnTrace w T) ≤ M)
    (hbig : M + Y ≤ 2 * δ * T * (κ * Fintype.card V / (4 * t))) {k : ℕ} {v : Fin k → Perm V → ℝ} {ν : Fin k → ℝ}
    (hv : IsEigenFamily (deckLap w) v ν) (hvK : ∀ j, v j ∈ highLayers V K) :
    ∑ j, Real.exp (-(2 * ((1 + δ) * T)) * ν j) ≤ Real.exp (-Y) := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h1 : ∀ j, κ * Fintype.card V / (4 * t) ≤ ν j := by
    intro j
    refine le_trans ?_ (high_eigenvalue_ge hH ht hmix (hvK j) (by rw [hv.orth, if_pos rfl]) (hv.eig j))
    refine div_le_div_of_nonneg_right (le_min hK ?_) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hκ hN.le]
  have h2 : ∀ j, Real.exp (-(2 * ((1 + δ) * T)) * ν j) ≤
      Real.exp (-(2 * δ * T * (κ * Fintype.card V / (4 * t)))) * Real.exp (-(2 * T) * ν j) := by
    intro j
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 := mul_le_mul_of_nonneg_left (h1 j) (by positivity : 0 ≤ 2 * δ * T)
    linarith only [h3]
  have h4 : ∑ j, Real.exp (-(2 * T) * ν j) ≤ Real.exp M := by
    refine (sum_exp_le_returnTrace w T hv).trans ?_
    have h5 : 0 < returnTrace w T := zero_lt_one.trans_le (one_le_returnTrace _ _)
    rw [← Real.exp_log h5]
    exact Real.exp_le_exp.2 hlog
  calc ∑ j, Real.exp (-(2 * ((1 + δ) * T)) * ν j)
      ≤ ∑ j, Real.exp (-(2 * δ * T * (κ * Fintype.card V / (4 * t)))) * Real.exp (-(2 * T) * ν j) :=
        Finset.sum_le_sum fun j _ => h2 j
    _ ≤ Real.exp (-(2 * δ * T * (κ * Fintype.card V / (4 * t)))) * Real.exp M := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    _ ≤ Real.exp (-Y) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith only [hbig])

end Mix

/-! ### Numbers -/

/-- `1 - e^(-x) ≥ x - x² / 2`. -/
lemma sub_sq_le_one_sub_exp_neg {x : ℝ} (hx : 0 ≤ x) : x - x ^ 2 / 2 ≤ 1 - Real.exp (-x) := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : 0 < 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  have h3 : 1 ≤ (1 - x + x ^ 2 / 2) * Real.exp x := by
    have h4 := mul_le_mul_of_nonneg_left h1 h2.le
    nlinarith [sq_nonneg (x ^ 2)]
  have h5 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h6 : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
    calc Real.exp (-x) = Real.exp (-x) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-x) * ((1 - x + x ^ 2 / 2) * Real.exp x) :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = (1 - x + x ^ 2 / 2) * (Real.exp (-x) * Real.exp x) := by ring
      _ = _ := by rw [h5, mul_one]
  linarith

/-- The numbers behind the high layers. -/
lemma high_layers_number {N Λ δ κ L t g T m x : ℝ} (hN : 0 < N) (hg : 0 < g) (ht : 0 < t) (hL : 0 < L)
    (htg : t * g = L) (hTg : T * (2 * g) = Λ) (hx : x ≤ N) (h : 4 * L * (4 * m + 1) ≤ δ * κ * Λ) :
    4 * m * N + x ≤ 2 * δ * T * (κ * N / (4 * t)) := by
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ hg
  calc (4 * m * N + x) * (4 * t) * g = 4 * (t * g) * (4 * m * N + x) := by ring
    _ = 4 * L * (4 * m * N + x) := by rw [htg]
    _ ≤ 4 * L * ((4 * m + 1) * N) :=
        mul_le_mul_of_nonneg_left (by linarith only [hx]) (by positivity)
    _ = 4 * L * (4 * m + 1) * N := by ring
    _ ≤ δ * κ * Λ * N := mul_le_mul_of_nonneg_right h hN.le
    _ = 2 * δ * T * (κ * N) * g := by rw [← hTg]; ring

/-- The numbers behind the low layers. Here `S` is the sum over one card, `e ^ Λ` the number of places, and `P` a power of
the number of factors. -/
lemma low_layers_number {Λ δ a S P : ℝ} (hΛ : 0 < Λ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (ha : 0 ≤ a)
    (haδ : a * (δ / 8) = (1 + δ) * Λ) (hP : 1 ≤ P) (hS : 0 ≤ S)
    (h : S ≤ 2 * (P * Real.exp (-(a * (1 - Real.exp (-(δ / 8)))))) +
      Real.exp Λ * Real.exp (-(a * (1 - Real.exp (-(4 * (δ / 8))))))) :
    Real.exp Λ * (Real.exp (a * (δ ^ 2 / 128)) * S) ≤ 3 * P * Real.exp (-(3 * δ / 8) * Λ) := by
  have hδδ : 0 < δ * (1 - δ) := mul_pos hδ0 (sub_pos.2 hδ1)
  have hone : (1 + δ / 2) * Λ ≤ a * (1 - Real.exp (-(δ / 8))) := by
    have h1 := mul_le_mul_of_nonneg_left (sub_sq_le_one_sub_exp_neg (by positivity : 0 ≤ δ / 8)) ha
    have h3 : a * (δ / 8 - (δ / 8) ^ 2 / 2) = (1 + δ) * Λ * (1 - δ / 16) := by rw [← haδ]; ring
    have h4 : 1 + δ / 2 ≤ (1 + δ) * (1 - δ / 16) := by linarith only [hδ0, hδδ]
    have h5 := mul_le_mul_of_nonneg_right h4 hΛ.le
    rw [h3] at h1
    linarith only [h1, h5]
  have hfour : 3 * Λ ≤ a * (1 - Real.exp (-(4 * (δ / 8)))) := by
    have h1 := mul_le_mul_of_nonneg_left (sub_sq_le_one_sub_exp_neg (by positivity : 0 ≤ 4 * (δ / 8))) ha
    have h3 : a * (4 * (δ / 8) - (4 * (δ / 8)) ^ 2 / 2) = (1 + δ) * Λ * (4 - δ) := by rw [← haδ]; ring
    have h4 : 3 ≤ (1 + δ) * (4 - δ) := by linarith only [hδ0, hδδ]
    have h5 := mul_le_mul_of_nonneg_right h4 hΛ.le
    rw [h3] at h1
    linarith only [h1, h5]
  have haη : a * (δ ^ 2 / 128) ≤ δ / 8 * Λ := by
    have h1 : a * (δ ^ 2 / 128) = (1 + δ) * Λ * (δ / 16) := by rw [← haδ]; ring
    rw [h1]
    linarith only [mul_pos hδδ hΛ]
  have hS' : S ≤ 2 * (P * Real.exp (-((1 + δ / 2) * Λ))) + Real.exp Λ * Real.exp (-(3 * Λ)) := by
    refine h.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hone))
        (zero_le_one.trans hP)) zero_le_two
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hfour)) (Real.exp_pos _).le
  have hA : Real.exp Λ * (Real.exp (δ / 8 * Λ) * (2 * (P * Real.exp (-((1 + δ / 2) * Λ))))) =
      2 * P * Real.exp (-(3 * δ / 8) * Λ) := by
    have h3 : Real.exp (-(3 * δ / 8) * Λ) =
        Real.exp Λ * (Real.exp (δ / 8 * Λ) * Real.exp (-((1 + δ / 2) * Λ))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [h3]; ring
  have hB : Real.exp Λ * (Real.exp (δ / 8 * Λ) * (Real.exp Λ * Real.exp (-(3 * Λ)))) ≤
      Real.exp (-(3 * δ / 8) * Λ) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    linarith only [mul_lt_mul_of_pos_right hδ1 hΛ, hΛ]
  calc Real.exp Λ * (Real.exp (a * (δ ^ 2 / 128)) * S)
      ≤ Real.exp Λ * (Real.exp (δ / 8 * Λ) * (2 * (P * Real.exp (-((1 + δ / 2) * Λ))) +
          Real.exp Λ * Real.exp (-(3 * Λ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.2 haη) hS' hS (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ = Real.exp Λ * (Real.exp (δ / 8 * Λ) * (2 * (P * Real.exp (-((1 + δ / 2) * Λ))))) +
          Real.exp Λ * (Real.exp (δ / 8 * Λ) * (Real.exp Λ * Real.exp (-(3 * Λ)))) := by ring
    _ ≤ 2 * P * Real.exp (-(3 * δ / 8) * Λ) + Real.exp (-(3 * δ / 8) * Λ) := by
        rw [hA]; exact add_le_add le_rfl hB
    _ ≤ 3 * P * Real.exp (-(3 * δ / 8) * Λ) := by
        linarith only [mul_le_mul_of_nonneg_right hP (Real.exp_pos (-(3 * δ / 8) * Λ)).le]

/-! ### Products -/

section Product

variable {n : ℕ} {W : Fin n → Type u} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
  {w : ∀ i, W i → W i → ℝ}

/-- The trace of the heat kernel of one card on a product. -/
lemma trace_cardHeat_product_le (hw : ∀ i, IsNetwork (w i)) {g : ℝ} (hg : ∀ i, GapAtLeast (w i) g)
    {ℓ : ℝ} (hℓ : ∀ i, (Fintype.card (W i) : ℝ) ≤ ℓ) {t : ℝ} (ht : 0 ≤ t) :
    trace (cardHeat (productRates w) t) ≤ Real.exp (n * (ℓ * Real.exp (-t * g))) := by
  have h1 : trace (cardHeat (productRates w) t) = ∏ i, trace (cardHeat (w i) t) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun x _ => cardHeat_product hw t x x
  have h2 : ∀ i, 0 ≤ trace (cardHeat (w i) t) := fun i =>
    Finset.sum_nonneg fun x _ => cardHeat_nonneg (hw i).nonneg ht x x
  have h3 : ∀ i, trace (cardHeat (w i) t) ≤ Real.exp (ℓ * Real.exp (-t * g)) := by
    intro i
    obtain ⟨x0⟩ : Nonempty (W i) := (hw i).connected.nonempty
    have hc : (0 : ℝ) < Fintype.card (W i) := by
      have : Nonempty (W i) := ⟨x0⟩
      exact_mod_cast Fintype.card_pos
    have h4 : ∀ x, cardHeat (w i) t x x ≤ (Fintype.card (W i) : ℝ)⁻¹ + Real.exp (-t * g) := by
      intro x
      have h5 := (abs_le.1 (cardHeat_sub_le (hw i) (hg i) ht x x)).2
      linarith
    calc trace (cardHeat (w i) t) ≤ ∑ _x : W i, ((Fintype.card (W i) : ℝ)⁻¹ + Real.exp (-t * g)) :=
          Finset.sum_le_sum fun x _ => h4 x
      _ = 1 + Fintype.card (W i) * Real.exp (-t * g) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add, mul_inv_cancel₀ hc.ne']
      _ ≤ ℓ * Real.exp (-t * g) + 1 := by
          have h5 := mul_le_mul_of_nonneg_right (hℓ i) (Real.exp_pos (-t * g)).le
          linarith
      _ ≤ _ := Real.add_one_le_exp _
  rw [h1]
  calc ∏ i, trace (cardHeat (w i) t) ≤ ∏ _i : Fin n, Real.exp (ℓ * Real.exp (-t * g)) :=
        Finset.prod_le_prod₀ (fun i _ => h2 i) fun i _ => h3 i
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]

/-- The product is cut into blocks of at most `m` factors. When every block is mixed, the logarithm of the return trace is at
most `4 m` times the number of places. -/
lemma log_returnTrace_le_of_blocks
    (hHC : ∀ (V : Type u) [Fintype V] [DecidableEq V] (w : V → V → ℝ), (∀ x y, w x y = w y x) →
      (∀ x y, 0 ≤ w x y) → HeatComparison w)
    {ℓ : ℕ} (hn : 0 < n) {g : ℝ} (hw : ∀ i, IsFactor g ℓ (w i)) {m : ℕ} (hm : n ≤ m * m) (hmn : m ≤ n)
    (hℓ : (1 : ℝ) ≤ ℓ) {t T : ℝ} (ht : 0 < t) (htg : (ℓ : ℝ) * Real.exp (-t * g) ≤ 1 / (2 * n))
    (hT : 4 * t * (m * Real.log ℓ) ≤ T) :
    Real.log (returnTrace (productRates w) T) ≤ 4 * m * Fintype.card (∀ i, W i) := by
  refine log_returnTrace_blocks (g := g) (T := T) (ℓ := ℓ) (m := m) ?_ m (Fin n) W w hw
    (by rw [Fintype.card_fin]; exact hm)
  intro ι _ _ W' _ _ w' hw' hι
  have hNe' : ∀ i, Nonempty (W' i) := fun i => (hw' i).net.connected.nonempty
  refine returnTrace_le_four (t := t)
    (hHC _ _ (productRates_symm fun i => (hw' i).net) (productRates_nonneg fun i => (hw' i).net)) ht
    (cardHeat_product_ge (fun i => (hw' i).net) (fun i => (hw' i).gap) (hι.trans hmn) hn
      (fun i => by exact_mod_cast (hw' i).card_le) ht.le htg) (le_trans ?_ hT)
  have h3 : (Fintype.card (∀ i, W' i) : ℝ) ≤ (ℓ : ℝ) ^ m := by
    rw [Fintype.card_pi, Nat.cast_prod]
    calc ∏ i, (Fintype.card (W' i) : ℝ) ≤ ∏ _i : ι, (ℓ : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => by
            exact_mod_cast (hw' i).card_le
      _ = (ℓ : ℝ) ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ (ℓ : ℝ) ^ m := pow_le_pow_right₀ hℓ hι
  have h4 := Real.log_le_log (by exact_mod_cast Fintype.card_pos) h3
  rw [Real.log_pow] at h4
  exact mul_le_mul_of_nonneg_left h4 (by positivity)

/-- The sum over one card on a product. -/
lemma cardSum_product_le [Nonempty (∀ i, W i)] (hnet : IsNetwork (productRates w)) {g ℓ : ℝ} (hg : 0 < g)
    (hgap : GapAtLeast (productRates w) g) (hw : ∀ i, IsNetwork (w i)) (hwg : ∀ i, GapAtLeast (w i) g)
    (hℓ : ∀ i, (Fintype.card (W i) : ℝ) ≤ ℓ) (hnℓ : 1 ≤ (n : ℝ) * ℓ) {u a : ℝ} (hu : 0 < u) (ha : 0 ≤ a)
    {q : ℕ} {e : Fin q → (∀ i, W i) → ℝ} {μ : Fin q → ℝ} (he : IsEigenFamily (lapMatrix (productRates w)) e μ)
    (hes : ∀ f, f ∈ Submodule.span ℝ (Set.range e)) :
    cardSum μ (u / g) a ≤ 2 * (((n : ℝ) * ℓ) ^ 4 * Real.exp (-(a * (1 - Real.exp (-u))))) +
      Fintype.card (∀ i, W i) * Real.exp (-(a * (1 - Real.exp (-(4 * u))))) := by
  have hX : 0 < (n : ℝ) * ℓ := zero_lt_one.trans_le hnℓ
  have hug : u / g * g = u := div_mul_cancel₀ u hg.ne'
  obtain ⟨r, hr0, hru⟩ : ∃ r : ℝ, 0 ≤ r ∧ r * u = Real.log ((n : ℝ) * ℓ) :=
    ⟨Real.log ((n : ℝ) * ℓ) / u, div_nonneg (Real.log_nonneg hnℓ) hu.le, div_mul_cancel₀ _ hu.ne'⟩
  have hθ : trace (cardHeat (productRates w) (r * (u / g))) ≤ 1 + 2 := by
    refine (trace_cardHeat_product_le hw hwg hℓ (mul_nonneg hr0 (div_pos hu hg).le)).trans ?_
    have h1 : -(r * (u / g)) * g = -Real.log ((n : ℝ) * ℓ) := by
      rw [neg_mul, mul_assoc, hug, hru]
    have h3 : (n : ℝ) * (ℓ * Real.exp (-(r * (u / g)) * g)) = 1 := by
      rw [h1, Real.exp_neg, Real.exp_log hX, ← mul_assoc, mul_inv_cancel₀ hX.ne']
    rw [h3]
    linarith only [Real.exp_one_lt_d9]
  have h := cardSum_le hnet hgap he hes (div_pos hu hg) ha hr0 hθ
  have h4 : Real.exp (4 * u * r) = ((n : ℝ) * ℓ) ^ 4 := by
    have h1 : 4 * u * r = ((4 : ℕ) : ℝ) * Real.log ((n : ℝ) * ℓ) := by rw [← hru]; push_cast; ring
    rw [h1, Real.exp_nat_mul, Real.exp_log hX]
  rw [hug, h4] at h
  exact h

/-- **The upper bound with explicit numbers.** -/
theorem returnTrace_product_le
    (hHC : ∀ (V : Type u) [Fintype V] [DecidableEq V] (w : V → V → ℝ), (∀ x y, w x y = w y x) →
      (∀ x y, 0 ≤ w x y) → HeatComparison w)
    (hnet : IsNetwork (productRates w)) {ℓ : ℕ} (hn : 0 < n) {g : ℝ} (hg0 : 0 < g)
    (hgap : GapAtLeast (productRates w) g) (hw : ∀ i, IsFactor g ℓ (w i))
    (h2 : ∀ i, 2 ≤ Fintype.card (W i)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {p m : ℕ} (hp0 : 0 < p)
    (hp : Real.log (2 * ℓ) ≤ p * (δ / 8)) (hm : n ≤ m * m) (hmn : m ≤ n)
    (hsmall : 8 * Real.log (2 * n * ℓ) * (m * Real.log ℓ) ≤ n * Real.log 2)
    (hlarge : 4 * Real.log (2 * n * ℓ) * (4 * m + 1) ≤
      δ * (δ ^ 2 / 128) ^ (4 * p) * (n * Real.log 2)) :
    returnTrace (productRates w)
        ((1 + δ) * (Real.log (Fintype.card (∀ i, W i)) / (2 * g))) ≤
      Real.exp (3 * (n * ℓ : ℝ) ^ 4 * Real.exp (-(3 * δ / 8) * (n * Real.log 2))) +
        Real.exp (-(n : ℝ)) := by
  have hNe : ∀ i, Nonempty (W i) := fun i => (hw i).net.connected.nonempty
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hℓ2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast (h2 ⟨0, hn⟩).trans (hw ⟨0, hn⟩).card_le
  have hℓ1 : (1 : ℝ) ≤ ℓ := one_le_two.trans hℓ2
  have hnℓ : (1 : ℝ) ≤ n * ℓ := one_le_mul_of_one_le_of_one_le hn1 hℓ1
  have hcardℓ : ∀ i, (Fintype.card (W i) : ℝ) ≤ ℓ := fun i => by exact_mod_cast (hw i).card_le
  -- the number of places is `e ^ Λ`
  have hN0 : (0 : ℝ) < Fintype.card (∀ i, W i) := by exact_mod_cast Fintype.card_pos
  have hN2 : (2 : ℝ) ^ n ≤ Fintype.card (∀ i, W i) := by
    rw [Fintype.card_pi, Nat.cast_prod]
    calc (2 : ℝ) ^ n = ∏ _i : Fin n, (2 : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => by exact_mod_cast h2 i
  have hNn : (n : ℝ) ≤ Fintype.card (∀ i, W i) := by
    have h1 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
    exact h1.trans hN2
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = Real.log (Fintype.card (∀ i, W i)) := ⟨_, rfl⟩
  have hexpΛ : (Fintype.card (∀ i, W i) : ℝ) = Real.exp Λ := by rw [hΛ, Real.exp_log hN0]
  have hΛn : n * Real.log 2 ≤ Λ := by
    have h1 := Real.log_le_log (by positivity) hN2
    rwa [Real.log_pow, ← hΛ] at h1
  have hΛ0 : 0 < Λ :=
    lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le hn1) (Real.log_pos one_lt_two)) hΛn
  -- the time after which one card is spread out everywhere
  have hL0 : 0 < Real.log (2 * n * ℓ) := Real.log_pos (by linarith only [hnℓ])
  obtain ⟨t, ht0, htL⟩ : ∃ t : ℝ, 0 < t ∧ t * g = Real.log (2 * n * ℓ) :=
    ⟨Real.log (2 * n * ℓ) / g, div_pos hL0 hg0, div_mul_cancel₀ _ hg0.ne'⟩
  have htg : (ℓ : ℝ) * Real.exp (-t * g) ≤ 1 / (2 * n) := by
    rw [neg_mul, htL, Real.exp_neg, Real.exp_log (by linarith only [hnℓ])]
    refine le_of_eq ?_
    field_simp
  -- half of the time `log N / g`
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = Λ / (2 * g) := ⟨_, rfl⟩
  have hTg : T * (2 * g) = Λ := by rw [hT]; exact div_mul_cancel₀ _ (by positivity)
  have hT0 : 0 < T := by rw [hT]; exact div_pos hΛ0 (by positivity)
  have hblocks := log_returnTrace_le_of_blocks hHC hn hw hm hmn hℓ1 (T := T) ht0 htg (by
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 * g)
    calc 4 * t * (m * Real.log ℓ) * (2 * g) = 8 * (t * g) * (m * Real.log ℓ) := by ring
      _ ≤ n * Real.log 2 := by rw [htL]; exact hsmall
      _ ≤ T * (2 * g) := by rw [hTg]; exact hΛn)
  have hmix := cardHeat_product_ge (fun i => (hw i).net) (fun i => (hw i).gap)
    (Fintype.card_fin n).le hn hcardℓ ht0.le htg
  have hH := hHC _ (productRates w) hnet.symm hnet.nonneg
  -- the border between the low and the high layers
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (δ ^ 2 / 128) ^ (4 * p) := ⟨_, rfl⟩
  have hη0 : 0 < δ ^ 2 / 128 := by positivity
  have hη1 : δ ^ 2 / 128 ≤ 1 / 128 := by
    have h1 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
    linarith only [h1]
  have hκ0 : 0 < κ := by rw [hκ]; exact pow_pos hη0 _
  have hκ1 : κ ≤ 1 / 2 := by
    have h1 : (δ ^ 2 / 128) ^ (4 * p) ≤ (δ ^ 2 / 128) ^ 1 :=
      pow_le_pow_of_le_one hη0.le (by linarith only [hη1]) (by omega)
    rw [pow_one, ← hκ] at h1
    linarith only [h1, hη1]
  obtain ⟨K, hK1, hK2⟩ : ∃ K : ℕ, κ * Fintype.card (∀ i, W i) ≤ (K : ℝ) + 1 ∧
      (K : ℝ) ≤ κ * Fintype.card (∀ i, W i) :=
    ⟨⌊κ * Fintype.card (∀ i, W i)⌋₊, (Nat.lt_floor_add_one _).le, Nat.floor_le (mul_pos hκ0 hN0).le⟩
  have hbig := high_layers_number (m := (m : ℝ)) (δ := δ) (κ := κ) hN0 hg0 ht0 hL0 htL hTg hNn (by
    rw [hκ]
    exact hlarge.trans (mul_le_mul_of_nonneg_left hΛn (mul_pos hδ0 (pow_pos hη0 _)).le))
  -- the sum over one card
  obtain ⟨q, e, μ, he, hes⟩ := exists_eigenFamily_top (lapMatrix_isSymm hnet.symm)
  have hu0 : 0 < δ / 8 := by positivity
  have hs0 : 0 < δ / 8 / g := div_pos hu0 hg0
  have hT1 : 0 ≤ (1 + δ) * T := by positivity
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 * ((1 + δ) * T) / (δ / 8 / g) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have haδ : a * (δ / 8) = (1 + δ) * Λ := by
    rw [ha, div_div_eq_mul_div, div_mul_cancel₀ _ hu0.ne', ← hTg]; ring
  have hsum := cardSum_product_le hnet hg0 hgap (fun i => (hw i).net) (fun i => (hw i).gap) hcardℓ hnℓ hu0 ha0
    he hes
  -- low layers
  have hlow : ∀ S : Finset (∀ i, W i), S.card ≤ K →
      ∀ (k : ℕ) (v : Fin k → Perm (∀ i, W i) → ℝ) (ν : Fin k → ℝ),
      IsEigenFamily (deckLap (productRates w)) v ν → (∀ j, v j ∈ pure S) →
        ∑ j, Real.exp (-(2 * ((1 + δ) * T)) * ν j) ≤
          (Real.exp (a * (δ ^ 2 / 128)) * cardSum μ (δ / 8 / g) a) ^ S.card := by
    intro S hS k v ν hv hvS
    have h := trace_pure_le hnet hH he hes hs0 hT1 (η := δ ^ 2 / 128) (S := S) (fun B hB => by
      refine small_sets (fun i => (hw i).net) hg0 (fun i => (hw i).gap) hℓ1 hcardℓ hu0 hp0 hp hη0.le B ?_
      rw [hB, ← hκ]
      exact (Nat.cast_le.2 hS).trans hK2) hv hvS
    rwa [← ha] at h
  rw [← hΛ, ← hT]
  refine (returnTrace_le_layers (productRates w) ((1 + δ) * T) K
    (mul_nonneg (Real.exp_pos _).le (cardSum_nonneg _ _ _)) hlow fun k v ν hv hvK =>
      sum_exp_high_le hH ht0 hmix hκ1 hK1 hδ0.le hT0.le hblocks hbig hv hvK).trans ?_
  refine add_le_add (Real.exp_le_exp.2 ?_) le_rfl
  rw [hexpΛ] at hsum ⊢
  refine (low_layers_number hΛ0 hδ0 hδ1 ha0 haδ (one_le_pow₀ hnℓ) (cardSum_nonneg _ _ _) hsum).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hΛn (by positivity : 0 ≤ 3 * δ / 8)]

end Product

end

end FullDeckCutoff
