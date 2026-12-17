import GroupApproximation.FullDeck.LowLayers
import GroupApproximation.FullDeck.SmallSets
import GroupApproximation.FullDeck.RowsColumns

/-!
# The upper bound for a product of networks

* `complete_le_of_heat`: a network whose heat kernel at time `t` is at least half of the uniform value everywhere has at
  least the energy of the complete graph, divided by `2 N t`.
* `returnTrace_le_four`: the deck on such a network has a return trace of at most `4` at the time `4 t log N`.
* `returnTrace_product_le`: an explicit bound for the return trace of a product of `n` networks at the time
  `(1 + δ) log N / (2 g)`, under two conditions that hold for all large `n`.

The inequality `HeatComparison` is an argument here; it is proved in its own file.
-/

set_option autoImplicit false

open Matrix hiding swap
open Equiv (Perm swap)

namespace GroupApproximation.FullDeck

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
        Finset.prod_le_prod (fun i _ => h2 i) fun i _ => h3 i
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]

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
  classical
  have hNe : ∀ i, Nonempty (W i) := fun i => (hw i).net.connected.nonempty
  set N : ℝ := (Fintype.card (∀ i, W i) : ℝ) with hN
  set Λ : ℝ := Real.log N with hΛ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hℓ2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast (h2 ⟨0, hn⟩).trans (hw ⟨0, hn⟩).card_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcardℓ : ∀ i, (Fintype.card (W i) : ℝ) ≤ ℓ := fun i => by exact_mod_cast (hw i).card_le
  -- the number of places
  have hN2 : (2 : ℝ) ^ n ≤ N := by
    rw [hN, Fintype.card_pi, Nat.cast_prod]
    calc (2 : ℝ) ^ n = ∏ _i : Fin n, (2 : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by norm_num) fun i _ => by exact_mod_cast h2 i
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN2
  have hΛn : n * Real.log 2 ≤ Λ := by
    have h1 := Real.log_le_log (by positivity) hN2
    rwa [Real.log_pow] at h1
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛn
  have hNn : (n : ℝ) ≤ N := by
    have h1 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
    exact h1.trans hN2
  have hexpΛ : Real.exp Λ = N := Real.exp_log hN0
  -- the time after which one card is spread out everywhere
  set lg : ℝ := Real.log (2 * n * ℓ) with hlg
  have hlg0 : 0 < lg := Real.log_pos (by nlinarith)
  set t : ℝ := lg / g with ht
  have ht0 : 0 < t := by positivity
  have htg : (ℓ : ℝ) * Real.exp (-t * g) ≤ 1 / (2 * n) := by
    have h1 : -t * g = -lg := by rw [ht]; field_simp
    rw [h1, Real.exp_neg, hlg, Real.exp_log (by positivity)]
    refine le_of_eq ?_
    field_simp
  set T0 : ℝ := Λ / (2 * g) with hT0
  have hT00 : 0 < T0 := by positivity
  -- blocks of at most `m` factors
  have hblocks : Real.log (returnTrace (productRates w) T0) ≤ 4 * m * N := by
    refine log_returnTrace_blocks (g := g) (T := T0) (ℓ := ℓ) (m := m) ?_ m (Fin n) W w hw
      (by rw [Fintype.card_fin]; exact hm)
    intro ι _ _ W' _ _ w' hw' hι
    have hNe' : ∀ i, Nonempty (W' i) := fun i => (hw' i).net.connected.nonempty
    refine returnTrace_le_four (t := t)
      (hHC _ _ (productRates_symm fun i => (hw' i).net) (productRates_nonneg fun i => (hw' i).net)) ht0
      (cardHeat_product_ge (fun i => (hw' i).net) (fun i => (hw' i).gap) (hι.trans hmn) hn
        (fun i => by exact_mod_cast (hw' i).card_le) ht0.le htg) ?_
    have h1 : Real.log (Fintype.card (∀ i, W' i)) ≤ m * Real.log ℓ := by
      have h3 : (Fintype.card (∀ i, W' i) : ℝ) ≤ (ℓ : ℝ) ^ m := by
        rw [Fintype.card_pi, Nat.cast_prod]
        calc ∏ i, (Fintype.card (W' i) : ℝ) ≤ ∏ _i : ι, (ℓ : ℝ) :=
              Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun i _ => by
                exact_mod_cast (hw' i).card_le
          _ = (ℓ : ℝ) ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
          _ ≤ (ℓ : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hι
      have h4 := Real.log_le_log (by exact_mod_cast Fintype.card_pos) h3
      rwa [Real.log_pow] at h4
    calc 4 * t * Real.log (Fintype.card (∀ i, W' i)) ≤ 4 * t * (m * Real.log ℓ) := by gcongr
      _ = (8 * lg * (m * Real.log ℓ)) / (2 * g) := by rw [ht]; field_simp; ring
      _ ≤ (n * Real.log 2) / (2 * g) := by gcongr
      _ ≤ T0 := by rw [hT0]; gcongr
  have hmix := cardHeat_product_ge (fun i => (hw i).net) (fun i => (hw i).gap)
    (by rw [Fintype.card_fin]) hn hcardℓ ht0.le htg
  have hH := hHC _ (productRates w) hnet.symm hnet.nonneg
  have : Nonempty (∀ i, W i) := inferInstance
  -- constants
  set u : ℝ := δ / 8 with hu
  have hu0 : 0 < u := by positivity
  set η : ℝ := δ ^ 2 / 128 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 128 := by rw [hη]; nlinarith
  set κ : ℝ := η ^ (4 * p) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 2 := by
    have h1 : κ ≤ η ^ 1 := pow_le_pow_of_le_one hη0.le (by linarith) (by omega)
    rw [pow_one] at h1; linarith
  set s : ℝ := u / g with hs
  have hs0 : 0 < s := by positivity
  have hsg : s * g = u := by rw [hs]; field_simp
  set T : ℝ := (1 + δ) * T0 with hT
  have hT0' : 0 ≤ T := by positivity
  set a : ℝ := 2 * T / s with ha
  have haval : a * u = (1 + δ) * Λ := by rw [ha, hT, hT0, hs]; field_simp
  have ha0 : 0 ≤ a := by positivity
  set K : ℕ := ⌊κ * N⌋₊ with hK
  obtain ⟨q, e, μ, he, hes⟩ := exists_eigenFamily_top (lapMatrix_isSymm hnet.symm)
  set b : ℝ := Real.exp (a * η) * cardSum μ s a with hb
  have hb0 : 0 ≤ b := mul_nonneg (Real.exp_pos _).le (cardSum_nonneg _ _ _)
  -- high layers
  have hhigh : ∀ (k : ℕ) (v : Fin k → Perm (∀ i, W i) → ℝ) (ν : Fin k → ℝ),
      IsEigenFamily (deckLap (productRates w)) v ν → (∀ j, v j ∈ highLayers (∀ i, W i) K) →
        ∑ j, Real.exp (-(2 * T) * ν j) ≤ Real.exp (-(n : ℝ)) := by
    intro k v ν hv hvK
    have h1 : ∀ j, κ * N / (4 * t) ≤ ν j := by
      intro j
      refine le_trans ?_ (high_eigenvalue_ge hH ht0 hmix (hvK j) (by rw [hv.orth, if_pos rfl]) (hv.eig j))
      refine div_le_div_of_nonneg_right (le_min (Nat.lt_floor_add_one _).le ?_) (by positivity)
      rw [← hN]
      nlinarith
    have h3 : ∀ j, Real.exp (-(2 * T) * ν j) ≤
        Real.exp (-(2 * δ * T0) * (κ * N / (4 * t))) * Real.exp (-(2 * T0) * ν j) := by
      intro j
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h4 := mul_le_mul_of_nonneg_left (h1 j) (by positivity : 0 ≤ 2 * δ * T0)
      rw [hT]
      linarith
    have h4 : ∑ j, Real.exp (-(2 * T0) * ν j) ≤ Real.exp (4 * m * N) := by
      refine (sum_exp_le_returnTrace (productRates w) T0 hv).trans ?_
      have h5 : 0 < returnTrace (productRates w) T0 := zero_lt_one.trans_le (one_le_returnTrace _ _)
      rw [← Real.exp_log h5]
      exact Real.exp_le_exp.2 hblocks
    calc ∑ j, Real.exp (-(2 * T) * ν j)
        ≤ ∑ j, Real.exp (-(2 * δ * T0) * (κ * N / (4 * t))) * Real.exp (-(2 * T0) * ν j) :=
          Finset.sum_le_sum fun j _ => h3 j
      _ ≤ Real.exp (-(2 * δ * T0) * (κ * N / (4 * t))) * Real.exp (4 * m * N) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
      _ ≤ Real.exp (-(n : ℝ)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have h5 : 2 * δ * T0 * (κ * N / (4 * t)) = δ * κ * Λ / (4 * lg) * N := by
            rw [hT0, ht]; field_simp; ring
          have h6 : 4 * (m : ℝ) + 1 ≤ δ * κ * Λ / (4 * lg) := by
            rw [le_div_iff₀ (by positivity)]
            have h7 := mul_le_mul_of_nonneg_left hΛn (by positivity : 0 ≤ δ * κ)
            linarith
          have h7 := mul_le_mul_of_nonneg_right h6 hN0.le
          rw [neg_mul, h5]
          linarith
  -- low layers
  have hlow : ∀ S : Finset (∀ i, W i), S.card ≤ K →
      ∀ (k : ℕ) (v : Fin k → Perm (∀ i, W i) → ℝ) (ν : Fin k → ℝ),
      IsEigenFamily (deckLap (productRates w)) v ν → (∀ j, v j ∈ pure S) →
        ∑ j, Real.exp (-(2 * T) * ν j) ≤ b ^ S.card := by
    intro S hS k v ν hv hvS
    refine trace_pure_le hnet hH he hes hs0 hT0' (η := η) (fun B hB => ?_) hv hvS
    refine small_sets (fun i => (hw i).net) hg0 (fun i => (hw i).gap) (by linarith) hcardℓ hu0 hp0 hp
      hη0.le B ?_
    have h1 : ((S.card : ℕ) : ℝ) ≤ κ * N :=
      (Nat.cast_le.2 hS).trans (Nat.floor_le (by positivity))
    rw [hB]
    exact h1
  -- the sum over one card
  have hnℓ : (1 : ℝ) ≤ n * ℓ := by nlinarith
  set r : ℝ := Real.log (n * ℓ) / u with hr
  have hr0 : 0 ≤ r := div_nonneg (Real.log_nonneg hnℓ) hu0.le
  have hθ : trace (cardHeat (productRates w) (r * s)) ≤ 1 + 2 := by
    refine (trace_cardHeat_product_le (fun i => (hw i).net) (fun i => (hw i).gap) hcardℓ
      (by positivity)).trans ?_
    have h1 : -(r * s) * g = -Real.log (n * ℓ) := by
      rw [neg_mul, mul_assoc, hsg, hr]; field_simp
    have h3 : (n : ℝ) * (ℓ * Real.exp (-(r * s) * g)) = 1 := by
      rw [h1, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp
    rw [h3]
    have h4 := Real.exp_one_lt_d9
    linarith
  have hcs := cardSum_le hnet hgap he hes hs0 ha0 hr0 hθ
  rw [hsg, ← hN] at hcs
  have hpow4 : Real.exp (4 * u * r) = (n * ℓ : ℝ) ^ 4 := by
    have h1 : 4 * u * r = ((4 : ℕ) : ℝ) * Real.log (n * ℓ) := by rw [hr]; push_cast; field_simp
    rw [h1, Real.exp_nat_mul, Real.exp_log (by positivity)]
  have hone : (1 + δ / 2) * Λ ≤ a * (1 - Real.exp (-u)) := by
    have h1 := mul_le_mul_of_nonneg_left (sub_sq_le_one_sub_exp_neg hu0.le) ha0
    have h3 : a * (u - u ^ 2 / 2) = (1 + δ) * Λ * (1 - u / 2) := by
      calc a * (u - u ^ 2 / 2) = a * u * (1 - u / 2) := by ring
        _ = _ := by rw [haval]
    have h4 : (1 + δ / 2) ≤ (1 + δ) * (1 - u / 2) := by rw [hu]; nlinarith
    have h5 := mul_le_mul_of_nonneg_right h4 hΛ0.le
    rw [h3] at h1
    linarith
  have hfour : 3 * Λ ≤ a * (1 - Real.exp (-(4 * u))) := by
    have h1 := mul_le_mul_of_nonneg_left (sub_sq_le_one_sub_exp_neg (by positivity : 0 ≤ 4 * u)) ha0
    have h3 : a * (4 * u - (4 * u) ^ 2 / 2) = (1 + δ) * Λ * (4 - 8 * u) := by
      calc a * (4 * u - (4 * u) ^ 2 / 2) = a * u * (4 - 8 * u) := by ring
        _ = _ := by rw [haval]
    have h4 : 3 ≤ (1 + δ) * (4 - 8 * u) := by rw [hu]; nlinarith
    have h5 := mul_le_mul_of_nonneg_right h4 hΛ0.le
    rw [h3] at h1
    linarith
  have haη : a * η ≤ δ / 8 * Λ := by
    have h1 : a * η = (1 + δ) * Λ * (δ / 16) := by
      rw [← haval, hη, hu]; ring
    rw [h1]
    nlinarith [mul_pos hδ0 hΛ0]
  -- together
  have hNb : N * b ≤ 3 * (n * ℓ : ℝ) ^ 4 * Real.exp (-(3 * δ / 8) * (n * Real.log 2)) := by
    have h1 : cardSum μ s a ≤ 2 * ((n * ℓ : ℝ) ^ 4 * Real.exp (-((1 + δ / 2) * Λ))) +
        N * Real.exp (-(3 * Λ)) := by
      refine hcs.trans ?_
      rw [hpow4]
      gcongr
    have hA : N * (Real.exp (δ / 8 * Λ) * (2 * ((n * ℓ : ℝ) ^ 4 * Real.exp (-((1 + δ / 2) * Λ))))) =
        2 * (n * ℓ : ℝ) ^ 4 * Real.exp (-(3 * δ / 8) * Λ) := by
      have h3 : Real.exp (-(3 * δ / 8) * Λ) =
          Real.exp Λ * (Real.exp (δ / 8 * Λ) * Real.exp (-((1 + δ / 2) * Λ))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [h3, hexpΛ]; ring
    have hB : N * (Real.exp (δ / 8 * Λ) * (N * Real.exp (-(3 * Λ)))) ≤
        Real.exp (-(3 * δ / 8) * Λ) := by
      have h3 : N * (Real.exp (δ / 8 * Λ) * (N * Real.exp (-(3 * Λ)))) =
          Real.exp ((δ / 8 - 1) * Λ) := by
        rw [← hexpΛ, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [h3]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hΛ0.le)
      linarith
    have hpos4 : (1 : ℝ) ≤ (n * ℓ : ℝ) ^ 4 := one_le_pow₀ hnℓ
    calc N * b ≤ N * (Real.exp (δ / 8 * Λ) * (2 * ((n * ℓ : ℝ) ^ 4 * Real.exp (-((1 + δ / 2) * Λ))) +
          N * Real.exp (-(3 * Λ)))) := by
          rw [hb]
          have h3 := Real.exp_le_exp.2 haη
          have h4 := cardSum_nonneg μ s a
          gcongr
      _ = N * (Real.exp (δ / 8 * Λ) * (2 * ((n * ℓ : ℝ) ^ 4 * Real.exp (-((1 + δ / 2) * Λ))))) +
          N * (Real.exp (δ / 8 * Λ) * (N * Real.exp (-(3 * Λ)))) := by ring
      _ ≤ 2 * (n * ℓ : ℝ) ^ 4 * Real.exp (-(3 * δ / 8) * Λ) + Real.exp (-(3 * δ / 8) * Λ) := by
          rw [hA]; linarith
      _ ≤ 3 * (n * ℓ : ℝ) ^ 4 * Real.exp (-(3 * δ / 8) * Λ) := by
          have h3 := mul_le_mul_of_nonneg_right hpos4 (Real.exp_pos (-(3 * δ / 8) * Λ)).le
          linarith
      _ ≤ 3 * (n * ℓ : ℝ) ^ 4 * Real.exp (-(3 * δ / 8) * (n * Real.log 2)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          have h3 := mul_le_mul_of_nonneg_left hΛn (by positivity : 0 ≤ 3 * δ / 8)
          linarith
  refine (returnTrace_le_layers (productRates w) T K hb0 hlow hhigh).trans ?_
  gcongr
  exact hNb

end Product

end

end GroupApproximation.FullDeck
