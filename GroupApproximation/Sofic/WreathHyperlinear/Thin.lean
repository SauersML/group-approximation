import GroupApproximation.Sofic.WreathHyperlinear.Flat
import Mathlib.Data.Fintype.BigOperators

/-!
# Thin projections in almost general position

For a finite nonempty type `Y` and `r : ℕ` there is a projection `P`, on
`Y` tensored with a finite auxiliary space, of normalized trace `1/(r+1)`, such
that for every unitary `m` over `Y`

  `|P (m ⊗ 1) P|² ≤ 1/(r+1)² + |τ(m)|²`   (`exists_thinProj`).

So the translates of `P` by two unitaries `u`, `v` with `τ(uᴴ v)` small overlap
about as little as two independent projections would.  In the written proof this
projection comes from a free product with `ℤ`; here it is an explicit matrix.

After the flattening of `Flat` every diagonal entry of `m ⊗ 1` is `τ(m)`.  Colour
the basis vectors independently and uniformly with `r + 1` colours and let `P`
be the projection onto the vectors of colour `0`: this is `mask`, on the basis
vectors tensored with the space of all colourings.  An off-diagonal entry
survives with probability `1/(r+1)²` and a diagonal one with probability
`1/(r+1)`.
-/

namespace GroupApproximation.WreathHyp

open Matrix
open scoped Kronecker

section Count

variable {K : Type} [Fintype K] [DecidableEq K] (r : ℕ)

/-- The number of colourings that give colour `0` to all points of `s`. -/
theorem card_vanish (s : Finset K) :
    (Finset.univ.filter (fun ω : K → Fin (r + 1) ↦ ∀ k ∈ s, ω k = 0)).card
      * (r + 1) ^ s.card = (r + 1) ^ Fintype.card K := by
  have hset : (Finset.univ.filter (fun ω : K → Fin (r + 1) ↦ ∀ k ∈ s, ω k = 0))
      = Fintype.piFinset (fun k : K ↦
          if k ∈ s then ({0} : Finset (Fin (r + 1))) else Finset.univ) := by
    ext ω
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨_, h⟩ k
      by_cases hk : k ∈ s
      · rw [if_pos hk, Finset.mem_singleton]
        exact h k hk
      · rw [if_neg hk]
        exact Finset.mem_univ _
    · intro h
      refine ⟨Finset.mem_univ _, fun k hk ↦ ?_⟩
      have h1 := h k
      rwa [if_pos hk, Finset.mem_singleton] at h1
  have h1 : (∏ k : K, if k ∈ s then r + 1 else 1) = (r + 1) ^ s.card := by
    rw [Finset.prod_ite_mem_eq s (fun _ ↦ r + 1), Finset.prod_const]
  have h2 : (∏ _k : K, (r + 1)) = (r + 1) ^ Fintype.card K := by
    rw [Finset.prod_const, Finset.card_univ]
  rw [hset, Fintype.card_piFinset, ← h1, ← h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hk : k ∈ s
  · rw [if_pos hk, if_pos hk, Finset.card_singleton, one_mul]
  · rw [if_neg hk, if_neg hk, Finset.card_univ, Fintype.card_fin, mul_one]

/-- The number of colourings giving colour `0` to `i` and to `j`, as a real number. -/
noncomputable def cnt (i j : K) : ℝ :=
  ∑ ω : K → Fin (r + 1), if ω i = 0 ∧ ω j = 0 then 1 else 0

theorem cnt_eq (i j : K) :
    cnt r i j = ((Finset.univ.filter
      (fun ω : K → Fin (r + 1) ↦ ∀ k ∈ ({i, j} : Finset K), ω k = 0)).card : ℝ) := by
  rw [cnt, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have h : (∀ k ∈ ({i, j} : Finset K), ω k = 0) ↔ (ω i = 0 ∧ ω j = 0) := by simp
  exact if_congr h.symm rfl rfl

theorem cnt_nonneg (i j : K) : 0 ≤ cnt r i j := by
  rw [cnt_eq]
  exact Nat.cast_nonneg _

theorem cnt_self (i : K) :
    cnt r i i * ((r : ℝ) + 1) = ((r : ℝ) + 1) ^ Fintype.card K := by
  have h := card_vanish r ({i, i} : Finset K)
  have hc : ({i, i} : Finset K).card = 1 := by simp
  rw [hc, pow_one] at h
  rw [cnt_eq]
  exact_mod_cast h

theorem cnt_ne {i j : K} (hij : i ≠ j) :
    cnt r i j * ((r : ℝ) + 1) ^ 2 = ((r : ℝ) + 1) ^ Fintype.card K := by
  have h := card_vanish r ({i, j} : Finset K)
  rw [Finset.card_pair hij] at h
  rw [cnt_eq]
  exact_mod_cast h

end Count

section Mask

variable (K : Type) [Fintype K] [DecidableEq K] (r : ℕ)

/-- The projection onto the basis vectors `(i, ω)` with `ω i = 0`. -/
noncomputable def mask : Matrix (K × (K → Fin (r + 1))) (K × (K → Fin (r + 1))) ℂ :=
  Matrix.diagonal (fun p ↦ if p.2 p.1 = 0 then 1 else 0)

theorem mask_isProj : IsProj (mask K r) where
  herm := by
    rw [mask, Matrix.diagonal_conjTranspose]
    refine congrArg Matrix.diagonal (funext fun p ↦ ?_)
    show star (if p.2 p.1 = 0 then (1 : ℂ) else 0) = if p.2 p.1 = 0 then 1 else 0
    split_ifs <;> simp
  idem := by
    rw [mask, Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun p ↦ ?_)
    show (if p.2 p.1 = 0 then (1 : ℂ) else 0) * (if p.2 p.1 = 0 then 1 else 0)
      = if p.2 p.1 = 0 then 1 else 0
    split_ifs <;> simp

variable {K}

theorem mask_sandwich_apply (M : Matrix K K ℂ) (i j : K) (ω ω' : K → Fin (r + 1)) :
    (mask K r * (M ⊗ₖ (1 : Matrix (K → Fin (r + 1)) (K → Fin (r + 1)) ℂ))
        * mask K r) (i, ω) (j, ω')
      = (if ω i = 0 then 1 else 0)
        * (M i j * (1 : Matrix (K → Fin (r + 1)) (K → Fin (r + 1)) ℂ) ω ω')
        * (if ω' j = 0 then 1 else 0) := by
  rw [mask, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

theorem hsq_mask_sandwich (M : Matrix K K ℂ) :
    hsq (mask K r * (M ⊗ₖ (1 : Matrix (K → Fin (r + 1)) (K → Fin (r + 1)) ℂ))
        * mask K r)
      = (∑ i, ∑ j, Complex.normSq (M i j) * cnt r i j)
        / ((Fintype.card K : ℝ) * ((r : ℝ) + 1) ^ Fintype.card K) := by
  have hsum : (∑ p, ∑ q, Complex.normSq
      ((mask K r * (M ⊗ₖ (1 : Matrix (K → Fin (r + 1)) (K → Fin (r + 1)) ℂ))
        * mask K r) p q))
      = ∑ i, ∑ j, Complex.normSq (M i j) * cnt r i j := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : ∀ ω : K → Fin (r + 1), (∑ q, Complex.normSq
        ((mask K r * (M ⊗ₖ (1 : Matrix (K → Fin (r + 1)) (K → Fin (r + 1)) ℂ))
          * mask K r) (i, ω) q))
        = ∑ j, Complex.normSq (M i j) * (if ω i = 0 ∧ ω j = 0 then 1 else 0) := by
      intro ω
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single ω]
      · rw [mask_sandwich_apply, Matrix.one_apply_eq, mul_one]
        by_cases hi : ω i = 0 <;> by_cases hj : ω j = 0 <;> simp [hi, hj]
      · intro ω' _ hne
        rw [mask_sandwich_apply, Matrix.one_apply_ne (Ne.symm hne), mul_zero,
          mul_zero, zero_mul, Complex.normSq_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl fun ω _ ↦ h1 ω, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cnt, Finset.mul_sum]
  have hcard : ((Fintype.card (K × (K → Fin (r + 1))) : ℕ) : ℝ)
      = (Fintype.card K : ℝ) * ((r : ℝ) + 1) ^ Fintype.card K := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  rw [hsq, hsum, hcard]

variable [Nonempty K]

theorem hsq_mask : hsq (mask K r) = 1 / ((r : ℝ) + 1) := by
  have hR : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hN : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : hsq (mask K r)
      = hsq (mask K r * ((1 : Matrix K K ℂ)
          ⊗ₖ (1 : Matrix (K → Fin (r + 1)) (K → Fin (r + 1)) ℂ)) * mask K r) := by
    rw [Matrix.one_kronecker_one, Matrix.mul_one, (mask_isProj K r).idem]
  have h2 : ∀ i : K, (∑ j, Complex.normSq ((1 : Matrix K K ℂ) i j) * cnt r i j)
      = ((r : ℝ) + 1) ^ Fintype.card K / ((r : ℝ) + 1) := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [Matrix.one_apply_eq, Complex.normSq_one, one_mul, eq_div_iff hR.ne']
      exact cnt_self r i
    · intro j _ hne
      rw [Matrix.one_apply_ne (Ne.symm hne), Complex.normSq_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [h1, hsq_mask_sandwich, Finset.sum_congr rfl fun i _ ↦ h2 i, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hT : ((r : ℝ) + 1) ^ Fintype.card K ≠ 0 := (pow_pos hR _).ne'
  rw [div_eq_div_iff (mul_ne_zero hN.ne' hT) hR.ne', one_mul, mul_assoc,
    div_mul_cancel₀ _ hR.ne']

/-- Off-diagonal entries survive with probability `1/(r+1)²`, diagonal ones
with probability `1/(r+1) ≤ 1`. -/
theorem hsq_mask_sandwich_le (M : Matrix K K ℂ) (hM : hsq M = 1) {d : ℝ}
    (hd0 : 0 ≤ d) (hd : ∀ i, Complex.normSq (M i i) ≤ d) :
    hsq (mask K r * (M ⊗ₖ (1 : Matrix (K → Fin (r + 1)) (K → Fin (r + 1)) ℂ))
        * mask K r) ≤ 1 / ((r : ℝ) + 1) ^ 2 + d := by
  have hR : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hR1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hN : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hT : (0 : ℝ) < ((r : ℝ) + 1) ^ Fintype.card K := pow_pos hR _
  have hS : (∑ i, ∑ j, Complex.normSq (M i j)) = (Fintype.card K : ℝ) := by
    rw [hsq, div_eq_one_iff_eq hN.ne'] at hM
    exact hM
  rw [hsq_mask_sandwich]
  set T : ℝ := ((r : ℝ) + 1) ^ Fintype.card K
  have hterm : ∀ i j : K, Complex.normSq (M i j) * cnt r i j
      ≤ T / ((r : ℝ) + 1) ^ 2 * Complex.normSq (M i j)
        + (if i = j then T * d else 0) := by
    intro i j
    by_cases hij : i = j
    · rw [if_pos hij, ← hij]
      have h1 : cnt r i i * ((r : ℝ) + 1) = T := cnt_self r i
      have h0 := cnt_nonneg r i i
      have h2 : cnt r i i ≤ T := by
        have h := mul_le_mul_of_nonneg_left hR1 h0
        rw [mul_one, h1] at h
        exact h
      have h3 : Complex.normSq (M i i) * cnt r i i ≤ d * T :=
        mul_le_mul (hd i) h2 h0 hd0
      have h4 : 0 ≤ T / ((r : ℝ) + 1) ^ 2 * Complex.normSq (M i i) :=
        mul_nonneg (div_nonneg hT.le (sq_nonneg _)) (Complex.normSq_nonneg _)
      linarith [mul_comm d T]
    · have h1 : cnt r i j = T / ((r : ℝ) + 1) ^ 2 := by
        rw [eq_div_iff (pow_pos hR 2).ne']
        exact cnt_ne r hij
      rw [if_neg hij, add_zero, h1, mul_comm]
  have hsum : (∑ i, ∑ j, Complex.normSq (M i j) * cnt r i j)
      ≤ T / ((r : ℝ) + 1) ^ 2 * (Fintype.card K : ℝ)
        + (Fintype.card K : ℝ) * (T * d) := by
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      hterm i j).trans_eq ?_
    have e1 : ∀ i : K, (∑ j, (T / ((r : ℝ) + 1) ^ 2 * Complex.normSq (M i j)
        + (if i = j then T * d else 0)))
        = T / ((r : ℝ) + 1) ^ 2 * (∑ j, Complex.normSq (M i j)) + T * d := by
      intro i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
        if_pos (Finset.mem_univ i)]
    rw [Finset.sum_congr rfl fun i _ ↦ e1 i, Finset.sum_add_distrib,
      ← Finset.mul_sum, hS, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [div_le_iff₀ (mul_pos hN hT)]
  refine hsum.trans_eq ?_
  ring

end Mask

/-- **Thin projections in almost general position.** -/
theorem exists_thinProj (Y : Type) [Fintype Y] [DecidableEq Y] [Nonempty Y] (r : ℕ) :
    ∃ P : Matrix ((Y × Y) × (Y × Y → Fin (r + 1)))
        ((Y × Y) × (Y × Y → Fin (r + 1))) ℂ,
      IsProj P ∧ hsq P = 1 / ((r : ℝ) + 1) ∧
      ∀ m ∈ Matrix.unitaryGroup Y ℂ,
        hsq (P * ((m ⊗ₖ (1 : Matrix Y Y ℂ))
            ⊗ₖ (1 : Matrix (Y × Y → Fin (r + 1)) (Y × Y → Fin (r + 1)) ℂ)) * P)
          ≤ 1 / ((r : ℝ) + 1) ^ 2 + Complex.normSq (normTrace (asModel Y) m) := by
  obtain ⟨W, hW, hdiag⟩ := exists_flattening Y
  have hX : W ⊗ₖ (1 : Matrix (Y × Y → Fin (r + 1)) (Y × Y → Fin (r + 1)) ℂ)
      ∈ Matrix.unitaryGroup ((Y × Y) × (Y × Y → Fin (r + 1))) ℂ :=
    kronecker_mem hW (Submonoid.one_mem _)
  have hexp : ∀ m : Matrix Y Y ℂ,
      (W ⊗ₖ (1 : Matrix (Y × Y → Fin (r + 1)) (Y × Y → Fin (r + 1)) ℂ))ᴴ
        * ((m ⊗ₖ (1 : Matrix Y Y ℂ))
            ⊗ₖ (1 : Matrix (Y × Y → Fin (r + 1)) (Y × Y → Fin (r + 1)) ℂ))
        * (W ⊗ₖ (1 : Matrix (Y × Y → Fin (r + 1)) (Y × Y → Fin (r + 1)) ℂ))
      = (Wᴴ * (m ⊗ₖ (1 : Matrix Y Y ℂ)) * W)
          ⊗ₖ (1 : Matrix (Y × Y → Fin (r + 1)) (Y × Y → Fin (r + 1)) ℂ) := by
    intro m
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one]
  set X := W ⊗ₖ (1 : Matrix (Y × Y → Fin (r + 1)) (Y × Y → Fin (r + 1)) ℂ)
  refine ⟨X * mask (Y × Y) r * Xᴴ, (mask_isProj (Y × Y) r).conj hX, ?_, ?_⟩
  · rw [hsq_mul_right (conjTranspose_mem hX), hsq_mul_left hX, hsq_mask]
  · intro m hm
    have hM : Wᴴ * (m ⊗ₖ (1 : Matrix Y Y ℂ)) * W ∈ Matrix.unitaryGroup (Y × Y) ℂ :=
      Submonoid.mul_mem _ (Submonoid.mul_mem _ (conjTranspose_mem hW)
        (kronecker_mem hm (Submonoid.one_mem _))) hW
    have hsand : X * mask (Y × Y) r * Xᴴ
        * ((m ⊗ₖ (1 : Matrix Y Y ℂ))
            ⊗ₖ (1 : Matrix (Y × Y → Fin (r + 1)) (Y × Y → Fin (r + 1)) ℂ))
        * (X * mask (Y × Y) r * Xᴴ)
        = X * (mask (Y × Y) r * ((Wᴴ * (m ⊗ₖ (1 : Matrix Y Y ℂ)) * W)
            ⊗ₖ (1 : Matrix (Y × Y → Fin (r + 1)) (Y × Y → Fin (r + 1)) ℂ))
          * mask (Y × Y) r) * Xᴴ := by
      rw [← hexp m]
      simp only [Matrix.mul_assoc]
    rw [hsand, hsq_mul_right (conjTranspose_mem hX), hsq_mul_left hX]
    exact hsq_mask_sandwich_le r _ (hsq_of_mem hM) (Complex.normSq_nonneg _)
      fun i ↦ (congrArg Complex.normSq (hdiag m i)).le

end GroupApproximation.WreathHyp
