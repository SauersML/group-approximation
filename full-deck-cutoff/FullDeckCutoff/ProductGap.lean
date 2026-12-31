/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FullDeckCutoff.Lower

/-!
# The gap of a product, and the lower bound for products

* `productRates_isNetwork`: a product of connected networks is connected.
* `exists_factor_eigenfunction`: the gap of a product belongs to an eigenfunction of one factor.
* `le_deckDistance_product`: at the time `(1 - δ) log N / (2 g)` the distance is at least `1 - 32 ℓ² N ^ (-δ)`.
-/

@[expose] public section


set_option autoImplicit false
set_option linter.unusedSectionVars false

open Matrix
open Equiv (Perm)

namespace FullDeckCutoff

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ι → Type*} [∀ i, Fintype (W i)]
  [∀ i, DecidableEq (W i)] {w : ∀ i, W i → W i → ℝ}

/-- A product of connected networks is a connected network. -/
theorem productRates_isNetwork (hw : ∀ i, IsNetwork (w i)) : IsNetwork (productRates w) := by
  classical
  refine ⟨productRates_symm hw, productRates_nonneg hw, ?_⟩
  set G : SimpleGraph (∀ i, W i) := SimpleGraph.fromRel fun x y => 0 < productRates w x y with hG
  have hne : ∀ i, Nonempty (W i) := fun i => (hw i).connected.nonempty
  -- a positive rate of a factor gives a positive rate of the product
  have hpos : ∀ (x : ∀ i, W i) (i : ι) (a b : W i), 0 < w i a b →
      0 < productRates w (Function.update x i a) (Function.update x i b) := by
    intro x i a b hab
    have h1 : ∀ j ∈ Finset.univ, 0 ≤ if ∀ k, k ≠ j → Function.update x i a k = Function.update x i b k
        then w j (Function.update x i a j) (Function.update x i b j) else 0 := by
      intro j _
      split_ifs
      · exact (hw j).nonneg _ _
      · exact le_rfl
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum h1 (Finset.mem_univ i))
    rw [if_pos fun k hk => by rw [Function.update_of_ne hk, Function.update_of_ne hk],
      Function.update_self, Function.update_self]
    exact hab
  -- one coordinate can be changed
  have hone : ∀ (x : ∀ i, W i) (i : ι) (a : W i), G.Reachable x (Function.update x i a) := by
    intro x i a
    let F : (SimpleGraph.fromRel fun a b => 0 < w i a b) →g G :=
      { toFun := fun a => Function.update x i a
        map_rel' := by
          intro a b hab
          rw [SimpleGraph.fromRel_adj] at hab
          rw [hG, SimpleGraph.fromRel_adj]
          exact ⟨fun h => hab.1 (Function.update_injective x i h),
            hab.2.imp (hpos x i a b) (hpos x i b a)⟩ }
    have h1 := ((hw i).connected.preconnected (x i) a).map F
    have h2 : F (x i) = x := Function.update_eq_self i x
    rw [h2] at h1
    exact h1
  -- one coordinate after the other
  have hall : ∀ (x y : ∀ i, W i) (s : Finset ι), G.Reachable x fun i => if i ∈ s then y i else x i := by
    intro x y s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have h1 : (fun j => if j ∈ insert i s then y j else x j) =
          Function.update (fun j => if j ∈ s then y j else x j) i (y i) := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp
        · rw [Function.update_of_ne hj]
          simp [Finset.mem_insert, hj]
      rw [h1]
      exact ih.trans (hone _ i (y i))
  have hpre : G.Preconnected := fun x y => by
    have h1 := hall x y Finset.univ
    simpa using h1
  exact { preconnected := hpre, nonempty := inferInstance }

/-- The Laplacian of the product on a function of one coordinate. -/
lemma lapMatrix_productRates_comp_eval (w : ∀ i, W i → W i → ℝ) (i : ι) (f : W i → ℝ) (x : ∀ i, W i) :
    (lapMatrix (productRates w) *ᵥ fun x => f (x i)) x = (lapMatrix (w i) *ᵥ f) (x i) := by
  rw [lapMatrix_productRates, piSum_mulVec, Finset.sum_eq_single i]
  · simp [mulVec, dotProduct]
  · intro j _ hj
    have h1 : ∀ z, f (Function.update x j z i) = f (x i) := fun z => by
      rw [Function.update_of_ne hj.symm]
    simp only [h1, ← Finset.sum_mul]
    have h2 := congrFun (lapMatrix_mulVec_const (w j) 1) (x j)
    have h3 : ∑ z, lapMatrix (w j) (x j) z = 0 := by simpa [mulVec, dotProduct] using h2
    rw [h3, zero_mul]
  · intro h1; exact absurd (Finset.mem_univ i) h1

/-- An eigenvalue of the product that is not zero and not larger than the nonzero eigenvalues of the factors is an
eigenvalue of a factor. -/
theorem exists_factor_eigenfunction (hw : ∀ i, IsNetwork (w i)) {g : ℝ} (hg0 : g ≠ 0)
    (hg : ∀ i, GapAtLeast (w i) g) {f : (∀ i, W i) → ℝ} (hf : f ≠ 0)
    (h : lapMatrix (productRates w) *ᵥ f = g • f) :
    ∃ i, ∃ φ : W i → ℝ, φ ≠ 0 ∧ lapMatrix (w i) *ᵥ φ = g • φ := by
  choose n e μ he hes using fun i => exists_eigenFamily_top (lapMatrix_isSymm (hw i).symm)
  have hne : ∀ i j, e i j ≠ 0 := fun i j h0 => by
    have h1 := (he i).orth j j
    rw [h0, dotProduct_zero, if_pos rfl] at h1
    exact zero_ne_one h1
  have hfam := isEigenFamily_piFun he
  have hspan := piFun_span he hes
  have hex : ∃ ω, piFun e ω ⬝ᵥ f ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hf
    rw [eq_sum_of_mem_span hfam.orth (hspan f)]
    exact Finset.sum_eq_zero fun ω _ => by rw [hall ω, zero_smul]
  obtain ⟨ω, hω⟩ := hex
  have hsum : ∑ i, μ i (ω i) = g := by
    have h1 := dotProduct_mulVec_comm (lapMatrix_isSymm (productRates_symm hw)) (piFun e ω) f
    rw [h, lapMatrix_productRates, hfam.eig, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul] at h1
    exact mul_right_cancel₀ hω h1
  have hex2 : ∃ i, μ i (ω i) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hg0 (by rw [← hsum]; exact Finset.sum_eq_zero fun i _ => hall i)
  obtain ⟨i, hi⟩ := hex2
  have h1 : g ≤ μ i (ω i) := hg i _ _ (hne i (ω i)) ((he i).eig (ω i)) hi
  have h2 : μ i (ω i) ≤ ∑ j, μ j (ω j) :=
    Finset.single_le_sum (f := fun j => μ j (ω j))
      (fun j _ => eigenvalue_nonneg (hw j).symm (hw j).nonneg (hne j (ω j)) ((he j).eig (ω j)))
      (Finset.mem_univ i)
  rw [hsum] at h2
  exact ⟨i, e i (ω i), hne i (ω i), by rw [(he i).eig, le_antisymm h2 h1]⟩

/-- A function of one coordinate has the same mean on the product as on the factor. -/
lemma card_mul_sum_eval (i : ι) (F : W i → ℝ) :
    (Fintype.card (W i) : ℝ) * ∑ x : ∀ i, W i, F (x i) = Fintype.card (∀ i, W i) * ∑ z, F z := by
  let Φ : (∀ i, W i) × W i ≃ (∀ i, W i) × W i :=
    { toFun := fun p => (Function.update p.1 i p.2, p.1 i)
      invFun := fun p => (Function.update p.1 i p.2, p.1 i)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 : ∑ p : (∀ i, W i) × W i, F (p.1 i) = ∑ p : (∀ i, W i) × W i, F p.2 :=
    Fintype.sum_equiv Φ _ _ fun p => rfl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  rw [← h1, Finset.mul_sum]

/-- An eigenfunction of a factor gives an eigenfunction of the product with values between `-1` and `1` and with a large
positive part. -/
theorem exists_large_eigenfunction [∀ i, Nonempty (W i)] {g ℓ : ℝ} (hg0 : 0 < g)
    (hℓ : ∀ i, (Fintype.card (W i) : ℝ) ≤ ℓ) (hw : ∀ i, IsNetwork (w i)) {i : ι} {φ : W i → ℝ}
    (hφ : φ ≠ 0) (h : lapMatrix (w i) *ᵥ φ = g • φ) :
    ∃ H : (∀ i, W i) → ℝ, lapMatrix (productRates w) *ᵥ H = g • H ∧ (∀ x, |H x| ≤ 1) ∧
      (Fintype.card (∀ i, W i) : ℝ) / (2 * ℓ) ≤ ∑ x ∈ Finset.univ.filter fun x => 0 < H x, H x := by
  classical
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => |φ a|
  set M : ℝ := |φ a| with hM
  have hM0 : 0 < M := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hφ
    exact (abs_pos.2 hb).trans_le (ha b)
  set ψ : W i → ℝ := fun z => M⁻¹ * φ z with hψ
  have hψeig : lapMatrix (w i) *ᵥ ψ = g • ψ := by
    have h1 : ψ = M⁻¹ • φ := rfl
    rw [h1, mulVec_smul, h, smul_comm]
  have hψabs : ∀ z, |ψ z| ≤ 1 := by
    intro z
    simp only [hψ]
    rw [abs_mul, abs_of_pos (inv_pos.2 hM0), inv_mul_le_iff₀ hM0, mul_one]
    exact ha z
  have hψa : |ψ a| = 1 := by
    simp only [hψ]
    rw [abs_mul, abs_of_pos (inv_pos.2 hM0), ← hM, inv_mul_cancel₀ hM0.ne']
  have hψ0 : ∑ z, ψ z = 0 := by
    have h1 := dotProduct_mulVec_comm (lapMatrix_isSymm (hw i).symm) (fun _ => (1 : ℝ)) ψ
    rw [lapMatrix_mulVec_const, zero_dotProduct, hψeig, dotProduct_smul, smul_eq_mul] at h1
    have h2 := (mul_eq_zero.1 h1.symm).resolve_left hg0.ne'
    simpa [dotProduct] using h2
  -- the positive part
  have hplus : (1 : ℝ) / 2 ≤ ∑ z, max (ψ z) 0 := by
    have h1 : ∀ z, |ψ z| = 2 * max (ψ z) 0 - ψ z := by
      intro z
      rcases le_total 0 (ψ z) with h2 | h2
      · rw [abs_of_nonneg h2, max_eq_left h2]; ring
      · rw [abs_of_nonpos h2, max_eq_right h2]; ring
    have h2 : ∑ z, |ψ z| = 2 * ∑ z, max (ψ z) 0 := by
      simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hψ0, sub_zero]
    have h3 : |ψ a| ≤ ∑ z, |ψ z| :=
      Finset.single_le_sum (f := fun z => |ψ z|) (fun z _ => abs_nonneg _) (Finset.mem_univ a)
    rw [hψa, h2] at h3
    linarith
  refine ⟨fun x => ψ (x i), ?_, fun x => hψabs (x i), ?_⟩
  · ext x
    rw [lapMatrix_productRates_comp_eval, hψeig]
    rfl
  · have hc : (0 : ℝ) < Fintype.card (W i) := by exact_mod_cast Fintype.card_pos
    have hℓ0 : 0 < ℓ := hc.trans_le (hℓ i)
    have h1 : ∑ x ∈ Finset.univ.filter fun x : ∀ i, W i => 0 < ψ (x i), ψ (x i) =
        ∑ x : ∀ i, W i, max (ψ (x i)) 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with h2
      · exact (max_eq_left h2.le).symm
      · exact (max_eq_right (not_lt.1 h2)).symm
    have h2 := card_mul_sum_eval (W := W) i fun z => max (ψ z) 0
    have hS0 : 0 ≤ ∑ x : ∀ i, W i, max (ψ (x i)) 0 := Finset.sum_nonneg fun x _ => le_max_right _ _
    have hN0 : (0 : ℝ) ≤ Fintype.card (∀ i, W i) := Nat.cast_nonneg _
    rw [h1, div_le_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left hplus hN0
    have h4 := mul_le_mul_of_nonneg_right (hℓ i) hS0
    rw [← h2] at h3
    linarith

/-- **The lower bound for products.** -/
theorem le_deckDistance_product (hw : ∀ i, IsNetwork (w i)) (h2 : 2 ≤ Fintype.card (∀ i, W i)) {ℓ : ℝ}
    (hℓ : ∀ i, (Fintype.card (W i) : ℝ) ≤ ℓ) {δ : ℝ} (hδ1 : δ < 1) (σ : Perm (∀ i, W i)) :
    1 - 32 * ℓ ^ 2 * Real.exp (-(δ * Real.log (Fintype.card (∀ i, W i)))) ≤
      deckDistance (productRates w) ((1 - δ) * (Real.log (Fintype.card (∀ i, W i)) /
        (2 * spectralGap (productRates w)))) σ := by
  have hNe : ∀ i, Nonempty (W i) := fun i => (hw i).connected.nonempty
  have hnet := productRates_isNetwork hw
  obtain ⟨hg0, f, hf, hfeig⟩ := hnet.exists_gap_eigenfunction h2
  set g : ℝ := spectralGap (productRates w) with hg
  have hgap : GapAtLeast (productRates w) g := gapAtLeast_spectralGap hnet.symm hnet.nonneg
  obtain ⟨i, φ, hφ, hφeig⟩ :=
    exists_factor_eigenfunction hw hg0.ne' (fun i => gapAtLeast_factor hgap i) hf hfeig
  obtain ⟨H, hH, habs, hlarge⟩ := exists_large_eigenfunction hg0 hℓ hw hφ hφeig
  set N : ℝ := (Fintype.card (∀ i, W i) : ℝ) with hN
  have hN2 : (2 : ℝ) ≤ N := by rw [hN]; exact_mod_cast h2
  have hN0 : 0 < N := by linarith
  set Λ : ℝ := Real.log N with hΛ
  have hΛ0 : 0 ≤ Λ := Real.log_nonneg (by linarith)
  have hexpΛ : Real.exp Λ = N := Real.exp_log hN0
  have hℓ0 : 0 < ℓ := by
    have h3 : (0 : ℝ) < Fintype.card (W i) := by exact_mod_cast Fintype.card_pos
    exact h3.trans_le (hℓ i)
  set t : ℝ := (1 - δ) * (Λ / (2 * g)) with ht
  have ht0 : 0 ≤ t := mul_nonneg (by linarith) (by positivity)
  have htg : -t * g = -((1 - δ) * Λ / 2) := by rw [ht]; field_simp
  set m : ℝ := Real.exp (-t * g) * (N / (2 * ℓ)) with hm
  have hm0 : 0 < m := by positivity
  have h3 := le_deckDistance_of_eigenfunction hnet.symm hnet.nonneg hH hg0 habs ht0 hm0
    (mul_le_mul_of_nonneg_left hlarge (Real.exp_pos _).le) σ
  refine le_trans (le_of_eq ?_) h3
  have h4 : Real.exp (-(δ * Λ)) * m ^ 2 = N / (4 * ℓ ^ 2) := by
    have h5 : Real.exp (-(δ * Λ)) * (Real.exp (-t * g) ^ 2 * Real.exp Λ) = 1 := by
      rw [← Real.exp_nat_mul, htg, ← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]
      push_cast; ring
    calc Real.exp (-(δ * Λ)) * m ^ 2
        = (Real.exp (-(δ * Λ)) * (Real.exp (-t * g) ^ 2 * N)) * (N / (4 * ℓ ^ 2)) := by
          rw [hm]; field_simp; ring
      _ = N / (4 * ℓ ^ 2) := by rw [← hexpΛ, h5, one_mul]
  have h6 : 32 * ℓ ^ 2 * Real.exp (-(δ * Λ)) = 8 * N / m ^ 2 := by
    rw [eq_div_iff (by positivity), mul_assoc, h4]
    field_simp; ring
  rw [h6]

end

end FullDeckCutoff
