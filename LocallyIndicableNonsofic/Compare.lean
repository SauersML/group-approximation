/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LocallyIndicableNonsofic.Defs
public import LocallyIndicableNonsofic.Near

/-!
# From the construction to the statement

The other files of this package use the norm `mnorm` on matrices and homomorphisms to `ℤ` that are not zero. Three short steps
lead from there to the definitions of the statement:

* `exists_surjective`: a group with a nonzero homomorphism to `ℤ` has a surjective one;
* `not_isHyperlinear_of_central`: a group is not hyperlinear if some element `c ≠ 1` goes to a matrix close to `1` in every good
  enough approximate representation by unitary matrices;
* `isHyperlinear_of_isSofic`: sofic groups are hyperlinear, by permutation matrices.
-/

@[expose] public section

set_option autoImplicit false

namespace LocallyIndicableNonsofic

/-! ### Homomorphisms to the integers -/

/-- Divide a nonzero homomorphism to `ℤ` by its smallest positive value: the result is surjective. -/
theorem exists_surjective {H : Type} [Group H] (χ : H →* Multiplicative ℤ) (hχ : χ ≠ 1) :
    ∃ ψ : H →* Multiplicative ℤ, Function.Surjective ψ := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : H → ℤ, ∀ h, v h = Multiplicative.toAdd (χ h) := ⟨_, fun _ => rfl⟩
  have hmul : ∀ a b, v (a * b) = v a + v b := fun a b => by
    rw [hv, hv, hv, map_mul, toAdd_mul]
  have hzpow : ∀ (a : H) (k : ℤ), v (a ^ k) = v a * k := fun a k => by
    rw [hv, hv, map_zpow, Int.toAdd_zpow]
  have hone : v 1 = 0 := by
    rw [hv, map_one, toAdd_one]
  have hex : ∃ m : ℕ, 0 < m ∧ ∃ h, v h = (m : ℤ) := by
    by_contra hno
    have hpos : ∀ h, ¬ 0 < v h := fun h hp => hno ⟨(v h).toNat, by omega, h, by omega⟩
    refine hχ (MonoidHom.ext fun h => ?_)
    have h1 := hpos h
    have h2 := hpos (h ^ (-1 : ℤ))
    rw [hzpow] at h2
    have h3 : v h = 0 := by omega
    rw [hv] at h3
    rw [MonoidHom.one_apply]
    exact Multiplicative.toAdd.injective (h3.trans toAdd_one.symm)
  obtain ⟨m, ⟨hm0, t, ht⟩, hmin⟩ : ∃ m : ℕ, (0 < m ∧ ∃ h, v h = (m : ℤ)) ∧
      ∀ k : ℕ, k < m → ¬ (0 < k ∧ ∃ h, v h = (k : ℤ)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hm1 : (m : ℤ) ≠ 0 := by omega
  have hdvd : ∀ a, (m : ℤ) ∣ v a := by
    intro a
    obtain ⟨r, hr⟩ : ∃ r, r = v a % (m : ℤ) := ⟨_, rfl⟩
    have h1 : v (a * t ^ (-(v a / (m : ℤ)))) = r := by
      rw [hmul, hzpow, ht, hr, Int.emod_def]
      ring
    have h2 : 0 ≤ r := by
      rw [hr]
      exact Int.emod_nonneg _ hm1
    have h3 : r < m := by
      rw [hr]
      exact Int.emod_lt_of_pos _ (by omega)
    by_contra h4
    have h5 : r ≠ 0 := fun e => h4 (Int.dvd_of_emod_eq_zero (hr.symm.trans e))
    exact hmin r.toNat (by omega) ⟨by omega, _, h1.trans (by omega)⟩
  refine ⟨{ toFun := fun a => Multiplicative.ofAdd (v a / (m : ℤ)), map_one' := ?_, map_mul' := ?_ },
    fun k => ⟨t ^ (Multiplicative.toAdd k), ?_⟩⟩
  · show Multiplicative.ofAdd (v 1 / (m : ℤ)) = 1
    rw [hone, Int.zero_ediv, ofAdd_zero]
  · intro a b
    show Multiplicative.ofAdd (v (a * b) / (m : ℤ))
      = Multiplicative.ofAdd (v a / (m : ℤ)) * Multiplicative.ofAdd (v b / (m : ℤ))
    rw [← ofAdd_add, hmul, Int.add_ediv_of_dvd_left (hdvd a)]
  · show Multiplicative.ofAdd (v (t ^ (Multiplicative.toAdd k)) / (m : ℤ)) = k
    rw [hzpow, ht, Int.mul_ediv_cancel_left _ hm1, ofAdd_toAdd]

/-! ### Groups that are not hyperlinear -/

/-- The Hilbert–Schmidt distance is the norm of the difference. -/
theorem hsDist_eq {n : ℕ} (u v : UMat n) : hsDist u v = mnorm ((u : Mat n) - (v : Mat n)) := by
  simp only [hsDist, mnorm, msq, Matrix.sub_apply]

/-- An element `c ≠ 1` that goes close to `1` in every good approximate representation excludes hyperlinearity. -/
theorem not_isHyperlinear_of_central {G : Type} [Group G] {c : G} (hc : c ≠ 1)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (F : Finset G) (δ : ℝ), 0 < δ ∧ ∀ (d : ℕ) (φ : G → UMat d),
      (∀ g ∈ F, ∀ h ∈ F, mnorm ((φ (g * h) : Mat d) - (φ g : Mat d) * (φ h : Mat d)) ≤ δ) →
        mnorm ((φ c : Mat d) - 1) ≤ ε) : ¬ IsHyperlinear G := by
  classical
  intro hG
  obtain ⟨F, δ, hδ, hF⟩ := h (1 / 16) (by norm_num)
  obtain ⟨T, hT⟩ : ∃ T : Finset G, T = insert 1 (insert c (F ∪ Finset.image₂ (· * ·) F F)) := ⟨_, rfl⟩
  have hFT : ∀ g ∈ F, g ∈ T := fun g hg => by
    rw [hT]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hg))
  have hFFT : ∀ g ∈ F, ∀ k ∈ F, g * k ∈ T := fun g hg k hk => by
    rw [hT]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image₂_of_mem hg hk)))
  have h1T : (1 : G) ∈ T := by
    rw [hT]
    exact Finset.mem_insert_self _ _
  have hcT : c ∈ T := by
    rw [hT]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  obtain ⟨n, θ, hmul, hone, hsep⟩ := hG T (min δ (1 / 16)) (lt_min hδ (by norm_num))
  have h1 : mnorm ((θ c : Mat n) - 1) ≤ 1 / 16 := by
    refine hF n θ fun g hg k hk => ?_
    have h2 := hmul g (hFT g hg) k (hFT k hk) (hFFT g hg k hk)
    rw [hsDist_eq, mnorm_sub_rev, Matrix.UnitaryGroup.mul_val] at h2
    exact h2.le.trans (min_le_left _ _)
  have h3 := hone h1T
  rw [hsDist_eq, Matrix.UnitaryGroup.one_val] at h3
  have h4 := hsep c hcT 1 h1T hc
  rw [hsDist_eq] at h4
  have h5 := mnorm_sub_le (θ c : Mat n) 1 (θ 1 : Mat n)
  rw [mnorm_sub_rev 1] at h5
  have h6 : min δ (1 / 16) ≤ 1 / 16 := min_le_right _ _
  linarith

/-! ### Sofic groups are hyperlinear -/

section permutation

variable {n : ℕ}

/-- The matrix of a permutation: it takes the basis vector `j` to the basis vector `σ j`. -/
noncomputable def permMat (σ : Equiv.Perm (Fin n)) : Mat n := Matrix.of fun i j => if i = σ j then 1 else 0

theorem permMat_apply (σ : Equiv.Perm (Fin n)) (i j : Fin n) : permMat σ i j = if i = σ j then 1 else 0 := rfl

theorem permMat_mul (σ τ : Equiv.Perm (Fin n)) : permMat (σ * τ) = permMat σ * permMat τ := by
  ext i k
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ k)]
  · rw [permMat_apply, permMat_apply, permMat_apply, Equiv.Perm.mul_apply, ite_eq_left (rfl : τ k = τ k), mul_one]
  · intro j _ hj
    rw [permMat_apply τ, ite_eq_right hj, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem permMat_one : permMat (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i j
  rw [permMat_apply, Matrix.one_apply, Equiv.Perm.one_apply]

theorem star_permMat (σ : Equiv.Perm (Fin n)) : star (permMat σ) = permMat σ⁻¹ := by
  ext i j
  have h : j = σ i ↔ i = σ⁻¹ j := by
    rw [Equiv.Perm.inv_def, Equiv.eq_symm_apply, eq_comm]
  rw [Matrix.star_apply, permMat_apply, permMat_apply]
  by_cases h1 : j = σ i
  · rw [ite_eq_left h1, ite_eq_left (h.1 h1), star_one]
  · rw [ite_eq_right h1, ite_eq_right fun e => h1 (h.2 e), star_zero]

/-- The unitary matrix of a permutation. -/
noncomputable def permU (σ : Equiv.Perm (Fin n)) : UMat n :=
  ⟨permMat σ, by
    rw [Matrix.mem_unitaryGroup_iff, star_permMat, ← permMat_mul, mul_inv_cancel, permMat_one]⟩

theorem permU_mul (σ τ : Equiv.Perm (Fin n)) : permU (σ * τ) = permU σ * permU τ := Subtype.ext (permMat_mul σ τ)

theorem permU_one : permU (1 : Equiv.Perm (Fin n)) = 1 := Subtype.ext permMat_one

/-- One column of the difference of two permutation matrices. -/
theorem column_sum (a b : Fin n) :
    ∑ i : Fin n, ‖(if i = a then (1 : ℂ) else 0) - (if i = b then 1 else 0)‖ ^ 2 = if a ≠ b then (2 : ℝ) else 0 := by
  by_cases h : a = b
  · subst h
    simp
  · have h' : a ≠ b := h
    have e : ∀ i : Fin n, ‖(if i = a then (1 : ℂ) else 0) - (if i = b then 1 else 0)‖ ^ 2
        = (if i = a then (1 : ℝ) else 0) + (if i = b then 1 else 0) := by
      intro i
      by_cases h1 : i = a
      · have h2 : ¬ i = b := fun e => h (h1.symm.trans e)
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1, ite_eq_right h2, sub_zero, norm_one, one_pow, add_zero]
      · by_cases h2 : i = b
        · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, zero_sub, norm_neg, norm_one, one_pow, zero_add]
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2, sub_zero, norm_zero, zero_pow two_ne_zero, add_zero]
    have s : ∀ c : Fin n, ∑ i : Fin n, (if i = c then (1 : ℝ) else 0) = 1 := fun c => by simp
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, s, s, ite_eq_left h']
    norm_num

theorem permDist_nonneg (σ τ : Equiv.Perm (Fin n)) : 0 ≤ permDist σ τ :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The square of the Hilbert–Schmidt distance of permutation matrices is twice the Hamming distance. -/
theorem hsDist_permU (σ τ : Equiv.Perm (Fin n)) : hsDist (permU σ) (permU τ) = √(2 * permDist σ τ) := by
  have h : ∑ i : Fin n, ∑ j : Fin n, ‖(permU σ).1 i j - (permU τ).1 i j‖ ^ 2
      = 2 * ((Finset.univ.filter fun j => σ j ≠ τ j).card : ℝ) := by
    rw [Finset.sum_comm, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (column_sum (σ j) (τ j)).trans ?_
    by_cases h1 : σ j = τ j
    · simp [h1]
    · simp [h1]
  rw [hsDist, h, permDist, mul_div_assoc]

end permutation

/-- **Sofic groups are hyperlinear.** -/
theorem isHyperlinear_of_isSofic {G : Type} [Group G] (h : IsSofic G) : IsHyperlinear G := by
  intro F ε hε
  obtain ⟨n, θ, h1, h2, h3⟩ := h F (ε ^ 2 / 2) (by positivity)
  have key : ∀ t : ℝ, 0 ≤ t → t < ε ^ 2 / 2 → √(2 * t) < ε := fun t h0 ht =>
    (Real.sqrt_lt (by linarith) hε.le).2 (by linarith)
  refine ⟨n, fun g => permU (θ g), fun g hg k hk hgk => ?_, fun h1F => ?_, fun x hx y hy hxy => ?_⟩
  · show hsDist (permU (θ g) * permU (θ k)) (permU (θ (g * k))) < ε
    rw [← permU_mul, hsDist_permU]
    exact key _ (permDist_nonneg _ _) (h1 g hg k hk hgk)
  · show hsDist (permU (θ 1)) 1 < ε
    rw [← permU_one, hsDist_permU]
    exact key _ (permDist_nonneg _ _) (h2 h1F)
  · show 1 / 4 ≤ hsDist (permU (θ x)) (permU (θ y))
    have h4 := h3 x hx y hy hxy
    rw [hsDist_permU]
    exact (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)

end LocallyIndicableNonsofic
