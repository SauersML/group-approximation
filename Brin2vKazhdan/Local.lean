/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Brin2vKazhdan.Bessel
public import Brin2vKazhdan.Cesaro
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Local contraction from cheap simultaneous copies

Let `k : σ → G` be finitely many elements of a group. Suppose that for each `m` there are `2 ^ m` commuting copies
`a i s` of each `k s`, which are involutions, elements `T i` with `k s * T i = T i * a i s`, and that running `k s` in
all copies at once costs only `C * (m + 1)` letters of `k` (`CheapCopies`). Then there is one length `J` such that in
every orthogonal representation each vector `v` can be replaced by a vector of `hull ρ gen J v` which the elements `k s`
move at most half as far (`exists_local_contraction`).

The new vector is the average over the addresses `i` of `T i (S i (S i v))`, where `S i` smooths over the copies at all
other addresses. The Bessel inequality of `Bessel.lean` bounds the sum of the `2 ^ m` squared displacements by one
displacement of length `C * (m + 1)`, and the average divides by `2 ^ m`.
-/

@[expose] public section

set_option autoImplicit false

namespace Brin2vKazhdan

/-- Exponentials beat squares, in the form used twice below. -/
theorem exists_mul_sq_le_two_pow (K : ℕ) : ∃ m : ℕ, K * (m + 1) ^ 2 ≤ 2 ^ m := by
  refine ⟨4 * (16 * K), ?_⟩
  have h1 : 16 * K + 1 ≤ 2 ^ (16 * K) := Nat.lt_two_pow_self
  have h2 : 1 ≤ 2 ^ (16 * K) := Nat.one_le_two_pow
  have h3 : 2 ^ (4 * (16 * K)) = (2 ^ (16 * K)) ^ 2 * (2 ^ (16 * K)) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  generalize 2 ^ (16 * K) = t at h1 h2 h3
  have h4 : 4 * (16 * K) + 1 ≤ 4 * t := by omega
  have h5 : (4 * (16 * K) + 1) ^ 2 ≤ (4 * t) ^ 2 := Nat.pow_le_pow_left h4 2
  have h6 : 16 * K ≤ t ^ 2 := by nlinarith
  calc K * (4 * (16 * K) + 1) ^ 2 ≤ K * (4 * t) ^ 2 := Nat.mul_le_mul_left K h5
    _ = 16 * K * t ^ 2 := by ring
    _ ≤ t ^ 2 * t ^ 2 := Nat.mul_le_mul_right _ h6
    _ = 2 ^ (4 * (16 * K)) := h3.symm

/-- The same for a real factor. -/
theorem exists_mul_sq_le_two_pow_real (K : ℝ) : ∃ m : ℕ, K * ((m : ℝ) + 1) ^ 2 ≤ 2 ^ m := by
  obtain ⟨k, hk⟩ := exists_nat_ge K
  obtain ⟨m, hm⟩ := exists_mul_sq_le_two_pow k
  refine ⟨m, (mul_le_mul_of_nonneg_right hk (sq_nonneg _)).trans ?_⟩
  exact_mod_cast hm

/-- Finitely many elements which are all words have a common bound for their lengths. -/
theorem exists_wordLE_forall {ι G κ : Type*} [Monoid G] [Finite κ] {gen : ι → G} {f : κ → G}
    (h : ∀ i, ∃ n, WordLE gen n (f i)) : ∃ n, ∀ i, WordLE gen n (f i) := by
  choose n hn using h
  obtain ⟨B, hB⟩ := (Set.finite_range n).bddAbove
  exact ⟨B, fun i ↦ (hn i).mono (hB (Set.mem_range_self i))⟩

/-- **Cheap simultaneous copies.** For each `m`, the elements `k s` have commuting copies `a i s` at `2 ^ m` addresses
`i`, each conjugate to the original by an element `T i` that does not depend on `s`, and the product of the copies
of `k s` at all addresses is a word of length at most `C * (m + 1)` in the elements `k`. -/
def CheapCopies {G : Type*} [Group G] {σ : Type*} (k : σ → G) (C : ℕ) : Prop :=
  ∀ m : ℕ, ∃ (a : (Fin m → Bool) → σ → G) (T : (Fin m → Bool) → G),
    (∀ i s, a i s * a i s = 1) ∧
    (∀ i j, i ≠ j → ∀ s t, Commute (a i s) (a j t)) ∧
    (∀ i s, k s * T i = T i * a i s) ∧
    (∀ i s, ∃ n, WordLE k n (a i s)) ∧
    ∀ s, WordLE k (C * (m + 1)) (((Finset.univ : Finset (Fin m → Bool)).toList.map fun i ↦ a i s).prod)

/-- **Local contraction.** One length `J` serves for all orthogonal representations. -/
theorem exists_local_contraction {G : Type*} [Group G] {σ : Type*} [Fintype σ] [Nonempty σ] {k : σ → G}
    {C : ℕ} (hk : CheapCopies k C) {ι : Type*} {gen : ι → G} (hgen : ∀ g, ∃ n, WordLE gen n g) :
    ∃ J : ℕ, ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ρ : G →* (H ≃ₗᵢ[ℝ] H))
      (v : H) (ε : ℝ), Slow ρ k ε v → ∃ v' ∈ hull ρ gen J v, Slow ρ k (ε / 2) v' := by
  classical
  -- the depth `m`
  obtain ⟨m, hm⟩ := exists_mul_sq_le_two_pow_real (8 * (C : ℝ) ^ 2)
  obtain ⟨a, T, ha, hcomm, hT, hword, hprod⟩ := hk m
  obtain ⟨c, hc⟩ := exists_wordLE_forall (κ := (Fin m → Bool) × σ) (f := fun x ↦ a x.1 x.2)
    fun x ↦ hword x.1 x.2
  have hcard : ((Fintype.card (Fin m → Bool) : ℕ) : ℝ) = 2 ^ m := by simp
  have hN : (0 : ℝ) < 2 ^ m := pow_pos zero_lt_two m
  have hN1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  -- the accuracy `η` of the smoothing
  obtain ⟨η, hη, hη1⟩ : ∃ η : ℝ, 0 < η ∧ 3 * (2 ^ m) ^ 2 * (η * (c : ℝ) ^ 2) ≤ 1 / 8 := by
    have h1 : (0 : ℝ) ≤ 3 * (2 ^ m) ^ 2 * (c : ℝ) ^ 2 := by positivity
    refine ⟨1 / (8 * (3 * (2 ^ m) ^ 2 * (c : ℝ) ^ 2 + 1)), by positivity, ?_⟩
    have h2 : (0 : ℝ) < 8 * (3 * (2 ^ m) ^ 2 * (c : ℝ) ^ 2 + 1) := by positivity
    have h3 : 3 * (2 ^ m) ^ 2 * (1 / (8 * (3 * (2 ^ m) ^ 2 * (c : ℝ) ^ 2 + 1)) * (c : ℝ) ^ 2) =
        (3 * (2 ^ m) ^ 2 * (c : ℝ) ^ 2) / (8 * (3 * (2 ^ m) ^ 2 * (c : ℝ) ^ 2 + 1)) := by ring
    rw [h3, div_le_div_iff₀ h2 (by norm_num)]
    linarith
  -- the family over which `S i` averages: the copies at all addresses except `i`
  let b : (Fin m → Bool) → (Fin m → Bool) × σ → G := fun i x ↦ if x.1 = i then 1 else a x.1 x.2
  have hb : ∀ i x, b i x * b i x = 1 := by
    intro i x
    by_cases h : x.1 = i
    · simp only [b, ite_eq_left h, mul_one]
    · simp only [b, ite_eq_right h, ha]
  have hbcomm : ∀ i s x, Commute (a i s) (b i x) := by
    intro i s x
    by_cases h : x.1 = i
    · simp only [b, ite_eq_left h]
      exact Commute.one_right _
    · simp only [b, ite_eq_right h]
      exact hcomm i x.1 (Ne.symm h) s x.2
  have hbj : ∀ i j s, j ≠ i → b i (j, s) = a j s := by
    intro i j s h
    simp only [b, ite_eq_right h]
  obtain ⟨c', hc'⟩ := exists_wordLE_forall (gen := gen)
    (f := fun x : (Fin m → Bool) × (Fin m → Bool) × σ ↦ b x.1 x.2) fun x ↦ hgen _
  obtain ⟨t, ht⟩ := exists_wordLE_forall (gen := gen) (f := T) fun i ↦ hgen (T i)
  choose n hn using fun i ↦ exists_smoother (gen := gen) (hb i) (fun x ↦ hc' (i, x)) hη
  obtain ⟨n₀, hn₀⟩ := (Set.finite_range n).bddAbove
  refine ⟨t + (n₀ + (n₀ + 0)), fun H _ _ ρ v ε hv ↦ ?_⟩
  choose S hsymm hnorm hScomm hSslow hShull using fun i ↦ hn i H ρ
  have hε : 0 ≤ ε := hv.nonneg
  have hne : (Finset.univ : Finset (Fin m → Bool)).Nonempty := Finset.univ_nonempty
  have hcardu : (((Finset.univ : Finset (Fin m → Bool)).card : ℕ) : ℝ) = 2 ^ m := by
    rw [Finset.card_univ, hcard]
  -- the new vector
  refine ⟨(((Finset.univ : Finset (Fin m → Bool)).card : ℕ) : ℝ)⁻¹ • ∑ i, ρ (T i) (S i (S i v)),
    average_mem_hull hne fun i _ ↦ ?_, fun s ↦ ?_⟩
  · have hle : n i ≤ n₀ := hn₀ (Set.mem_range_self i)
    refine hull_mono ?_ v (rep_mem_hull (ht i) (hShull i _ v _ (hShull i 0 v v (self_mem_hull 0 v))))
    exact Nat.add_le_add_left (Nat.add_le_add hle (Nat.add_le_add_right hle 0)) t
  -- the displacements of the summands
  have hstep : ∀ i, ρ (k s) (ρ (T i) (S i (S i v))) - ρ (T i) (S i (S i v)) =
      ρ (T i) (S i (S i (ρ (a i s) v - v))) := by
    intro i
    have h1 : ρ (k s) (ρ (T i) (S i (S i v))) = ρ (T i) (S i (S i (ρ (a i s) v))) := by
      rw [← rep_mul, hT i s, rep_mul, hScomm i _ (hbcomm i s), hScomm i _ (hbcomm i s)]
    rw [h1, map_sub, map_sub, map_sub]
  -- the copies move `v` by at most `c * ε`, and their product by at most `C * (m + 1) * ε`
  have hslow : Slow ρ (fun i ↦ a i s) (c * ε) v := fun i ↦ hv.norm_word hε (hc (i, s))
  have hB := hv.norm_word hε (hprod s)
  have hsum := sum_norm_sq_smoothed_le (ρ := ρ) (a := fun i ↦ a i s) (fun i ↦ ha i s)
    (mul_nonneg (Nat.cast_nonneg c) hε) hη.le hslow (S := S) hsymm hnorm
    (fun i x ↦ hScomm i _ (hbcomm i s) x)
    (fun i j x hj ↦ by
      have h := hSslow i (j, s) x
      rwa [hbj i j s hj] at h)
    (Finset.univ : Finset (Fin m → Bool)).toList (Finset.nodup_toList _)
    fun i ↦ Finset.mem_toList.2 (Finset.mem_univ i)
  rw [Finset.length_toList, hcardu, hcard] at hsum
  have hB2 : ‖ρ (((Finset.univ : Finset (Fin m → Bool)).toList.map fun i ↦ a i s).prod) v - v‖ ^ 2 ≤
      2 ^ m * (1 / 8 * ε ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hB 2).trans ?_
    have h1 : (((C * (m + 1) : ℕ) : ℝ) * ε) ^ 2 = 8 * (C : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 * (1 / 8 * ε ^ 2) := by
      push_cast
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  have hE : 2 * ((2 : ℝ) ^ m * ((2 ^ m) ^ 2 * (η * (c * ε) * (c * ε)))) +
      2 ^ m * (2 ^ m * (η * (c * ε) * (c * ε))) ≤ 2 ^ m * (1 / 8 * ε ^ 2) := by
    have h1 : (2 : ℝ) ^ m ≤ (2 ^ m) ^ 2 := by nlinarith
    have h2 : 0 ≤ η * (c : ℝ) ^ 2 * ε ^ 2 := by positivity
    have h3 : (2 : ℝ) ^ m * (η * (c : ℝ) ^ 2 * ε ^ 2) ≤ (2 ^ m) ^ 2 * (η * (c : ℝ) ^ 2 * ε ^ 2) :=
      mul_le_mul_of_nonneg_right h1 h2
    have h4 : 3 * (2 ^ m) ^ 2 * (η * (c : ℝ) ^ 2) * ε ^ 2 ≤ 1 / 8 * ε ^ 2 :=
      mul_le_mul_of_nonneg_right hη1 (sq_nonneg ε)
    have h5 : 2 * ((2 ^ m) ^ 2 * (η * (c : ℝ) ^ 2 * ε ^ 2)) + 2 ^ m * (η * (c : ℝ) ^ 2 * ε ^ 2) ≤
        1 / 8 * ε ^ 2 := by linarith
    calc 2 * ((2 : ℝ) ^ m * ((2 ^ m) ^ 2 * (η * (c * ε) * (c * ε)))) +
          2 ^ m * (2 ^ m * (η * (c * ε) * (c * ε)))
        = 2 ^ m * (2 * ((2 ^ m) ^ 2 * (η * (c : ℝ) ^ 2 * ε ^ 2)) +
            2 ^ m * (η * (c : ℝ) ^ 2 * ε ^ 2)) := by ring
      _ ≤ 2 ^ m * (1 / 8 * ε ^ 2) := mul_le_mul_of_nonneg_left h5 hN.le
  -- the average divides by `2 ^ m`
  have hfin : ‖ρ (k s) ((((Finset.univ : Finset (Fin m → Bool)).card : ℕ) : ℝ)⁻¹ •
      ∑ i, ρ (T i) (S i (S i v))) - (((Finset.univ : Finset (Fin m → Bool)).card : ℕ) : ℝ)⁻¹ •
        ∑ i, ρ (T i) (S i (S i v))‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    rw [rep_average_sub]
    refine (norm_average_sq_le hne _).trans ?_
    have h1 : ∑ i, ‖ρ (k s) (ρ (T i) (S i (S i v))) - ρ (T i) (S i (S i v))‖ ^ 2 =
        ∑ i, ‖S i (S i (ρ (a i s) v - v))‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hstep i, norm_rep]
    rw [h1, hcardu]
    have h2 : ∑ i, ‖S i (S i (ρ (a i s) v - v))‖ ^ 2 ≤ 2 ^ m * (ε / 2) ^ 2 := by
      have h3 : (2 : ℝ) ^ m * (ε / 2) ^ 2 = 2 ^ m * (1 / 8 * ε ^ 2) + 2 ^ m * (1 / 8 * ε ^ 2) := by ring
      rw [h3]
      linarith
    calc ((2 : ℝ) ^ m)⁻¹ * ∑ i, ‖S i (S i (ρ (a i s) v - v))‖ ^ 2
        ≤ ((2 : ℝ) ^ m)⁻¹ * (2 ^ m * (ε / 2) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hN.le)
      _ = (ε / 2) ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hfin (div_nonneg hε zero_le_two))

end Brin2vKazhdan
