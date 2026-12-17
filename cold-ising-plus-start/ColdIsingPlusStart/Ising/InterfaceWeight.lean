/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Bubbles
public import ColdIsingPlusStart.Ising.FarClusters

/-!
# The probability of an interface, written with the clusters of contours around it

The setting is that of `ColdIsingPlusStart.Ising.Contours`: the sites of the finite set `Λ` are
free, and the spins outside are those of `η`.  `Bubbles.massOf β η Λ U` is the probability that a
configuration consists of `spins η U` and of contours far from it.  It is `exp (-β * cost η Λ U)`
times the partition function of these contours, divided by the partition function of all
configurations.  The cluster expansion compares it with the partition function of all contours in
`Λ`: the clusters with a contour that is not far from `spins η U` are missing.

* `nearSum`: the sum of the weights of these clusters, if they have at most `n` plaquettes.
* `sum_all_clusters_le`: all clusters together, large ones with a large factor, have a weight of at
  most a constant for each site of `Λ`.
* `massOf_near`: `massOf β η Λ U` is a number that does not depend on `U`, times
  `exp (-(β * (cost η Λ U - cost η Λ ∅) + nearSum))`, up to the factor `exp t` with
  `|t| ≤ 4 * d * #Λ * exp (-(β - 24 * d) * (n + 1))`.

Neither the interface nor its size enters the error, and `spins η U` may have bubbles.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.InterfaceWeight

open Contours Bubbles
open ColdIsing.TrueLaw (contourWeight sizeWeight sum_clusters_le sum_meeting_le)

variable {d : ℕ} {β : ℝ} {η : Site d → ZMod 2} {Λ : Finset (Site d)}

/-! ## 1. All clusters together -/

/-- **All clusters of contours in `Λ`**, each with the absolute value of its weight and a factor
that grows exponentially with its number of plaquettes. -/
theorem sum_all_clusters_le (hd : 2 ≤ d) (hβ : 24 * (d : ℝ) ≤ β) :
    ∑ K ∈ (contours Λ).powerset.filter (fun K ↦ K.Nonempty),
        |PolymerGas.cluster Touch (contourWeight β) K| * sizeWeight β K ≤ 4 * d * Λ.card := by
  obtain ⟨F, hF⟩ : ∃ F : Finset (Finset (Bond d)) → ℝ, ∀ K, F K =
      |PolymerGas.cluster Touch (contourWeight β) K| * sizeWeight β K := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = contours Λ := ⟨_, rfl⟩
  have hSc : ∀ Γ ∈ S, Γ ∈ contours Λ := fun Γ hΓ ↦ by
    rw [← hS]
    exact hΓ
  have hF₀ : ∀ K, 0 ≤ F K := fun K ↦ by
    rw [hF]
    exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hite : ∀ (Γ : Finset (Bond d)) (K : Finset (Finset (Bond d))),
      0 ≤ if Γ ∈ K then F K else 0 := by
    intro Γ K
    split_ifs
    · exact hF₀ K
    · exact le_rfl
  have h₁ : ∀ K ∈ S.powerset.filter (fun K ↦ K.Nonempty),
      F K ≤ ∑ Γ ∈ S, if Γ ∈ K then F K else 0 := by
    intro K hK
    have hK' := Finset.mem_filter.1 hK
    obtain ⟨Γ, hΓ⟩ := hK'.2
    have h : (if Γ ∈ K then F K else 0) ≤ ∑ Δ ∈ S, if Δ ∈ K then F K else 0 :=
      Finset.single_le_sum (f := fun Δ ↦ if Δ ∈ K then F K else 0) (fun Δ _ ↦ hite Δ K)
        (Finset.mem_powerset.1 hK'.1 hΓ)
    rwa [ite_eq_left hΓ] at h
  have h₂ : ∀ Γ ∈ S, (∑ K ∈ S.powerset.filter (fun K ↦ K.Nonempty), if Γ ∈ K then F K else 0) ≤
      2 * Real.exp (-(8 * (d : ℝ))) ^ Γ.card := by
    intro Γ hΓ
    have h := sum_clusters_le hd hβ hSc hΓ
    have h' : ∑ K ∈ S.powerset.filter (fun K ↦ Γ ∈ K), F K ≤
        2 * Real.exp (-(8 * (d : ℝ))) ^ Γ.card :=
      (Finset.sum_congr rfl fun K _ ↦ hF K).le.trans h
    rw [Finset.sum_filter] at h'
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun K _ _ ↦ hite Γ K).trans h'
  have h₃ : ∑ Γ ∈ S, Real.exp (-(8 * (d : ℝ))) ^ Γ.card ≤ (touching Λ).card := by
    refine sum_meeting_le (touching Λ) hSc fun Γ hΓ ↦ ?_
    obtain ⟨b, hb⟩ := (mem_contours.1 (hSc Γ hΓ)).2.1
    exact ⟨b, contour_subset (hSc Γ hΓ) hb, hb⟩
  have h₄ : ((touching Λ).card : ℝ) ≤ 2 * d * Λ.card := by
    exact_mod_cast card_touching_le Λ
  rw [← hS]
  calc ∑ K ∈ S.powerset.filter (fun K ↦ K.Nonempty),
        |PolymerGas.cluster Touch (contourWeight β) K| * sizeWeight β K
      = ∑ K ∈ S.powerset.filter (fun K ↦ K.Nonempty), F K :=
        Finset.sum_congr rfl fun K _ ↦ (hF K).symm
    _ ≤ ∑ K ∈ S.powerset.filter (fun K ↦ K.Nonempty), ∑ Γ ∈ S, if Γ ∈ K then F K else 0 :=
        Finset.sum_le_sum h₁
    _ = ∑ Γ ∈ S, ∑ K ∈ S.powerset.filter (fun K ↦ K.Nonempty), if Γ ∈ K then F K else 0 :=
        Finset.sum_comm
    _ ≤ ∑ Γ ∈ S, 2 * Real.exp (-(8 * (d : ℝ))) ^ Γ.card := Finset.sum_le_sum h₂
    _ = 2 * ∑ Γ ∈ S, Real.exp (-(8 * (d : ℝ))) ^ Γ.card := (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * d * Λ.card := by linarith

/-! ## 2. The clusters near an interface -/

open scoped Classical in
/-- The sum of the cluster weights over the clusters of contours in `Λ` that have at most `n`
plaquettes and are not far from the plaquettes with `g ≠ 0`. -/
noncomputable def nearSum (β : ℝ) (Λ : Finset (Site d)) (n : ℕ) (g : Bond d → ZMod 2) : ℝ :=
  ∑ K ∈ (contours Λ).powerset.filter (fun K ↦ (∑ Γ ∈ K, Γ.card) ≤ n ∧ ∃ Γ ∈ K, ¬ Far g Γ),
    PolymerGas.cluster Touch (contourWeight β) K

open scoped Classical in
/-- **The contours that are not far from given plaquettes.**  Forbidding them changes the logarithm
of the partition function by `nearSum`, up to the clusters with more than `n` plaquettes. -/
theorem log_Z_near (hd : 2 ≤ d) (hβ : 24 * (d : ℝ) ≤ β) (g : Bond d → ZMod 2) (n : ℕ) :
    |Real.log (PolymerGas.Z Touch (contourWeight β) (contours Λ)) -
        Real.log (PolymerGas.Z Touch (contourWeight β) ((contours Λ).filter fun Γ ↦ Far g Γ)) -
        nearSum β Λ n g| ≤ 4 * d * Λ.card * Real.exp (-(β - 24 * d) * (n + 1)) := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Real.exp (-(β - 24 * d) * (n + 1)) := ⟨_, rfl⟩
  have hq₀ : 0 ≤ q := by
    rw [hq]
    exact (Real.exp_pos _).le
  obtain ⟨F, hF⟩ : ∃ F : Finset (Finset (Bond d)) → ℝ, ∀ K, F K =
      |PolymerGas.cluster Touch (contourWeight β) K| * sizeWeight β K := ⟨_, fun _ ↦ rfl⟩
  have hF₀ : ∀ K, 0 ≤ F K := fun K ↦ by
    rw [hF]
    exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  obtain ⟨G, hG⟩ : ∃ G : Finset (Finset (Bond d)) → ℝ, ∀ K, G K =
      if K.Nonempty then q * F K else 0 := ⟨_, fun _ ↦ rfl⟩
  have hG₀ : ∀ K, 0 ≤ G K := by
    intro K
    rw [hG]
    split_ifs
    · exact mul_nonneg hq₀ (hF₀ K)
    · exact le_rfl
  rw [PolymerGas.log_Z_sub]
  unfold nearSum
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := G) fun K _ ↦ ?_) ?_
  · by_cases h : ∀ Γ ∈ K, Far g Γ
    · have h' : ¬ ((∑ Γ ∈ K, Γ.card) ≤ n ∧ ∃ Γ ∈ K, ¬ Far g Γ) :=
        fun h' ↦ h'.2.elim fun Γ hΓ ↦ hΓ.2 (h Γ hΓ.1)
      rw [ite_eq_left h, ite_eq_right h', sub_self, abs_zero]
      exact hG₀ K
    · have hex : ∃ Γ ∈ K, ¬ Far g Γ := by
        by_contra h'
        exact h fun Γ hΓ ↦ by_contra fun h'' ↦ h' ⟨Γ, hΓ, h''⟩
      have hne : K.Nonempty := hex.elim fun Γ hΓ ↦ ⟨Γ, hΓ.1⟩
      by_cases hn : (∑ Γ ∈ K, Γ.card) ≤ n
      · have h' : (∑ Γ ∈ K, Γ.card) ≤ n ∧ ∃ Γ ∈ K, ¬ Far g Γ := ⟨hn, hex⟩
        rw [ite_eq_right h, ite_eq_left h', sub_self, abs_zero]
        exact hG₀ K
      · have h' : ¬ ((∑ Γ ∈ K, Γ.card) ≤ n ∧ ∃ Γ ∈ K, ¬ Far g Γ) := fun h' ↦ hn h'.1
        have h₁ : 1 ≤ q * sizeWeight β K := by
          have h₂ : n + 1 ≤ ∑ Γ ∈ K, Γ.card := by omega
          have h₃ : ((n + 1 : ℕ) : ℝ) ≤ ((∑ Γ ∈ K, Γ.card : ℕ) : ℝ) := Nat.cast_le.2 h₂
          rw [Nat.cast_add, Nat.cast_one] at h₃
          have h₄ := mul_le_mul_of_nonneg_left h₃ (sub_nonneg.2 hβ)
          rw [hq]
          unfold ColdIsing.TrueLaw.sizeWeight ColdIsing.TrueLaw.size
          rw [← Real.exp_add]
          refine Real.one_le_exp ?_
          linarith
        rw [ite_eq_right h, ite_eq_right h', sub_zero, hG, ite_eq_left hne, hF]
        calc |PolymerGas.cluster Touch (contourWeight β) K|
            = |PolymerGas.cluster Touch (contourWeight β) K| * 1 := (mul_one _).symm
          _ ≤ |PolymerGas.cluster Touch (contourWeight β) K| * (q * sizeWeight β K) :=
              mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)
          _ = q * (|PolymerGas.cluster Touch (contourWeight β) K| * sizeWeight β K) := by ring
  · have h₁ : ∑ K ∈ (contours Λ).powerset, G K =
        q * ∑ K ∈ (contours Λ).powerset.filter (fun K ↦ K.Nonempty), F K := by
      rw [Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun K _ ↦ hG K
    have h₂ : ∑ K ∈ (contours Λ).powerset.filter (fun K ↦ K.Nonempty), F K ≤ 4 * d * Λ.card :=
      (Finset.sum_congr rfl fun K _ ↦ hF K).le.trans (sum_all_clusters_le hd hβ)
    rw [h₁, ← hq]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right h₂ hq₀)

/-! ## 3. The probability of an interface -/

/-- The factor that is the same for all interfaces. -/
noncomputable def scale (β : ℝ) (η : Site d → ZMod 2) (Λ : Finset (Site d)) : ℝ :=
  Real.exp (-β * cost η Λ ∅) * PolymerGas.Z Touch (contourWeight β) (contours Λ) /
    ∑ W ∈ Λ.powerset, Real.exp (-β * cost η Λ W)

theorem Z_pos (S : Finset (Finset (Bond d))) : 0 < PolymerGas.Z Touch (contourWeight β) S :=
  zero_lt_one.trans_le (PolymerGas.one_le_Z (fun _ ↦ (Real.exp_pos _).le) S)

theorem scale_pos : 0 < scale β η Λ := by
  unfold scale
  exact div_pos (mul_pos (Real.exp_pos _) (Z_pos _)) partition_pos

open scoped Classical in
/-- The probability of an interface is the weight of its plaquettes times the partition function of
the contours far from it, divided by the partition function of all configurations. -/
theorem massOf_eq (hd : 2 ≤ d) (hΛ : Escapes η Λ) (U : Finset (Site d)) :
    massOf β η Λ U = Real.exp (-β * cost η Λ U) * PolymerGas.Z Touch (contourWeight β)
        ((contours Λ).filter fun Γ ↦ Far (bd (spins η U)) Γ) /
      ∑ W ∈ Λ.powerset, Real.exp (-β * cost η Λ W) := by
  unfold massOf farSets prob
  rw [← Finset.sum_div]
  exact congrArg (fun x : ℝ ↦ x / ∑ W ∈ Λ.powerset, Real.exp (-β * cost η Λ W))
    (sum_given hd hΛ U β)

/-- **The probability of an interface, written with the clusters near it.** -/
theorem massOf_near (hd : 2 ≤ d) (hβ : 24 * (d : ℝ) ≤ β) (hΛ : Escapes η Λ) (U : Finset (Site d))
    (n : ℕ) :
    ∃ t : ℝ, |t| ≤ 4 * d * Λ.card * Real.exp (-(β - 24 * d) * (n + 1)) ∧
      massOf β η Λ U = scale β η Λ * Real.exp (-(β * ((cost η Λ U : ℝ) - cost η Λ ∅) +
        nearSum β Λ n (bd (spins η U)))) * Real.exp t := by
  classical
  have hlog := log_Z_near (Λ := Λ) hd hβ (bd (spins η U)) n
  have hmass := massOf_eq (β := β) hd hΛ U
  have hpos := Z_pos (β := β) (contours Λ)
  have hpos' := Z_pos (β := β) ((contours Λ).filter fun Γ ↦ Far (bd (spins η U)) Γ)
  unfold scale
  obtain ⟨N, hN⟩ : ∃ N, N = nearSum β Λ n (bd (spins η U)) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ W ∈ Λ.powerset, Real.exp (-β * cost η Λ W) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = PolymerGas.Z Touch (contourWeight β) (contours Λ) := ⟨_, rfl⟩
  obtain ⟨Z', hZ'⟩ : ∃ Z', Z' = PolymerGas.Z Touch (contourWeight β)
    ((contours Λ).filter fun Γ ↦ Far (bd (spins η U)) Γ) := ⟨_, rfl⟩
  rw [← hN, ← hZ, ← hZ'] at hlog
  rw [← hT, ← hZ'] at hmass
  rw [← hZ] at hpos
  rw [← hZ'] at hpos'
  rw [← hN, ← hT, ← hZ]
  refine ⟨-(Real.log Z - Real.log Z' - N), ?_, ?_⟩
  · rw [abs_neg]
    exact hlog
  · have h₁ : Z' = Z * Real.exp (-N) * Real.exp (-(Real.log Z - Real.log Z' - N)) := by
      calc Z' = Real.exp (Real.log Z') := (Real.exp_log hpos').symm
        _ = Real.exp (Real.log Z + -N + -(Real.log Z - Real.log Z' - N)) :=
            congrArg Real.exp (by ring)
        _ = Z * Real.exp (-N) * Real.exp (-(Real.log Z - Real.log Z' - N)) := by
            rw [Real.exp_add, Real.exp_add, Real.exp_log hpos]
    obtain ⟨t, ht⟩ : ∃ t, t = -(Real.log Z - Real.log Z' - N) := ⟨_, rfl⟩
    rw [← ht] at h₁ ⊢
    have h₂ : Real.exp (-β * cost η Λ U) * Real.exp (-N) = Real.exp (-β * cost η Λ ∅) *
        Real.exp (-(β * ((cost η Λ U : ℝ) - cost η Λ ∅) + N)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact congrArg Real.exp (by ring)
    calc massOf β η Λ U = Real.exp (-β * cost η Λ U) * Z' / T := hmass
      _ = Real.exp (-β * cost η Λ U) * (Z * Real.exp (-N) * Real.exp t) / T :=
          congrArg (fun x : ℝ ↦ Real.exp (-β * cost η Λ U) * x / T) h₁
      _ = Real.exp (-β * cost η Λ U) * Real.exp (-N) * (Z * Real.exp t / T) := by ring
      _ = Real.exp (-β * cost η Λ ∅) * Real.exp (-(β * ((cost η Λ U : ℝ) - cost η Λ ∅) + N)) *
            (Z * Real.exp t / T) := by rw [h₂]
      _ = Real.exp (-β * cost η Λ ∅) * Z / T *
            Real.exp (-(β * ((cost η Λ U : ℝ) - cost η Λ ∅) + N)) * Real.exp t := by ring

end ColdIsing.InterfaceWeight
