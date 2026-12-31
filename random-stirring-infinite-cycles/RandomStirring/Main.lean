/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RandomStirring.Induction
public import RandomStirring.Lattice
public import RandomStirring.ZeroOne

/-!
# Infinite cycles from the return estimate
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Finset Filter Topology
open Equiv (Perm)

namespace RandomStirring

theorem infinite_cycles_proof (d : ℕ) (hd : 3 ≤ d) (H : ReturnEstimate d) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      (∀ᵐ ω ∂stirLaw d β, ∃ σ : Perm (Site d), ∀ x y, Carries ω x 0 y ↔ y = σ x) ∧
      (stirLaw d β).real {ω | (cycleOf ω 0).Finite} ≤ (5 / β) ^ ((10 : ℝ) / 11) ∧
      (5 / β) ^ ((10 : ℝ) / 11) < 1 / 4 ∧
      ∀ᵐ ω ∂stirLaw d β, ∃ x : Site d, (cycleOf ω x).Infinite := by
  obtain ⟨p₀, hp0, hp4, cube⟩ := cube_bound H
  set β₀ := 5 * p₀ ^ (-(11 : ℝ) / 10) with hβ₀
  have hβ0 : 0 < β₀ := mul_pos (by norm_num) (Real.rpow_pos_of_pos hp0 _)
  refine ⟨β₀, hβ0, fun β hβ => ?_⟩
  have hβp : 0 < β := hβ0.trans_le hβ
  have h5 : 0 < 5 / β := div_pos (by norm_num) hβp
  set p := (5 / β) ^ ((10 : ℝ) / 11) with hp
  have pp : 0 < p := Real.rpow_pos_of_pos h5 _
  have inv : ∀ q : ℝ, 0 < q → (q ^ (-(11 : ℝ) / 10)) ^ (-((10 : ℝ) / 11)) = q := by
    intro q hq
    rw [← Real.rpow_mul hq.le, show -(11 : ℝ) / 10 * -(10 / 11) = 1 by norm_num, Real.rpow_one]
  have ple : p ≤ p₀ := by
    have h1 : 5 / β ≤ (p₀ ^ (-(11 : ℝ) / 10))⁻¹ := by
      rw [div_le_iff₀ hβp, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hp0 _)]
      exact hβ
    have h2 := Real.rpow_le_rpow h5.le h1 (show (0 : ℝ) ≤ 10 / 11 by norm_num)
    rwa [Real.inv_rpow (Real.rpow_nonneg hp0.le _), ← Real.rpow_neg (Real.rpow_nonneg hp0.le _),
      inv _ hp0] at h2
  have βp : 5 * p ^ (-(11 : ℝ) / 10) = β := by
    rw [hp, ← Real.rpow_mul h5.le, show (10 : ℝ) / 11 * (-(11) / 10) = -1 by norm_num,
      Real.rpow_neg_one, inv_div]
    field_simp
  have bound := cube p pp ple β βp.le
  obtain ⟨M, hM, nice⟩ := ae_nice (d := d) β
  set μ := stirLaw d β with hμ
  have h0 : ∀ N : ℕ, (0 : Site d) ∈ box d N := fun N => mem_box fun k => by simp
  set E : ℕ → Set (Rings d) := fun N => {ω | Misses ω N (boundary d N) (⟨0, h0 N⟩, 0)} with hE
  have finite : μ.real {ω | (cycleOf ω 0).Finite} ≤ p := by
    set F : ℕ → Set (Rings d) := fun n => ⋂ N, ⋂ (_ : n ≤ N), E N with hF
    have mono : Monotone F := by
      intro a b hab ω hω
      simp only [hF, Set.mem_iInter] at hω ⊢
      exact fun N hN => hω N (hab.trans hN)
    have sub : ({ω | (cycleOf ω 0).Finite} : Set (Rings d)) ≤ᵐ[μ] (⋃ n, F n : Set (Rings d)) := by
      filter_upwards [nice] with ω hω
      intro fin
      obtain ⟨N₀, hN⟩ := finite_cycle_misses hM hω fin
      refine Set.mem_iUnion.2 ⟨N₀, ?_⟩
      simp only [hF, Set.mem_iInter]
      exact fun N hN' => hN N hN' (h0 N)
    have le : μ (⋃ n, F n) ≤ ENNReal.ofReal p := by
      rw [mono.measure_iUnion]
      refine iSup_le fun n => ?_
      have : F n ⊆ E n := Set.iInter₂_subset n le_rfl
      refine (measure_mono this).trans ?_
      rw [← ofReal_measureReal (measure_ne_top μ (E n))]
      exact ENNReal.ofReal_le_ofReal (bound n _)
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal pp.le ((measure_mono_ae sub).trans le)
  have p4 : p < 1 / 4 := lt_of_le_of_lt ple hp4
  refine ⟨?_, finite, p4, ?_⟩
  · filter_upwards [nice] with ω hω
    exact exists_perm hM hω
  have pos : 0 < μ.real (SomeInfinite d) := by
    have sub : ({ω | (cycleOf ω 0).Finite} : Set (Rings d))ᶜ ⊆ SomeInfinite d :=
      fun ω hω => ⟨0, hω⟩
    have m : MeasurableSet ({ω | (cycleOf ω 0).Finite} : Set (Rings d)) := by
      have e : {ω : Rings d | (cycleOf ω 0).Finite} = ⋃ s : Finset (Site d), ⋂ y : Site d,
          ⋂ (_ : y ∉ s), {ω | Relation.ReflTransGen (fun a b => Carries ω a 0 b) 0 y}ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_compl_iff]
        constructor
        · intro fin
          exact ⟨fin.toFinset, fun y hy c => hy (fin.mem_toFinset.2 c)⟩
        · rintro ⟨s, hs⟩
          refine s.finite_toSet.subset fun y hy => ?_
          by_contra c
          exact hs y c hy
      rw [e]
      exact MeasurableSet.iUnion fun s => MeasurableSet.iInter fun y =>
        MeasurableSet.iInter fun _ => (measurableSet_reach 0 y).compl
    have := measureReal_mono (μ := μ) sub
    rw [probReal_compl_eq_one_sub m] at this
    linarith
  exact ae_someInfinite (by omega) β pos

end RandomStirring
