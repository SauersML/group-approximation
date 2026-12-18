/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.CladoMove
public import SlowWalksOnTriangulations.Main

/-!
# The branch-rotation chain on cladograms is slower than `n ^ (3/2)`

The relaxation time of the branch-rotation chain on the cladograms with `n` leaves is at least a
constant times `n ^ (3/2) * log n` (`rotationSlowerThanThreeHalves`). So the upper bound of order
`n ^ (3/2)` that David Aldous asks for does not hold for this chain either
(`not_rotationAtMostThreeHalves`).

The test function is `len x` for one fixed leaf `x`. Its variance and its energy are the same sums over
plane trees as for the triangulations.
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations

open Finset Filter

section Walk

variable {n : ℕ}

/-- The probability of one exchange. -/
noncomputable def rate (n : ℕ) : ℝ := 3 / (8 * ((n : ℝ) - 1))

theorem rate_pos (hn : 2 ≤ n) : 0 < rate n := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [rate]
  exact div_pos (by norm_num) (by linarith)

theorem isExchange_symm {T T' : Cladogram n} (h : IsExchange T T') : IsExchange T' T :=
  ⟨h.2, h.1⟩

theorem not_isExchange_self (T : Cladogram n) : ¬IsExchange T T := by
  intro h
  have h1 : (T.1 \ T.1).card = 1 := h.1
  obtain ⟨y, hy⟩ := card_pos.1 (show 0 < (T.1 \ T.1).card by omega)
  exact (mem_sdiff.1 hy).2 (mem_sdiff.1 hy).1

theorem rotation_of_exchange {T T' : Cladogram n} (h : IsExchange T T') :
    rotation n T T' = rate n := by
  have hne : T ≠ T' := by
    intro e
    rw [← e] at h
    exact not_isExchange_self T h
  exact (if_neg hne).trans (if_pos h)

theorem rotation_of_not {T T' : Cladogram n} (hne : T ≠ T') (h : ¬IsExchange T T') :
    rotation n T T' = 0 :=
  (if_neg hne).trans (if_neg h)

open Classical in
theorem rotation_eq (T T' : Cladogram n) : rotation n T T' =
    (if IsExchange T T' then rate n else 0) +
      (if T' = T then 1 - ∑ T'', (if IsExchange T T'' then rate n else 0) else 0) := by
  by_cases h : T = T'
  · subst h
    rw [if_neg (not_isExchange_self T), if_pos rfl, zero_add]
    exact if_pos rfl
  · rw [if_neg (Ne.symm h), add_zero]
    exact if_neg h

theorem isWalk_rotation (hn : 2 ≤ n) : IsWalk (rotation n) where
  symm T T' := by
    by_cases h : T = T'
    · rw [h]
    · by_cases hx : IsExchange T T'
      · rw [rotation_of_exchange hx, rotation_of_exchange (isExchange_symm hx)]
      · rw [rotation_of_not h hx,
          rotation_of_not (Ne.symm h) fun h' => hx (isExchange_symm h')]
  nonneg T T' hne := by
    by_cases hx : IsExchange T T'
    · rw [rotation_of_exchange hx]
      exact (rate_pos hn).le
    · exact (rotation_of_not hne hx).ge
  row_sum T := by
    classical
    obtain ⟨e, he⟩ : ∃ e : Cladogram n → ℝ, ∀ T', e T' = if IsExchange T T' then rate n else 0 :=
      ⟨_, fun _ => rfl⟩
    have h1 : ∀ T', rotation n T T' = e T' + if T' = T then 1 - ∑ T'', e T'' else 0 := by
      intro T'
      simp only [he]
      convert rotation_eq T T'
    have h2 : ∑ T', (if T' = T then 1 - ∑ T'', e T'' else 0) = 1 - ∑ T'', e T'' := by
      refine (sum_eq_single T ?_ ?_).trans ?_
      · intro b _ hb
        exact if_neg hb
      · intro h
        exact absurd (mem_univ T) h
      · exact if_pos rfl
    rw [sum_congr rfl fun T' _ => h1 T', sum_add_distrib, h2]
    ring

/-- Only the constants are fixed by the chain. -/
theorem rotation_connected {m : ℕ} (f : Cladogram (m + 2) → ℝ)
    (hf : (rotation (m + 2)).mulVec f = f) (T T' : Cladogram (m + 2)) : f T = f T' := by
  classical
  obtain ⟨G, hG⟩ : ∃ G : Finset (Finset (Fin (m + 2))) → ℝ, ∀ T : Cladogram (m + 2), G T.1 = f T :=
    ⟨fun T => if h : IsCladogram univ T then f ⟨T, h⟩ else 0, fun T => dif_pos T.2⟩
  have key : ∀ U U' : Finset (Finset (Fin (m + 2))), IsCladogram univ U → IsCladogram univ U' →
      Exch U U' → G U = G U' := by
    intro U U' hU hU' hE
    have hE' : IsExchange (⟨U, hU⟩ : Cladogram (m + 2)) ⟨U', hU'⟩ := hE
    have hp : 0 < rotation (m + 2) ⟨U, hU⟩ ⟨U', hU'⟩ := by
      rw [rotation_of_exchange hE']
      exact rate_pos (Nat.le_add_left 2 m)
    have h3 := eq_of_fixed (isWalk_rotation (Nat.le_add_left 2 m)) hf hp
    exact (hG ⟨U, hU⟩).trans (h3.trans (hG ⟨U', hU'⟩).symm)
  rw [← hG T, ← hG T']
  exact eq_of_exchange_invariant (m + 1) univ (card_univ.trans (Fintype.card_fin _)) G key
    T.1 T'.1 T.2 T'.2

theorem sum_cladogram (g : Finset (Finset (Fin n)) → ℝ) :
    ∑ T : Cladogram n, g T.1 = ∑ T ∈ clads univ, g T :=
  (sum_subtype (clads univ) (fun _ => mem_clads) g).symm

theorem sum_rotation_mul (T : Cladogram n) (g : Finset (Finset (Fin n)) → ℝ) (hg : g T.1 = 0) :
    ∑ T', rotation n T T' * g T'.1 = rate n * ∑ T' ∈ exchanges univ T.1, g T' := by
  obtain ⟨H, hH⟩ : ∃ H : Finset (Finset (Fin n)) → ℝ,
      ∀ U, H U = if U ∈ exchanges univ T.1 then rate n * g U else 0 := ⟨_, fun _ => rfl⟩
  have h1 : ∀ T' : Cladogram n, rotation n T T' * g T'.1 = H T'.1 := by
    intro T'
    rw [hH]
    by_cases h : T'.1 ∈ exchanges univ T.1
    · have h' : IsExchange T T' := (mem_exchanges.1 h).2
      rw [if_pos h, rotation_of_exchange h']
    · rw [if_neg h]
      by_cases e : T' = T
      · rw [e, hg, mul_zero]
      · have h' : ¬IsExchange T T' := fun h' => h (mem_exchanges.2 ⟨T'.2, h'⟩)
        rw [rotation_of_not (Ne.symm e) h', zero_mul]
  have h2 : ∑ T' ∈ exchanges univ T.1, H T' = ∑ T' ∈ clads univ, H T' :=
    sum_subset (fun T' h => mem_clads.2 (mem_exchanges.1 h).1) fun T' _ h =>
      (hH T').trans (if_neg h)
  rw [sum_congr rfl fun T' _ => h1 T', sum_cladogram H, ← h2, mul_sum]
  exact sum_congr rfl fun T' h => (hH T').trans (if_pos h)

theorem energy_rotation (F : Finset (Finset (Fin n)) → ℝ) :
    energy (rotation n) (fun T => F T.1) =
      rate n * (∑ T ∈ clads univ, ∑ T' ∈ exchanges univ T, (F T - F T') ^ 2) / 2 := by
  have h : ∑ T : Cladogram n, ∑ T', rotation n T T' * (F T.1 - F T'.1) ^ 2 =
      rate n * ∑ T ∈ clads univ, ∑ T' ∈ exchanges univ T, (F T - F T') ^ 2 := by
    rw [mul_sum, ← sum_cladogram fun T => rate n * ∑ T' ∈ exchanges univ T, (F T - F T') ^ 2]
    exact sum_congr rfl fun T _ => sum_rotation_mul T (fun U => (F T.1 - F U) ^ 2) (by simp)
  rw [energy, h]

end Walk

section Bound

/-- The mean minimizes the sum of the squared distances. -/
theorem sum_sq_sub_le {ι : Type*} (s : Finset ι) (u : ι → ℝ) (p c : ℝ)
    (h : ∑ i ∈ s, (u i - p) = 0) : ∑ i ∈ s, (u i - p) ^ 2 ≤ ∑ i ∈ s, (u i - c) ^ 2 := by
  have e : ∑ i ∈ s, (u i - c) ^ 2 = ∑ i ∈ s, (u i - p) ^ 2 + 2 * (p - c) * ∑ i ∈ s, (u i - p) +
      ∑ _i ∈ s, (p - c) ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h2 : 0 ≤ ∑ _i ∈ s, (p - c) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [e, h]
  linarith

theorem harm_nonneg (m : ℕ) : 0 ≤ harm m := by
  rw [harm]
  exact sum_nonneg fun i _ => by positivity

theorem rate_le {m : ℕ} (hm : 1 ≤ m) : rate (m + 2) ≤ 1 / (m : ℝ) / 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have e : ((m + 2 : ℕ) : ℝ) - 1 = (m : ℝ) + 1 := by
    push_cast
    ring
  have hi : 1 / (m : ℝ) * m = 1 := one_div_mul_cancel hm0.ne'
  have h1 : 1 / (m : ℝ) / 2 * (8 * ((m : ℝ) + 1)) = 4 * (1 / (m : ℝ) * m) + 4 * (1 / (m : ℝ)) := by
    ring
  have h2 : 0 < 1 / (m : ℝ) := by positivity
  rw [rate, e, div_le_iff₀ (by positivity), h1, hi]
  linarith

/-- The variational bound for `len x`, written with plane trees. -/
theorem rotation_gap_mul_le {m : ℕ} (hm : 1 ≤ m) :
    (1 - secondEigenvalue (rotation (m + 2))) *
      ∑ h ∈ range (m + 1 + 1), ∑ t ∈ trees (m + 1),
        (path rt t h - treeMean (path rt) (m + 1) h) ^ 2 ≤
      4 ^ (m + 1) * harm m * (1 / (m : ℝ)) / 2 := by
  have h2m : 2 ≤ m + 2 := Nat.le_add_left 2 m
  have hcard : (univ : Finset (Fin (m + 2))).card = m + 1 + 1 :=
    card_univ.trans (Fintype.card_fin _)
  have hx : (0 : Fin (m + 2)) ∈ (univ : Finset (Fin (m + 2))) := mem_univ 0
  have hg : 0 ≤ 1 - secondEigenvalue (rotation (m + 2)) :=
    (sub_pos.2 (secondEigenvalue_lt_one (isWalk_rotation h2m) rotation_connected)).le
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = 1 - secondEigenvalue (rotation (m + 2)) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((m + 1).factorial : ℝ) / 2 ^ (m + 1) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = ∑ h ∈ range (m + 1 + 1), ∑ t ∈ trees (m + 1),
      (path rt t h - treeMean (path rt) (m + 1) h) ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    have hf : (0 : ℝ) < ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 1)
    rw [hK]
    exact div_pos hf (by positivity)
  -- the mean
  obtain ⟨c, hc⟩ : ∃ c : ℝ,
      ∑ T ∈ clads (univ : Finset (Fin (m + 2))), (len (0 : Fin (m + 2)) T - c) = 0 := by
    have hpos : (0 : ℝ) < ((clads (univ : Finset (Fin (m + 2)))).card : ℝ) := by
      exact_mod_cast card_pos.2 (clads_nonempty ⟨0, hx⟩)
    refine ⟨(∑ T ∈ clads (univ : Finset (Fin (m + 2))), len (0 : Fin (m + 2)) T) /
      ((clads (univ : Finset (Fin (m + 2)))).card : ℝ), ?_⟩
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_div_same_eq _ hpos.ne', sub_self]
  -- the variance from below
  have hvar : K * V ≤
      ∑ T ∈ clads (univ : Finset (Fin (m + 2))), (len (0 : Fin (m + 2)) T - c) ^ 2 := by
    have h1 : ∑ T ∈ clads (univ : Finset (Fin (m + 2))), (len (0 : Fin (m + 2)) T - c) ^ 2 =
        ((m + 1).factorial : ℝ) / 2 ^ (m + 1) *
          ∑ t ∈ trees (m + 1), ∑ h ∈ range (m + 1 + 1), (path rt t h - c) ^ 2 :=
      sum_len (m + 1) univ 0 (fun y => (y - c) ^ 2) hx hcard
    have h2 : ∑ t ∈ trees (m + 1), ∑ h ∈ range (m + 1 + 1), (path rt t h - c) ^ 2 =
        ∑ h ∈ range (m + 1 + 1), ∑ t ∈ trees (m + 1), (path rt t h - c) ^ 2 := sum_comm
    rw [h1, ← hK, h2, hV]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun h _ =>
      sum_sq_sub_le (trees (m + 1)) (fun t => path rt t h) _ c
        (sum_sub_treeMean (path rt) (m + 1) h)) hK0.le
  -- the energy from above
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ∑ T ∈ clads (univ : Finset (Fin (m + 2))),
      ∑ T' ∈ exchanges univ T, (len (0 : Fin (m + 2)) T - len 0 T') ^ 2 := ⟨_, rfl⟩
  have hen : g * ∑ T ∈ clads (univ : Finset (Fin (m + 2))), (len (0 : Fin (m + 2)) T - c) ^ 2 ≤
      rate (m + 2) * E / 2 := by
    rw [hE, hgdef, ← energy_rotation (len (0 : Fin (m + 2))),
      ← sum_cladogram fun T => (len (0 : Fin (m + 2)) T - c) ^ 2]
    exact gap_mul_variance_le (isWalk_rotation h2m) rotation_connected
      (fun T => len (0 : Fin (m + 2)) T.1) c
      ((sum_cladogram fun T => len (0 : Fin (m + 2)) T - c).trans hc)
  have hE1 : E ≤ 2 * (K * (4 ^ (m + 1) * harm m)) := by
    have h1 := sum_exchange_le (univ : Finset (Fin (m + 2))) 0
    have h2 : ∑ T ∈ clads (univ : Finset (Fin (m + 2))), ∑ D ∈ side 0 T, cuts D T =
        ((m + 1).factorial : ℝ) / 2 ^ (m + 1) *
          ∑ t ∈ trees (m + 1), ∑ h ∈ range (m + 1 + 1), path (fun s => 2 * join rt s) t h :=
      sum_side cuts (fun s => 2 * join rt s) cuts_low sum_cuts (m + 1) univ 0 hx hcard
    have h3 : ∑ t ∈ trees (m + 1), ∑ h ∈ range (m + 1 + 1), path (fun s => 2 * join rt s) t h ≤
        4 ^ (m + 1) * harm m := by
      rw [sum_path]
      refine le_trans (le_of_eq ?_) (sum_join_rt_le m)
      simp only [inside_rt, zero_add]
    rw [h2, ← hK, ← hE] at h1
    have h4 := mul_le_mul_of_nonneg_left h3 hK0.le
    linarith
  have hQ : 0 ≤ K * (4 ^ (m + 1) * harm m) :=
    mul_nonneg hK0.le (mul_nonneg (by positivity) (harm_nonneg m))
  rw [← hgdef] at hg
  rw [← hgdef, ← hV]
  refine le_of_mul_le_mul_left ?_ hK0
  calc K * (g * V) = g * (K * V) := by ring
    _ ≤ g * ∑ T ∈ clads (univ : Finset (Fin (m + 2))), (len (0 : Fin (m + 2)) T - c) ^ 2 :=
        mul_le_mul_of_nonneg_left hvar hg
    _ ≤ rate (m + 2) * E / 2 := hen
    _ ≤ K * (4 ^ (m + 1) * harm m) * rate (m + 2) := by
        have h5 := mul_le_mul_of_nonneg_left hE1 (rate_pos h2m).le
        linarith
    _ ≤ K * (4 ^ (m + 1) * harm m) * (1 / (m : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (rate_le hm) hQ
    _ = K * (4 ^ (m + 1) * harm m * (1 / (m : ℝ)) / 2) := by ring

end Bound

/-- **The relaxation time of the branch-rotation chain on cladograms is at least of order
`n ^ (3/2) * log n`.** -/
theorem rotationSlowerThanThreeHalves : RotationSlowerThanThreeHalves := by
  refine ⟨1 / 200000, by norm_num, ?_⟩
  filter_upwards [tendsto_log_nat.eventually_ge_atTop 320, eventually_ge_atTop 3] with n hn h3
  obtain ⟨m, hm, rfl⟩ : ∃ m, 1 ≤ m ∧ n = m + 2 := ⟨n - 2, by omega, by omega⟩
  have hcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by norm_num
  rw [hcast] at hn ⊢
  have h1 := log_le_harm m
  have h6 : 0 < 1 - secondEigenvalue (rotation (m + 2)) :=
    sub_pos.2 (secondEigenvalue_lt_one (isWalk_rotation (Nat.le_add_left 2 m)) rotation_connected)
  have h5 := bound_of_variance h6.le hm (hn.trans h1) (rotation_gap_mul_le hm)
  have h7 : ((m : ℝ) + 2) ^ (3 / 2 : ℝ) ≤ ((m : ℝ) + 3) * √((m : ℝ) + 3) := by
    have e : ((m : ℝ) + 3) ^ (3 / 2 : ℝ) = ((m : ℝ) + 3) * √((m : ℝ) + 3) := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by positivity), Real.rpow_one]
    rw [← e]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have h8 := mul_le_mul_of_nonneg_left
    (mul_le_mul h7 h1 (by linarith) (by positivity)) h6.le
  rw [relaxationTime, le_div_iff₀ h6]
  linarith

/-- **The upper bound of order `n ^ (3/2)` does not hold for the chain on cladograms.** -/
theorem not_rotationAtMostThreeHalves : ¬RotationAtMostThreeHalves :=
  not_atMost_of_slower (τ := fun n => relaxationTime (rotation n)) rotationSlowerThanThreeHalves

end SlowWalksOnTriangulations
