/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Sum
public import ColdIsingBox.Ising.Flat.Reduction

/-!
# The variance given the special group

For the true law `μ` of the stepped interfaces and each class (base and special group, near the
level), the standard groups relax (`stepGroups_relax`, for `stepWeight`), and the two laws are
comparable.  Outside the typical interfaces the function is replaced by a constant.  Summed over the
classes, the conditional variance is at most the sum over the typical interfaces and their standard
groups of the squared change when the group is removed, plus a small error.  The changes are
bounded by the flip energy along the paths of `Stepped/StepPaths.lean`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas
open Contours (Site spins)
open ColdIsing.Columns (ground)
open ColdIsing.Frame (cylinder Sizes groupsOf groupExcess chance avg vari)
open ColdIsing.TypicalInterfaces (IsTypical)

variable {k : ℕ}

/-- **One class.**  `F` is a class, `T` its typical part, `rm U G` the removal of the group `G`, and
`μ` is comparable with the weight `W`, for which the groups relax. -/
theorem class_vari_le {Ω ι : Type*} {F T : Finset Ω} {μ W f : Ω → ℝ} {s ε a b : ℝ} {N : ℕ}
    {gr : Ω → Finset ι} {rm : Ω → ι → Ω} (hs : 0 ≤ s) (hε : 0 ≤ ε) (hTF : T ⊆ F)
    (hμ : ∀ x, 0 ≤ μ x) (hW : ∀ x, 0 < W x)
    (hhi : ∀ x ∈ F, μ x ≤ s * Real.exp 1 * W x) (hlo : ∀ x ∈ F, s * Real.exp (-1) * W x ≤ μ x)
    (hf : ∀ x, a ≤ f x ∧ f x ≤ b)
    (hrelax : ∀ q : Ω → ℝ, vari F W q ≤ 2 * avg F W fun x ↦ ∑ G ∈ gr x, (q x - q (rm x G)) ^ 2)
    (hcl : ∀ x ∈ T, ∀ G ∈ gr x, rm x G ∈ T) (hN : ∀ x ∈ F, (gr x).card ≤ N)
    (hT : chance F W (fun x ↦ x ∉ T) ≤ ε) :
    (∑ x ∈ F, μ x) * vari F μ f ≤
      2 * Real.exp 2 * ∑ x ∈ T, ∑ G ∈ gr x, μ x * (f x - f (rm x G)) ^ 2 +
        (2 * Real.exp 2 * N + 1) * Real.exp 2 * ε * (∑ x ∈ F, μ x) * (b - a) ^ 2 := by
  have ho : 0 ≤ (b - a) ^ 2 := sq_nonneg _
  have he : (0 : ℝ) < Real.exp 2 := Real.exp_pos _
  have hsumμ : 0 ≤ ∑ x ∈ F, μ x := Finset.sum_nonneg fun x _ ↦ hμ x
  have hsumT : 0 ≤ ∑ x ∈ T, ∑ G ∈ gr x, μ x * (f x - f (rm x G)) ^ 2 :=
    Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hμ x) (sq_nonneg _)
  have hN₀ : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hrhs : 0 ≤ 2 * Real.exp 2 * ∑ x ∈ T, ∑ G ∈ gr x, μ x * (f x - f (rm x G)) ^ 2 +
      (2 * Real.exp 2 * N + 1) * Real.exp 2 * ε * (∑ x ∈ F, μ x) * (b - a) ^ 2 := by
    refine add_nonneg (mul_nonneg (by positivity) hsumT) ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) he.le) hε) hsumμ) ho
  rcases hsumμ.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    rwa [← h0] at hrhs
  have hne : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hpos
    exact lt_irrefl 0 hpos
  have hWpos : 0 < ∑ x ∈ F, W x := Finset.sum_pos (fun x _ ↦ hW x) hne
  obtain ⟨q, hq⟩ : ∃ q : Ω → ℝ, ∀ x, q x = if x ∈ T then f x else a := ⟨_, fun _ ↦ rfl⟩
  have hqT : ∀ x ∈ T, q x = f x := fun x hx ↦ (hq x).trans (ite_eq_left hx)
  have hqab : ∀ x, a ≤ q x ∧ q x ≤ b := by
    intro x
    by_cases hx : x ∈ T
    · rw [hqT x hx]
      exact hf x
    · rw [hq x, ite_eq_right hx]
      exact ⟨le_rfl, (hf x).1.trans (hf x).2⟩
  obtain ⟨m, hm⟩ : ∃ m, m = avg F W q := ⟨_, rfl⟩
  have hmab : a ≤ m ∧ m ≤ b := by
    rw [hm]
    exact ColdIsing.Flat.avg_mem (fun x _ ↦ (hW x).le) hWpos fun x _ ↦ hqab x
  have sq_le : ∀ u v : ℝ, a ≤ u → u ≤ b → a ≤ v → v ≤ b → (u - v) ^ 2 ≤ (b - a) ^ 2 :=
    fun u v h₁ h₂ h₃ h₄ ↦ sq_le_sq' (by linarith) (by linarith)
  -- the variance is at most the mean square distance from `m`
  have h₁ : (∑ x ∈ F, μ x) * vari F μ f ≤ ∑ x ∈ F, μ x * (f x - m) ^ 2 := by
    have h := ColdIsing.Flat.vari_le hpos f m
    rw [le_div_iff₀ hpos] at h
    rwa [mul_comm]
  have h₂ : ∑ x ∈ F, μ x * (f x - m) ^ 2 ≤
      ∑ x ∈ F, μ x * (q x - m) ^ 2 + (∑ x ∈ F, (if x ∉ T then μ x else 0)) * (b - a) ^ 2 := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hx : x ∈ T
    · rw [hqT x hx, ite_eq_right (not_not_intro hx), zero_mul, add_zero]
    · rw [ite_eq_left hx]
      have h₃ := mul_le_mul_of_nonneg_left
        (sq_le (f x) m (hf x).1 (hf x).2 hmab.1 hmab.2) (hμ x)
      have h₄ : 0 ≤ μ x * (q x - m) ^ 2 := mul_nonneg (hμ x) (sq_nonneg _)
      linarith
  have hbad := sum_bad_le (s := s) (e := 1) hs hε (fun x ↦ x ∉ T) (fun x _ ↦ (hW x).le) hhi hlo hT
  rw [show (2 : ℝ) * 1 = 2 by norm_num] at hbad
  -- the groups relax
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Ω → ℝ, ∀ x, Φ x = ∑ G ∈ gr x, (q x - q (rm x G)) ^ 2 :=
    ⟨_, fun _ ↦ rfl⟩
  have hΦ₀ : ∀ x, 0 ≤ Φ x := fun x ↦ by
    rw [hΦ x]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h₃ : ∑ x ∈ F, W x * (q x - m) ^ 2 ≤ 2 * ∑ x ∈ F, W x * Φ x := by
    have h := hrelax q
    have e : (fun x ↦ ∑ G ∈ gr x, (q x - q (rm x G)) ^ 2) = Φ := funext fun x ↦ (hΦ x).symm
    rw [e] at h
    have e₁ := ColdIsing.Flat.sum_sq_avg hWpos q
    rw [← hm] at e₁
    rw [e₁]
    refine (mul_le_mul_of_nonneg_left h hWpos.le).trans (le_of_eq ?_)
    unfold avg
    field_simp
  have h₄ : ∑ x ∈ F, μ x * (q x - m) ^ 2 ≤ 2 * Real.exp 2 * ∑ x ∈ F, μ x * Φ x := by
    have e₂ : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have e₃ : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h₅ : ∑ x ∈ F, μ x * (q x - m) ^ 2 ≤
        s * Real.exp 1 * ∑ x ∈ F, W x * (q x - m) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hhi x hx) (sq_nonneg _)
    have h₆ : s * ∑ x ∈ F, W x * Φ x ≤ Real.exp 1 * ∑ x ∈ F, μ x * Φ x := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have h := mul_le_mul_of_nonneg_left (hlo x hx) (Real.exp_pos 1).le
      have e₄ : Real.exp 1 * (s * Real.exp (-1) * W x) = s * W x := by
        calc Real.exp 1 * (s * Real.exp (-1) * W x)
            = (Real.exp 1 * Real.exp (-1)) * (s * W x) := by ring
          _ = s * W x := by rw [e₃, one_mul]
      rw [e₄] at h
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h (hΦ₀ x)
    refine h₅.trans ((mul_le_mul_of_nonneg_left h₃ (mul_nonneg hs (Real.exp_pos 1).le)).trans ?_)
    have h₇ := mul_le_mul_of_nonneg_left h₆ (mul_nonneg zero_le_two (Real.exp_pos 1).le)
    rw [e₂]
    calc s * Real.exp 1 * (2 * ∑ x ∈ F, W x * Φ x)
        = 2 * Real.exp 1 * (s * ∑ x ∈ F, W x * Φ x) := by ring
      _ ≤ 2 * Real.exp 1 * (Real.exp 1 * ∑ x ∈ F, μ x * Φ x) := h₇
      _ = 2 * (Real.exp 1 * Real.exp 1) * ∑ x ∈ F, μ x * Φ x := by ring
  have h₅ : ∑ x ∈ F, μ x * Φ x ≤
      ∑ x ∈ T, ∑ G ∈ gr x, μ x * (f x - f (rm x G)) ^ 2 +
        (∑ x ∈ F, (if x ∉ T then μ x else 0)) * (N * (b - a) ^ 2) := by
    rw [← Finset.sum_sdiff (f := fun x ↦ μ x * Φ x) hTF, add_comm]
    refine add_le_add (le_of_eq (Finset.sum_congr rfl fun x hx ↦ ?_)) ?_
    · rw [hΦ x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun G hG ↦ by rw [hqT x hx, hqT _ (hcl x hx G hG)]
    · have h₆ : ∀ x ∈ F \ T, μ x * Φ x ≤ (if x ∉ T then μ x else 0) * (N * (b - a) ^ 2) := by
        intro x hx
        obtain ⟨hxF, hxT⟩ := Finset.mem_sdiff.1 hx
        rw [ite_eq_left hxT]
        refine mul_le_mul_of_nonneg_left ?_ (hμ x)
        rw [hΦ x]
        calc ∑ G ∈ gr x, (q x - q (rm x G)) ^ 2 ≤ ∑ _G ∈ gr x, (b - a) ^ 2 :=
              Finset.sum_le_sum fun G _ ↦
                sq_le _ _ (hqab _).1 (hqab _).2 (hqab _).1 (hqab _).2
          _ = (gr x).card * (b - a) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ N * (b - a) ^ 2 := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hN x hxF)) ho
      refine (Finset.sum_le_sum h₆).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x _ _ ↦ ?_
      refine mul_nonneg ?_ (mul_nonneg hN₀ ho)
      split_ifs
      · exact le_rfl
      · exact hμ x
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ x ∈ F, (if x ∉ T then μ x else 0) := ⟨_, rfl⟩
  rw [← hB] at h₂ h₅ hbad
  have h₆ := mul_le_mul_of_nonneg_left h₅ (show (0 : ℝ) ≤ 2 * Real.exp 2 by positivity)
  have h₇ := mul_le_mul_of_nonneg_right hbad
    (show 0 ≤ (2 * Real.exp 2 * N + 1) * (b - a) ^ 2 from
      mul_nonneg (add_nonneg (mul_nonneg (by positivity) hN₀) zero_le_one) ho)
  have e₅ : 2 * Real.exp 2 * (∑ x ∈ T, ∑ G ∈ gr x, μ x * (f x - f (rm x G)) ^ 2 +
        B * (N * (b - a) ^ 2)) + B * (b - a) ^ 2 =
      2 * Real.exp 2 * (∑ x ∈ T, ∑ G ∈ gr x, μ x * (f x - f (rm x G)) ^ 2) +
        B * ((2 * Real.exp 2 * N + 1) * (b - a) ^ 2) := by ring
  have e₆ : Real.exp 2 * ε * (∑ x ∈ F, μ x) * ((2 * Real.exp 2 * N + 1) * (b - a) ^ 2) =
      (2 * Real.exp 2 * N + 1) * Real.exp 2 * ε * (∑ x ∈ F, μ x) * (b - a) ^ 2 := by ring
  linarith

/-- The interfaces of a class whose flat part is typical. -/
noncomputable def typClass (g : Cell k → ℤ) (Q : Finset (Site k)) (H L : ℕ) (C : ℝ)
    (𝒥 : Finset (Finset (Cell k))) (κ : (Cell k → Col) × Finset (Cell k → Col)) :
    Finset (Finset (Site (k + 1))) :=
  (stepClass g Q H L κ.1 κ.2).filter fun U ↦
    IsTypical (Real.log L) (C * Real.log L / 8 - 1) (Real.log L) 𝒥 (flatOf g U)

/-- **The variance given the special group** (the first part of the estimate for a boundary
condition with a step): summed over the classes near the level. -/
theorem exists_cond_vari_le {m : ℕ} (hk : 2 ≤ m + 1) : ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ → ℝ,
    ColdIsing.Frame.AtScales fun C β L ↦ ∀ (g : Cell (m + 1) → ℤ) (Q : Finset (Site (m + 1)))
      (H : ℕ) (𝒥 : Finset (Finset (Cell (m + 1)))),
      StepData g Q H → Sizes (m + 1) L H L Q → 4096 * (m + 2) * L * (Q.card + 1) ≤ H →
      (𝒥.card : ℝ) ≤ (L : ℝ) ^ a C →
      ∀ keys : Finset ((Cell (m + 1) → Col) × Finset (Cell (m + 1) → Col)),
        (∀ κ ∈ keys, Low g (H / 4) (compose κ.1 κ.2)) →
        ∀ (f : Finset (Site (m + 1 + 1)) → ℝ) (lo hi : ℝ), (∀ U, lo ≤ f U ∧ f U ≤ hi) →
          ∑ κ ∈ keys, (∑ U ∈ stepClass g Q H L κ.1 κ.2,
                Bubbles.massOf β (ground g) (cylinder Q H H) U) *
              vari (stepClass g Q H L κ.1 κ.2)
                (Bubbles.massOf β (ground g) (cylinder Q H H)) f ≤
            2 * Real.exp 2 * ∑ κ ∈ keys, ∑ U ∈ typClass g Q H L C 𝒥 κ, ∑ G ∈ stdGroups g U,
                Bubbles.massOf β (ground g) (cylinder Q H H) U * (f U - f (removeW g U G)) ^ 2 +
              (L : ℝ) ^ (c - β / c) * (hi - lo) ^ 2 := by
  obtain ⟨β₀, hβ₀⟩ := exists_chance_not_typical (k := m + 1) hk
  obtain ⟨β₁, hrelax⟩ := stepGroups_relax (k := m + 1) hk
  obtain ⟨β₂, hremove⟩ := stepRemove (k := m + 1) hk
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 2 * ((m + 1 : ℕ) : ℝ) + 4 := ⟨_, rfl⟩
  have hm₀ : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hc₀4 : 4 ≤ c₀ := by
    rw [hc₀]
    linarith
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = 2 * (m + 1) + 7 := ⟨_, rfl⟩
  have hd₀ : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine ⟨c₀ + d, by linarith, fun a ↦ ?_⟩
  unfold ColdIsing.Frame.AtScales
  refine (Filter.eventually_ge_atTop (16 : ℝ)).mono fun C hC ↦ ?_
  refine ((Filter.eventually_ge_atTop (max β₀ (max β₁ β₂))).and
    ((Filter.eventually_ge_atTop (64 * ((m + 2 : ℕ) : ℝ))).and
      (Filter.eventually_ge_atTop (max 1 (4 * a C + 1))))).mono fun β hβ ↦ ?_
  refine (Filter.eventually_ge_atTop (3 : ℕ)).mono fun L hL ↦ ?_
  intro g Q H 𝒥 hD hS hroom h𝒥 keys hkeys f lo hi hf
  obtain ⟨hβm, hβ₂', hβ₃'⟩ := hβ
  have hβa : β₀ ≤ β := (le_max_left _ _).trans hβm
  have hβb : β₁ ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβm
  have hβc : β₂ ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβm
  have hβ₃ : 1 ≤ β := (le_max_left _ _).trans hβ₃'
  have hβ₄ : 4 * a C + 1 ≤ β := (le_max_right _ _).trans hβ₃'
  have hL₃ : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hL₀ : (0 : ℝ) < L := by linarith
  have hL₁ : (1 : ℝ) ≤ L := by linarith
  have hl : 1 ≤ Real.log L := TypicalInterfaces.one_le_log hL₃
  have hCl : 16 * Real.log L ≤ C * Real.log L :=
    mul_le_mul_of_nonneg_right hC (zero_le_one.trans hl)
  have h4096 : 4096 * (m + 2) * (Q.card + 1) ≤ H := by
    refine le_trans (Nat.mul_le_mul_right _ ?_) hroom
    exact Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by norm_num) hL)
  have h1 : 8192 ≤ 4096 * (m + 2) * (Q.card + 1) := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left 4096 (Nat.le_add_left 2 m))
      (Nat.le_add_left 1 Q.card)
    exact le_trans (by norm_num) h
  have hH : 384 ≤ H := le_trans (by norm_num) (h1.trans h4096)
  have h8Q : 8 * (m + 1 + 1) * Q.card ≤ H :=
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (Nat.le_succ _)) h4096
  have hroomR : Room H (H / 4) :=
    ⟨(Nat.le_div_iff_mul_le (by norm_num)).2 (le_trans (by norm_num) hH), Nat.mul_div_le _ _⟩
  have hk2 : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := rfl
  have h3 : (3 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ m + 2 by omega)
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = Bubbles.massOf β (ground g) (cylinder Q H H) := ⟨_, rfl⟩
  rw [← hμ]
  have hμ₀ : ∀ U, 0 ≤ μ U := fun U ↦ by
    rw [hμ]
    exact (Bubbles.massOf_pos U).le
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (L : ℝ) ^ (c₀ - β / c₀) := ⟨_, rfl⟩
  have hε₀ : 0 ≤ ε := by
    rw [hε]
    exact Real.rpow_nonneg hL₀.le _
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (L + 2) ^ (m + 1) := ⟨_, rfl⟩
  have hclass : ∀ κ ∈ keys,
      (∑ U ∈ stepClass g Q H L κ.1 κ.2, μ U) * vari (stepClass g Q H L κ.1 κ.2) μ f ≤
        2 * Real.exp 2 * ∑ U ∈ typClass g Q H L C 𝒥 κ, ∑ G ∈ stdGroups g U,
            μ U * (f U - f (removeW g U G)) ^ 2 +
          (2 * Real.exp 2 * N + 1) * Real.exp 2 * ε * (∑ U ∈ stepClass g Q H L κ.1 κ.2, μ U) *
            (hi - lo) ^ 2 := by
    intro κ hκ
    have hlow := hkeys κ hκ
    have hnear := fun U ↦ true_mass_near (β := β) hk hD (by rw [hk2]; linarith) hH h8Q U
    have hsub : typClass g Q H L C 𝒥 κ ⊆ stepClass g Q H L κ.1 κ.2 := Finset.filter_subset _ _
    refine class_vari_le (W := stepWeight g β Q H)
      (s := InterfaceWeight.scale β (ground g) (cylinder Q H H)) ?_ hε₀ hsub hμ₀
      (fun U ↦ by unfold stepWeight; exact Real.exp_pos _)
      (fun U _ ↦ by rw [hμ]; exact (hnear U).1) (fun U _ ↦ by rw [hμ]; exact (hnear U).2) hf
      (fun q ↦ hrelax β hβb g Q L H L (H / 4) κ.1 κ.2 hD hS hroomR hlow q)
      (fun U hU G hG ↦ ?_) (fun U hU ↦ ?_) ?_
    · unfold InterfaceWeight.scale
      exact div_nonneg (mul_nonneg (Real.exp_pos _).le (InterfaceWeight.Z_pos _).le)
        (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    · obtain ⟨hUc, hty⟩ := Finset.mem_filter.1 hU
      obtain ⟨hV, herase, -, -⟩ :=
        hremove β hβc g Q L H L (H / 4) κ.1 κ.2 hD hS hroomR hlow U hUc G hG
      refine Finset.mem_filter.2 ⟨hV, ?_⟩
      have e₁ := (flatOf_mem_capped hk hD hS hUc).2
      have e₂ := (flatOf_mem_capped hk hD hS hV).2
      refine TypicalInterfaces.IsTypical.mono hty ?_ fun G' hG' ↦ ?_
      · rw [e₁, e₂, herase]
        exact Finset.erase_subset _ _
      · rw [e₁] at hG'
        exact TypicalInterfaces.excess_nonneg
          ((admissible_of_mem hk hD hUc).allowed G' hG')
    · obtain ⟨h₁, h₂⟩ := flatOf_mem_capped hk hD hS hU
      rw [← h₂, hN]
      exact ColdIsing.Flat.card_groupsOf_le hk hS h₁
    · have h₁ := hβ₀ β hβa g Q L L H H (H / 4) κ.1 κ.2 hD hS hS hroomR hlow (Real.log L)
        (C * Real.log L / 8 - 1) (Real.log L) (by linarith) (by linarith) 𝒥
      have h₂ : chance (stepClass g Q H L κ.1 κ.2) (stepWeight g β Q H)
          (fun U ↦ ¬ IsTypical (Real.log L) (C * Real.log L / 8 - 1) (Real.log L) 𝒥
            (flatOf g U)) ≤ ε := by
        refine h₁.trans ?_
        rw [hε, hc₀]
        rw [Real.rpow_def_of_pos hL₀] at h𝒥 ⊢
        exact TypicalInterfaces.four_terms_le hl hβ₃ hβ₄ (by linarith)
          (TypicalInterfaces.cells_le_exp (m + 1) hL₃) h𝒥
      refine le_trans (TypicalInterfaces.chance_mono (fun U _ ↦ ?_) fun U hU h ↦ ?_) h₂
      · unfold stepWeight
        exact (Real.exp_pos _).le
      · exact fun h' ↦ h (Finset.mem_filter.2 ⟨hU, h'⟩)
  -- the classes are disjoint parts of the interfaces
  have htotal : ∑ κ ∈ keys, ∑ U ∈ stepClass g Q H L κ.1 κ.2, μ U ≤ 1 := by
    have hdis : Set.PairwiseDisjoint (↑keys)
        (fun κ : (Cell (m + 1) → Col) × Finset (Cell (m + 1) → Col) ↦
          stepClass g Q H L κ.1 κ.2) := by
      intro κ _ κ' _ hne
      refine Finset.disjoint_left.2 fun U hU hU' ↦ hne ?_
      obtain ⟨-, a₁, a₂, -⟩ := mem_stepClass.1 hU
      obtain ⟨-, b₁, b₂, -⟩ := mem_stepClass.1 hU'
      exact Prod.ext (a₁.symm.trans b₁) (a₂.symm.trans b₂)
    rw [← Finset.sum_biUnion hdis]
    have hesc := escapes_step hD
    have hint : stepInterfaces g (cylinder Q H H) =
        ColdIsing.TrueLaw.interfaces (ground g) (cylinder Q H H) := by
      refine Finset.ext fun V ↦ ?_
      unfold stepInterfaces ColdIsing.TrueLaw.interfaces
      rw [Finset.mem_filter]
    have e : ∑ V ∈ stepInterfaces g (cylinder Q H H), μ V = 1 := by
      rw [hint, hμ]
      refine (Finset.sum_congr rfl fun V hV ↦ ?_).trans
        (ColdIsing.TrueLaw.sum_law (by omega) hesc (cylinder Q H H) β)
      exact ColdIsing.TrueLaw.massOf_eq_law (Finset.Subset.refl _)
        (ColdIsing.TrueLaw.mem_interfaces.1 hV).1
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.biUnion_subset.2 fun κ _ U hU ↦ (mem_stepClass.1 hU).1) fun U _ _ ↦ hμ₀ U) e.le
  -- the error
  have herr : (2 * Real.exp 2 * N + 1) * Real.exp 2 * ε ≤ (L : ℝ) ^ (c₀ + d - β / (c₀ + d)) := by
    have he : Real.exp 2 ≤ 9 := by
      have e₂ : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      have h := Real.exp_one_lt_d9
      have := mul_le_mul (show Real.exp 1 ≤ 3 by linarith) (show Real.exp 1 ≤ 3 by linarith)
        (Real.exp_pos 1).le (by norm_num)
      linarith
    have hN₁ : (1 : ℝ) ≤ N := by
      have h : 1 ≤ N := by
        rw [hN]
        exact Nat.one_le_pow _ _ (by omega)
      exact_mod_cast h
    have hNle : (N : ℝ) ≤ (L : ℝ) ^ (2 * (m + 1)) := by
      have h : L + 2 ≤ L ^ 2 := by
        have h' := Nat.mul_le_mul_right L hL
        rw [sq]
        omega
      have h'' : N ≤ L ^ (2 * (m + 1)) := by
        rw [hN, pow_mul]
        exact Nat.pow_le_pow_left h _
      exact_mod_cast h''
    have h₁ : (2 * Real.exp 2 * N + 1) * Real.exp 2 ≤ (L : ℝ) ^ d := by
      have h₂ : 2 * Real.exp 2 * N ≤ 18 * N :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h₃ : (2 * Real.exp 2 * N + 1) * Real.exp 2 ≤ (19 * N) * 9 :=
        mul_le_mul (by linarith) he (Real.exp_pos 2).le (by linarith)
      have h₄ : (3 : ℝ) ^ 7 ≤ (L : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hL₃ 7
      have h₅ : (171 : ℝ) ≤ (L : ℝ) ^ 7 := le_trans (by norm_num) h₄
      have h₆ := mul_le_mul h₅ hNle (by linarith) (by positivity)
      rw [hd, pow_add, mul_comm ((L : ℝ) ^ (2 * (m + 1)))]
      linarith
    refine (mul_le_mul_of_nonneg_right h₁ hε₀).trans ?_
    rw [hε, ← Real.rpow_natCast, ← Real.rpow_add hL₀]
    refine Real.rpow_le_rpow_of_exponent_le hL₁ ?_
    have h : β / (c₀ + d) ≤ β / c₀ :=
      div_le_div_of_nonneg_left (zero_le_one.trans hβ₃) (by linarith) (by linarith)
    linarith
  refine (Finset.sum_le_sum hclass).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have h₀ : 0 ≤ (2 * Real.exp 2 * N + 1) * Real.exp 2 * ε := by positivity
  exact (mul_le_of_le_one_right h₀ htotal).trans herr

end ColdIsing.Stepped
