/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Rare
public import ColdIsingBox.Stepped.Law
public import ColdIsingBox.Stepped.Tall
public import ColdIsingBox.Ising.FlatInterface

/-!
# The flat part is typical under the true law

The probability of a stepped interface is a constant times its `stepWeight`, up to a factor at most
`e`.  Summing over the base and the special group, the estimate of `Stepped/Rare.lean`, which holds
given these, holds for the true law.  Interfaces with many additional plaquettes are rare and are
thrown away, so that the special group is near the level and no standard group is large.

* `true_chance_high`: many additional plaquettes are rare.
* `true_mass_near`: the probability of an interface against its `stepWeight`.
* `exists_true_typical`: **with probability nearly one the flat part of the interface is typical**,
  and the set of these interfaces satisfies `StepSet` in every class.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas
open Contours (Site bd spins cost)
open ColdIsing.Columns (ground)
open ColdIsing.Frame (cylinder InSlab Sizes groupsOf groupExcess chance avg)
open ColdIsing.TrueLaw (interfaces law lawOf rim)
open ColdIsing.TypicalInterfaces (IsTypical typicalInterfaces mem_typicalInterfaces)

variable {k H : ℕ} {g : Cell k → ℤ} {Q : Finset (Site k)} {β : ℝ}

/-- **Many additional plaquettes are rare** under the true law. -/
theorem true_chance_high (hk : 2 ≤ k) (hD : StepData g Q H) (hβ : 64 * ((k + 1 : ℕ) : ℝ) ≤ β)
    {n : ℕ} (hn : 128 * (k + 1) * (Q.card + 1) ≤ n) :
    chance (stepInterfaces g (cylinder Q H H))
        (Bubbles.massOf β (ground g) (cylinder Q H H))
        (fun U ↦ cost (ground g) (cylinder Q H H) ∅ + n ≤ cost (ground g) (cylinder Q H H) U) ≤
      Real.exp (-(β * n / 2)) := by
  have h01 := hD.zero_or_one
  have hesc := escapes_step hD
  obtain ⟨C, hC⟩ : ∃ C, C = cylinder Q H H := ⟨_, rfl⟩
  rw [← hC] at hesc ⊢
  have hint : stepInterfaces g C = interfaces (ground g) C := by
    refine Finset.ext fun V ↦ ?_
    unfold stepInterfaces ColdIsing.TrueLaw.interfaces
    rw [Finset.mem_filter]
  have havg : ∀ f : Finset (Site (k + 1)) → ℝ,
      avg (stepInterfaces g C) (Bubbles.massOf β (ground g) C) f =
        ∑ U ∈ interfaces (ground g) C, law (ground g) C C β U * f U := by
    intro f
    have e : ∀ V ∈ interfaces (ground g) C,
        Bubbles.massOf β (ground g) C V = law (ground g) C C β V :=
      fun V hV ↦ ColdIsing.TrueLaw.massOf_eq_law (Finset.Subset.refl C)
        (ColdIsing.TrueLaw.mem_interfaces.1 hV).1
    have e' : ∑ V ∈ interfaces (ground g) C, Bubbles.massOf β (ground g) C V = 1 :=
      (Finset.sum_congr rfl e).trans (ColdIsing.TrueLaw.sum_law (by omega) hesc C β)
    unfold avg
    rw [hint, e', div_one]
    exact Finset.sum_congr rfl fun V hV ↦ by rw [e V hV]
  have hchance : ∀ p : Finset (Site (k + 1)) → Prop,
      chance (stepInterfaces g C) (Bubbles.massOf β (ground g) C) p =
        lawOf (ground g) C C β p := by
    intro p
    unfold chance lawOf
    rw [havg, Finset.sum_filter]
    refine Finset.sum_congr rfl fun V _ ↦ ?_
    by_cases h : p V
    · rw [ite_eq_left h, ite_eq_left h, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  rw [hchance]
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ((k + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hd₃ : 3 ≤ d := by
    rw [hd]
    exact_mod_cast Nat.succ_le_succ hk
  rw [← hd] at hβ
  have h₁ := ColdIsing.TrueLaw.lawOf_high_le (β := β) (show 2 ≤ k + 1 by omega) hesc
    (noBubble_stairs hk h01) (by rw [← hd]; linarith) n
  refine h₁.trans (Real.exp_le_exp.2 ?_)
  rw [← hd]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = (rim (ground g) C).card := ⟨_, rfl⟩
  rw [← hr]
  have hr₁ : (r : ℝ) ≤ 12 * d * Q.card := by
    have h : r ≤ 12 * (k + 1) * Q.card := by
      rw [hr, hC]
      exact card_rim_stairs h01
    have h' : (r : ℝ) ≤ ((12 * (k + 1) * Q.card : ℕ) : ℝ) := Nat.cast_le.2 h
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← hd] at h'
    exact h'
  have hn' : 128 * d * (Q.card + 1) ≤ (n : ℝ) := by
    have h' : ((128 * (k + 1) * (Q.card + 1) : ℕ) : ℝ) ≤ n := Nat.cast_le.2 hn
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← hd, Nat.cast_add, Nat.cast_one] at h'
    exact h'
  have hq : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have a₁ : (8 * d + 2) * r ≤ (9 * d) * (12 * d * Q.card) :=
    mul_le_mul (by linarith) hr₁ (Nat.cast_nonneg _) (by linarith)
  have a₂ : (24 * d) * n ≤ (β / 2 - 8 * d) * n :=
    mul_le_mul_of_nonneg_right (by linarith) hn₀
  have a₃ : (24 * d) * (128 * d * (Q.card + 1)) ≤ (24 * d) * n :=
    mul_le_mul_of_nonneg_left hn' (by linarith)
  have a₄ : 0 ≤ d * d * Q.card := mul_nonneg (mul_self_nonneg d) hq
  have a₅ : 0 ≤ d * d := mul_self_nonneg d
  nlinarith

/-- **The probability of a stepped interface** is a constant times its `stepWeight`, up to a factor
`e`, in a long cylinder. -/
theorem true_mass_near (hk : 2 ≤ k) (hD : StepData g Q H) (hβ : 24 * ((k + 1 : ℕ) : ℝ) + 1 ≤ β)
    (hH : 384 ≤ H) (hQ : 8 * (k + 1) * Q.card ≤ H) (U : Finset (Site (k + 1))) :
    Bubbles.massOf β (ground g) (cylinder Q H H) U ≤
        InterfaceWeight.scale β (ground g) (cylinder Q H H) * Real.exp 1 *
          stepWeight g β Q H U ∧
      InterfaceWeight.scale β (ground g) (cylinder Q H H) * Real.exp (-1) * stepWeight g β Q H U ≤
        Bubbles.massOf β (ground g) (cylinder Q H H) U := by
  obtain ⟨t, ht, h⟩ := InterfaceWeight.massOf_near (d := k + 1) (β := β) (by omega)
    (by linarith) (escapes_step hD) U (H / 4)
  have hs : 0 ≤ InterfaceWeight.scale β (ground g) (cylinder Q H H) := by
    unfold InterfaceWeight.scale
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (InterfaceWeight.Z_pos _).le)
      (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have ht₁ : |t| ≤ 1 := by
    refine ht.trans ?_
    have hH' : (384 : ℝ) ≤ H := by exact_mod_cast hH
    have hc : 4 * ((k + 1 : ℕ) : ℝ) * (cylinder Q H H).card ≤ (H : ℝ) ^ 2 := by
      have h₁ : 4 * (k + 1) * (cylinder Q H H).card ≤ H ^ 2 := by
        have h₂ := Nat.mul_le_mul_left (4 * (k + 1)) (ColdIsing.Flat.card_cylinder_le Q H H)
        have e : 4 * (k + 1) * ((H + H) * Q.card) = (8 * (k + 1) * Q.card) * H := by ring
        rw [sq]
        exact (h₂.trans_eq e).trans (Nat.mul_le_mul_right _ hQ)
      have h₃ : ((4 * (k + 1) * (cylinder Q H H).card : ℕ) : ℝ) ≤ ((H ^ 2 : ℕ) : ℝ) :=
        Nat.cast_le.2 h₁
      rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at h₃
    have hfl : (H : ℝ) / 4 ≤ ((H / 4 : ℕ) : ℝ) + 1 := by
      have h₁ : H ≤ 4 * (H / 4 + 1) := by omega
      have h₂ : (H : ℝ) ≤ 4 * (((H / 4 : ℕ) : ℝ) + 1) := by exact_mod_cast h₁
      linarith
    have he : Real.exp (-(β - 24 * ((k + 1 : ℕ) : ℝ)) * (((H / 4 : ℕ) : ℝ) + 1)) ≤
        Real.exp (-((H : ℝ) / 4)) := by
      refine Real.exp_le_exp.2 ?_
      have h₁ : 1 * (((H / 4 : ℕ) : ℝ) + 1) ≤
          (β - 24 * ((k + 1 : ℕ) : ℝ)) * (((H / 4 : ℕ) : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      rw [neg_mul]
      linarith
    have hsq : (H : ℝ) ^ 2 ≤ Real.exp ((H : ℝ) / 4) := by
      have h₁ := Real.pow_div_factorial_le_exp (x := (H : ℝ) / 4) (by positivity) 3
      have e : ((H : ℝ) / 4) ^ 3 / (Nat.factorial 3 : ℕ) = (H : ℝ) ^ 2 * H / 384 := by
        rw [show Nat.factorial 3 = 6 by rfl]
        push_cast
        ring
      rw [e] at h₁
      have h₂ : (H : ℝ) ^ 2 * 384 ≤ (H : ℝ) ^ 2 * H :=
        mul_le_mul_of_nonneg_left hH' (sq_nonneg _)
      linarith
    refine (mul_le_mul hc he (Real.exp_pos _).le (sq_nonneg _)).trans ?_
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).2 hsq
  have e : Bubbles.massOf β (ground g) (cylinder Q H H) U =
      InterfaceWeight.scale β (ground g) (cylinder Q H H) * stepWeight g β Q H U * Real.exp t := by
    rw [h]
    rfl
  obtain ⟨h₁, h₂⟩ := abs_le.1 ht₁
  have hW : 0 ≤ stepWeight g β Q H U := by
    unfold stepWeight
    exact (Real.exp_pos _).le
  rw [e, mul_right_comm _ (Real.exp 1), mul_right_comm _ (Real.exp (-1))]
  have hsW := mul_nonneg hs hW
  have m₁ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h₂) hsW
  have m₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h₁) hsW
  constructor
  · exact m₁
  · exact m₂

/-- A conditional estimate for `W` gives one for a weight `μ` comparable with `W`. -/
theorem sum_bad_le {Ω : Type*} {F : Finset Ω} {μ W : Ω → ℝ} {s e ε : ℝ} (hs : 0 ≤ s)
    (hε : 0 ≤ ε) (p : Ω → Prop) [DecidablePred p] (hW : ∀ x ∈ F, 0 ≤ W x)
    (hhi : ∀ x ∈ F, μ x ≤ s * Real.exp e * W x) (hlo : ∀ x ∈ F, s * Real.exp (-e) * W x ≤ μ x)
    (h : chance F W p ≤ ε) :
    ∑ x ∈ F, (if p x then μ x else 0) ≤ Real.exp (2 * e) * ε * ∑ x ∈ F, μ x := by
  have h₁ := ColdIsing.TypicalInterfaces.mass_le_of_chance_le hW h
  have h₂ : ∑ x ∈ F, (if p x then μ x else 0) ≤ s * Real.exp e * Typical.mass F W p := by
    unfold Typical.mass
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    split_ifs
    · exact hhi x hx
    · rw [mul_zero]
  have h₃ : s * Real.exp (-e) * ∑ x ∈ F, W x ≤ ∑ x ∈ F, μ x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hlo
  have e₁ : s * Real.exp e * (ε * ∑ x ∈ F, W x) =
      Real.exp (2 * e) * ε * (s * Real.exp (-e) * ∑ x ∈ F, W x) := by
    have e₂ : Real.exp e = Real.exp (2 * e) * Real.exp (-e) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e₂]
    ring
  refine h₂.trans ((mul_le_mul_of_nonneg_left h₁ (mul_nonneg hs (Real.exp_pos _).le)).trans ?_)
  rw [e₁]
  exact mul_le_mul_of_nonneg_left h₃ (mul_nonneg (Real.exp_pos _).le hε)

theorem le_half_mul {L M : ℕ} (h₁ : L / 8 ≤ M) (h₂ : 1024 ≤ M) : L ≤ 32 * (M / 2) := by
  omega

/-- The base and the walls outside the standard groups. -/
noncomputable def stepKey (g : Cell k → ℤ) (U : Finset (Site (k + 1))) :
    (Cell k → Col) × Finset (Cell k → Col) :=
  (baseWall g U, walls g U \ (stdGroups g U).biUnion id)

/-- **With probability nearly one the flat part of the interface is typical** under the true law,
and in every class the set of these interfaces satisfies `StepSet`. -/
theorem exists_true_typical {m : ℕ} (hk : 2 ≤ m + 1) : ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ → ℝ,
    ColdIsing.Frame.AtScales fun C β L ↦ ∀ (g : Cell (m + 1) → ℤ) (Q : Finset (Site (m + 1)))
      (H : ℕ) (𝒥 : Finset (Finset (Cell (m + 1)))),
      StepData g Q H → Sizes (m + 1) L H L Q → 4096 * (m + 2) * L * (Q.card + 1) ≤ H →
      (𝒥.card : ℝ) ≤ (L : ℝ) ^ a C →
      ∃ Gd ⊆ stepInterfaces g (cylinder Q H H),
        (∀ (b₀ : Cell (m + 1) → Col) (S : Finset (Cell (m + 1) → Col)),
          StepSet g Q H (H / 4 + 1) (typicalInterfaces C L 𝒥 (cylinder Q H H))
            (Gd ∩ stepClass g Q H L b₀ S)) ∧
        (∀ U ∈ Gd, U ∈ stepClass g Q H L (stepKey g U).1 (stepKey g U).2 ∧
          Low g (H / 4) (compose (stepKey g U).1 (stepKey g U).2)) ∧
        chance (stepInterfaces g (cylinder Q H H))
            (Bubbles.massOf β (ground g) (cylinder Q H H)) (fun U ↦ U ∉ Gd) ≤
          (L : ℝ) ^ (c - β / c) := by
  obtain ⟨β₀, hβ₀⟩ := exists_chance_not_typical (k := m + 1) hk
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 2 * ((m + 1 : ℕ) : ℝ) + 4 := ⟨_, rfl⟩
  have hc₀4 : 4 ≤ c₀ := by
    have h : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [hc₀]
    linarith
  refine ⟨128 * c₀ + c₀ + 3, by linarith, fun a ↦ ?_⟩
  unfold ColdIsing.Frame.AtScales
  refine (Filter.eventually_ge_atTop (16 : ℝ)).mono fun C hC ↦ ?_
  refine ((Filter.eventually_ge_atTop β₀).and
    ((Filter.eventually_ge_atTop (64 * ((m + 2 : ℕ) : ℝ))).and
      (Filter.eventually_ge_atTop (max 1 (4 * a C + 1))))).mono fun β hβ ↦ ?_
  refine (Filter.eventually_ge_atTop (3 : ℕ)).mono fun L hL ↦ ?_
  intro g Q H 𝒥 hD hS hroom h𝒥
  obtain ⟨hβ₁, hβ₂, hβ₃'⟩ := hβ
  have hβ₃ : 1 ≤ β := (le_max_left _ _).trans hβ₃'
  have hβ₄ : 4 * a C + 1 ≤ β := (le_max_right _ _).trans hβ₃'
  have hL₃ : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hL₀ : (0 : ℝ) < L := by linarith
  have hl : 1 ≤ Real.log L := TypicalInterfaces.one_le_log hL₃
  have hCl : 16 * Real.log L ≤ C * Real.log L :=
    mul_le_mul_of_nonneg_right hC (zero_le_one.trans hl)
  -- the cap on the standard groups and on the additional plaquettes
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = H / (8 * L) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = M / 2 := ⟨_, rfl⟩
  have hbig : 512 * (m + 2) * (Q.card + 1) ≤ M := by
    rw [hM, Nat.le_div_iff_mul_le (by omega)]
    have e : 512 * (m + 2) * (Q.card + 1) * (8 * L) = 4096 * (m + 2) * L * (Q.card + 1) := by ring
    rw [e]
    exact hroom
  have hLM : 8 * L * M ≤ H := by
    rw [hM]
    exact Nat.mul_div_le _ _
  have h1024 : 1024 ≤ 512 * (m + 2) * (Q.card + 1) := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left 512 (show 2 ≤ m + 2 by omega))
      (show 1 ≤ Q.card + 1 by omega)
    exact le_trans (by norm_num) h
  have hMH : 24 * M ≤ H :=
    le_trans (Nat.mul_le_mul_right _ (by omega : 24 ≤ 8 * L)) hLM
  have h1M : 1024 ≤ M := h1024.trans hbig
  have hML : M ≤ H := le_trans (Nat.le_mul_of_pos_left M (by norm_num : 0 < 24)) hMH
  have hsize : Sizes (m + 1) L H M Q :=
    ⟨hS.base, hS.outside, hS.side, le_trans (by norm_num) h1M, hS.long, hLM⟩
  have hH : 384 ≤ H := le_trans (by norm_num) (h1M.trans hML)
  have h256 : 128 * (m + 1 + 1) * (Q.card + 1) * 2 ≤ M := by
    refine le_trans ?_ hbig
    have e : 128 * (m + 1 + 1) * (Q.card + 1) * 2 = 256 * (m + 2) * (Q.card + 1) := by ring
    rw [e]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
  have h128n : 128 * (m + 1 + 1) * (Q.card + 1) ≤ n := by
    rw [hn, Nat.le_div_iff_mul_le (by norm_num)]
    exact h256
  have h128 : 128 * (m + 1 + 1) * (Q.card + 1) ≤ H :=
    le_trans (le_trans (Nat.le_mul_of_pos_right _ (by norm_num : 0 < 2)) h256) hML
  have h12 : 12 * (m + 1 + 1) * Q.card ≤ n :=
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (Nat.le_succ _)) h128n
  have h8Q : 8 * (m + 1 + 1) * Q.card ≤ H :=
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (Nat.le_succ _)) h128
  have hroomR : Room H (H / 4) :=
    ⟨(Nat.le_div_iff_mul_le (by norm_num)).2 (le_trans (by norm_num) hH), Nat.mul_div_le _ _⟩
  have hnn : n * 2 ≤ M := by
    rw [hn]
    exact Nat.div_mul_le_self _ _
  have hn8 : n ≤ H / 8 := by
    refine (Nat.le_div_iff_mul_le (by norm_num)).2 (le_trans ?_ hMH)
    calc n * 8 = n * 2 * 4 := by ring
      _ ≤ M * 4 := Nat.mul_le_mul_right _ hnn
      _ ≤ 24 * M := by
        rw [mul_comm]
        exact Nat.mul_le_mul_right _ (by norm_num)
  have hk2 : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := rfl
  have h3 : (3 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ m + 2 by omega)
  obtain ⟨F, hF⟩ : ∃ F, F = stepInterfaces g (cylinder Q H H) := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = Bubbles.massOf β (ground g) (cylinder Q H H) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = typicalInterfaces C L 𝒥 (cylinder Q H H) := ⟨_, rfl⟩
  obtain ⟨low, hlowdef⟩ : ∃ low : Finset (Site (m + 1 + 1)) → Prop, low = fun U ↦
      cost (ground g) (cylinder Q H H) U < cost (ground g) (cylinder Q H H) ∅ + n := ⟨_, rfl⟩
  obtain ⟨typ, htyp⟩ : ∃ typ : Finset (Site (m + 1 + 1)) → Prop, typ = fun U ↦
      IsTypical (Real.log L) (C * Real.log L / 8 - 1) (Real.log L) 𝒥 (flatOf g U) := ⟨_, rfl⟩
  have hμ₀ : ∀ U, 0 ≤ μ U := fun U ↦ by
    rw [hμ]
    exact (Bubbles.massOf_pos U).le
  have hW₀ : ∀ U, 0 ≤ stepWeight g β Q H U := fun U ↦ by
    unfold stepWeight
    exact (Real.exp_pos _).le
  -- low interfaces have heights near the level and small groups
  have hfew : ∀ U ∈ F, low U →
      cost (ground g) (cylinder Q H H) U <
        cost (ground g) (cylinder Q H H) ∅ + H / 8 := by
    intro U _ h
    rw [hlowdef] at h
    have h' : cost (ground g) (cylinder Q H H) U <
        cost (ground g) (cylinder Q H H) ∅ + n := h
    exact lt_of_lt_of_le h' (Nat.add_le_add_left hn8 _)
  have hcap : ∀ U ∈ F, low U → ∀ G ∈ stdGroups g U, groupExcess G ≤ (M : ℤ) := by
    intro U hU h G hG
    have hUF : U ∈ stepInterfaces g (cylinder Q H H) := hF ▸ hU
    have h₁ := flat_heights hk hD h128 hUF (hfew U hU h)
    have hs : InSlab ((H : ℝ) / 2 + 1) (removeW g U G) := by
      intro y hy
      obtain ⟨p, q⟩ := h₁.1 G (stdGroups_subset hG) y hy
      have h4 : (((H / 4 : ℕ)) : ℝ) ≤ (H : ℝ) / 2 + 1 := by
        have h5 : (((H / 4 : ℕ)) : ℝ) ≤ (H : ℝ) / 4 := Nat.cast_div_le
        have h6 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
        linarith
      exact ⟨by linarith, by linarith⟩
    have hV := remove_mem_of_slab hk hD hUF G hs
    have hgain := cost_remove hk hD.tame ((mem_stepInterfaces hk).1 hUF).1 (stdGroups_subset hG)
      ((mem_stepInterfaces hk).1 hV).1
    have h₀ : cost (ground g) (cylinder Q H H) ∅ ≤ 12 * (m + 1 + 1) * Q.card :=
      (ColdIsing.TrueLaw.cost_empty_le (by omega)).trans (card_rim_stairs hD.zero_or_one)
    rw [hlowdef] at h
    have h' : cost (ground g) (cylinder Q H H) U <
        cost (ground g) (cylinder Q H H) ∅ + n := h
    have h₄ := h₀.trans h12
    have h₂ : cost (ground g) (cylinder Q H H) U ≤ M :=
      le_trans (le_trans h'.le (Nat.add_le_add_right h₄ _)) (le_trans (le_of_eq (mul_two n).symm) hnn)
    have h₃ : (cost (ground g) (cylinder Q H H) U : ℤ) ≤ (M : ℤ) := by exact_mod_cast h₂
    unfold groupExcess
    omega
  have hclass : ∀ U ∈ F, low U → U ∈ stepClass g Q H M (stepKey g U).1 (stepKey g U).2 := by
    intro U hU h
    exact mem_stepClass.2 ⟨hF ▸ hU, rfl, rfl, hcap U hU h⟩
  -- the good interfaces
  obtain ⟨Gd, hGd⟩ : ∃ Gd, Gd = F.filter fun U ↦ low U ∧ typ U := ⟨_, rfl⟩
  have hgood : ∀ U ∈ Gd, U ∈ stepClass g Q H L (stepKey g U).1 (stepKey g U).2 ∧
      flatOf g U ∈ T ∧ InSlab ((H / 4 : ℕ) : ℝ) U ∧
      Low g (H / 4) (compose (stepKey g U).1 (stepKey g U).2) := by
    intro U hU
    rw [hGd, Finset.mem_filter] at hU
    obtain ⟨hUF, hlo, hty⟩ := hU
    have hc := hclass U hUF hlo
    obtain ⟨h₁, h₂⟩ := flatOf_mem_capped hk hD hsize hc
    rw [htyp] at hty
    have hsmall : ∀ G ∈ groupsOf (flatOf g U), groupExcess G ≤ (L : ℤ) := by
      intro G hG
      have h₃ := IsTypical.excess_le hty G hG
      have h₄ : (groupExcess G : ℝ) ≤ (L : ℝ) := h₃.trans (Real.log_le_self hL₀.le)
      exact_mod_cast h₄
    have hfh := flat_heights hk hD h128 (hF ▸ hUF) (hfew U hUF hlo)
    refine ⟨?_, ?_, hfh.2.1, hfh.2.2.2⟩
    · exact mem_stepClass.2 ⟨hF ▸ hUF, rfl, rfl, h₂ ▸ hsmall⟩
    · rw [hT]
      refine mem_typicalInterfaces.2 ⟨?_, hty⟩
      unfold Frame.capped at h₁ ⊢
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h₁).1, hsmall⟩
  refine ⟨Gd, ?_, fun b₀ S ↦ ?_, fun U hU ↦ ⟨(hgood U hU).1, (hgood U hU).2.2.2⟩, ?_⟩
  · rw [hGd, ← hF]
    exact Finset.filter_subset _ _
  · rw [← hT]
    refine ⟨hD, fun U hU ↦ ⟨L, b₀, S, (Finset.mem_inter.1 hU).2⟩,
      fun U hU ↦ (hgood U (Finset.mem_inter.1 hU).1).2.1, fun U hU y hy ↦ ?_⟩
    obtain ⟨p, q⟩ := (hgood U (Finset.mem_inter.1 hU).1).2.2.1 y hy
    obtain ⟨E, hE⟩ : ∃ E : ℕ, E = H / 4 := ⟨_, rfl⟩
    rw [← hE] at p q ⊢
    have p' : -(E : ℤ) ≤ y 0 := by exact_mod_cast p
    have q' : y 0 + 1 ≤ (E : ℤ) := by exact_mod_cast q
    rw [abs_le]
    push_cast
    omega
  rw [← hF, ← hμ]
  -- the probability of the other interfaces
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (L : ℝ) ^ (c₀ - β / c₀) := ⟨_, rfl⟩
  have hε₀ : 0 ≤ ε := by
    rw [hε]
    exact Real.rpow_nonneg hL₀.le _
  have htotal : 0 < ∑ U ∈ F, μ U := by
    have hne : (∅ : Finset (Site (m + 1 + 1))) ∈ F := by
      have e : cols g (∅ : Finset (Site (m + 1 + 1))) = fun x ↦ flat (g x) := by
        funext x z
        exact Columns.columns_spins_iff.2 (Finset.notMem_empty _)
      rw [hF]
      exact (mem_stepInterfaces hk).2 ⟨Finset.empty_subset _, by
        rw [e]
        exact isInterface_stairs hD.zero_or_one⟩
    exact Finset.sum_pos (fun U _ ↦ by rw [hμ]; exact Bubbles.massOf_pos U) ⟨_, hne⟩
  -- given the base and the special group
  have hfiber : ∀ κ ∈ (F.filter low).image (stepKey g),
      ∑ U ∈ stepClass g Q H M κ.1 κ.2, (if ¬ typ U then μ U else 0) ≤
        Real.exp (2 * 1) * ε * ∑ U ∈ stepClass g Q H M κ.1 κ.2, μ U := by
    intro κ hκ
    obtain ⟨U₀, hU₀, rfl⟩ := Finset.mem_image.1 hκ
    obtain ⟨hU₀F, hU₀low⟩ := Finset.mem_filter.1 hU₀
    have hfh := flat_heights hk hD h128 (hF ▸ hU₀F) (hfew U₀ hU₀F hU₀low)
    have hlowS : Low g (H / 4) (compose (stepKey g U₀).1 (stepKey g U₀).2) := hfh.2.2.2
    have h₁ := hβ₀ β hβ₁ g Q L M H H (H / 4) (stepKey g U₀).1 (stepKey g U₀).2 hD hsize hsize
      hroomR hlowS (Real.log L) (C * Real.log L / 8 - 1) (Real.log L) (by linarith)
      (by linarith) 𝒥
    have h₂ : chance (stepClass g Q H M (stepKey g U₀).1 (stepKey g U₀).2) (stepWeight g β Q H)
        (fun U ↦ ¬ typ U) ≤ ε := by
      rw [htyp]
      refine h₁.trans ?_
      rw [hε, hc₀]
      rw [Real.rpow_def_of_pos hL₀] at h𝒥 ⊢
      exact TypicalInterfaces.four_terms_le hl hβ₃ hβ₄ (by linarith)
        (TypicalInterfaces.cells_le_exp (m + 1) hL₃) h𝒥
    have hnear := fun U ↦ true_mass_near (β := β) hk hD (by rw [hk2]; linarith) hH h8Q U
    refine sum_bad_le (μ := μ) (e := 1) (s := InterfaceWeight.scale β (ground g) (cylinder Q H H))
      (W := stepWeight g β Q H) ?_ hε₀ _ (fun U _ ↦ hW₀ U)
      (fun U _ ↦ by rw [hμ]; exact (hnear U).1) (fun U _ ↦ by rw [hμ]; exact (hnear U).2) h₂
    unfold InterfaceWeight.scale
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (InterfaceWeight.Z_pos _).le)
      (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  -- the sum over the base and the special group
  have hsum : ∑ U ∈ F.filter low, (if ¬ typ U then μ U else 0) ≤
      Real.exp (2 * 1) * ε * ∑ U ∈ F, μ U := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := F.filter low) (g := stepKey g)
      (t := (F.filter low).image (stepKey g)) (fun U hU ↦ Finset.mem_image_of_mem _ hU)]
    have h₁ : ∀ κ ∈ (F.filter low).image (stepKey g),
        ∑ U ∈ F.filter low with stepKey g U = κ, (if ¬ typ U then μ U else 0) ≤
          Real.exp (2 * 1) * ε * ∑ U ∈ stepClass g Q H M κ.1 κ.2, μ U := by
      intro κ hκ
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun U hU ↦ ?_) fun U _ _ ↦ ?_)
        (hfiber κ hκ)
      · obtain ⟨hU', e⟩ := Finset.mem_filter.1 hU
        obtain ⟨hUF, hlo⟩ := Finset.mem_filter.1 hU'
        rw [← e]
        exact hclass U hUF hlo
      · split_ifs <;> first | exact hμ₀ U | exact le_rfl
    refine (Finset.sum_le_sum h₁).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le hε₀)
    have hdis : Set.PairwiseDisjoint (↑((F.filter low).image (stepKey g)))
        (fun κ : (Cell (m + 1) → Col) × Finset (Cell (m + 1) → Col) ↦
          stepClass g Q H M κ.1 κ.2) := by
      intro κ _ κ' _ hne
      refine Finset.disjoint_left.2 fun U hU hU' ↦ hne ?_
      obtain ⟨-, a₁, a₂, -⟩ := mem_stepClass.1 hU
      obtain ⟨-, b₁, b₂, -⟩ := mem_stepClass.1 hU'
      exact Prod.ext (a₁.symm.trans b₁) (a₂.symm.trans b₂)
    rw [← Finset.sum_biUnion hdis]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.biUnion_subset.2 fun κ _ U hU ↦ ?_) fun U _ _ ↦ hμ₀ U
    rw [hF]
    exact (mem_stepClass.1 hU).1
  have hhigh : chance F μ (fun U ↦ ¬ low U) ≤ Real.exp (-(β * n / 2)) := by
    have h := true_chance_high (β := β) hk hD (by rw [hk2]; linarith) h128n
    rw [← hF, ← hμ] at h
    refine le_trans (le_of_eq ?_) h
    refine congrArg (chance F μ) (funext fun U ↦ propext ?_)
    rw [hlowdef]
    exact not_lt
  have hbad : chance F μ (fun U ↦ U ∉ Gd) ≤
      Real.exp (2 * 1) * ε + Real.exp (-(β * n / 2)) := by
    have h₁ := ColdIsing.TypicalInterfaces.mass_le_of_chance_le (fun U _ ↦ hμ₀ U) hhigh
    refine ColdIsing.TypicalInterfaces.chance_le_of_mass_le (fun U _ ↦ hμ₀ U)
      (add_nonneg (mul_nonneg (Real.exp_pos _).le hε₀) (Real.exp_pos _).le) ?_
    have h₂ : Typical.mass F μ (fun U ↦ U ∉ Gd) ≤
        ∑ U ∈ F.filter low, (if ¬ typ U then μ U else 0) +
          Typical.mass F μ (fun U ↦ ¬ low U) := by
      unfold Typical.mass
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun U hU ↦ ?_
      have h0 := hμ₀ U
      by_cases hlo : low U
      · by_cases hty : typ U
        · have hmem : U ∈ Gd := by
            rw [hGd]
            exact Finset.mem_filter.2 ⟨hU, hlo, hty⟩
          simp [hmem, hlo, hty]
        · have e : ¬¬low U := not_not_intro hlo
          rw [ite_eq_left hlo, ite_eq_left hty, ite_eq_right e, add_zero]
          split_ifs <;> first | exact le_rfl | exact h0
      · have hmem : U ∉ Gd := by
          rw [hGd, Finset.mem_filter]
          exact fun h ↦ hlo h.2.1
        simp [hmem, hlo]
    rw [add_mul]
    exact h₂.trans (add_le_add hsum h₁)
  -- the two terms together
  refine hbad.trans ?_
  have hlogn : Real.log L / 128 ≤ (n : ℝ) / 2 := by
    have h₁ : L * L ≤ H := by
      refine le_trans ?_ hS.long
      rw [← sq]
      exact Nat.pow_le_pow_right (by omega) hk
    have h₂ : L / 8 ≤ M := by
      rw [hM, Nat.le_div_iff_mul_le (by omega)]
      refine le_trans ?_ h₁
      have h₃ := Nat.div_mul_le_self L 8
      calc L / 8 * (8 * L) = (L / 8 * 8) * L := by ring
        _ ≤ L * L := Nat.mul_le_mul_right _ h₃
    have h₄ : L ≤ 32 * n := by
      rw [hn]
      exact le_half_mul h₂ h1M
    have h₅ : (L : ℝ) ≤ 32 * n := by exact_mod_cast h₄
    have h₆ : Real.log L ≤ (L : ℝ) := Real.log_le_self hL₀.le
    linarith
  have hsecond : Real.exp (-(β * n / 2)) ≤ (L : ℝ) ^ (-(β / 128)) := by
    rw [Real.rpow_def_of_pos hL₀]
    refine Real.exp_le_exp.2 ?_
    have h := mul_le_mul_of_nonneg_left hlogn (zero_le_one.trans hβ₃)
    have e₁ : Real.log L * -(β / 128) = -(β * (Real.log L / 128)) := by ring
    have e₂ : β * n / 2 = β * ((n : ℝ) / 2) := by ring
    rw [e₁, e₂]
    exact neg_le_neg h
  have hL₁ : (1 : ℝ) ≤ L := by linarith
  have hβ₀' : 0 ≤ β := zero_le_one.trans hβ₃
  have x₁ : ε ≤ (L : ℝ) ^ (c₀ - β / (128 * c₀)) := by
    rw [hε]
    refine Real.rpow_le_rpow_of_exponent_le hL₁ (sub_le_sub_left ?_ _)
    exact div_le_div_of_nonneg_left hβ₀' (by linarith) (by linarith)
  have x₂ : Real.exp (-(β * n / 2)) ≤ (L : ℝ) ^ (c₀ - β / (128 * c₀)) := by
    refine hsecond.trans (Real.rpow_le_rpow_of_exponent_le hL₁ ?_)
    have h : β / (128 * c₀) ≤ β / 128 :=
      div_le_div_of_nonneg_left hβ₀' (by norm_num) (by linarith)
    linarith
  have he : Real.exp (2 * 1) + 1 ≤ (L : ℝ) ^ (3 : ℝ) := by
    have h₁ : Real.exp (2 * 1) ≤ 9 := by
      rw [two_mul, Real.exp_add]
      have h := Real.exp_one_lt_d9
      have h₀ := (Real.exp_pos 1).le
      have := mul_le_mul (show Real.exp 1 ≤ 3 by linarith) (show Real.exp 1 ≤ 3 by linarith)
        h₀ (by norm_num)
      linarith
    have h₂ : (27 : ℝ) ≤ (L : ℝ) ^ (3 : ℕ) :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL₃ 3)
    have e : (L : ℝ) ^ (3 : ℝ) = (L : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast]
      norm_num
    rw [e]
    linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (L : ℝ) ^ (c₀ - β / (128 * c₀)) := ⟨_, rfl⟩
  have hy₀ : 0 ≤ y := by
    rw [hy]
    exact Real.rpow_nonneg hL₀.le _
  rw [← hy] at x₁ x₂
  have s₁ : Real.exp (2 * 1) * ε + Real.exp (-(β * n / 2)) ≤ (Real.exp (2 * 1) + 1) * y := by
    rw [add_mul, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left x₁ (Real.exp_pos (2 * 1)).le) x₂
  refine s₁.trans ((mul_le_mul_of_nonneg_right he hy₀).trans ?_)
  rw [hy, ← Real.rpow_add hL₀]
  refine Real.rpow_le_rpow_of_exponent_le hL₁ ?_
  have h : β / (128 * c₀ + c₀ + 3) ≤ β / (128 * c₀) :=
    div_le_div_of_nonneg_left hβ₀' (by linarith) (by linarith)
  linarith

end ColdIsing.Stepped
