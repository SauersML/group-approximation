/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.ThetaKP

/-!
# `Θ_R`: the standard groups summed out

`Θ g Q H M β b₀ S R` is the term of a set `R` of cells in the logarithm of the sum of the weights of
a class.

* `exists_theta`: for large `β`,
  `∑_{U ∈ class} stepWeight U = const * exp (-β * (cost V₀ - cost ∅) + ∑ R, Θ R)`, where `V₀` is
  the interface of the class without standard groups and `const > 0` does not depend on the class,
  and `|Θ R| ≤ (2 + 32 (k+1) 3^k |R| (1 + ∑_{v near R} load v)) exp (-c |R|)`.
* `theta_congr`: `Θ R` depends only on what the class does near `R`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas Finset PolymerGas PolymerGas.Interaction
open Contours (Site Bond bd spins cost contours mem_contours Escapes)
open ColdIsing.Columns (ground spinsOf)
open ColdIsing.Frame (cylinder InSlab Sizes IsAllowed groupExcess)

variable {k H L M Rm : ℕ} {g g' : Cell k → ℤ} {Q : Finset (Site k)} {b₀ b₀' : Cell k → Col}
  {S S' : Finset (Cell k → Col)} {T : Finset (Finset (Cell k → Col))}
  {G : Finset (Cell k → Col)} {β : ℝ}

/-! ## The factors of the feet -/

/-- The bound for the clusters with a foot of `n` cells over at most `m` plaquettes per cell. -/
noncomputable def footB (k : ℕ) (β : ℝ) (n m : ℕ) : ℝ :=
  16 * ((k + 1 : ℕ) : ℝ) * ((n * 3 ^ k : ℕ) * (1 + m : ℝ)) * Real.exp (-β / 4 * n)

theorem footB_nonneg (k : ℕ) (β : ℝ) (n m : ℕ) : 0 ≤ footB k β n m := by
  unfold footB
  positivity

theorem isFamily_of_admissible (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S)
    (hT : Admissible Q M b₀ S T) : IsFamily g b₀ (S ∪ T.biUnion id) := by
  obtain ⟨V, -, -, -, -, -, hf, -⟩ := exists_interface hk h hT
  exact hf

theorem abs_fC_le (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S) (hT : Admissible Q M b₀ S T)
    (hβ : 64 * ((k + 1 : ℕ) : ℝ) ≤ β) {F : Finset (Site k)} {m : ℕ}
    (hm : ∀ v ∈ grow F,
      Groups.load Groups.plaqs (insert b₀ (S ∪ T.biUnion id)) v ≤ m) :
    |fC H Q β b₀ S F T| ≤ footB k β F.card m :=
  abs_fval_le hk (isFamily_of_admissible hk h hT) hβ _ _ F hm

/-- The special group has a cell with plaquettes next to a foot that comes near it. -/
theorem sees_special (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S) {F : Finset (Site k)}
    (hF : MeetsS b₀ S F) : Sees2 (insert b₀ S) F := by
  obtain ⟨x, hx, c, hc, w, hw, hgap⟩ := hF
  have hfam := h.special.family
  have hcol : ∀ y, IsColumn (c y) := by
    rcases mem_insert.1 hc with e | e
    · rw [e]
      exact hfam.config.column
    · exact (hfam.standard c e).config.column
  exact ⟨c, hc, w, (plaqs_ne_zero_of_column hcol).2 hw, x, hx, le_trans hgap (by omega)⟩

theorem sees_group {F : Finset (Site k)} (hG : IsAllowed Q M G) (hF : Meets F G) :
    Sees2 G F := by
  obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 hF
  obtain ⟨u, hu, hux⟩ := mem_biUnion.1 hx'
  obtain ⟨b, hb, hbu⟩ := mem_biUnion.1 hu
  have hc := (allowed_walls hG b hb).1.config
  refine ⟨b, hb, u, (Groups.plaqs_ne_zero hc).2 ((Groups.mem_support hc).1 hbu), x, hx, ?_⟩
  have h₁ := Groups.mem_cube.1 hux
  rw [Groups.gap_comm] at h₁
  omega

theorem load_flat_insert (W : Finset (Cell k → Col)) (v : Site k) :
    Groups.load Groups.plaqs (insert (flatB : Cell k → Col) W) v ≤
      Groups.load Groups.plaqs W v := by
  unfold Groups.load
  by_cases h : (flatB : Cell k → Col) ∈ W
  · rw [insert_eq_of_mem h]
  · rw [sum_insert h, plaqs_flatB, zero_add]

/-- The special group and the groups, as objects far from each other. -/
theorem objects_far (h : Admissible Q M b₀ S T) :
    ∀ X ∈ insert (insert b₀ S) T, ∀ Y ∈ insert (insert b₀ S) T, X ≠ Y →
      Groups.FarApart Groups.plaqs (Groups.root k) X Y := by
  intro X hX Y hY hne
  rcases mem_insert.1 hX with e | e <;> rcases mem_insert.1 hY with e' | e'
  · exact absurd (e.trans e'.symm) hne
  · rw [e]
    exact h.special Y e'
  · rw [e']
    exact farApart_symm (h.special X e)
  · exact h.apart X e Y e' hne

theorem special_notMem (hk : 2 ≤ k) (h : Admissible Q M b₀ S T) : insert b₀ S ∉ T := by
  intro hm
  have hA := h.allowed _ hm
  exact notMem_of_far hk (h.special _ hm) (hA.separate.1 b₀ (mem_insert_self _ _))
    (mem_insert_self _ _) (mem_insert_self _ _)

/-- **The factor of a foot.**  `T` consists of groups that the foot comes near. -/
theorem abs_rem_le (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S) (hT : Admissible Q M b₀ S T)
    (hT₀ : Admissible Q M (flatB : Cell k → Col) ∅ T) (hβ : 64 * ((k + 1 : ℕ) : ℝ) ≤ β)
    {F : Finset (Site k)} (hF : FootLinked F) (hne : F.Nonempty) (hm : ∀ G ∈ T, Meets F G) :
    |fC H Q β b₀ S F T - fC H Q β b₀ S F ∅ - ∑ G ∈ T, DC H Q β F G| ≤
      4 * F.card * footB k β F.card ((F.card + 4) ^ k) := by
  obtain ⟨n, hn⟩ : ∃ n, n = F.card := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = footB k β F.card ((F.card + 4) ^ k) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hB ▸ footB_nonneg _ _ _ _
  have hn1 : 1 ≤ F.card := hne.card_pos
  have hgoal0 : (0 : ℝ) ≤ 4 * F.card * B := by positivity
  rw [← hB]
  have hdisj : ∀ G ∈ T, ∀ G' ∈ T, G ≠ G' → Disjoint (thick G) (thick G') :=
    fun G hG G' hG' hne ↦ thick_disjoint hk (allowed_config (hT.allowed G hG))
      (allowed_config (hT.allowed G' hG')) (hT.apart G hG G' hG' hne)
  have hcard : T.card ≤ F.card := by
    have h₁ : ∀ G ∈ T, 1 ≤ (F ∩ thick G).card := by
      intro G hG
      obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 (hm G hG)
      exact card_pos.2 ⟨x, mem_inter.2 ⟨hx, hx'⟩⟩
    have h₂ : (T.biUnion fun G ↦ F ∩ thick G).card = ∑ G ∈ T, (F ∩ thick G).card :=
      card_biUnion fun G hG G' hG' hne ↦
        (hdisj G hG G' hG' hne).mono inter_subset_right inter_subset_right
    have h₃ : (T.biUnion fun G ↦ F ∩ thick G) ⊆ F :=
      biUnion_subset.2 fun _ _ ↦ inter_subset_left
    have h₄ := sum_le_sum h₁
    rw [sum_const, smul_eq_mul, mul_one] at h₄
    exact h₄.trans (h₂ ▸ card_le_card h₃)
  -- the bound from two objects
  have two : ∀ Y₁ ∈ insert (insert b₀ S) T, ∀ Y₂ ∈ insert (insert b₀ S) T, Y₁ ≠ Y₂ →
      Sees2 Y₁ F → Sees2 Y₂ F →
      |fC H Q β b₀ S F T - fC H Q β b₀ S F ∅ - ∑ G ∈ T, DC H Q β F G| ≤ 4 * F.card * B := by
    intro Y₁ h₁ Y₂ h₂ hY s₁ s₂
    have hload : ∀ X ∈ insert (insert b₀ S) T, ∀ v ∈ grow F,
        Groups.load Groups.plaqs X v ≤ (F.card + 4) ^ k :=
      fun X hX v hv ↦ load_le_of_two hk (objects_far hT) hF h₁ h₂ hY s₁ s₂ hX hv
    have e : (insert (insert b₀ S) T).biUnion id = insert b₀ (S ∪ T.biUnion id) := by
      rw [biUnion_insert, id_eq, insert_union]
    have a₁ : |fC H Q β b₀ S F T| ≤ B := by
      rw [hB]
      refine abs_fC_le hk h hT hβ fun v hv ↦ ?_
      rw [← e]
      exact load_biUnion_le hk (objects_far hT) fun X hX ↦ hload X hX v hv
    have a₂ : |fC H Q β b₀ S F ∅| ≤ B := by
      rw [hB]
      refine abs_fC_le hk h (admissible_empty _ _) hβ fun v hv ↦ ?_
      rw [biUnion_empty, union_empty]
      exact hload _ (mem_insert_self _ _) v hv
    have a₃ : ∀ G ∈ T, |DC H Q β F G| ≤ 2 * B := by
      intro G hG
      have h0 := flat_env hk h
      have b₁ : |fC H Q β flatB ∅ F {G}| ≤ B := by
        rw [hB]
        refine abs_fC_le hk h0 (admissible_flat_single (hT.allowed G hG)) hβ fun v hv ↦ ?_
        rw [singleton_biUnion, id_eq, empty_union]
        exact (load_flat_insert G v).trans (hload G (mem_insert_of_mem hG) v hv)
      have b₂ : |fC H Q β flatB ∅ F ∅| ≤ B := by
        rw [hB]
        refine abs_fC_le hk h0 (admissible_empty _ _) hβ fun v _ ↦ ?_
        rw [biUnion_empty, union_empty]
        refine (load_flat_insert ∅ v).trans ?_
        unfold Groups.load
        rw [sum_empty]
        exact Nat.zero_le _
      unfold DC
      exact (abs_sub _ _).trans (by linarith)
    have a₄ : |∑ G ∈ T, DC H Q β F G| ≤ F.card * (2 * B) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum a₃).trans ?_)
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) (by linarith)
    have hn2 : (1 : ℝ) ≤ F.card := by exact_mod_cast hn1
    have a₅ := mul_le_mul_of_nonneg_right hn2 hB0
    have a₆ := abs_sub (fC H Q β b₀ S F T - fC H Q β b₀ S F ∅) (∑ G ∈ T, DC H Q β F G)
    have a₇ := abs_sub (fC H Q β b₀ S F T) (fC H Q β b₀ S F ∅)
    nlinarith [a₁, a₂, a₄, a₅, a₆, a₇]
  rcases Nat.lt_or_ge T.card 2 with h2 | h2
  · rcases Nat.lt_or_ge T.card 1 with h1 | h1
    · have e : T = ∅ := card_eq_zero.1 (by omega)
      rw [e, sum_empty, sub_self, sub_zero, abs_zero]
      exact hgoal0
    · obtain ⟨G, e⟩ := card_eq_one.1 (show T.card = 1 by omega)
      have hGT : G ∈ T := e ▸ mem_singleton_self G
      by_cases hS : MeetsS b₀ S F
      · refine two _ (mem_insert_self _ _) G (mem_insert_of_mem hGT) ?_ (sees_special hk h hS)
          (sees_group (hT.allowed G hGT) (hm G hGT))
        intro hc
        exact special_notMem hk hT (hc ▸ hGT)
      · have h₁ := fC_flat (β := β) hk h hT hT₀ hS
        have h₂ := fC_flat (β := β) hk h (admissible_empty b₀ S) (admissible_empty _ _) hS
        have e' : fC H Q β b₀ S F T - fC H Q β b₀ S F ∅ - ∑ G ∈ T, DC H Q β F G = 0 := by
          rw [h₁, h₂, e, sum_singleton]
          unfold DC
          ring
        rw [e', abs_zero]
        exact hgoal0
  · obtain ⟨G₁, h₁, G₂, h₂, hne12⟩ := one_lt_card.1 (show 1 < T.card by omega)
    exact two G₁ (mem_insert_of_mem h₁) G₂ (mem_insert_of_mem h₂) hne12
      (sees_group (hT.allowed G₁ h₁) (hm G₁ h₁)) (sees_group (hT.allowed G₂ h₂) (hm G₂ h₂))

/-- For large `β` the factor of a foot is small. -/
theorem exists_abs_rest_le (hk : 2 ≤ k) : ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ n : ℕ, 1 ≤ n →
    2 * (4 * n * footB k β n ((n + 4) ^ k)) ≤ Real.exp (-(β / 8) * n) ∧
      4 * n * footB k β n ((n + 4) ^ k) ≤ 1 := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 128 * ((k + 1 : ℕ) : ℝ) * 3 ^ k * 5 ^ k := ⟨_, rfl⟩
  have hC0 : 0 < C := by
    rw [hC]
    positivity
  refine ⟨max 0 (8 * (2 * C + (k + 2 : ℕ))), fun β hβ n hn ↦ ?_⟩
  have hβ0 : 0 ≤ β := (le_max_left _ _).trans hβ
  have hβ1 : 8 * (2 * C + (k + 2 : ℕ)) ≤ β := (le_max_right _ _).trans hβ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (1 : ℝ) + (((n + 4) ^ k : ℕ) : ℝ) ≤ 2 * 5 ^ k * (n : ℝ) ^ k := by
    have h₁ : (n + 4) ^ k ≤ 5 ^ k * n ^ k := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by omega) k
    have h₂ : 1 ≤ 5 ^ k * n ^ k :=
      Nat.one_le_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (by omega)) (pow_ne_zero _ (by omega)))
    have h₃ : 1 + (n + 4) ^ k ≤ 2 * 5 ^ k * n ^ k := by
      rw [mul_assoc]
      omega
    exact_mod_cast h₃
  have hexpn : (n : ℝ) ^ (k + 2) ≤ Real.exp (((k + 2 : ℕ) : ℝ) * n) := by
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
    have := Real.add_one_le_exp (n : ℝ)
    linarith
  have h₁ : 4 * n * footB k β n ((n + 4) ^ k) ≤
      C * (n : ℝ) ^ (k + 2) * Real.exp (-β / 4 * n) := by
    have e : C * (n : ℝ) ^ (k + 2) * Real.exp (-β / 4 * n) =
        4 * n * (16 * ((k + 1 : ℕ) : ℝ) * (((n : ℝ) * 3 ^ k) * (2 * 5 ^ k * (n : ℝ) ^ k)) *
          Real.exp (-β / 4 * n)) := by
      rw [hC, pow_add]
      ring
    rw [e]
    unfold footB
    rw [Nat.cast_mul (n) (3 ^ k), Nat.cast_pow 3 k, Nat.cast_ofNat]
    gcongr
  have h₂ : 2 * (C * (n : ℝ) ^ (k + 2) * Real.exp (-β / 4 * n)) ≤ Real.exp (-(β / 8) * n) := by
    have h₃ : 2 * C ≤ Real.exp (2 * C * n) := by
      have h₄ := Real.add_one_le_exp (2 * C * n)
      have h₅ := mul_le_mul_of_nonneg_left hn1 (show 0 ≤ 2 * C by linarith)
      linarith
    have h₆ : 2 * C * (n : ℝ) ^ (k + 2) * Real.exp (-β / 4 * n) ≤
        Real.exp (2 * C * n) * Real.exp (((k + 2 : ℕ) : ℝ) * n) * Real.exp (-β / 4 * n) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact mul_le_mul h₃ hexpn (pow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le
    rw [← Real.exp_add, ← Real.exp_add] at h₆
    have h₇ : 2 * C * n + ((k + 2 : ℕ) : ℝ) * n + -β / 4 * n ≤ -(β / 8) * n := by
      have h₈ := mul_le_mul_of_nonneg_right hβ1 (Nat.cast_nonneg (α := ℝ) n)
      nlinarith [h₈]
    have h₉ := h₆.trans (Real.exp_le_exp.2 h₇)
    linarith
  refine ⟨by linarith, ?_⟩
  have h₃ : Real.exp (-(β / 8) * n) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := mul_nonneg hβ0 (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have h₄ : 0 ≤ 4 * (n : ℝ) * footB k β n ((n + 4) ^ k) := by
    have := footB_nonneg k β n ((n + 4) ^ k)
    positivity
  linarith

/-! ## The total weight of what contains a cell -/

/-- The cells of a particle or of a foot. -/
noncomputable def suppC : Finset (Cell k → Col) ⊕ Finset (Site k) → Finset (Site k) :=
  Sum.elim (Groups.fat Groups.plaqs (Groups.root k) Groups.support) fun F ↦ F

/-- The bounds for the factors. -/
noncomputable def rhoC (β : ℝ) : Finset (Cell k → Col) ⊕ Finset (Site k) → ℝ :=
  Sum.elim (fun G ↦ Real.exp (-((β - 1) * (groupExcess G : ℝ))))
    fun F ↦ Real.exp (-(β / 8) * F.card)

theorem thick_subset_fat (hk : 2 ≤ k) (G : Finset (Cell k → Col)) :
    thick G ⊆ Groups.fat Groups.plaqs (Groups.root k) Groups.support G := by
  intro y hy
  obtain ⟨u, hu, huy⟩ := mem_biUnion.1 hy
  have h₁ := Groups.mem_cube.1 huy
  obtain ⟨b, hb, hbu⟩ := mem_biUnion.1 hu
  exact Groups.mem_fat.2 ⟨b, hb, u, hbu, le_trans h₁ (by omega)⟩

theorem card_fat_allowed (hk : 2 ≤ k) (hG : IsAllowed Q M G) :
    ((Groups.fat Groups.plaqs (Groups.root k) Groups.support G).card : ℝ) ≤
      15 ^ k * ((∑ b ∈ G, Walls.size b : ℕ) : ℝ) := by
  obtain ⟨c₀, hd⟩ := Groups.exists_countData (k := k) hk
  have e : (15 : ℝ) ^ k = 5 ^ k * 3 ^ k := by
    rw [← mul_pow]
    norm_num
  rw [e]
  exact Groups.card_fat_le (size := Walls.size) (by positivity) hd.one_le_r hd.pow_r_le
    (fun b hb ↦ hd.mem_S b (allowed_walls hG b hb))
    fun b hb ↦ hd.sum_le b (allowed_walls hG b hb)

/-- **The particles and feet that contain a cell have a small total weight.** -/
theorem exists_sum_le (hk : 2 ≤ k) {c : ℝ} (hc : 0 ≤ c) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (Q : Finset (Site k)) (M : ℕ) (P : Finset (Finset (Cell k → Col)))
      (Φ : Finset (Finset (Site k))), (∀ G ∈ P, IsAllowed Q M G) →
      (∀ F ∈ Φ, F.Nonempty ∧ FootLinked F) → ∀ x : Site k,
      ∑ v ∈ (P.disjSum Φ).filter (fun v ↦ x ∈ suppC v),
        rhoC β v * Real.exp ((c + 2) * (suppC v).card) ≤ 1 / 2 := by
  obtain ⟨c₀, hd⟩ := Groups.exists_countData (k := k) hk
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ,
      c₁ = c₀ + 1 + 5 ^ k * 3 ^ k * (1 + Real.log (3 * 3 ^ k)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 3 * 3 ^ k := ⟨_, rfl⟩
  have hq0 : 0 < q := by
    rw [hq]
    positivity
  refine ⟨max (3 / 2 * (c₁ + 3 + (c + 2) * 15 ^ k) + 1) (8 * (c + 2 + Real.log q + Real.log 4)),
    fun β hβ Q M P Φ hP hΦ x ↦ ?_⟩
  have hβ₁ := (le_max_left _ _).trans hβ
  have hβ₂ := (le_max_right _ _).trans hβ
  have hc₁0 : 0 ≤ c₁ := by
    rw [hc₁]
    have h₁ : (1 : ℝ) ≤ 3 * 3 ^ k := by
      have := one_le_pow₀ (n := k) (show (1 : ℝ) ≤ 3 by norm_num)
      linarith
    have h₂ := Real.log_nonneg h₁
    have h₃ := hd.c₀_nonneg
    positivity
  have h15 : (0 : ℝ) ≤ (c + 2) * 15 ^ k := mul_nonneg (by linarith) (by positivity)
  have hβ1 : 0 ≤ β - 1 := by linarith
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = 2 / 3 * (β - 1) - (c + 2) * 15 ^ k := ⟨_, rfl⟩
  have hμ₁ : c₁ + 3 ≤ μ := by linarith
  rw [sum_filter, sum_disjSum, ← sum_filter, ← sum_filter]
  have groups : ∑ G ∈ P.filter (fun G ↦ x ∈ suppC (.inl G : _ ⊕ Finset (Site k))),
      rhoC β (.inl G) * Real.exp ((c + 2) * (suppC (.inl G : _ ⊕ Finset (Site k))).card) ≤
        1 / 4 := by
    have h₁ : ∀ G ∈ P.filter (fun G ↦ x ∈ suppC (.inl G : _ ⊕ Finset (Site k))),
        rhoC β (.inl G) * Real.exp ((c + 2) * (suppC (.inl G : _ ⊕ Finset (Site k))).card) ≤
          Real.exp (-(μ * ((∑ b ∈ G, Walls.size b : ℕ) : ℝ))) := by
      intro G hG
      have hA := hP G (mem_filter.1 hG).1
      change Real.exp (-((β - 1) * (groupExcess G : ℝ))) *
        Real.exp ((c + 2) *
          (Groups.fat Groups.plaqs (Groups.root k) Groups.support G).card) ≤ _
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h₂ := Groups.two_mul_sum_size_le (G := G) fun b hb ↦
        (allowed_walls hA b hb).1.config
      obtain ⟨s, hs⟩ : ∃ s, s = ∑ b ∈ G, Walls.size b := ⟨_, rfl⟩
      rw [← hs] at h₂ ⊢
      have h₃ : 2 * (s : ℝ) ≤ 3 * (groupExcess G : ℝ) := by
        unfold groupExcess
        exact_mod_cast h₂
      have h₄ := card_fat_allowed hk hA
      rw [← hs] at h₄
      have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ c + 2 by linarith)
      have h₆ := mul_le_mul_of_nonneg_left h₃ hβ1
      rw [hμ]
      nlinarith [h₅, h₆]
    refine (sum_le_sum h₁).trans ?_
    refine (Groups.sum_groups_le hd hc₁ (by linarith) x _ fun G hG ↦ ?_).trans ?_
    · obtain ⟨hG₁, hG₂⟩ := mem_filter.1 hG
      have hA := hP G hG₁
      exact ⟨hA.std, allowed_walls hA, hG₂⟩
    · have h₂ : Real.exp (c₁ + 1 - μ) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
      refine h₂.trans ?_
      have h₃ : 2 ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      have h₄ : 4 ≤ Real.exp 2 := by
        have e : (2 : ℝ) = 1 + 1 := by norm_num
        rw [e, Real.exp_add]
        nlinarith
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h₄
  have feet : ∑ F ∈ Φ.filter (fun F ↦ x ∈ suppC (.inr F : Finset (Cell k → Col) ⊕ _)),
      rhoC β (.inr F) *
        Real.exp ((c + 2) * (suppC (.inr F : Finset (Cell k → Col) ⊕ _)).card) ≤ 1 / 4 := by
    have h₁ : ∀ F ∈ Φ.filter (fun F ↦ x ∈ suppC (.inr F : Finset (Cell k → Col) ⊕ _)),
        rhoC β (.inr F) *
            Real.exp ((c + 2) * (suppC (.inr F : Finset (Cell k → Col) ⊕ _)).card) ≤
          1 / 4 * q⁻¹ ^ F.card := by
      intro F hF
      have hn : 1 ≤ F.card := (hΦ F (mem_filter.1 hF).1).1.card_pos
      change Real.exp (-(β / 8) * F.card) * Real.exp ((c + 2) * F.card) ≤ _
      rw [← Real.exp_add]
      have h₂ : -(β / 8) * F.card + (c + 2) * F.card ≤
          (F.card : ℝ) * (-Real.log q + -Real.log 4) := by
        have h₃ := mul_le_mul_of_nonneg_right hβ₂ (Nat.cast_nonneg (α := ℝ) F.card)
        nlinarith [h₃]
      refine (Real.exp_le_exp.2 h₂).trans ?_
      rw [Real.exp_nat_mul, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hq0,
        Real.exp_log (by norm_num : (0 : ℝ) < 4), mul_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (inv_nonneg.2 hq0.le) _)
      have h₄ := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 4⁻¹ by norm_num)
        (show (4 : ℝ)⁻¹ ≤ 1 by norm_num) hn
      rw [pow_one] at h₄
      rw [one_div]
      exact h₄
    refine (sum_le_sum h₁).trans ?_
    rw [← mul_sum]
    have h₂ := Groups.sum_linked_le_one x
      (Φ.filter (fun F ↦ x ∈ suppC (.inr F : Finset (Cell k → Col) ⊕ _))) fun F hF ↦
        ⟨(mem_filter.1 hF).2, (hΦ F (mem_filter.1 hF).1).2⟩
    rw [← hq] at h₂
    linarith
  linarith

end ColdIsing.Stepped
