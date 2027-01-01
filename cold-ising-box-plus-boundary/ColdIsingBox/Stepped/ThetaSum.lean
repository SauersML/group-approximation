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

/-! ## `Θ_R` -/

/-- The clusters of the class whose cells are `R`. -/
noncomputable def clC (g : Cell k → ℤ) (Q : Finset (Site k)) (H M : ℕ) (β : ℝ)
    (b₀ : Cell k → Col) (S : Finset (Cell k → Col)) (R : Finset (Site k)) : ℝ :=
  ∑ K ∈ (polyC g Q H M b₀ S).powerset.filter (fun K ↦ csupp suppC K = R),
    cluster (Inc Close Meets) (wC H Q β b₀ S) K

/-- The interaction of the special group alone with the foot `R`. -/
noncomputable def ownC (Q : Finset (Site k)) (H : ℕ) (β : ℝ) (b₀ : Cell k → Col)
    (S : Finset (Cell k → Col)) (R : Finset (Site k)) : ℝ :=
  if R ∈ Phi Q H then -(fC H Q β b₀ S R ∅ - fC H Q β flatB ∅ R ∅) else 0

/-- **`Θ_R`.** -/
noncomputable def Theta (g : Cell k → ℤ) (Q : Finset (Site k)) (H M : ℕ) (β : ℝ)
    (b₀ : Cell k → Col) (S : Finset (Cell k → Col)) (R : Finset (Site k)) : ℝ :=
  ownC Q H β b₀ S R + clC g Q H M β b₀ S R - clC (fun _ ↦ 0) Q H M β flatB ∅ R

/-- A finite set of cell sets outside which the class and flat ground have no terms. -/
noncomputable def rangeC (g : Cell k → ℤ) (Q : Finset (Site k)) (H M : ℕ) (b₀ : Cell k → Col)
    (S : Finset (Cell k → Col)) : Finset (Finset (Site k)) :=
  Phi Q H ∪ (polyC g Q H M b₀ S).powerset.image (csupp suppC) ∪
    (polyC (fun _ ↦ 0) Q H M (flatB : Cell k → Col) ∅).powerset.image (csupp suppC)

/-- The constant, the same for all classes. -/
noncomputable def constC (Q : Finset (Site k)) (H M : ℕ) (β : ℝ) : ℝ :=
  Real.exp (-∑ F ∈ Phi Q H, fC H Q β (flatB : Cell k → Col) ∅ F ∅) *
    Z (Inc Close Meets) (wC H Q β (flatB : Cell k → Col) ∅)
      (polyC (fun _ ↦ 0) Q H M (flatB : Cell k → Col) ∅)

theorem sum_clC (g : Cell k → ℤ) (Q : Finset (Site k)) (H M : ℕ) (β : ℝ) (b₀ : Cell k → Col)
    (S : Finset (Cell k → Col)) (𝓡 : Finset (Finset (Site k)))
    (h𝓡 : (polyC g Q H M b₀ S).powerset.image (csupp suppC) ⊆ 𝓡) :
    ∑ R ∈ 𝓡, clC g Q H M β b₀ S R =
      ∑ K ∈ (polyC g Q H M b₀ S).powerset,
        cluster (Inc Close Meets) (wC H Q β b₀ S) K := by
  unfold clC
  exact sum_fiberwise_of_maps_to (fun K hK ↦ h𝓡 (mem_image_of_mem _ hK)) _

theorem sum_ownC (Q : Finset (Site k)) (H : ℕ) (β : ℝ) (b₀ : Cell k → Col)
    (S : Finset (Cell k → Col)) (𝓡 : Finset (Finset (Site k))) (h𝓡 : Phi Q H ⊆ 𝓡) :
    ∑ R ∈ 𝓡, ownC Q H β b₀ S R =
      -∑ F ∈ Phi Q H, (fC H Q β b₀ S F ∅ - fC H Q β flatB ∅ F ∅) := by
  unfold ownC
  rw [sum_ite_mem, inter_eq_right.2 h𝓡, sum_neg_distrib]

theorem theta_eq_zero_of_notMem (g : Cell k → ℤ) (Q : Finset (Site k)) (H M : ℕ) (β : ℝ)
    (b₀ : Cell k → Col) (S : Finset (Cell k → Col)) (R : Finset (Site k))
    (h : R ∉ rangeC g Q H M b₀ S) : Theta g Q H M β b₀ S R = 0 := by
  have z : ∀ (g' : Cell k → ℤ) (b : Cell k → Col) (W : Finset (Cell k → Col)),
      (polyC g' Q H M b W).powerset.image (csupp suppC) ⊆ rangeC g Q H M b₀ S →
      clC g' Q H M β b W R = 0 := by
    intro g' b W sub
    have n : R ∉ (polyC g' Q H M b W).powerset.image (csupp suppC) := fun c ↦ h (sub c)
    have e₁ := sum_clC g' Q H M β b W _ (Subset.refl _)
    have e₂ := sum_clC g' Q H M β b W _ (subset_insert R _)
    rw [sum_insert n, e₁] at e₂
    linarith
  have c₁ : ownC Q H β b₀ S R = 0 := by
    refine if_neg fun c ↦ h ?_
    exact (subset_union_left.trans subset_union_left : Phi Q H ⊆ rangeC g Q H M b₀ S) c
  unfold Theta
  rw [c₁, z g b₀ S (subset_union_right.trans subset_union_left),
    z (fun _ ↦ 0) flatB ∅ subset_union_right, zero_add, sub_zero]

theorem suppC_nonempty (hk : 2 ≤ k) (P : Finset (Finset (Cell k → Col)))
    (Φ : Finset (Finset (Site k))) (hP : ∀ G ∈ P, IsAllowed Q M G) (hΦ : ∀ F ∈ Φ, F.Nonempty) :
    ∀ v ∈ P.disjSum Φ, (suppC v).Nonempty := by
  intro v hv
  cases v with
  | inl G =>
    have hG := hP G (inl_mem_disjSum.1 hv)
    obtain ⟨b, hb⟩ := nonempty_of_allowed hG
    obtain ⟨u, hu⟩ := exists_plaqs hk (allowed_walls hG b hb).1
    have hc := (allowed_walls hG b hb).1.config
    refine ⟨u, Groups.subset_fat (n := Groups.plaqs) hb
      ((Groups.mem_support hc).2 ((Groups.plaqs_ne_zero hc).1 hu))⟩
  | inr F => exact hΦ F (inr_mem_disjSum.1 hv)

theorem suppC_meet (hk : 2 ≤ k) (P : Finset (Finset (Cell k → Col)))
    (Φ : Finset (Finset (Site k))) (hP : ∀ G ∈ P, IsAllowed Q M G) (hΦ : ∀ F ∈ Φ, F.Nonempty) :
    ∀ u ∈ P.disjSum Φ, ∀ v ∈ P.disjSum Φ, Bad Close Meets u v →
      ¬ Disjoint (suppC u) (suppC v) := by
  have feet : ∀ (F : Finset (Site k)) (G : Finset (Cell k → Col)), Meets F G →
      ¬ Disjoint F (Groups.fat Groups.plaqs (Groups.root k) Groups.support G) :=
    fun F G h hd ↦ h (hd.mono_right (thick_subset_fat hk G))
  have self : ∀ v ∈ P.disjSum Φ, ¬ Disjoint (suppC v) (suppC v) := fun v hv h ↦
    (suppC_nonempty hk P Φ hP hΦ v hv).ne_empty (disjoint_self.1 h)
  intro u hu v hv h
  cases u with
  | inl G =>
    cases v with
    | inl G' =>
      rcases h with e | h
      · rw [← e]
        exact self _ hu
      · intro hd
        have hG := hP G (inl_mem_disjSum.1 hu)
        have hG' := hP G' (inl_mem_disjSum.1 hv)
        refine h fun b hb b' hb' x y hx hy ↦ ?_
        by_contra hc
        have h₁ := (allowed_walls hG b hb).1.config
        have h₂ := (allowed_walls hG' b' hb').1.config
        obtain ⟨z, hz, hz'⟩ := Groups.exists_mem_fat (n := Groups.plaqs) (r := Groups.root k)
          (S := Groups.support) (G := G) (G' := G') hb hb'
          ((Groups.mem_support h₁).2 ((Groups.plaqs_ne_zero h₁).1 hx))
          ((Groups.mem_support h₂).2 ((Groups.plaqs_ne_zero h₂).1 hy)) (not_lt.1 hc)
        exact disjoint_left.1 hd hz hz'
    | inr F => exact fun hd ↦ feet F G h hd.symm
  | inr F =>
    cases v with
    | inl G => exact feet F G h
    | inr F' =>
      have e : F = F' := h
      rw [← e]
      exact self _ hu

theorem abs_vw_le (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S)
    (hβ : 64 * ((k + 1 : ℕ) : ℝ) ≤ β)
    (hDC : ∀ G ∈ pool g Q H M b₀ S, |∑ F ∈ Phi Q H, DC H Q β F G| ≤ (groupExcess G : ℝ))
    (hrest : ∀ n : ℕ, 1 ≤ n →
      2 * (4 * n * footB k β n ((n + 4) ^ k)) ≤ Real.exp (-(β / 8) * n) ∧
        4 * n * footB k β n ((n + 4) ^ k) ≤ 1) :
    ∀ A ∈ polyC g Q H M b₀ S, ∀ v ∈ A,
      |vw Meets (act (Phi Q H) (zC β) (DC H Q β)) (PolymerGas.Interaction.rest (fC H Q β b₀ S) (DC H Q β)) A v| ≤
        rhoC β v := by
  intro A hA v hv
  obtain ⟨hsub, -, -, hval⟩ := mem_polys.1 hA
  cases v with
  | inl G =>
    have hG : G ∈ pool g Q H M b₀ S := inl_mem_disjSum.1 (hsub hv)
    change |zC β G * Real.exp (-∑ F ∈ Phi Q H, DC H Q β F G)| ≤
      Real.exp (-((β - 1) * (groupExcess G : ℝ)))
    unfold zC
    rw [← Real.exp_add, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    have h₁ := (abs_le.1 (hDC G hG)).1
    linarith
  | inr F =>
    have hF : F ∈ Phi Q H := inr_mem_disjSum.1 (hsub hv)
    obtain ⟨-, hne, hlink⟩ := mem_filter.1 hF
    obtain ⟨T, hT⟩ : ∃ T, T = A.toLeft.filter (fun G ↦ Meets F G) := ⟨_, rfl⟩
    have hsubP : T ⊆ pool g Q H M b₀ S := fun G hG ↦ by
      rw [hT] at hG
      exact inl_mem_disjSum.1 (hsub (mem_toLeft.1 (mem_filter.1 hG).1))
    have hspread : Spread Close T := fun G hG G' hG' hne ↦ by
      rw [hT] at hG hG'
      exact hval.1 G (mem_filter.1 hG).1 G' (mem_filter.1 hG').1 hne
    have hm : ∀ G ∈ T, Meets F G := fun G hG ↦ by
      rw [hT] at hG
      exact (mem_filter.1 hG).2
    have hadm : Admissible Q M b₀ S T := (admissible_iff hk h).2 ⟨hsubP, hspread⟩
    have hadm₀ : Admissible Q M (flatB : Cell k → Col) ∅ T := by
      refine ⟨hadm.allowed, hadm.apart, fun G _ a ha b _ u u' hu _ ↦ ?_⟩
      rcases mem_insert.1 ha with e | e
      · rw [e, plaqs_flatB] at hu
        exact absurd rfl hu
      · exact absurd e (notMem_empty a)
    have h₁ := abs_rem_le hk h hadm hadm₀ hβ hlink hne hm
    have h₂ := hrest F.card hne.card_pos
    change |PolymerGas.Interaction.rest (fC H Q β b₀ S) (DC H Q β) F (A.toLeft.filter fun G ↦ Meets F G)| ≤
      Real.exp (-(β / 8) * F.card)
    rw [← hT]
    unfold PolymerGas.Interaction.rest
    refine (Real.abs_exp_sub_one_le ?_).trans ?_
    · rw [abs_neg]
      exact h₁.trans h₂.2
    · rw [abs_neg]
      exact (mul_le_mul_of_nonneg_left h₁ zero_le_two).trans h₂.1

/-- **The expansion converges** for large `β`, in every class. -/
theorem exists_gas (hk : 2 ≤ k) {c : ℝ} (hc : 0 ≤ c) : ∃ β₀ : ℝ,
    64 * ((k + 1 : ℕ) : ℝ) ≤ β₀ ∧ ∀ β ≥ β₀,
    ∀ (g : Cell k → ℤ) (Q : Finset (Site k)) (H L M Rm : ℕ) (b₀ : Cell k → Col)
      (S : Finset (Cell k → Col)), Env g Q H L M Rm b₀ S →
      (∀ W ⊆ polyC g Q H M b₀ S, 0 < Z (Inc Close Meets) (wC H Q β b₀ S) W) ∧
        ∀ x : Site k, ∑ K ∈ (polyC g Q H M b₀ S).powerset.filter (fun K ↦ x ∈ csupp suppC K),
          |cluster (Inc Close Meets) (wC H Q β b₀ S) K| *
            Real.exp (c * (csupp suppC K).card) ≤ 1 := by
  obtain ⟨β₁, h64, hDC⟩ := exists_abs_DC_le (k := k) hk
  obtain ⟨β₂, hrest⟩ := exists_abs_rest_le (k := k) hk
  obtain ⟨β₃, hsum⟩ := exists_sum_le (k := k) hk hc
  refine ⟨max β₁ (max β₂ β₃), h64.trans (le_max_left _ _),
    fun β hβ g Q H L M Rm b₀ S h ↦ ?_⟩
  have h₁ : β₁ ≤ β := (le_max_left _ _).trans hβ
  have h₂ : β₂ ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have h₃ : β₃ ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have hP : ∀ G ∈ pool g Q H M b₀ S, IsAllowed Q M G := fun G hG ↦ allowed_of_pool hk h hG
  have hΦ : ∀ F ∈ Phi Q H, F.Nonempty ∧ FootLinked F := fun F hF ↦ (mem_filter.1 hF).2
  exact gas_expansion (P := pool g Q H M b₀ S) (Φ := Phi Q H) (close := Close) (meets := Meets)
    suppC close_symm (act (Phi Q H) (zC β) (DC H Q β)) (PolymerGas.Interaction.rest (fC H Q β b₀ S) (DC H Q β))
    (rhoC β) (fun v ↦ by cases v <;> exact (Real.exp_pos _).le)
    (abs_vw_le hk h (h64.trans h₁) (hDC β h₁ g Q H L M Rm b₀ S h) (hrest β h₂))
    (suppC_nonempty hk _ _ hP fun F hF ↦ (hΦ F hF).1)
    (suppC_meet hk _ _ hP fun F hF ↦ (hΦ F hF).1) hc
    (hsum β h₃ Q M _ _ hP hΦ)

/-- A bound on the terms through a point bounds the terms with a given set. -/
theorem abs_sum_fiber_le {ι X : Type*} [DecidableEq X] (𝒦 : Finset ι) (f : ι → Finset X)
    (a : ι → ℝ) (c : ℝ) {R : Finset X} {x : X} (hx : x ∈ R)
    (h : ∑ K ∈ 𝒦.filter (fun K ↦ x ∈ f K), |a K| * Real.exp (c * (f K).card) ≤ 1) :
    |∑ K ∈ 𝒦.filter (fun K ↦ f K = R), a K| ≤ Real.exp (-c * R.card) := by
  have h₁ : ∑ K ∈ 𝒦.filter (fun K ↦ f K = R), |a K| * Real.exp (c * R.card) =
      ∑ K ∈ 𝒦.filter (fun K ↦ f K = R), |a K| * Real.exp (c * (f K).card) :=
    sum_congr rfl fun K hK ↦ by rw [(mem_filter.1 hK).2]
  have h₂ : 𝒦.filter (fun K ↦ f K = R) ⊆ 𝒦.filter (fun K ↦ x ∈ f K) := by
    intro K hK
    obtain ⟨hK, e⟩ := mem_filter.1 hK
    exact mem_filter.2 ⟨hK, e.symm ▸ hx⟩
  have h₃ := h₁.le.trans ((sum_le_sum_of_subset_of_nonneg h₂ fun _ _ _ ↦
    mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans h)
  rw [← sum_mul] at h₃
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [neg_mul, Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  exact h₃

/-- The clusters with the cells `R` are small. -/
theorem abs_clC_le (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S) {c : ℝ}
    (hgas : ∀ x : Site k,
      ∑ K ∈ (polyC g Q H M b₀ S).powerset.filter (fun K ↦ x ∈ csupp suppC K),
        |cluster (Inc Close Meets) (wC H Q β b₀ S) K| *
          Real.exp (c * (csupp suppC K).card) ≤ 1) (R : Finset (Site k)) :
    |clC g Q H M β b₀ S R| ≤ Real.exp (-c * R.card) := by
  unfold clC
  rcases R.eq_empty_or_nonempty with hR | ⟨x, hx⟩
  · have h0 : ∀ K ∈ (polyC g Q H M b₀ S).powerset.filter (fun K ↦ csupp suppC K = R),
        cluster (Inc Close Meets) (wC H Q β b₀ S) K = 0 := by
      intro K hK
      obtain ⟨hK, e⟩ := mem_filter.1 hK
      have hK0 : K = ∅ := by
        refine eq_empty_of_forall_notMem fun A hA ↦ ?_
        obtain ⟨hsub, hne, -⟩ := mem_polys.1 (mem_powerset.1 hK hA)
        obtain ⟨v, hv⟩ := hne
        obtain ⟨y, hy⟩ := suppC_nonempty (M := M) (Q := Q) hk _ _
          (fun G hG ↦ allowed_of_pool hk h hG) (fun F hF ↦ (mem_filter.1 hF).2.1) v (hsub hv)
        have : y ∈ csupp suppC K := mem_biUnion.2 ⟨A, hA, mem_biUnion.2 ⟨v, hv, hy⟩⟩
        rw [e, hR] at this
        exact notMem_empty _ this
      have h₁ := sum_cluster (Inc Close Meets) (wC H Q β b₀ S)
        (∅ : Finset (Finset (Finset (Cell k → Col) ⊕ Finset (Site k))))
      rw [powerset_empty, sum_singleton] at h₁
      rw [hK0, h₁]
      have h₂ : Z (Inc Close Meets) (wC H Q β b₀ S)
          (∅ : Finset (Finset (Finset (Cell k → Col) ⊕ Finset (Site k)))) = 1 := by
        unfold Z wt
        rw [powerset_empty, sum_singleton]
        split_ifs with hc
        · exact prod_empty
        · exact absurd (fun p hp ↦ absurd hp (notMem_empty p)) hc
      rw [h₂, Real.log_one]
    rw [sum_eq_zero h0, abs_zero]
    exact (Real.exp_pos _).le
  · exact abs_sum_fiber_le (polyC g Q H M b₀ S).powerset (csupp suppC)
      (cluster (Inc Close Meets) (wC H Q β b₀ S)) c hx (hgas x)

/-- The interaction of the special group alone is small. -/
theorem abs_ownC_le (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S)
    (hβ : 64 * ((k + 1 : ℕ) : ℝ) ≤ β) {c : ℝ} (hc : c ≤ β / 4) (R : Finset (Site k)) :
    |ownC Q H β b₀ S R| ≤
      32 * ((k + 1 : ℕ) : ℝ) * 3 ^ k * R.card *
        (1 + ∑ v ∈ grow R, (Groups.load Groups.plaqs (insert b₀ S) v : ℝ)) *
        Real.exp (-c * R.card) := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ v ∈ grow R, Groups.load Groups.plaqs (insert b₀ S) v := ⟨_, rfl⟩
  have e : (∑ v ∈ grow R, (Groups.load Groups.plaqs (insert b₀ S) v : ℝ)) = (m : ℝ) := by
    rw [hm, Nat.cast_sum]
  rw [e]
  unfold ownC
  split_ifs with hR
  swap
  · rw [abs_zero]
    positivity
  have a₁ : |fC H Q β b₀ S R ∅| ≤ footB k β R.card m := by
    refine abs_fC_le hk h (admissible_empty _ _) hβ fun v hv ↦ ?_
    rw [biUnion_empty, union_empty, hm]
    exact single_le_sum (f := fun v ↦ Groups.load Groups.plaqs (insert b₀ S) v)
      (fun _ _ ↦ Nat.zero_le _) hv
  have a₂ : |fC H Q β flatB ∅ R ∅| ≤ footB k β R.card m := by
    refine abs_fC_le hk (flat_env hk h) (admissible_empty _ _) hβ fun v _ ↦ ?_
    rw [biUnion_empty, union_empty]
    refine (load_flat_insert ∅ v).trans ?_
    unfold Groups.load
    rw [sum_empty]
    exact Nat.zero_le _
  rw [abs_neg]
  refine (abs_sub _ _).trans ((add_le_add a₁ a₂).trans ?_)
  have h₁ : Real.exp (-β / 4 * R.card) ≤ Real.exp (-c * R.card) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have e' : footB k β R.card m + footB k β R.card m =
      32 * ((k + 1 : ℕ) : ℝ) * 3 ^ k * R.card * (1 + (m : ℝ)) * Real.exp (-β / 4 * R.card) := by
    unfold footB
    rw [Nat.cast_mul (R.card) (3 ^ k), Nat.cast_pow 3 k, Nat.cast_ofNat]
    ring
  rw [e']
  exact mul_le_mul_of_nonneg_left h₁ (by positivity)

/-- **The law of the special group.**  The sum of the weights of a class is a constant times
`exp (-β m + ∑ R, Θ R)`, with `Θ R` small. -/
theorem exists_theta (hk : 2 ≤ k) {c : ℝ} (hc : 0 ≤ c) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (g : Cell k → ℤ) (Q : Finset (Site k)) (H L M Rm : ℕ) (b₀ : Cell k → Col)
      (S : Finset (Cell k → Col)), Env g Q H L M Rm b₀ S →
      0 < constC (k := k) Q H M β ∧
      (∀ V₀ ∈ stepClass g Q H M b₀ S, stdGroups g V₀ = ∅ →
        ∑ U ∈ stepClass g Q H M b₀ S, stepWeight g β Q H U =
          constC (k := k) Q H M β *
            Real.exp (-β * ((cost (ground g) (cylinder Q H H) V₀ : ℝ) -
                cost (ground g) (cylinder Q H H) ∅) +
              ∑ R ∈ rangeC g Q H M b₀ S, Theta g Q H M β b₀ S R)) ∧
      ∀ R : Finset (Site k), |Theta g Q H M β b₀ S R| ≤
        (2 + 32 * ((k + 1 : ℕ) : ℝ) * 3 ^ k * R.card *
          (1 + ∑ v ∈ grow R, (Groups.load Groups.plaqs (insert b₀ S) v : ℝ))) *
          Real.exp (-c * R.card) := by
  obtain ⟨β₁, h64, hgas⟩ := exists_gas (k := k) hk hc
  refine ⟨max β₁ (4 * c), fun β hβ g Q H L M Rm b₀ S h ↦ ?_⟩
  have hβ₁ : β₁ ≤ β := (le_max_left _ _).trans hβ
  have hβ₂ : 4 * c ≤ β := (le_max_right _ _).trans hβ
  obtain ⟨hZ, hx⟩ := hgas β hβ₁ g Q H L M Rm b₀ S h
  replace hZ := hZ _ Subset.rfl
  obtain ⟨hZ₀, hx₀⟩ := hgas β hβ₁ _ Q H L M 1 _ _ (flat_env hk h)
  replace hZ₀ := hZ₀ _ Subset.rfl
  have hconst : 0 < constC (k := k) Q H M β := mul_pos (Real.exp_pos _) hZ₀
  refine ⟨hconst, fun V₀ hV₀ e₀ ↦ ?_, fun R ↦ ?_⟩
  · have hsum : ∑ R ∈ rangeC g Q H M b₀ S, Theta g Q H M β b₀ S R =
        -∑ F ∈ Phi Q H, (fC H Q β b₀ S F ∅ - fC H Q β flatB ∅ F ∅) +
          Real.log (Z (Inc Close Meets) (wC H Q β b₀ S) (polyC g Q H M b₀ S)) -
          Real.log (Z (Inc Close Meets) (wC H Q β (flatB : Cell k → Col) ∅)
            (polyC (fun _ ↦ 0) Q H M (flatB : Cell k → Col) ∅)) := by
      unfold Theta
      rw [sum_sub_distrib, sum_add_distrib, sum_ownC, sum_clC, sum_clC, sum_cluster,
        sum_cluster]
      · exact subset_union_right
      · exact subset_union_right.trans subset_union_left
      · exact subset_union_left.trans subset_union_left
    rw [sum_stepWeight_eq_Z hk h β hV₀ e₀, hsum]
    unfold constC
    rw [sum_sub_distrib]
    obtain ⟨z, hz⟩ : ∃ z, z = Z (Inc Close Meets) (wC H Q β b₀ S) (polyC g Q H M b₀ S) :=
      ⟨_, rfl⟩
    obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ = Z (Inc Close Meets) (wC H Q β (flatB : Cell k → Col) ∅)
        (polyC (fun _ ↦ 0) Q H M (flatB : Cell k → Col) ∅) := ⟨_, rfl⟩
    rw [← hz] at hZ ⊢
    rw [← hz₀] at hZ₀ ⊢
    obtain ⟨a, ha⟩ : ∃ a, a = ∑ F ∈ Phi Q H, fC H Q β b₀ S F ∅ := ⟨_, rfl⟩
    obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = ∑ F ∈ Phi Q H, fC H Q β (flatB : Cell k → Col) ∅ F ∅ :=
      ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, m = -β * ((cost (ground g) (cylinder Q H H) V₀ : ℝ) -
        cost (ground g) (cylinder Q H H) ∅) := ⟨_, rfl⟩
    rw [← ha, ← ha₀, ← hm]
    have e : m + (-(a - a₀) + Real.log z - Real.log z₀) =
        m + -a + a₀ + Real.log z + -Real.log z₀ := by ring
    rw [e, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_neg (Real.log z₀),
      Real.exp_log hZ, Real.exp_log hZ₀, Real.exp_neg a₀]
    have h₁ := hZ₀.ne'
    have h₂ := (Real.exp_pos a₀).ne'
    field_simp
  · have a₁ := abs_clC_le hk h hx R
    have a₂ := abs_clC_le hk (flat_env hk h) hx₀ R
    have a₃ := abs_ownC_le hk h (h64.trans hβ₁) (c := c) (by linarith) R
    have a₄ := abs_sub (ownC Q H β b₀ S R + clC g Q H M β b₀ S R)
      (clC (fun _ ↦ 0) Q H M β flatB ∅ R)
    have a₅ := abs_add_le (ownC Q H β b₀ S R) (clC g Q H M β b₀ S R)
    unfold Theta
    nlinarith [a₁, a₂, a₃, a₄, a₅]

/-! ## Locality -/

theorem cluster_congr {P : Type*} [DecidableEq P] (inc : P → P → Prop) [DecidableRel inc]
    {w w' : P → ℝ} {K : Finset P} (h : ∀ A ∈ K, w A = w' A) :
    cluster inc w K = cluster inc w' K := by
  unfold cluster
  refine mob_congr fun X hX ↦ ?_
  have e : Z inc w X = Z inc w' X := by
    unfold Z wt
    refine sum_congr rfl fun Y hY ↦ ?_
    split_ifs
    · exact prod_congr rfl fun A hA ↦ h A (hX (mem_powerset.1 hY hA))
    · rfl
  rw [e]

/-- A polymer stays one if fewer or other particles are permitted, all its own still among
them. -/
theorem mem_polys_of_subset {α φ : Type*} [DecidableEq α] [DecidableEq φ] {P P' : Finset α}
    {Φ Φ' : Finset φ} {close : α → α → Prop} {meets : φ → α → Prop} {A : Finset (α ⊕ φ)}
    (hA : A ∈ polys P Φ close meets) (hsub' : A ⊆ P'.disjSum Φ') :
    A ∈ polys P' Φ' close meets := by
  obtain ⟨-, hne, hlink, hval⟩ := mem_polys.1 hA
  refine mem_polys.2 ⟨hsub', hne, fun B hB hB₁ hB₂ ↦ ?_, hval⟩
  obtain ⟨u, hu, v, hv, huv⟩ := hlink B hB hB₁ hB₂
  refine ⟨u, hu, v, hv, ?_⟩
  have huA := (mem_sdiff.1 hu).1
  have hvA := hB hv
  cases u with
  | inl G =>
    cases v with
    | inl G' =>
      rw [inl_mem_nbr_inl huv]
      exact self_mem_nbr _
    | inr F =>
      exact inr_mem_nbr_inl.2 ⟨inl_mem_disjSum.1 (hsub' huA), inr_mem_disjSum.1 (hsub' hvA),
        (inr_mem_nbr_inl.1 huv).2.2⟩
  | inr F =>
    cases v with
    | inl G =>
      exact inl_mem_nbr_inr.2 ⟨inl_mem_disjSum.1 (hsub' hvA), inr_mem_disjSum.1 (hsub' huA),
        (inl_mem_nbr_inr.1 huv).2.2⟩
    | inr F' =>
      rw [inr_mem_nbr_inr huv]
      exact self_mem_nbr _

theorem vw_inr {α φ : Type*} [DecidableEq α] [DecidableEq φ] (meets : φ → α → Prop)
    (a : α → ℝ) (h : φ → Finset α → ℝ) (B : Finset (α ⊕ φ)) (F : φ) :
    vw meets a h B (.inr F) = h F (B.toLeft.filter fun G ↦ meets F G) := rfl

theorem vw_inl {α φ : Type*} [DecidableEq α] [DecidableEq φ] (meets : φ → α → Prop)
    (a : α → ℝ) (h : φ → Finset α → ℝ) (B : Finset (α ⊕ φ)) (G : α) :
    vw meets a h B (.inl G) = a G := rfl

set_option maxHeartbeats 800000 in
-- the two classes have to be compared polymer by polymer
/-- **`Θ_R` depends only on what the class does near `R`**: on which groups with cells in `R` are
permitted, and on the interactions with feet inside `R`. -/
theorem theta_congr (hk : 2 ≤ k) (h : Env g Q H L M Rm b₀ S) (h' : Env g' Q H L M Rm b₀' S')
    (β : ℝ) (R : Finset (Site k))
    (h0 : R ∈ Phi Q H → fC H Q β b₀ S R ∅ = fC H Q β b₀' S' R ∅)
    (h1 : ∀ G, IsAllowed Q M G →
      Groups.fat Groups.plaqs (Groups.root k) Groups.support G ⊆ R →
      (Groups.FarApart Groups.plaqs (Groups.root k) (insert b₀ S) G ↔
        Groups.FarApart Groups.plaqs (Groups.root k) (insert b₀' S') G))
    (h2 : ∀ F ∈ Phi Q H, F ⊆ R → ∀ T, Admissible Q M b₀ S T → Admissible Q M b₀' S' T →
      (∀ G ∈ T, Meets F G) →
      fC H Q β b₀ S F T - fC H Q β b₀ S F ∅ = fC H Q β b₀' S' F T - fC H Q β b₀' S' F ∅) :
    Theta g Q H M β b₀ S R = Theta g' Q H M β b₀' S' R := by
  -- a polymer of one class with cells in `R` is one of the other
  have mono : ∀ (g₁ g₂ : Cell k → ℤ) (c₁ c₂ : Cell k → Col) (W₁ W₂ : Finset (Cell k → Col)),
      Env g₁ Q H L M Rm c₁ W₁ → Env g₂ Q H L M Rm c₂ W₂ →
      (∀ G, IsAllowed Q M G →
        Groups.fat Groups.plaqs (Groups.root k) Groups.support G ⊆ R →
        Groups.FarApart Groups.plaqs (Groups.root k) (insert c₁ W₁) G →
        Groups.FarApart Groups.plaqs (Groups.root k) (insert c₂ W₂) G) →
      ∀ A ∈ polyC g₁ Q H M c₁ W₁, psupp suppC A ⊆ R → A ∈ polyC g₂ Q H M c₂ W₂ := by
    intro g₁ g₂ c₁ c₂ W₁ W₂ e₁ e₂ hf A hA hR
    refine mem_polys_of_subset hA fun v hv ↦ ?_
    have hsub := (mem_polys.1 hA).1
    cases v with
    | inl G =>
      have hG := (mem_pool_iff hk e₁).1 (inl_mem_disjSum.1 (hsub hv))
      have hfat : Groups.fat Groups.plaqs (Groups.root k) Groups.support G ⊆ R :=
        fun y hy ↦ hR (mem_biUnion.2 ⟨_, hv, hy⟩)
      exact inl_mem_disjSum.2 ((mem_pool_iff hk e₂).2 ⟨hG.1, hf G hG.1 hfat hG.2⟩)
    | inr F => exact inr_mem_disjSum.2 (inr_mem_disjSum.1 (hsub hv))
  have h1' : ∀ G, IsAllowed Q M G →
      Groups.fat Groups.plaqs (Groups.root k) Groups.support G ⊆ R →
      Groups.FarApart Groups.plaqs (Groups.root k) (insert b₀' S') G →
      Groups.FarApart Groups.plaqs (Groups.root k) (insert b₀ S) G :=
    fun G hG hR ↦ (h1 G hG hR).2
  have h1'' : ∀ G, IsAllowed Q M G →
      Groups.fat Groups.plaqs (Groups.root k) Groups.support G ⊆ R →
      Groups.FarApart Groups.plaqs (Groups.root k) (insert b₀ S) G →
      Groups.FarApart Groups.plaqs (Groups.root k) (insert b₀' S') G :=
    fun G hG hR ↦ (h1 G hG hR).1
  have psub : ∀ K : Finset (Finset (Finset (Cell k → Col) ⊕ Finset (Site k))),
      csupp suppC K = R → ∀ A ∈ K, psupp suppC A ⊆ R := by
    intro K e A hA y hy
    rw [← e]
    exact mem_biUnion.2 ⟨A, hA, hy⟩
  have esets : (polyC g Q H M b₀ S).powerset.filter (fun K ↦ csupp suppC K = R) =
      (polyC g' Q H M b₀' S').powerset.filter (fun K ↦ csupp suppC K = R) := by
    ext K
    simp only [mem_filter, mem_powerset]
    refine and_congr_left fun e ↦ ⟨fun hK A hA ↦ ?_, fun hK A hA ↦ ?_⟩
    · exact mono g g' b₀ b₀' S S' h h' h1'' A (hK hA) (psub K e A hA)
    · exact mono g' g b₀' b₀ S' S h' h h1' A (hK hA) (psub K e A hA)
  have ecl : clC g Q H M β b₀ S R = clC g' Q H M β b₀' S' R := by
    unfold clC
    rw [← esets]
    refine sum_congr rfl fun K hK ↦ cluster_congr _ fun A hA ↦ ?_
    obtain ⟨hK, e⟩ := mem_filter.1 hK
    have hA₁ := mem_powerset.1 hK hA
    have hA₂ := mono g g' b₀ b₀' S S' h h' h1'' A hA₁ (psub K e A hA)
    obtain ⟨hsub, -, -, hval⟩ := mem_polys.1 hA₁
    obtain ⟨hsub', -, -, -⟩ := mem_polys.1 hA₂
    unfold wC wgt
    refine prod_congr rfl fun v hv ↦ ?_
    cases v with
    | inl G => rw [vw_inl, vw_inl]
    | inr F =>
      rw [vw_inr, vw_inr]
      have hFR : F ⊆ R := fun y hy ↦ psub K e A hA (mem_biUnion.2 ⟨_, hv, hy⟩)
      have hspread : Spread Close (A.toLeft.filter fun G ↦ Meets F G) :=
        fun G hG G' hG' hne ↦ hval.1 G (mem_filter.1 hG).1 G' (mem_filter.1 hG').1 hne
      have hadm : Admissible Q M b₀ S (A.toLeft.filter fun G ↦ Meets F G) :=
        (admissible_iff hk h).2 ⟨fun G hG ↦
          inl_mem_disjSum.1 (hsub (mem_toLeft.1 (mem_filter.1 hG).1)), hspread⟩
      have hadm' : Admissible Q M b₀' S' (A.toLeft.filter fun G ↦ Meets F G) :=
        (admissible_iff hk h').2 ⟨fun G hG ↦
          inl_mem_disjSum.1 (hsub' (mem_toLeft.1 (mem_filter.1 hG).1)), hspread⟩
      have h₃ := h2 F (inr_mem_disjSum.1 (hsub hv)) hFR _ hadm hadm'
        fun G hG ↦ (mem_filter.1 hG).2
      unfold PolymerGas.Interaction.rest
      rw [h₃]
  have eown : ownC Q H β b₀ S R = ownC Q H β b₀' S' R := by
    unfold ownC
    split_ifs with hR
    · rw [h0 hR]
    · rfl
  unfold Theta
  rw [ecl, eown]

/-- `Θ_R` vanishes if near `R` the class does what flat ground does. -/
theorem theta_flat (Q : Finset (Site k)) (H M : ℕ) (β : ℝ)
    (R : Finset (Site k)) : Theta (fun _ ↦ 0) Q H M β (flatB : Cell k → Col) ∅ R = 0 := by
  have h : ownC Q H β (flatB : Cell k → Col) ∅ R = 0 := by
    unfold ownC
    split_ifs
    · rw [sub_self, neg_zero]
    · rfl
  unfold Theta
  rw [h, zero_add, sub_self]

end ColdIsing.Stepped
