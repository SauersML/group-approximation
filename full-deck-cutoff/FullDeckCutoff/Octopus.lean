/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This file is a part of `PaperLib/Probability/InteractingParticleSystem/OctopusInequality.lean` of the repository
google-deepmind/formal-papers. Changes: only the lemmas that the octopus inequality needs are kept, the namespace is
different, and the last theorem `octopus_sum_erase` has a new proof that does not use unordered pairs.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.Tactic.Positivity

/-!
# The octopus inequality

The inequality of Caputo, Liggett and Richthammer (2010) for orthogonal representations of the symmetric group: the
energy of a star is at least the energy of the network that remains when its centre is removed.
-/

@[expose] public section


set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace FullDeckCutoff.OctopusInequality

private lemma viaEmbeddingHom_swap {α β : Type*} [DecidableEq α] [DecidableEq β]
    (ι : α ↪ β) (u v : α) :
    Equiv.Perm.viaEmbeddingHom ι (Equiv.swap u v) = Equiv.swap (ι u) (ι v) := by
  ext y; rw [Equiv.Perm.viaEmbeddingHom_apply]
  by_cases hy : y ∈ Set.range ι
  · obtain ⟨x, rfl⟩ := hy; rw [Equiv.Perm.viaEmbedding_apply]
    by_cases hxu : x = u
    · subst hxu; simp
    · by_cases hxv : x = v
      · subst hxv; simp
      · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv,
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ hxu (ι.injective h)) (fun h ↦ hxv (ι.injective h))]
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem (e := Equiv.swap u v) (ι := ι) y hy,
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ hy ⟨u, h.symm⟩) (fun h ↦ hy ⟨v, h.symm⟩)]

private lemma injective_vec4 {α : Type*} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective ![a, b, c, d] := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all

private lemma swap_conj_swap_left {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Equiv.swap a b * Equiv.swap a c * Equiv.swap a b = Equiv.swap c b := by
  ext x; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

private lemma swap_comm_of_disjoint {α : Type*} [DecidableEq α] {a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b := by
  ext x; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

private lemma swap_braid {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Equiv.swap a b * Equiv.swap a c * Equiv.swap a b =
      Equiv.swap a c * Equiv.swap a b * Equiv.swap a c := by
  rw [swap_conj_swap_left hab hac hbc, swap_conj_swap_left hac hab hbc.symm, Equiv.swap_comm]

private lemma inner_rep_inv {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : Equiv.Perm V →* (E →ₗ[ℝ] E)) (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ)
    (σ : Equiv.Perm V) (x y : E) : ⟪ρ σ x, y⟫_ℝ = ⟪x, ρ σ⁻¹ y⟫_ℝ := by
  rw [← hρ σ⁻¹ (ρ σ x) y, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
    Module.End.one_apply]

private lemma inner_rep_swap_symm {V E : Type*} [DecidableEq V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ρ : Equiv.Perm V →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ) (u v : V) (x y : E) :
    ⟪ρ (Equiv.swap u v) x, y⟫_ℝ = ⟪x, ρ (Equiv.swap u v) y⟫_ℝ := by
  rw [inner_rep_inv ρ hρ, Equiv.swap_inv]

private lemma inner_one_sub_swap_eq_half_norm_sq {V E : Type*} [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : Equiv.Perm V →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ) (u v : V) (x : E) :
    ⟪x, (1 - ρ (Equiv.swap u v)) x⟫_ℝ = (1 / 2 : ℝ) * ‖x - ρ (Equiv.swap u v) x‖ ^ 2 := by
  have hnorm : ‖ρ (Equiv.swap u v) x‖ = ‖x‖ := by
    have h := hρ (Equiv.swap u v) x x
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg x, norm_nonneg (ρ (Equiv.swap u v) x)]
  rw [norm_sub_sq_real, hnorm, LinearMap.sub_apply, Module.End.one_apply, inner_sub_right,
    real_inner_self_eq_norm_sq]; ring

private lemma inner_one_sub_swap_nonneg {V E : Type*} [DecidableEq V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ρ : Equiv.Perm V →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ) (u v : V) (x : E) :
    0 ≤ ⟪x, (1 - ρ (Equiv.swap u v)) x⟫_ℝ := by
  rw [inner_one_sub_swap_eq_half_norm_sq ρ hρ u v x]; positivity

private lemma inner_one_sub_swap_symm {V E : Type*} [DecidableEq V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ρ : Equiv.Perm V →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ) (u v : V) (x y : E) :
    ⟪(1 - ρ (Equiv.swap u v)) x, y⟫_ℝ = ⟪x, (1 - ρ (Equiv.swap u v)) y⟫_ℝ := by
  simp only [LinearMap.sub_apply, Module.End.one_apply, inner_sub_left, inner_sub_right,
    inner_rep_swap_symm ρ hρ u v]

private lemma sum_fin_double_split {m : ℕ} {M : Type*} [AddCommMonoid M] (F : Fin m → Fin m → M) :
    ∑ i : Fin m, ∑ j : Fin m, F i j = (∑ i : Fin m, F i i) +
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), (F i j + F j i) := by
  have hpart : ∀ i : Fin m, ∑ j : Fin m, F i j =
      F i i + (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), F i j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j < i), F i j) := fun i ↦ by
    have h1 : (Finset.univ : Finset (Fin m)) = insert i
        ((Finset.univ.filter (fun j : Fin m ↦ i < j)) ∪
          (Finset.univ.filter (fun j : Fin m ↦ j < i))) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]; rcases lt_trichotomy j i with h | rfl | h <;> tauto
    conv_lhs => rw [h1]
    rw [Finset.sum_insert (by simp), Finset.sum_union
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2), ← add_assoc]
  simp_rw [hpart, Finset.sum_add_distrib]
  have hswap : ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j < i), F i j =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), F j i := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
  rw [hswap, add_assoc]

/-! #### The four-point group-algebra positivity lemma in `S_4` -/

private def pairClass4 (x : Fin 4) : Bool := decide (x = 0 ∨ x = 3)

private def isH4 (σ : Equiv.Perm (Fin 4)) : Bool :=
  decide (∃ b : Bool, ∀ x : Fin 4, pairClass4 (σ x) = xor b (pairClass4 x))

private def H4 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ | isH4 σ = true}
  one_mem' := by
    change isH4 1 = true; rw [isH4, decide_eq_true_eq]; exact ⟨false, fun x ↦ by simp⟩
  mul_mem' {σ τ} hσ hτ := by
    change isH4 (σ * τ) = true; change isH4 σ = true at hσ; change isH4 τ = true at hτ
    rw [isH4, decide_eq_true_eq] at hσ hτ ⊢; obtain ⟨b₁, hb₁⟩ := hσ; obtain ⟨b₂, hb₂⟩ := hτ
    exact ⟨xor b₁ b₂, fun x ↦ by rw [Equiv.Perm.mul_apply, hb₁, hb₂, Bool.xor_assoc]⟩
  inv_mem' {σ} hσ := by
    change isH4 σ⁻¹ = true; change isH4 σ = true at hσ; rw [isH4, decide_eq_true_eq] at hσ ⊢
    obtain ⟨b, hb⟩ := hσ; refine ⟨b, fun x ↦ ?_⟩
    have h := hb (σ⁻¹ x); rw [show σ (σ⁻¹ x) = x from Equiv.apply_symm_apply σ x] at h
    rw [h]; cases b <;> cases pairClass4 (σ⁻¹ x) <;> rfl

private lemma card_filter_H4 :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) ↦ isH4 σ = true)).card = 8 := by decide

private lemma card_perm_fin4 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
  rw [Fintype.card_perm, Fintype.card_fin]; decide

private def perm4Eq (σ g : Equiv.Perm (Fin 4)) : Bool :=
  (σ 0 == g 0) && (σ 1 == g 1) && (σ 2 == g 2) && (σ 3 == g 3)

private lemma perm4Eq_eq_true_iff (σ g : Equiv.Perm (Fin 4)) : perm4Eq σ g = true ↔ σ = g := by
  constructor
  · intro h; ext x; simp only [perm4Eq, Bool.and_eq_true, beq_iff_eq] at h; fin_cases x <;> tauto
  · rintro rfl; simp [perm4Eq]

private def coeffD4Z (σ : Equiv.Perm (Fin 4)) : ℤ :=
  let t03 : Equiv.Perm (Fin 4) := Equiv.swap 0 3; let t01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let t02 : Equiv.Perm (Fin 4) := Equiv.swap 0 2; let t12 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  let term (g : Equiv.Perm (Fin 4)) : ℤ :=
    (if perm4Eq σ g then 1 else 0) + (if perm4Eq σ (t03 * g) then 1 else 0) +
      (if perm4Eq σ (g * t03) then 1 else 0) + (if perm4Eq σ (t03 * g * t03) then 1 else 0)
  term 1 + term t12 - term t01 - term t02 - term (t01 * t02) - term (t02 * t01) +
    term (t01 * t03 * t02) + term (t02 * t03 * t01)

private lemma coeffD4Z_eq_isH4 :
    ∀ σ : Equiv.Perm (Fin 4), coeffD4Z σ = if isH4 σ then 2 else -1 := by decide

private lemma subgroup_avg_props {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (τ : Equiv.Perm V →* (E →ₗ[ℝ] E)) (hτ : ∀ σ x y, ⟪τ σ x, τ σ y⟫_ℝ = ⟪x, y⟫_ℝ)
    (p : Equiv.Perm V → Bool) (hinv : ∀ σ, p σ = true → p σ⁻¹ = true)
    (hmul : ∀ σ τ, p σ = true → p τ = true → p (σ * τ) = true) (r : ℝ) :
    let Q : E →ₗ[ℝ] E := r • ∑ σ ∈ Finset.univ.filter (fun σ ↦ p σ = true), τ σ
    (∀ x y : E, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ) ∧ (∀ g, p g = true → τ g * Q = Q) := by
  intro Q; constructor
  · intro x y
    simp only [Q, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_left, inner_smul_right,
      sum_inner, inner_sum, conj_trivial]
    congr 1; refine Finset.sum_bij (fun σ _ ↦ σ⁻¹)
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinv σ (Finset.mem_filter.mp hσ).2⟩)
      (fun _ _ _ _ h ↦ inv_injective h)
      (fun σ hσ ↦ ⟨σ⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hinv σ (Finset.mem_filter.mp hσ).2⟩, inv_inv σ⟩) (fun σ _ ↦ inner_rep_inv τ hτ σ x y)
  · intro g hg
    simp only [Q, Algebra.mul_smul_comm, Finset.mul_sum]; congr 1
    refine Finset.sum_bij (fun σ _ ↦ g * σ)
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hmul g σ hg (Finset.mem_filter.mp hσ).2⟩) (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun σ hσ ↦ ⟨g⁻¹ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hmul g⁻¹ σ (hinv g hg) (Finset.mem_filter.mp hσ).2⟩, by simp⟩)
      (fun σ _ ↦ (map_mul τ g σ).symm)

private lemma four_point_D_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (τ : Equiv.Perm (Fin 4) →* (E →ₗ[ℝ] E))
    (hτ : ∀ σ x y, ⟪τ σ x, τ σ y⟫_ℝ = ⟪x, y⟫_ℝ) (w : E) :
    let t03 := τ (Equiv.swap 0 3); let t01 := τ (Equiv.swap 0 1)
    let t02 := τ (Equiv.swap 0 2); let t12 := τ (Equiv.swap 1 2)
    let pPos := (1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) + t03)
    let pNeg := (1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) - t03)
    let D := pPos * ((1 - t01) + (1 - t02) - (1 - t12)) * pPos -
      (2 : ℝ) • (pPos * t01 * pNeg * t02 * pPos + pPos * t02 * pNeg * t01 * pPos)
    0 ≤ ⟪w, D w⟫_ℝ := by
  intro t03 t01 t02 t12 pPos pNeg D
  let s03 : Equiv.Perm (Fin 4) := Equiv.swap 0 3; let s01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let s02 : Equiv.Perm (Fin 4) := Equiv.swap 0 2; let s12 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  have hp_conj : ∀ g : Equiv.Perm (Fin 4), pPos * τ g * pPos =
      ∑ σ : Equiv.Perm (Fin 4), ((1 / 4 : ℝ) * (((if perm4Eq σ g then (1 : ℤ) else 0) +
        (if perm4Eq σ (s03 * g) then 1 else 0) + (if perm4Eq σ (g * s03) then 1 else 0) +
        (if perm4Eq σ (s03 * g * s03) then 1 else 0) : ℤ) : ℝ)) • τ σ := fun g ↦ by
    have hsum : ∀ a : Equiv.Perm (Fin 4),
        ∑ σ : Equiv.Perm (Fin 4), ((1 / 4 : ℝ) * (if σ = a then 1 else 0)) • τ σ =
          (1 / 4 : ℝ) • τ a := fun a ↦ by
      rw [Finset.sum_eq_single a (fun _ _ hσ ↦ by simp [hσ]) (fun h ↦ absurd (Finset.mem_univ a) h)]
      simp
    simp only [Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, perm4Eq_eq_true_iff,
      mul_add, add_smul, Finset.sum_add_distrib, hsum, pPos, t03, s03, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_add, add_mul, mul_add, one_mul, mul_one, map_mul, smul_smul]
    norm_num; abel
  have hD_expand : D = pPos * τ 1 * pPos + pPos * τ s12 * pPos - pPos * τ s01 * pPos -
      pPos * τ s02 * pPos - pPos * τ (s01 * s02) * pPos - pPos * τ (s02 * s01) * pPos +
      pPos * τ (s01 * s03 * s02) * pPos + pPos * τ (s02 * s03 * s01) * pPos := by
    have hterm : ∀ a b : Equiv.Perm (Fin 4), (2 : ℝ) • (pPos * τ a * pNeg * τ b * pPos) =
        pPos * τ (a * b) * pPos - pPos * τ (a * s03 * b) * pPos := fun a b ↦ by
      calc (2 : ℝ) • (pPos * τ a * pNeg * τ b * pPos)
          = pPos * τ a * ((2 : ℝ) • pNeg) * τ b * pPos := by
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        _ = pPos * τ a * (1 - t03) * τ b * pPos := by
            rw [show (2 : ℝ) • pNeg = 1 - t03 by simp only [pNeg, smul_smul]; norm_num]
        _ = pPos * τ (a * b) * pPos - pPos * τ (a * s03 * b) * pPos := by
            simp only [t03, s03, map_mul]; noncomm_ring
    dsimp only [D]; rw [smul_add, hterm s01 s02, hterm s02 s01,
      show (1 : E →ₗ[ℝ] E) - t01 + (1 - t02) - (1 - t12) = 1 + t12 - t01 - t02 by abel, map_one]
    simp only [t01, t02, t12, s01, s02, s12]; noncomm_ring
  have hD_sum : D = ∑ σ : Equiv.Perm (Fin 4), ((1 / 4 : ℝ) * (coeffD4Z σ : ℝ)) • τ σ := by
    rw [hD_expand, hp_conj 1, hp_conj s12, hp_conj s01, hp_conj s02, hp_conj (s01 * s02),
      hp_conj (s02 * s01), hp_conj (s01 * s03 * s02), hp_conj (s02 * s03 * s01)]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← add_smul, ← sub_smul]
    refine Finset.sum_congr rfl fun σ _ ↦ congrArg (· • τ σ) ?_
    simp only [coeffD4Z, s03, s01, s02, s12, Int.cast_add, Int.cast_sub]; ring
  set qH : E →ₗ[ℝ] E := (1 / 8 : ℝ) • ∑ σ ∈ Finset.univ.filter (fun σ ↦ isH4 σ = true), τ σ
  set qG : E →ₗ[ℝ] E := (1 / 24 : ℝ) • ∑ σ ∈ Finset.univ.filter (fun _ ↦ true = true), τ σ
  obtain ⟨hqH_symm, hqH_mul⟩ := subgroup_avg_props τ hτ isH4 (fun _ h ↦ H4.inv_mem h)
    (fun _ _ h₁ h₂ ↦ H4.mul_mem h₁ h₂) (1 / 8)
  obtain ⟨hqG_symm, hqG_mul⟩ := subgroup_avg_props τ hτ (fun _ ↦ true) (fun _ _ ↦ rfl)
    (fun _ _ _ _ ↦ rfl) (1 / 24)
  have hqH_symm' : ∀ x y : E, ⟪qH x, y⟫_ℝ = ⟪x, qH y⟫_ℝ := hqH_symm
  have hqH_mul' : ∀ g, isH4 g = true → τ g * qH = qH := hqH_mul
  have hqG_symm' : ∀ x y : E, ⟪qG x, y⟫_ℝ = ⟪x, qG y⟫_ℝ := hqG_symm
  have hqG_mul' : ∀ g, τ g * qG = qG := fun g ↦ hqG_mul g rfl
  have hD_eq : D = (6 : ℝ) • (qH - qG) := by
    rw [hD_sum]
    have hqH : qH = ∑ σ : Equiv.Perm (Fin 4), (if isH4 σ = true then (1 / 8 : ℝ) else 0) • τ σ := by
      dsimp only [qH]; rw [Finset.smul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun σ _ ↦ by split_ifs <;> simp
    have hqG : qG = ∑ σ : Equiv.Perm (Fin 4), (1 / 24 : ℝ) • τ σ := by
      dsimp only [qG]; simp [Finset.smul_sum]
    rw [hqH, hqG, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [coeffD4Z_eq_isH4 σ, ← sub_smul, smul_smul]; congr 1; cases isH4 σ <;> norm_num
  have hqH_sq : qH * qH = qH := by
    conv_lhs => rw [show qH = (1 / 8 : ℝ) • ∑ σ ∈ Finset.univ.filter (fun σ ↦ isH4 σ = true), τ σ
      from rfl]
    rw [Algebra.smul_mul_assoc, Finset.sum_mul,
      Finset.sum_congr rfl fun σ hσ ↦ hqH_mul' σ (Finset.mem_filter.mp hσ).2,
      Finset.sum_const, card_filter_H4, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
  have hqH_qG : qH * qG = qG := by
    conv_lhs => rw [show qH = (1 / 8 : ℝ) • ∑ σ ∈ Finset.univ.filter (fun σ ↦ isH4 σ = true), τ σ
      from rfl]
    rw [Algebra.smul_mul_assoc, Finset.sum_mul, Finset.sum_congr rfl fun σ _ ↦ hqG_mul' σ,
      Finset.sum_const, card_filter_H4, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
  have hqG_sq : qG * qG = qG := by
    conv_lhs => rw [show qG = (1 / 24 : ℝ) • ∑ σ ∈ Finset.univ.filter (fun _ ↦ true = true), τ σ
      from rfl]
    rw [Algebra.smul_mul_assoc, Finset.sum_mul, Finset.sum_congr rfl fun σ _ ↦ hqG_mul' σ,
      Finset.sum_const, show (Finset.univ.filter (fun _ : Equiv.Perm (Fin 4) ↦ true = true)).card
        = 24 by simpa using card_perm_fin4, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
  have hqG_qH : qG * qH = qG := by
    ext x; refine ext_inner_right ℝ fun y ↦ ?_
    rw [Module.End.mul_apply, hqG_symm', hqH_symm', ← Module.End.mul_apply, hqH_qG, ← hqG_symm']
  have hproj : (qH - qG) * (qH - qG) = qH - qG := by
    rw [mul_sub, sub_mul, sub_mul, hqH_sq, hqH_qG, hqG_qH, hqG_sq]; abel
  have hsymm : ∀ x y : E, ⟪(qH - qG) x, y⟫_ℝ = ⟪x, (qH - qG) y⟫_ℝ := fun x y ↦ by
    simp only [LinearMap.sub_apply, inner_sub_left, inner_sub_right, hqH_symm', hqG_symm']
  rw [hD_eq, LinearMap.smul_apply, inner_smul_right,
    show ⟪w, (qH - qG) w⟫_ℝ = ‖(qH - qG) w‖ ^ 2 by
      rw [← real_inner_self_eq_norm_sq, hsymm, ← Module.End.mul_apply, hproj]]
  positivity

/-! #### Inductive-step algebraic helpers for the octopus inequality -/

private lemma proj_identities {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T pPos pNeg : E →ₗ[ℝ] E} (hT_sq : T * T = 1) (hT_symm : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hpPos : pPos = (1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) + T))
    (hpNeg : pNeg = (1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) - T)) :
    pPos + pNeg = 1 ∧ pPos * pPos = pPos ∧ pNeg * pNeg = pNeg ∧ pPos * pNeg = 0 ∧
      pNeg * pPos = 0 ∧ pPos * T = pPos ∧ T * pPos = pPos ∧ T * pNeg = -pNeg ∧
      (∀ x y, ⟪pPos x, y⟫_ℝ = ⟪x, pPos y⟫_ℝ) ∧ (∀ x y, ⟪pNeg x, y⟫_ℝ = ⟪x, pNeg y⟫_ℝ) := by
  subst hpPos hpNeg
  have hTT : ∀ x : E, T (T x) = x := fun x ↦ by
    simpa [Module.End.mul_apply, Module.End.one_apply] using LinearMap.congr_fun hT_sq x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  all_goals first
    | (ext x; simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.zero_apply, Module.End.one_apply,
        map_smul, map_add, map_sub, hTT]; module)
    | simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, Module.End.one_apply,
        inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, conj_trivial, hT_symm]

private lemma octopus_stepA_quad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A T O : E →ₗ[ℝ] E} {C' cLast C : ℝ}
    (hC' : 0 < C') (hcLast : 0 < cLast) (hC_eq : C = C' + cLast)
    (hT_sq : T * T = 1) (hT_symm : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hA_symm : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (hO_id : O = A + cLast • (1 - T) - (cLast / C) • (T * A * T)) (v : E) :
    let pPos : E →ₗ[ℝ] E := (1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) + T)
    let pNeg : E →ₗ[ℝ] E := (1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) - T)
    let M : E →ₗ[ℝ] E := pPos * A * pPos + pPos * A * pNeg + pNeg * A * pPos + (C' / 2 : ℝ) • pNeg
    let w : E := pPos v + ((C + cLast) / C') • pNeg v
    ⟪v, O v⟫_ℝ = (C' ^ 3 / (C * (C + cLast) ^ 2)) * ⟪w, A w⟫_ℝ +
        (4 * cLast * C' / (C + cLast) ^ 2) * ⟪w, M w⟫_ℝ := by
  intro pPos pNeg M w
  have hC_pos : 0 < C := by linarith
  have hK_pos : 0 < C + cLast := by linarith
  obtain ⟨hpPos_add_pNeg, hpPos_sq, hpNeg_sq, hpPos_pNeg, hpNeg_pPos, _, hT_pPos, hT_pNeg,
    hpPos_symm, hpNeg_symm⟩ := proj_identities (pPos := pPos) (pNeg := pNeg) hT_sq hT_symm rfl rfl
  let vp : E := pPos v; let vm : E := pNeg v; let lam : ℝ := (C + cLast) / C'
  have hvp_add_vm : vp + vm = v := by
    simpa only [LinearMap.add_apply, Module.End.one_apply] using LinearMap.congr_fun hpPos_add_pNeg v
  have hT_vp : T vp = vp := by change (T * pPos) v = pPos v; rw [hT_pPos]
  have hT_vm : T vm = -vm := by change (T * pNeg) v = -(pNeg v); rw [hT_pNeg]; rfl
  have hpPos_w : pPos w = vp := by
    simp only [w, map_add, map_smul, vp, ← Module.End.mul_apply, hpPos_sq, hpPos_pNeg,
      LinearMap.zero_apply, smul_zero, add_zero]
  have hpNeg_w : pNeg w = lam • vm := by
    simp only [w, map_add, map_smul, vm, lam, ← Module.End.mul_apply, hpNeg_pPos, hpNeg_sq,
      LinearMap.zero_apply, zero_add]
  set α := ⟪vp, A vp⟫_ℝ; set β := ⟪vp, A vm⟫_ℝ; set γ := ⟪vm, A vm⟫_ℝ; set δ := ⟪vm, vm⟫_ℝ
  have hβ' : ⟪vm, A vp⟫_ℝ = β := by rw [← hA_symm, real_inner_comm]
  have hvA : ⟪v, A v⟫_ℝ = α + 2 * β + γ := by
    conv_lhs => rw [← hvp_add_vm]
    simp only [map_add, inner_add_left, inner_add_right, hβ', α, β, γ]; ring
  have hvTAT : ⟪v, (T * A * T) v⟫_ℝ = α - 2 * β + γ := by
    have hTv : T v = vp - vm := by
      conv_lhs => rw [← hvp_add_vm]
      rw [map_add, hT_vp, hT_vm, sub_eq_add_neg]
    change ⟪v, T (A (T v))⟫_ℝ = _
    rw [← hT_symm, hTv, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hβ']; ring
  have hv1T : ⟪v, (1 - T) v⟫_ℝ = 2 * δ := by
    have h1Tv : (1 - T) v = (2 : ℝ) • vm := by
      conv_lhs => rw [← hvp_add_vm]
      simp only [LinearMap.sub_apply, Module.End.one_apply, map_add, hT_vp, hT_vm]; module
    have horth : ⟪vp, vm⟫_ℝ = 0 := by
      change ⟪pPos v, pNeg v⟫_ℝ = 0
      rw [hpPos_symm, ← Module.End.mul_apply, hpPos_pNeg, LinearMap.zero_apply, inner_zero_right]
    rw [h1Tv, inner_smul_right, ← hvp_add_vm, inner_add_left, horth, zero_add]
  have hvO : ⟪v, O v⟫_ℝ = (α + 2 * β + γ) + cLast * (2 * δ) - (cLast / C) * (α - 2 * β + γ) := by
    rw [hO_id, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
      hvA, hv1T, hvTAT]
  have hwA : ⟪w, A w⟫_ℝ = α + 2 * lam * β + lam ^ 2 * γ := by
    change ⟪vp + lam • vm, A (vp + lam • vm)⟫_ℝ = _
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial, hβ', α, β, γ]; ring
  have hwM : ⟪w, M w⟫_ℝ = α + 2 * lam * β + (C' / 2) * lam ^ 2 * δ := by
    have h1 : ⟪w, (pPos * A * pPos) w⟫_ℝ = α := by
      change ⟪w, pPos (A (pPos w))⟫_ℝ = α; rw [← hpPos_symm, hpPos_w]
    have h2 : ⟪w, (pPos * A * pNeg) w⟫_ℝ = lam * β := by
      change ⟪w, pPos (A (pNeg w))⟫_ℝ = lam * β
      rw [← hpPos_symm, hpPos_w, hpNeg_w, map_smul, inner_smul_right]
    have h3 : ⟪w, (pNeg * A * pPos) w⟫_ℝ = lam * β := by
      change ⟪w, pNeg (A (pPos w))⟫_ℝ = lam * β
      rw [← hpNeg_symm, hpNeg_w, hpPos_w, inner_smul_left, conj_trivial, hβ']
    have h4 : ⟪w, pNeg w⟫_ℝ = lam ^ 2 * δ := by
      rw [← hpNeg_sq, Module.End.mul_apply, ← hpNeg_symm, hpNeg_w, inner_smul_left,
        inner_smul_right, conj_trivial]; ring
    simp only [M, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
      inner_smul_right, h1, h2, h3, h4]; ring
  rw [hvO, hwA, hwM]; dsimp only [lam]; field_simp [hC'.ne', hC_pos.ne', hK_pos.ne']; rw [hC_eq]
  ring

private lemma octopus_stepB_nonneg {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ρ : Equiv.Perm (Fin (m + 2)) →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ)
    {c' : Fin m → ℝ} (hc' : ∀ i, 0 ≤ c' i) (hC'_pos : 0 < ∑ i : Fin m, c' i) (w : E) :
    let z : Fin (m + 2) := 0; let lLast : Fin (m + 2) := Fin.last (m + 1)
    let leaf : Fin m → Fin (m + 2) := fun i ↦ i.castSucc.succ
    let L : Fin (m + 2) → Fin (m + 2) → (E →ₗ[ℝ] E) := fun a b ↦ 1 - ρ (Equiv.swap a b)
    let T : E →ₗ[ℝ] E := ρ (Equiv.swap z lLast)
    let pPos : E →ₗ[ℝ] E := (1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) + T)
    let pNeg : E →ₗ[ℝ] E := (1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) - T)
    let C' : ℝ := ∑ i : Fin m, c' i
    let A : E →ₗ[ℝ] E := (∑ i : Fin m, c' i • L z (leaf i)) -
      C'⁻¹ • ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        (c' i * c' j) • L (leaf i) (leaf j)
    let M : E →ₗ[ℝ] E := pPos * A * pPos + pPos * A * pNeg + pNeg * A * pPos + (C' / 2 : ℝ) • pNeg
    (∀ x y : E, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) → 0 ≤ ⟪w, M w⟫_ℝ := by
  intro z lLast leaf L T pPos pNeg C' A M hA_symm
  have hC'_ne : C' ≠ 0 := hC'_pos.ne'
  have hT_sq : T * T = 1 := by simp only [T, ← map_mul, Equiv.swap_mul_self, map_one]
  obtain ⟨_, _, hpNeg_sq, hpPos_pNeg, _, hpPos_T, hT_pPos, _, hpPos_symm, hpNeg_symm⟩ :=
    proj_identities (pPos := pPos) (pNeg := pNeg) hT_sq (inner_rep_swap_symm ρ hρ z lLast) rfl rfl
  have hleaf_ne_z : ∀ i : Fin m, leaf i ≠ z := fun i ↦ Fin.succ_ne_zero _
  have hleaf_ne_last : ∀ i : Fin m, leaf i ≠ lLast := fun i h ↦ by
    have hv := congrArg Fin.val h; simp [leaf, lLast] at hv; omega
  have hzl : z ≠ lLast := fun h ↦ by have hv := congrArg Fin.val h; simp [z, lLast] at hv
  have hT_comm_leaf : ∀ i j : Fin m, T * L (leaf i) (leaf j) = L (leaf i) (leaf j) * T := by
    intro i j; have hperm := swap_comm_of_disjoint (hleaf_ne_z i).symm (hleaf_ne_z j).symm
      (hleaf_ne_last i).symm (hleaf_ne_last j).symm
    simp only [L, T, mul_sub, sub_mul, mul_one, one_mul, ← map_mul, hperm]
  let Ti : Fin m → (E →ₗ[ℝ] E) := fun i ↦ ρ (Equiv.swap z (leaf i))
  let S' : E →ₗ[ℝ] E := ∑ i : Fin m, c' i • Ti i
  let B : E →ₗ[ℝ] E := (C' / 2 : ℝ) • pNeg - pNeg * S' * pPos
  let Bs : E →ₗ[ℝ] E := (C' / 2 : ℝ) • pNeg - pPos * S' * pNeg
  have hS'_symm : ∀ x y : E, ⟪S' x, y⟫_ℝ = ⟪x, S' y⟫_ℝ := fun x y ↦ by
    simp only [S', Ti, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, conj_trivial, inner_rep_swap_symm ρ hρ]
  have hB_adj : ∀ x y : E, ⟪Bs x, y⟫_ℝ = ⟪x, B y⟫_ℝ := fun x y ↦ by
    simp only [Bs, B, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
      hpNeg_symm, hpPos_symm, hS'_symm]
  have hpPos_A_pNeg : pPos * A * pNeg = -(pPos * S' * pNeg) := by
    have hleaf_zero : ∀ i j : Fin m, pPos * L (leaf i) (leaf j) * pNeg = 0 := fun i j ↦ by
      have hcomm : pPos * L (leaf i) (leaf j) = L (leaf i) (leaf j) * pPos := by
        simp only [pPos, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, add_mul, mul_add,
          one_mul, mul_one, hT_comm_leaf]
      rw [hcomm, mul_assoc, hpPos_pNeg, mul_zero]
    have hA_alt : A = C' • (1 : E →ₗ[ℝ] E) - S' - C'⁻¹ • ∑ i : Fin m,
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), (c' i * c' j) • L (leaf i) (leaf j) := by
      rw [← show ∑ i : Fin m, c' i • L z (leaf i) = C' • (1 : E →ₗ[ℝ] E) - S' by
        simp only [L, Ti, S', smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, C']]
    rw [hA_alt]; simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Finset.mul_sum, Finset.sum_mul, mul_one, hpPos_pNeg, hleaf_zero, smul_zero,
      Finset.sum_const_zero, sub_zero, zero_sub]
  have hpNeg_A_pPos : pNeg * A * pPos = -(pNeg * S' * pPos) := by
    ext x; refine ext_inner_right ℝ fun y ↦ ?_
    rw [LinearMap.neg_apply, inner_neg_left, Module.End.mul_apply, Module.End.mul_apply,
      Module.End.mul_apply, Module.End.mul_apply, hpNeg_symm, hA_symm, hpPos_symm,
      ← Module.End.mul_apply, ← Module.End.mul_apply, hpPos_A_pNeg, LinearMap.neg_apply,
      inner_neg_right, Module.End.mul_apply, Module.End.mul_apply, ← hpPos_symm, ← hS'_symm, ← hpNeg_symm]
  have hM_sub_BsB : M - (2 / C' : ℝ) • (Bs * B) =
      pPos * A * pPos - (2 / C' : ℝ) • (pPos * S' * pNeg * S' * pPos) := by
    have hmul : Bs * B = ((C' / 2) ^ 2 : ℝ) • pNeg - (C' / 2 : ℝ) • (pNeg * S' * pPos) -
        (C' / 2 : ℝ) • (pPos * S' * pNeg) + pPos * S' * pNeg * S' * pPos := by
      have h1 : pNeg * (pNeg * S' * pPos) = pNeg * S' * pPos := by
        rw [← mul_assoc, ← mul_assoc, hpNeg_sq]
      have h2 : pPos * S' * pNeg * pNeg = pPos * S' * pNeg := by rw [mul_assoc, hpNeg_sq]
      have h3 : pPos * S' * pNeg * (pNeg * S' * pPos) = pPos * S' * pNeg * S' * pPos := by
        calc pPos * S' * pNeg * (pNeg * S' * pPos) = pPos * S' * (pNeg * pNeg) * S' * pPos := by
              noncomm_ring
          _ = pPos * S' * pNeg * S' * pPos := by rw [hpNeg_sq]
      dsimp only [Bs, B]; simp only [sub_mul, mul_sub, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_sub, smul_smul, hpNeg_sq, h1, h2, h3, sq]; abel
    have hBsB : (2 / C' : ℝ) • (Bs * B) = (C' / 2 : ℝ) • pNeg + pNeg * A * pPos + pPos * A * pNeg +
        (2 / C' : ℝ) • (pPos * S' * pNeg * S' * pPos) := by
      rw [hmul, hpPos_A_pNeg, hpNeg_A_pPos]; simp only [smul_add, smul_sub, smul_smul]
      rw [show (2 / C') * (C' / 2) ^ 2 = C' / 2 by field_simp [hC'_ne],
        show (2 / C') * (C' / 2) = 1 by field_simp [hC'_ne], one_smul, one_smul]; abel
    dsimp only [M]; rw [hBsB]; abel
  have hdiag_zero : ∀ i : Fin m,
      pPos * L z (leaf i) * pPos - (2 : ℝ) • (pPos * Ti i * pNeg * Ti i * pPos) = 0 := fun i ↦ by
    have hTi_sq : Ti i * Ti i = 1 := by simp only [Ti, ← map_mul, Equiv.swap_mul_self, map_one]
    have hbraid : Ti i * T * Ti i = T * Ti i * T := by
      simp only [Ti, T, ← map_mul, swap_braid (hleaf_ne_z i).symm hzl (hleaf_ne_last i)]
    have hterm : (2 : ℝ) • (pPos * Ti i * pNeg * Ti i * pPos) = pPos * L z (leaf i) * pPos := by
      calc (2 : ℝ) • (pPos * Ti i * pNeg * Ti i * pPos)
          = pPos * Ti i * ((2 : ℝ) • pNeg) * Ti i * pPos := by
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        _ = pPos * Ti i * (1 - T) * Ti i * pPos := by
            rw [show (2 : ℝ) • pNeg = 1 - T by simp only [pNeg, smul_smul]; norm_num]
        _ = pPos * (Ti i * Ti i) * pPos - pPos * (Ti i * T * Ti i) * pPos := by noncomm_ring
        _ = pPos * 1 * pPos - (pPos * T) * Ti i * (T * pPos) := by rw [hTi_sq, hbraid]; noncomm_ring
        _ = pPos * L z (leaf i) * pPos := by rw [hpPos_T, hT_pPos]; simp only [L, Ti]; noncomm_ring
    rw [hterm, sub_self]
  let Dij : Fin m → Fin m → (E →ₗ[ℝ] E) := fun i j ↦
    pPos * (L z (leaf i) + L z (leaf j) - L (leaf i) (leaf j)) * pPos -
      (2 : ℝ) • (pPos * Ti i * pNeg * Ti j * pPos + pPos * Ti j * pNeg * Ti i * pPos)
  have hM_decomp : C' • (M - (2 / C' : ℝ) • (Bs * B)) =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), (c' i * c' j) • Dij i j := by
    rw [hM_sub_BsB, smul_sub, smul_smul, show C' * (2 / C') = 2 by field_simp [hC'_ne]]
    have hA_exp : C' • (pPos * A * pPos) =
        (∑ i : Fin m, (c' i * c' i) • (pPos * L z (leaf i) * pPos)) +
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
          (c' i * c' j) • (pPos * (L z (leaf i) + L z (leaf j) - L (leaf i) (leaf j)) * pPos) := by
      have h1 : C' • (pPos * A * pPos) =
          (∑ i : Fin m, ∑ j : Fin m, (c' i * c' j) • (pPos * L z (leaf j) * pPos)) -
            ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
              (c' i * c' j) • (pPos * L (leaf i) (leaf j) * pPos) := by
        dsimp only [A]; simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          Finset.mul_sum, Finset.sum_mul, smul_sub, smul_smul, mul_inv_cancel₀ hC'_ne, one_smul]
        congr 1; rw [show C' = ∑ i : Fin m, c' i from rfl, Finset.sum_smul]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
      rw [h1, sum_fin_double_split, add_sub_assoc]; congr 1
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm (c' j) (c' i), ← smul_add, ← smul_sub]; congr 1; noncomm_ring
    have hS_exp : (2 : ℝ) • (pPos * S' * pNeg * S' * pPos) =
        (∑ i : Fin m, (c' i * c' i) • ((2 : ℝ) • (pPos * Ti i * pNeg * Ti i * pPos))) +
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
          (c' i * c' j) • ((2 : ℝ) • (pPos * Ti i * pNeg * Ti j * pPos +
            pPos * Ti j * pNeg * Ti i * pPos)) := by
      have h1 : pPos * S' * pNeg * S' * pPos =
          ∑ i : Fin m, ∑ j : Fin m, (c' i * c' j) • (pPos * Ti i * pNeg * Ti j * pPos) := by
        dsimp only [S']; simp only [Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm]
      rw [h1, sum_fin_double_split, smul_add, Finset.smul_sum, Finset.smul_sum]; congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
      · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (c' j) (c' i), ← smul_add, smul_comm]
    rw [hA_exp, hS_exp, show ∀ a₁ a₂ b₁ b₂ : E →ₗ[ℝ] E, (a₁ + b₁) - (a₂ + b₂) =
        (a₁ - a₂) + (b₁ - b₂) from fun _ _ _ _ ↦ by abel]
    have hdiag_sum : (∑ i : Fin m, (c' i * c' i) • (pPos * L z (leaf i) * pPos)) -
        (∑ i : Fin m, (c' i * c' i) • ((2 : ℝ) • (pPos * Ti i * pNeg * Ti i * pPos))) = 0 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [← smul_sub, hdiag_zero i, smul_zero]
    rw [hdiag_sum, zero_add]; simp only [← Finset.sum_sub_distrib, ← smul_sub, Dij]
  have hDij_nonneg : ∀ i j : Fin m, i < j → 0 ≤ ⟪w, Dij i j w⟫_ℝ := fun i j hij ↦ by
    have hij' : leaf i ≠ leaf j := fun h ↦
      hij.ne (Fin.castSucc_injective m (Fin.succ_injective _ h))
    let ι4 : Fin 4 ↪ Fin (m + 2) := ⟨![z, leaf i, leaf j, lLast], injective_vec4
      (hleaf_ne_z i).symm (hleaf_ne_z j).symm hzl hij' (hleaf_ne_last i) (hleaf_ne_last j)⟩
    let τ4 : Equiv.Perm (Fin 4) →* (E →ₗ[ℝ] E) := ρ.comp (Equiv.Perm.viaEmbeddingHom ι4)
    have h := four_point_D_nonneg τ4 (fun σ x y ↦ hρ _ x y) w
    dsimp only at h
    rw [show τ4 (Equiv.swap 0 3) = T by simp [τ4, viaEmbeddingHom_swap, ι4, T],
      show τ4 (Equiv.swap 0 1) = Ti i by simp [τ4, viaEmbeddingHom_swap, ι4, Ti],
      show τ4 (Equiv.swap 0 2) = Ti j by simp [τ4, viaEmbeddingHom_swap, ι4, Ti],
      show τ4 (Equiv.swap 1 2) = ρ (Equiv.swap (leaf i) (leaf j)) by
        simp [τ4, viaEmbeddingHom_swap, ι4]] at h
    exact h
  have hBsB_nonneg : 0 ≤ ⟪w, (Bs * B) w⟫_ℝ := by
    rw [Module.End.mul_apply, real_inner_comm, hB_adj, real_inner_self_eq_norm_sq]; exact sq_nonneg _
  have hdiff_nonneg : 0 ≤ ⟪w, (M - (2 / C' : ℝ) • (Bs * B)) w⟫_ℝ := by
    have h1 : C' * ⟪w, (M - (2 / C' : ℝ) • (Bs * B)) w⟫_ℝ = ∑ i : Fin m,
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), c' i * c' j * ⟪w, Dij i j w⟫_ℝ := by
      rw [← inner_smul_right, ← LinearMap.smul_apply, hM_decomp]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right]
    have hsum_nn : 0 ≤ ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        c' i * c' j * ⟪w, Dij i j w⟫_ℝ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦
      mul_nonneg (mul_nonneg (hc' i) (hc' j)) (hDij_nonneg i j (Finset.mem_filter.mp hj).2)
    nlinarith
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
    inner_smul_right] at hdiff_nonneg
  linarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC'_pos.le) hBsB_nonneg]

/-- The Caputo–Liggett–Richthammer (2010) octopus inequality on `Fin (m + 1)` in denominator-free
form: for any orthogonal representation $\rho$ of $\mathfrak{S}_{\mathrm{Fin}\,(m + 1)}$ on a real
inner product space $E$ and any nonnegative weights $c \colon \mathrm{Fin}\,m \to [0, \infty)$,
\[
  \sum_{i < j} c_i c_j \langle v, (1 - \rho(i{+}1, j{+}1)) v \rangle
  \le \Bigl(\sum_i c_i\Bigr) \sum_i c_i \langle v, (1 - \rho(0, i{+}1)) v \rangle.
\] -/
theorem octopusInequality_fin {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : Equiv.Perm (Fin (m + 1)) →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ)
    {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i) (v : E) :
    ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        c i * c j * ⟪v, (1 - ρ (Equiv.swap i.succ j.succ)) v⟫_ℝ ≤
      (∑ i : Fin m, c i) *
        ∑ i : Fin m, c i * ⟪v, (1 - ρ (Equiv.swap 0 i.succ)) v⟫_ℝ := by
  induction m generalizing E with
  | zero => simp
  | succ m ih =>
    let c' : Fin m → ℝ := fun i ↦ c i.castSucc; let cLast : ℝ := c (Fin.last m)
    let C' : ℝ := ∑ i : Fin m, c' i; let C : ℝ := ∑ i : Fin (m + 1), c i
    have hC_eq : C = C' + cLast := Fin.sum_univ_castSucc c
    have hc' : ∀ i : Fin m, 0 ≤ c' i := fun i ↦ hc i.castSucc
    have hcLast : 0 ≤ cLast := hc (Fin.last m)
    have hC'_nonneg : 0 ≤ C' := Finset.sum_nonneg fun i _ ↦ hc' i
    let ρ' : Equiv.Perm (Fin (m + 1)) →* (E →ₗ[ℝ] E) :=
      ρ.comp (Equiv.Perm.viaEmbeddingHom Fin.castSuccEmb)
    have hρ'_swap : ∀ u w : Fin (m + 1),
        ρ' (Equiv.swap u w) = ρ (Equiv.swap u.castSucc w.castSucc) := fun u w ↦ by
      simp [ρ', viaEmbeddingHom_swap]
    have hih : ∀ x : E,
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
            c' i * c' j * ⟪x, (1 - ρ (Equiv.swap i.castSucc.succ j.castSucc.succ)) x⟫_ℝ ≤
          C' * ∑ i : Fin m, c' i * ⟪x, (1 - ρ (Equiv.swap 0 i.castSucc.succ)) x⟫_ℝ := fun x ↦ by
      have h := ih ρ' (fun σ a b ↦ hρ _ a b) hc' x
      refine (le_of_eq ?_).trans (h.trans (le_of_eq ?_))
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [hρ'_swap, Fin.succ_castSucc, Fin.succ_castSucc]
      · exact congrArg (C' * ·) (Finset.sum_congr rfl fun i _ ↦ by
          rw [hρ'_swap, Fin.castSucc_zero, Fin.succ_castSucc])
    have hdouble_split :
        ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j),
            c i * c j * ⟪v, (1 - ρ (Equiv.swap i.succ j.succ)) v⟫_ℝ =
          (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
              c' i * c' j * ⟪v, (1 - ρ (Equiv.swap i.castSucc.succ j.castSucc.succ)) v⟫_ℝ) +
            ∑ i : Fin m, c' i * cLast *
              ⟪v, (1 - ρ (Equiv.swap i.castSucc.succ (Fin.last (m + 1)))) v⟫_ℝ := by
      rw [Fin.sum_univ_castSucc, show Finset.univ.filter (fun j : Fin (m + 1) ↦ Fin.last m < j) =
        ∅ by ext j; simp [not_lt.mpr (Fin.le_last j)], Finset.sum_empty, add_zero]
      have hinner : ∀ i : Fin m,
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i.castSucc < j),
              c i.castSucc * c j * ⟪v, (1 - ρ (Equiv.swap i.castSucc.succ j.succ)) v⟫_ℝ =
            (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
                c' i * c' j * ⟪v, (1 - ρ (Equiv.swap i.castSucc.succ j.castSucc.succ)) v⟫_ℝ) +
              c' i * cLast *
                ⟪v, (1 - ρ (Equiv.swap i.castSucc.succ (Fin.last (m + 1)))) v⟫_ℝ := fun i ↦ by
        have hfilt : Finset.univ.filter (fun j : Fin (m + 1) ↦ i.castSucc < j) =
            insert (Fin.last m)
              ((Finset.univ.filter (fun j : Fin m ↦ i < j)).map Fin.castSuccEmb) := by
          ext j; refine Fin.lastCases (by simp [Fin.castSucc_lt_last])
            (fun k ↦ by simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last]) j
        rw [hfilt, Finset.sum_insert (by simp [Fin.castSucc_ne_last]), Finset.sum_map, add_comm]
        simp [c', cLast, Fin.succ_last]
      simp_rw [hinner, Finset.sum_add_distrib]
    have hstar_split : ∑ i : Fin (m + 1), c i * ⟪v, (1 - ρ (Equiv.swap 0 i.succ)) v⟫_ℝ =
        (∑ i : Fin m, c' i * ⟪v, (1 - ρ (Equiv.swap 0 i.castSucc.succ)) v⟫_ℝ) +
          cLast * ⟪v, (1 - ρ (Equiv.swap 0 (Fin.last (m + 1)))) v⟫_ℝ := by
      rw [Fin.sum_univ_castSucc]; simp [c', cLast, Fin.succ_last]
    rcases eq_or_lt_of_le hcLast with hcLast0 | hcLast_pos
    · rw [hdouble_split, hstar_split, show (∑ i : Fin (m + 1), c i) = C' + cLast from hC_eq,
        ← hcLast0, add_zero, zero_mul, add_zero]
      simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero]; exact hih v
    rcases eq_or_lt_of_le hC'_nonneg with hC'0 | hC'_pos
    · have hc'0 : ∀ i : Fin m, c' i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hc' k).mp hC'0.symm i (Finset.mem_univ i)
      rw [hdouble_split, hstar_split, show (∑ i : Fin (m + 1), c i) = C' + cLast from hC_eq,
        ← hC'0, zero_add]; simp only [hc'0, zero_mul, Finset.sum_const_zero, zero_add]
      exact mul_nonneg hcLast (mul_nonneg hcLast (inner_one_sub_swap_nonneg ρ hρ _ _ v))
    have hC_pos : 0 < C := by linarith
    let z : Fin (m + 2) := 0; let lLast : Fin (m + 2) := Fin.last (m + 1)
    let leaf : Fin m → Fin (m + 2) := fun i ↦ i.castSucc.succ
    let L : Fin (m + 2) → Fin (m + 2) → (E →ₗ[ℝ] E) := fun a b ↦ 1 - ρ (Equiv.swap a b)
    let T : E →ₗ[ℝ] E := ρ (Equiv.swap z lLast)
    let A : E →ₗ[ℝ] E := (∑ i : Fin m, c' i • L z (leaf i)) -
      C'⁻¹ • ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        (c' i * c' j) • L (leaf i) (leaf j)
    let O : E →ₗ[ℝ] E := (∑ i : Fin m, c' i • L z (leaf i)) + cLast • L z lLast -
      C⁻¹ • (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        (c' i * c' j) • L (leaf i) (leaf j)) -
      C⁻¹ • ∑ i : Fin m, (c' i * cLast) • L (leaf i) lLast
    suffices hO_nonneg : 0 ≤ ⟪v, O v⟫_ℝ by
      have hOv : ⟪v, O v⟫_ℝ =
          (∑ i : Fin (m + 1), c i * ⟪v, (1 - ρ (Equiv.swap 0 i.succ)) v⟫_ℝ) -
            C⁻¹ * ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j),
              c i * c j * ⟪v, (1 - ρ (Equiv.swap i.succ j.succ)) v⟫_ℝ := by
        rw [hstar_split, hdouble_split]
        simp only [O, L, z, lLast, leaf, LinearMap.sub_apply, LinearMap.add_apply,
          LinearMap.sum_apply, LinearMap.smul_apply, inner_sub_right, inner_add_right,
          inner_sum, inner_smul_right]; ring
      rw [hOv, sub_nonneg, inv_mul_le_iff₀ hC_pos] at hO_nonneg; exact hO_nonneg
    have hT_sq : T * T = 1 := by simp only [T, ← map_mul, Equiv.swap_mul_self, map_one]
    have hleaf_ne_z : ∀ i : Fin m, leaf i ≠ z := fun i ↦ Fin.succ_ne_zero _
    have hleaf_ne_last : ∀ i : Fin m, leaf i ≠ lLast := fun i h ↦ by
      have hv := congrArg Fin.val h; simp [leaf, lLast] at hv; omega
    have hzl : z ≠ lLast := fun h ↦ by have hv := congrArg Fin.val h; simp [z, lLast] at hv
    have hT_conj_star : ∀ i : Fin m, T * L z (leaf i) * T = L (leaf i) lLast := fun i ↦ by
      have hperm := swap_conj_swap_left hzl (hleaf_ne_z i).symm (hleaf_ne_last i).symm
      calc T * L z (leaf i) * T = T * T - T * ρ (Equiv.swap z (leaf i)) * T := by
            simp only [L]; noncomm_ring
        _ = 1 - ρ (Equiv.swap z lLast * Equiv.swap z (leaf i) * Equiv.swap z lLast) := by
            rw [hT_sq]; simp only [T, map_mul]
        _ = L (leaf i) lLast := by rw [hperm]
    have hT_conj_leaf : ∀ i j : Fin m, T * L (leaf i) (leaf j) * T = L (leaf i) (leaf j) := by
      intro i j; have hperm := swap_comm_of_disjoint (hleaf_ne_z i).symm (hleaf_ne_z j).symm
        (hleaf_ne_last i).symm (hleaf_ne_last j).symm
      have hcomm : T * L (leaf i) (leaf j) = L (leaf i) (leaf j) * T := by
        simp only [L, T, mul_sub, sub_mul, mul_one, one_mul, ← map_mul, hperm]
      rw [hcomm, mul_assoc, hT_sq, mul_one]
    have hO_id : O = A + cLast • (1 - T) - (cLast / C) • (T * A * T) := by
      have hTAT : T * A * T = (∑ i : Fin m, c' i • L (leaf i) lLast) - C'⁻¹ • ∑ i : Fin m,
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
            (c' i * c' j) • L (leaf i) (leaf j) := by
        simp only [A, mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          Finset.mul_sum, Finset.sum_mul, hT_conj_star, hT_conj_leaf]
      rw [hTAT]
      set X : E →ₗ[ℝ] E := ∑ i : Fin m, c' i • L z (leaf i)
      set Y : E →ₗ[ℝ] E := ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        (c' i * c' j) • L (leaf i) (leaf j)
      have hZ : (cLast / C) • ∑ i : Fin m, c' i • L (leaf i) lLast =
          C⁻¹ • ∑ i : Fin m, (c' i * cLast) • L (leaf i) lLast := by
        rw [Finset.smul_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, smul_smul]; congr 1; ring
      have hY : C⁻¹ • Y = C'⁻¹ • Y - ((cLast / C) * C'⁻¹) • Y := by
        rw [← sub_smul, show C'⁻¹ - (cLast / C) * C'⁻¹ = C⁻¹ by
          field_simp [hC'_pos.ne', hC_pos.ne']; linarith [hC_eq]]
      change X + cLast • (1 - T) - C⁻¹ • Y - C⁻¹ • ∑ i : Fin m, (c' i * cLast) • L (leaf i) lLast =
        (X - C'⁻¹ • Y) + cLast • (1 - T) -
          (cLast / C) • ((∑ i : Fin m, c' i • L (leaf i) lLast) - C'⁻¹ • Y)
      simp only [smul_sub, smul_smul, hZ, hY]; abel
    have hA_symm : ∀ x y : E, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := fun x y ↦ by
      simp only [A, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, sum_inner, inner_sum,
        conj_trivial]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦
          congrArg (c' i * ·) (inner_one_sub_swap_symm ρ hρ _ _ x y)
      · exact congrArg (C'⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          congrArg ((c' i * c' j) * ·) (inner_one_sub_swap_symm ρ hρ _ _ x y))
    have hA_nonneg : ∀ x : E, 0 ≤ ⟪x, A x⟫_ℝ := fun x ↦ by
      have hAx : ⟪x, A x⟫_ℝ =
          (∑ i : Fin m, c' i * ⟪x, (1 - ρ (Equiv.swap 0 i.castSucc.succ)) x⟫_ℝ) -
          C'⁻¹ * ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
            c' i * c' j * ⟪x, (1 - ρ (Equiv.swap i.castSucc.succ j.castSucc.succ)) x⟫_ℝ := by
        simp only [A, L, z, leaf, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
          inner_sub_right, inner_smul_right, inner_sum]
      rw [hAx, sub_nonneg, inv_mul_le_iff₀ hC'_pos]; exact hih x
    rw [octopus_stepA_quad hC'_pos hcLast_pos hC_eq hT_sq (inner_rep_swap_symm ρ hρ z lLast)
      hA_symm hO_id v]
    have hM_nn := octopus_stepB_nonneg ρ hρ hc' hC'_pos
      (((1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) + T)) v +
        ((C + cLast) / C') • ((1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) - T)) v) hA_symm
    exact add_nonneg (mul_nonneg (div_nonneg (pow_nonneg hC'_pos.le 3)
      (mul_nonneg hC_pos.le (sq_nonneg _))) (hA_nonneg _))
      (mul_nonneg (div_nonneg (by positivity) (sq_nonneg _)) hM_nn)

/-- **The octopus inequality** of Caputo, Liggett and Richthammer for an arbitrary finite set and an arbitrary centre,
with sums over ordered pairs. -/
theorem octopus_sum_erase {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : Equiv.Perm V →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ)
    (v₀ : V) {c : V → ℝ} (hc : ∀ x, x ≠ v₀ → 0 ≤ c x) (v : E) :
    ∑ x ∈ Finset.univ.erase v₀, ∑ y ∈ Finset.univ.erase v₀,
        c x * c y * ⟪v, (1 - ρ (Equiv.swap x y)) v⟫_ℝ ≤
      2 * (∑ x ∈ Finset.univ.erase v₀, c x) *
        ∑ x ∈ Finset.univ.erase v₀, c x * ⟪v, (1 - ρ (Equiv.swap v₀ x)) v⟫_ℝ := by
  set m := Fintype.card {x : V // x ≠ v₀}
  let eSub : Fin m ≃ {x : V // x ≠ v₀} := (Fintype.equivFin {x : V // x ≠ v₀}).symm
  let eV : Fin (m + 1) ≃ V :=
    { toFun := Fin.cases v₀ (fun i ↦ (eSub i).1)
      invFun := fun x ↦ if hx : x = v₀ then 0 else (eSub.symm ⟨x, hx⟩).succ
      left_inv := fun k ↦ Fin.cases (by simp) (fun i ↦ by simp [(eSub i).2]) k
      right_inv := fun x ↦ by by_cases hx : x = v₀ <;> [exact (by subst hx; simp); simp [hx]] }
  have heV0 : eV 0 = v₀ := rfl
  have heVs : ∀ i : Fin m, eV i.succ = (eSub i).1 := fun _ ↦ rfl
  let ρ' : Equiv.Perm (Fin (m + 1)) →* (E →ₗ[ℝ] E) :=
    ρ.comp (Equiv.Perm.viaEmbeddingHom eV.toEmbedding)
  have hρ' : ∀ u w : Fin (m + 1), ρ' (Equiv.swap u w) = ρ (Equiv.swap (eV u) (eV w)) := fun u w ↦ by
    change ρ (Equiv.Perm.viaEmbeddingHom eV.toEmbedding (Equiv.swap u w)) = _
    rw [viaEmbeddingHom_swap]
    rfl
  let c' : Fin m → ℝ := fun i ↦ c (eSub i).1
  have hfin := octopusInequality_fin ρ' (fun σ x y ↦ hρ _ x y) (c := c')
    (fun i ↦ hc (eSub i).1 (eSub i).2) v
  -- sums over the leaves
  have hsum : ∀ F : V → ℝ, ∑ x ∈ Finset.univ.erase v₀, F x = ∑ i : Fin m, F (eSub i).1 := by
    intro F
    rw [Finset.sum_subtype (p := fun x ↦ x ≠ v₀) (Finset.univ.erase v₀) (fun x ↦ by simp) F]
    exact (Fintype.sum_equiv eSub _ _ fun i ↦ rfl).symm
  -- ordered pairs and pairs with `i < j`
  let F : Fin m → Fin m → ℝ := fun i j ↦
    c' i * c' j * ⟪v, (1 - ρ' (Equiv.swap i.succ j.succ)) v⟫_ℝ
  have hF : ∑ i, ∑ j, F i j = 2 * ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), F i j := by
    rw [sum_fin_double_split, Finset.sum_eq_zero, zero_add, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : F j i = F i j := by
        change c' j * c' i * ⟪v, (1 - ρ' (Equiv.swap j.succ i.succ)) v⟫_ℝ =
          c' i * c' j * ⟪v, (1 - ρ' (Equiv.swap i.succ j.succ)) v⟫_ℝ
        rw [Equiv.swap_comm, mul_comm (c' j)]
      rw [h1]; ring
    · intro i _
      change c' i * c' i * ⟪v, (1 - ρ' (Equiv.swap i.succ i.succ)) v⟫_ℝ = 0
      have h1 : Equiv.swap i.succ i.succ = (1 : Equiv.Perm (Fin (m + 1))) := Equiv.swap_self _
      rw [h1, map_one, sub_self, LinearMap.zero_apply, inner_zero_right, mul_zero]
  have hleft : ∑ x ∈ Finset.univ.erase v₀, ∑ y ∈ Finset.univ.erase v₀,
      c x * c y * ⟪v, (1 - ρ (Equiv.swap x y)) v⟫_ℝ = ∑ i, ∑ j, F i j := by
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change _ = c' i * c' j * ⟪v, (1 - ρ' (Equiv.swap i.succ j.succ)) v⟫_ℝ
    rw [hρ', heVs, heVs]
  have hright : ∑ x ∈ Finset.univ.erase v₀, c x * ⟪v, (1 - ρ (Equiv.swap v₀ x)) v⟫_ℝ =
      ∑ i : Fin m, c' i * ⟪v, (1 - ρ' (Equiv.swap 0 i.succ)) v⟫_ℝ := by
    rw [hsum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hρ', heV0, heVs]
  rw [hleft, hF, hright, hsum, mul_assoc]
  exact mul_le_mul_of_nonneg_left hfin (by norm_num)

end FullDeckCutoff.OctopusInequality

end
