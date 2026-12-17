/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.InterfaceLaw

/-!
# Frozen spins far away hardly see the interface

Let `P` be a set of sites far above the interface.  If the spins in `P` are frozen, the contours
that surround a site of `P` are forbidden.  By the cluster expansion this divides the partition
function of the contours by a number that is almost the same for all interfaces: only clusters that
reach from the interface to `P` make a difference, and they are large.

* `linked_of_cluster_ne_zero`: the plaquettes of a cluster form a linked set.
* `log_ratio`: the comparison for two sets of contours, with the geometry as a hypothesis.
* `mass_ratio_up`, `mass_ratio_down`: the weights of the interfaces with and without frozen spins
  are proportional, up to a factor close to one.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.TrueLaw

open Contours LinkedSets

variable {d : ℕ}

/-! ## 1. The cluster expansion for contours -/

section Expansion

/-- The weight of a contour. -/
noncomputable abbrev contourWeight (β : ℝ) (Γ : Finset (Bond d)) : ℝ :=
  Real.exp (-β * Γ.card)

/-- The total number of plaquettes of a set of contours. -/
def size (K : Finset (Finset (Bond d))) : ℕ :=
  ∑ Γ ∈ K, Γ.card

/-- The weights that measure the size of a cluster. -/
noncomputable def sizeWeight (β : ℝ) (K : Finset (Finset (Bond d))) : ℝ :=
  Real.exp ((β - 24 * d) * size K)

variable {C Λ : Finset (Site d)} {β : ℝ}

theorem isWeight_sizeWeight (hβ : 24 * (d : ℝ) ≤ β) :
    PolymerGas.IsWeight (sizeWeight β : Finset (Finset (Bond d)) → ℝ) where
  pos _ := Real.exp_pos _
  empty := by
    unfold sizeWeight size
    rw [Finset.sum_empty, Nat.cast_zero, mul_zero, Real.exp_zero]
  union A B := by
    have h : size (A ∪ B) ≤ size A + size B := by
      have h₁ : ∑ Γ ∈ A ∪ B, Γ.card + ∑ Γ ∈ A ∩ B, Γ.card =
          ∑ Γ ∈ A, Γ.card + ∑ Γ ∈ B, Γ.card := Finset.sum_union_inter
      unfold size
      exact (Nat.le_add_right _ _).trans h₁.le
    have h' : (size (A ∪ B) : ℝ) ≤ size A + size B := by exact_mod_cast h
    unfold sizeWeight
    rw [← Real.exp_add, ← mul_add, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left h' (sub_nonneg.2 hβ)

theorem enlarged_eq (β : ℝ) (Γ : Finset (Bond d)) :
    |contourWeight β Γ| * Real.exp (16 * d * Γ.card) * sizeWeight β {Γ} =
      Real.exp (-(8 * (d : ℝ))) ^ Γ.card := by
  unfold sizeWeight size contourWeight
  rw [Finset.sum_singleton, abs_of_pos (Real.exp_pos _), ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_natCast_mul]
  congr 1
  ring

/-- The clusters that contain a given contour. -/
theorem sum_clusters_le (hd : 2 ≤ d) (hβ : 24 * (d : ℝ) ≤ β) {S : Finset (Finset (Bond d))}
    (hS : ∀ Γ ∈ S, Γ ∈ contours Λ) {Γ : Finset (Bond d)} (hΓ : Γ ∈ S) :
    ∑ K ∈ S.powerset.filter (fun K ↦ Γ ∈ K),
        |PolymerGas.cluster Touch (contourWeight β) K| * sizeWeight β K ≤
      2 * Real.exp (-(8 * (d : ℝ))) ^ Γ.card := by
  have hx := exp_entropy_le d
  have hx₀ : 0 ≤ Real.exp (-(8 * (d : ℝ))) := (Real.exp_pos _).le
  have hhalf : Real.exp (-(8 * (d : ℝ))) ≤ 1 / 2 := by
    have h₁ : (2 : ℝ) ≤ 2 ^ (8 * d) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
        _ ≤ 2 ^ (8 * d) := pow_le_pow_right₀ one_le_two (by omega)
    have h₂ := mul_le_mul_of_nonneg_left h₁ hx₀
    linarith
  have h := (PolymerGas.expansion (inc := Touch) (w := contourWeight β) touch_symm
    (isWeight_sizeWeight hβ) (fun Γ ↦ 16 * d * Γ.card) S (fun Δ hΔ ↦ ?_) fun Δ hΔ ↦ ?_).2 Γ hΓ
  · rwa [enlarged_eq] at h
  · rw [enlarged_eq]
    have hne : Δ.card ≠ 0 := (Finset.card_pos.2 (mem_contours.1 (hS Δ hΔ)).2.1).ne'
    exact (pow_le_of_le_one hx₀ (hhalf.trans (by norm_num)) hne).trans hhalf
  · have h₁ : ((Δ.biUnion near).card : ℝ) ≤ Δ.card * (8 * d) := by
      exact_mod_cast Finset.card_biUnion_le_card_mul Δ near (8 * d) fun b _ ↦ card_near_le b
    have h₂ : 2 * ((Δ.biUnion near).card : ℝ) ≤ 16 * d * Δ.card := by linarith
    have h₃ : ∀ q : Finset (Bond d), 2 * (|contourWeight β q| * Real.exp (16 * d * q.card) *
        sizeWeight β {q}) = 2 * Real.exp (-(8 * (d : ℝ))) ^ q.card := fun q ↦ by rw [enlarged_eq]
    refine (Finset.sum_congr rfl fun q _ ↦ h₃ q).le.trans ?_
    rw [← Finset.mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left (sum_meeting_le (Δ.biUnion near)
      (fun q hq ↦ hS q (Finset.mem_filter.1 hq).1) fun q hq ↦ ?_) zero_le_two) h₂
    obtain ⟨a, ha, b, hb, hab⟩ := (Finset.mem_filter.1 hq).2.2
    exact ⟨b, Finset.mem_biUnion.2 ⟨a, ha, hab⟩, hb⟩

/-- **The plaquettes of a cluster form a linked set.** -/
theorem linked_of_cluster_ne_zero {K : Finset (Finset (Bond d))}
    (hK : ∀ Γ ∈ K, Linked near Γ) (h : PolymerGas.cluster Touch (contourWeight β) K ≠ 0) :
    Linked near (K.biUnion id) := by
  classical
  intro B hB hne hne'
  by_contra hcon
  -- each contour lies in `B` or avoids it
  have hor : ∀ Γ ∈ K, Γ ⊆ B ∨ Disjoint Γ B := by
    intro Γ hΓ
    by_contra h'
    rw [not_or, Finset.not_disjoint_iff] at h'
    obtain ⟨h₁, c, hc, hcB⟩ := h'
    obtain ⟨c', hc', hcB'⟩ := Finset.not_subset.1 h₁
    obtain ⟨a, ha, b, hb, hab⟩ := hK Γ hΓ (Γ ∩ B) Finset.inter_subset_left
      ⟨c, Finset.mem_inter.2 ⟨hc, hcB⟩⟩
      ⟨c', Finset.mem_sdiff.2 ⟨hc', fun h ↦ hcB' (Finset.mem_inter.1 h).2⟩⟩
    have ha' := Finset.mem_sdiff.1 ha
    refine hcon ⟨a, Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2 ⟨Γ, hΓ, ha'.1⟩, fun h ↦ ?_⟩, b,
      (Finset.mem_inter.1 hb).2, hab⟩
    exact ha'.2 (Finset.mem_inter.2 ⟨ha'.1, h⟩)
  obtain ⟨b, hb⟩ := hne
  obtain ⟨c, hc⟩ := hne'
  obtain ⟨Γ, hΓ, hbΓ⟩ := Finset.mem_biUnion.1 (hB hb)
  obtain ⟨Γ', hΓ', hcΓ⟩ := Finset.mem_biUnion.1 (Finset.mem_sdiff.1 hc).1
  have hΓB : Γ ⊆ B := (hor Γ hΓ).resolve_right fun h' ↦ Finset.disjoint_left.1 h' hbΓ hb
  have hΓB' : ¬ Γ' ⊆ B := fun h' ↦ (Finset.mem_sdiff.1 hc).2 (h' hcΓ)
  have e : K.filter (fun Δ ↦ Δ ⊆ B) ∪ K.filter (fun Δ ↦ ¬ Δ ⊆ B) = K :=
    Finset.filter_union_filter_not_eq _ _
  refine h ?_
  rw [← e]
  refine PolymerGas.cluster_eq_zero touch_symm ⟨Γ, Finset.mem_filter.2 ⟨hΓ, hΓB⟩⟩
    ⟨Γ', Finset.mem_filter.2 ⟨hΓ', hΓB'⟩⟩ (Finset.disjoint_filter_filter_not _ _ _)
    (fun p hp q hq hpq ↦ ?_)
    fun X _ ↦ zero_lt_one.trans_le (PolymerGas.one_le_Z (fun _ ↦ (Real.exp_pos _).le) X)
  have hp' := Finset.mem_filter.1 hp
  have hq' := Finset.mem_filter.1 hq
  obtain ⟨a, ha, a', ha', haa⟩ := hpq
  refine hcon ⟨a', Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2 ⟨q, hq'.1, ha'⟩, fun h' ↦ ?_⟩, a,
    hp'.2 ha, near_symm a a' haa⟩
  exact Finset.disjoint_left.1 ((hor q hq'.1).resolve_left hq'.2) ha' h'

end Expansion

/-! ## 2. Two sets of contours -/

section Ratio

variable {C Λ Λ' : Finset (Site d)} {β : ℝ}

open scoped Classical in
/-- **The contours that are in `Λ` but not in `Λ'` hardly see the interface.**  Call the sets of
plaquettes with `G` clear, and let the clear contours in `Λ` be far from the plaquettes with
`g ≠ 0`.  Suppose that each linked set of plaquettes that contains a set that is not clear, whether
a contour or not, and a contour in `Λ` that is not in `Λ'` passes through the height `s` and has at
least `n` elements.  Then the ratio of the partition functions of the contours far from `g` in `Λ`
and in `Λ'` is nearly the same for all `g`. -/
theorem log_ratio (hd : 2 ≤ d) (hΛC : Λ ⊆ C) (hsub : Λ' ⊆ Λ) (hβ : 24 * (d : ℝ) ≤ β) (k : Fin d)
    (s : ℤ) (n : ℕ) {G : Finset (Bond d) → Prop}
    (hcross : ∀ A : Finset (Bond d), Linked near A →
      (∃ Γ ⊆ A, Γ ∈ contours Λ ∧ Γ ∉ contours Λ') → (∃ Γ ⊆ A, ¬ G Γ) →
        (∃ b ∈ A, b.1 k = s) ∧ n ≤ A.card) :
    ∃ A : ℝ, ∀ g : Bond d → ZMod 2, (∀ Γ ∈ contours Λ, G Γ → Far g Γ) →
      |Real.log (PolymerGas.Z Touch (contourWeight β) ((contours Λ).filter fun Γ ↦ Far g Γ)) -
          Real.log (PolymerGas.Z Touch (contourWeight β) ((contours Λ').filter fun Γ ↦ Far g Γ)) -
          A| ≤ 2 * (layer k C s).card * Real.exp (-(β - 24 * d) * n) := by
  refine ⟨∑ K ∈ (contours Λ).powerset, if (∀ Γ ∈ K, G Γ) ∧ ¬ ∀ Γ ∈ K, Γ ∈ contours Λ' then
    PolymerGas.cluster Touch (contourWeight β) K else 0, fun g hg ↦ ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = (contours Λ).filter fun Γ ↦ Far g Γ := ⟨_, rfl⟩
  have hSΛ : ∀ Γ ∈ S, Γ ∈ contours Λ := by
    intro Γ hΓ
    rw [hS] at hΓ
    exact (Finset.mem_filter.1 hΓ).1
  have hmono : ∀ Γ ∈ contours Λ', Γ ∈ contours Λ := by
    intro Γ hΓ
    obtain ⟨⟨V, hV, e⟩, h⟩ := mem_contours.1 hΓ
    exact mem_contours.2 ⟨⟨V, hV.trans hsub, e⟩, h⟩
  have hS' : (contours Λ').filter (fun Γ ↦ Far g Γ) = S.filter fun Γ ↦ Γ ∈ contours Λ' := by
    refine Finset.ext fun Γ ↦ ?_
    rw [hS, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨⟨hmono Γ h.1, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩
  -- the constant is a sum over the clusters far from `g`
  have hA : (∑ K ∈ (contours Λ).powerset, if (∀ Γ ∈ K, G Γ) ∧ ¬ ∀ Γ ∈ K, Γ ∈ contours Λ' then
      PolymerGas.cluster Touch (contourWeight β) K else 0) =
      ∑ K ∈ S.powerset, if (∀ Γ ∈ K, G Γ) ∧ ¬ ∀ Γ ∈ K, Γ ∈ contours Λ' then
        PolymerGas.cluster Touch (contourWeight β) K else 0 := by
    symm
    refine Finset.sum_subset (Finset.powerset_mono.2 hSΛ) fun K hK hKS ↦ ite_eq_right fun h ↦ hKS ?_
    refine Finset.mem_powerset.2 fun Γ hΓ ↦ ?_
    rw [hS]
    have hΓΛ := Finset.mem_powerset.1 hK hΓ
    exact Finset.mem_filter.2 ⟨hΓΛ, hg Γ hΓΛ (h.1 Γ hΓ)⟩
  -- the contours of `S` that pass through the height `s`
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = S.filter fun Γ ↦ ∃ b ∈ layer k C s, b ∈ Γ := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Finset (Finset (Bond d)) → ℝ, ∀ K, F K =
      |PolymerGas.cluster Touch (contourWeight β) K| * sizeWeight β K := ⟨_, fun _ ↦ rfl⟩
  have hF₀ : ∀ K, 0 ≤ F K := fun K ↦ by
    rw [hF]
    exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hite : ∀ (Γ : Finset (Bond d)) (K : Finset (Finset (Bond d))),
      0 ≤ if Γ ∈ K then F K else 0 := by
    intro Γ K
    split_ifs
    · exact hF₀ K
    · exact le_rfl
  have hE : 0 ≤ Real.exp (-(β - 24 * d) * n) := (Real.exp_pos _).le
  have hterm : ∀ K ∈ S.powerset,
      |(if ∀ Γ ∈ K, Γ ∈ contours Λ' then 0 else
          PolymerGas.cluster Touch (contourWeight β) K) -
        (if (∀ Γ ∈ K, G Γ) ∧ ¬ ∀ Γ ∈ K, Γ ∈ contours Λ' then
          PolymerGas.cluster Touch (contourWeight β) K else 0)| ≤
      Real.exp (-(β - 24 * d) * n) * ∑ Γ ∈ S₀, if Γ ∈ K then F K else 0 := by
    intro K hK
    have hKS := Finset.mem_powerset.1 hK
    have hnn : 0 ≤ Real.exp (-(β - 24 * d) * n) * ∑ Γ ∈ S₀, if Γ ∈ K then F K else 0 :=
      mul_nonneg hE (Finset.sum_nonneg fun Γ _ ↦ hite Γ K)
    by_cases h₁ : ∀ Γ ∈ K, Γ ∈ contours Λ'
    · rw [ite_eq_left h₁, ite_eq_right fun h ↦ h.2 h₁, sub_zero, abs_zero]
      exact hnn
    by_cases h₂ : ∀ Γ ∈ K, G Γ
    · rw [ite_eq_right h₁, ite_eq_left ⟨h₂, h₁⟩, sub_self, abs_zero]
      exact hnn
    rw [ite_eq_right h₁, ite_eq_right fun h ↦ h₂ h.1, sub_zero]
    by_cases h₃ : PolymerGas.cluster Touch (contourWeight β) K = 0
    · rw [h₃, abs_zero]
      exact hnn
    -- a cluster that reaches from the interface to a forbidden contour
    have hlink := linked_of_cluster_ne_zero
      (fun Γ hΓ ↦ (mem_contours.1 (hSΛ Γ (hKS hΓ))).2.2) h₃
    obtain ⟨Γ₁, hΓ₁, hΓ₁'⟩ : ∃ Γ ∈ K, Γ ∉ contours Λ' := by
      by_contra h
      exact h₁ fun Γ hΓ ↦ by_contra fun h' ↦ h ⟨Γ, hΓ, h'⟩
    obtain ⟨Γ₂, hΓ₂, hΓ₂'⟩ : ∃ Γ ∈ K, ¬ G Γ := by
      by_contra h
      exact h₂ fun Γ hΓ ↦ by_contra fun h' ↦ h ⟨Γ, hΓ, h'⟩
    obtain ⟨⟨b, hb, hbs⟩, hn⟩ := hcross (K.biUnion id) hlink
      ⟨Γ₁, Finset.subset_biUnion_of_mem id hΓ₁, hSΛ Γ₁ (hKS hΓ₁), hΓ₁'⟩
      ⟨Γ₂, Finset.subset_biUnion_of_mem id hΓ₂, hΓ₂'⟩
    obtain ⟨Γ, hΓ, hbΓ⟩ := Finset.mem_biUnion.1 hb
    have hΓS₀ : Γ ∈ S₀ := by
      rw [hS₀]
      exact Finset.mem_filter.2 ⟨hKS hΓ, b, Finset.mem_filter.2
        ⟨contour_subset_touching hΛC (hSΛ Γ (hKS hΓ)) hbΓ, hbs⟩, hbΓ⟩
    have hsize : (n : ℝ) ≤ size K := by
      exact_mod_cast hn.trans Finset.card_biUnion_le
    have h₄ : 1 ≤ Real.exp (-(β - 24 * d) * n) * sizeWeight β K := by
      unfold sizeWeight
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h₅ := mul_le_mul_of_nonneg_left hsize (sub_nonneg.2 hβ)
      linarith
    calc |PolymerGas.cluster Touch (contourWeight β) K|
        ≤ |PolymerGas.cluster Touch (contourWeight β) K| *
            (Real.exp (-(β - 24 * d) * n) * sizeWeight β K) :=
          le_mul_of_one_le_right (abs_nonneg _) h₄
      _ = Real.exp (-(β - 24 * d) * n) * F K := by
          rw [hF]
          ring
      _ = Real.exp (-(β - 24 * d) * n) * if Γ ∈ K then F K else 0 := by rw [ite_eq_left hΓ]
      _ ≤ Real.exp (-(β - 24 * d) * n) * ∑ Γ ∈ S₀, if Γ ∈ K then F K else 0 :=
          mul_le_mul_of_nonneg_left (Finset.single_le_sum
            (f := fun Γ ↦ if Γ ∈ K then F K else 0) (fun Γ _ ↦ hite Γ K) hΓS₀) hE
  have hS₀S : ∀ Γ ∈ S₀, Γ ∈ S := by
    intro Γ hΓ
    rw [hS₀] at hΓ
    exact (Finset.mem_filter.1 hΓ).1
  have hsum : ∑ Γ ∈ S₀, Real.exp (-(8 * (d : ℝ))) ^ Γ.card ≤ (layer k C s).card := by
    refine sum_meeting_le (layer k C s) (fun Γ hΓ ↦ hSΛ Γ (hS₀S Γ hΓ))
      fun Γ hΓ ↦ ?_
    rw [hS₀] at hΓ
    exact (Finset.mem_filter.1 hΓ).2
  rw [hS', ← hS, PolymerGas.log_Z_sub, hA, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_comm, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hE
  calc ∑ Γ ∈ S₀, ∑ K ∈ S.powerset, (if Γ ∈ K then F K else 0)
      ≤ ∑ Γ ∈ S₀, 2 * Real.exp (-(8 * (d : ℝ))) ^ Γ.card := by
        refine Finset.sum_le_sum fun Γ hΓ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_congr rfl fun K _ ↦ hF K]
        exact sum_clusters_le hd hβ hSΛ (hS₀S Γ hΓ)
    _ = 2 * ∑ Γ ∈ S₀, Real.exp (-(8 * (d : ℝ))) ^ Γ.card := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (layer k C s).card := mul_le_mul_of_nonneg_left hsum zero_le_two

end Ratio

/-! ## 3. Frozen spins above and below -/

section Mass

variable {η : Site d → ZMod 2} {C Λ P : Finset (Site d)} {β : ℝ}

/-- From the logarithms of the partition functions to the weights of the interfaces. -/
theorem mass_ratio (hd : 2 ≤ d) (hΛ : Escapes η Λ) (hΛ' : Escapes η (Λ \ P)) (hΛC : Λ ⊆ C)
    (hβ : 24 * (d : ℝ) ≤ β) (k : Fin d) (s : ℤ) (n : ℕ) {G : Finset (Bond d) → Prop}
    {B : Finset (Site d) → Prop}
    (hclear : ∀ U, B U → ∀ Γ ∈ contours Λ, G Γ → Far (bd (spins η U)) Γ)
    (hcross : ∀ A : Finset (Bond d), Linked near A →
      (∃ Γ ⊆ A, Γ ∈ contours Λ ∧ Γ ∉ contours (Λ \ P)) → (∃ Γ ⊆ A, ¬ G Γ) →
        (∃ b ∈ A, b.1 k = s) ∧ n ≤ A.card) :
    ∃ a : ℝ, 0 < a ∧ ∀ U, B U →
      mass η C Λ β U ≤
        a * Real.exp (2 * (layer k C s).card * Real.exp (-(β - 24 * d) * n)) *
          mass η C (Λ \ P) β U ∧
      a * mass η C (Λ \ P) β U ≤
        Real.exp (2 * (layer k C s).card * Real.exp (-(β - 24 * d) * n)) * mass η C Λ β U := by
  classical
  obtain ⟨A, hA⟩ := log_ratio hd hΛC Finset.sdiff_subset hβ k s n hcross
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 2 * (layer k C s).card * Real.exp (-(β - 24 * d) * n) := ⟨_, rfl⟩
  refine ⟨Real.exp A, Real.exp_pos A, fun U hU ↦ ?_⟩
  have h := abs_le.1 (hA (bd (spins η U)) (hclear U hU))
  rw [← hr] at h ⊢
  have hw := weight_pos η C β U
  have h₁ := mass_eq hd hΛ hΛC β U
  have h₂ := mass_eq hd hΛ' (Finset.sdiff_subset.trans hΛC) β U
  obtain ⟨z, hz⟩ : ∃ z, z = PolymerGas.Z Touch (contourWeight β)
      ((contours Λ).filter fun Γ ↦ Far (bd (spins η U)) Γ) := ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z', z' = PolymerGas.Z Touch (contourWeight β)
      ((contours (Λ \ P)).filter fun Γ ↦ Far (bd (spins η U)) Γ) := ⟨_, rfl⟩
  have hz₀ : 0 < z := by
    rw [hz]
    exact zero_lt_one.trans_le (PolymerGas.one_le_Z (fun _ ↦ (Real.exp_pos _).le) _)
  have hz₀' : 0 < z' := by
    rw [hz']
    exact zero_lt_one.trans_le (PolymerGas.one_le_Z (fun _ ↦ (Real.exp_pos _).le) _)
  have h₁' : mass η C Λ β U = weight η C β U * z := by rw [hz]; exact h₁
  have h₂' : mass η C (Λ \ P) β U = weight η C β U * z' := by rw [hz']; exact h₂
  rw [← hz, ← hz'] at h
  have h₃ : z ≤ Real.exp A * Real.exp r * z' := by
    calc z = Real.exp (Real.log z) := (Real.exp_log hz₀).symm
      _ ≤ Real.exp (A + r + Real.log z') := Real.exp_le_exp.2 (by linarith [h.2])
      _ = Real.exp A * Real.exp r * z' := by rw [Real.exp_add, Real.exp_add, Real.exp_log hz₀']
  have h₄ : Real.exp A * z' ≤ Real.exp r * z := by
    calc Real.exp A * z' = Real.exp (A + Real.log z') := by rw [Real.exp_add, Real.exp_log hz₀']
      _ ≤ Real.exp (r + Real.log z) := Real.exp_le_exp.2 (by linarith [h.1])
      _ = Real.exp r * z := by rw [Real.exp_add, Real.exp_log hz₀]
  rw [h₁', h₂']
  constructor
  · calc weight η C β U * z ≤ weight η C β U * (Real.exp A * Real.exp r * z') :=
        mul_le_mul_of_nonneg_left h₃ hw.le
      _ = Real.exp A * Real.exp r * (weight η C β U * z') := by ring
  · calc Real.exp A * (weight η C β U * z') = weight η C β U * (Real.exp A * z') := by ring
      _ ≤ weight η C β U * (Real.exp r * z) := mul_le_mul_of_nonneg_left h₄ hw.le
      _ = Real.exp r * (weight η C β U * z) := by ring

/-- A contour in `Λ` that is forbidden when `P` is frozen has a plaquette at the height of a site of
`P`. -/
theorem exists_height_frozen (hd : 2 ≤ d) (k : Fin d) {Γ : Finset (Bond d)}
    (hΓ : Γ ∈ contours Λ) (hΓ' : Γ ∉ contours (Λ \ P)) : ∃ x ∈ P, ∃ b ∈ Γ, b.1 k = x k := by
  obtain ⟨⟨V, hV, e⟩, h⟩ := mem_contours.1 hΓ
  have hne : ¬ V ⊆ Λ \ P := fun h' ↦ hΓ' (mem_contours.2 ⟨⟨V, h', e⟩, h⟩)
  obtain ⟨x, hx, hx'⟩ := Finset.not_subset.1 hne
  have hxP : x ∈ P := by
    by_contra hcon
    exact hx' (Finset.mem_sdiff.2 ⟨hV hx, hcon⟩)
  obtain ⟨b, hb, hbx, _⟩ := exists_side hd k hx
  rw [e] at hb
  exact ⟨x, hxP, b, hb, hbx⟩

/-- Where the interface and the boundary condition are constant, there are no plaquettes. -/
theorem bd_spins_eq_zero {U : Finset (Site d)} {c : ZMod 2} {b : Bond d} (h₁ : b.1 ∉ U)
    (h₂ : b.1 + (Pi.single b.2 1 : Site d) ∉ U) (h₃ : η b.1 = c)
    (h₄ : η (b.1 + (Pi.single b.2 1 : Site d)) = c) : bd (spins η U) b = 0 := by
  change η b.1 + ind U b.1 + (η (b.1 + (Pi.single b.2 1 : Site d)) +
    ind U (b.1 + (Pi.single b.2 1 : Site d))) = 0
  rw [ind_of_notMem h₁, ind_of_notMem h₂, h₃, h₄]
  linear_combination c * two_eq_zero

/-- **Frozen spins far above.**  For the interfaces below the height `s`, the weights with and
without the frozen spins in `P` are proportional up to a factor close to one.  Both `Λ` and `Λ`
without `P` must satisfy `Escapes`. -/
theorem mass_ratio_up (hd : 2 ≤ d) (hΛ : Escapes η Λ) (hΛ' : Escapes η (Λ \ P)) (hΛC : Λ ⊆ C)
    (hβ : 24 * (d : ℝ) ≤ β) (k : Fin d) {s t : ℤ} {n : ℕ} (hn : s + n ≤ t) {c : ZMod 2}
    (hη : ∀ x : Site d, s < x k → η x = c) (hP : ∀ x ∈ P, t < x k) :
    ∃ a : ℝ, 0 < a ∧ ∀ U : Finset (Site d), (∀ x ∈ U, x k ≤ s) →
      mass η C Λ β U ≤ a * Real.exp (2 * (layer k C (s + 1)).card * Real.exp (-(β - 24 * d) * n)) *
        mass η C (Λ \ P) β U ∧
      a * mass η C (Λ \ P) β U ≤
        Real.exp (2 * (layer k C (s + 1)).card * Real.exp (-(β - 24 * d) * n)) *
          mass η C Λ β U := by
  refine mass_ratio hd hΛ hΛ' hΛC hβ k (s + 1) n (G := fun Γ ↦ ∀ b ∈ Γ, s + 1 < b.1 k)
    (fun U hU Γ _ hG a ha b hb ↦ ?_) fun A hA hA₁ hA₂ ↦ ?_
  · have h₁ := hG a ha
    have h₂ := height_near k (near_symm a b hb)
    have h₃ := (single_bounds b.2 k).1
    have h₄ : (b.1 + (Pi.single b.2 1 : Site d)) k = b.1 k + (Pi.single b.2 1 : Site d) k := rfl
    have h₅ : s < b.1 k := by omega
    have h₆ : s < (b.1 + (Pi.single b.2 1 : Site d)) k := by omega
    exact bd_spins_eq_zero (fun h ↦ absurd (hU _ h) (not_le.2 h₅))
      (fun h ↦ absurd (hU _ h) (not_le.2 h₆)) (hη _ h₅) (hη _ h₆)
  · obtain ⟨Γ, hΓA, hΓ, hΓ'⟩ := hA₁
    obtain ⟨x, hx, b, hb, hbx⟩ := exists_height_frozen hd k hΓ hΓ'
    obtain ⟨Γ₂, hΓ₂A, hΓ₂⟩ := hA₂
    obtain ⟨b₂, hb₂, hb₂s⟩ : ∃ b₂ ∈ Γ₂, b₂.1 k ≤ s + 1 := by
      by_contra h
      exact hΓ₂ fun b₂ hb₂ ↦ not_le.1 fun h' ↦ h ⟨b₂, hb₂, h'⟩
    have h₁ := hP x hx
    have h₂ := card_height k hA (hΓ₂A hb₂) (hΓA hb)
    exact ⟨exists_height k hA (hΓ₂A hb₂) (hΓA hb) hb₂s (by omega), by omega⟩

/-- **Frozen spins far below.**  The same for the interfaces above the height `s`; again both `Λ`
and `Λ` without `P` must satisfy `Escapes`. -/
theorem mass_ratio_down (hd : 2 ≤ d) (hΛ : Escapes η Λ) (hΛ' : Escapes η (Λ \ P)) (hΛC : Λ ⊆ C)
    (hβ : 24 * (d : ℝ) ≤ β) (k : Fin d) {s t : ℤ} {n : ℕ} (hn : t + n < s) {c : ZMod 2}
    (hη : ∀ x : Site d, x k ≤ s → η x = c) (hP : ∀ x ∈ P, x k ≤ t) :
    ∃ a : ℝ, 0 < a ∧ ∀ U : Finset (Site d), (∀ x ∈ U, s < x k) →
      mass η C Λ β U ≤ a * Real.exp (2 * (layer k C (s - 1)).card * Real.exp (-(β - 24 * d) * n)) *
        mass η C (Λ \ P) β U ∧
      a * mass η C (Λ \ P) β U ≤
        Real.exp (2 * (layer k C (s - 1)).card * Real.exp (-(β - 24 * d) * n)) *
          mass η C Λ β U := by
  refine mass_ratio hd hΛ hΛ' hΛC hβ k (s - 1) n (G := fun Γ ↦ ∀ b ∈ Γ, b.1 k < s - 1)
    (fun U hU Γ _ hG a ha b hb ↦ ?_) fun A hA hA₁ hA₂ ↦ ?_
  · have h₁ := hG a ha
    have h₂ := height_near k hb
    have h₃ := (single_bounds b.2 k).2
    have h₄ : (b.1 + (Pi.single b.2 1 : Site d)) k = b.1 k + (Pi.single b.2 1 : Site d) k := rfl
    have h₅ : b.1 k ≤ s := by omega
    have h₆ : (b.1 + (Pi.single b.2 1 : Site d)) k ≤ s := by omega
    exact bd_spins_eq_zero (fun h ↦ absurd (hU _ h) (not_lt.2 h₅))
      (fun h ↦ absurd (hU _ h) (not_lt.2 h₆)) (hη _ h₅) (hη _ h₆)
  · obtain ⟨Γ, hΓA, hΓ, hΓ'⟩ := hA₁
    obtain ⟨x, hx, b, hb, hbx⟩ := exists_height_frozen hd k hΓ hΓ'
    obtain ⟨Γ₂, hΓ₂A, hΓ₂⟩ := hA₂
    obtain ⟨b₂, hb₂, hb₂s⟩ : ∃ b₂ ∈ Γ₂, s - 1 ≤ b₂.1 k := by
      by_contra h
      exact hΓ₂ fun b₂ hb₂ ↦ not_le.1 fun h' ↦ h ⟨b₂, hb₂, h'⟩
    have h₁ := hP x hx
    have h₂ := card_height k hA (hΓA hb) (hΓ₂A hb₂)
    exact ⟨exists_height k hA (hΓA hb) (hΓ₂A hb₂) (by omega) hb₂s, by omega⟩

end Mass

end ColdIsing.TrueLaw
