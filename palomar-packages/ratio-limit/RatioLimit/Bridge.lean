/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RatioLimit.Defs
public import RatioLimit.FreeProduct
public import RatioLimit.Quad
public import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.Choose

/-!
# From step laws to the walks of the statement

If `L` is a finite list of steps with weights, then `L.prob 1` is a finitely supported probability
measure, and the matrix powers of the induced random walk are given by `L.prob n`.
-/

@[expose] public section

set_option autoImplicit false


open Finset Filter Topology

namespace RatioLimit

namespace Law

variable {G : Type*} [Group G] (L : Law G)

theorem prob_one_apply (x : G) : L.prob 1 x = ∑ s, L.w s * dirac ((L.g s)⁻¹ * x) := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, L.prob_succ 0]; rfl

theorem stepProb_eq (n : ℕ) (x y : G) : stepProb (L.prob 1) n x y = L.prob n (x⁻¹ * y) := by
  classical
  induction n generalizing y with
  | zero =>
    show (if x = y then (1 : ℝ) else 0) = dirac (x⁻¹ * y)
    by_cases h : x = y
    · subst h; simp
    · rw [dirac_of_ne fun h2 => h (inv_mul_eq_one.1 h2)]; simp [h]
  | succ n ih =>
    show ∑ᶠ z, stepProb (L.prob 1) n x z * transition (L.prob 1) z y = _
    have h1 : ∀ z, stepProb (L.prob 1) n x z * transition (L.prob 1) z y =
        ∑ s, L.prob n (x⁻¹ * z) * (L.w s * dirac ((L.g s)⁻¹ * (z⁻¹ * y))) := by
      intro z
      rw [ih, transition, L.prob_one_apply, mul_sum]
    have h2 : ∀ (s : L.ι) (z : G), z ≠ y * (L.g s)⁻¹ → dirac ((L.g s)⁻¹ * (z⁻¹ * y)) = 0 := by
      intro s z hz
      refine dirac_of_ne fun h => hz ?_
      rw [inv_mul_eq_one] at h
      rw [h, mul_inv_rev, inv_inv, mul_inv_cancel_left]
    have h3 : (Function.support fun z =>
        stepProb (L.prob 1) n x z * transition (L.prob 1) z y) ⊆
        ((univ.image fun s => y * (L.g s)⁻¹ : Finset G) : Set G) := by
      intro z hz
      by_contra h4
      refine hz ?_
      show stepProb (L.prob 1) n x z * transition (L.prob 1) z y = 0
      rw [h1]
      refine sum_eq_zero fun s _ => ?_
      rw [h2 s z fun h5 => h4 ?_, mul_zero, mul_zero]
      rw [h5]; exact mem_coe.2 (mem_image_of_mem _ (mem_univ s))
    rw [finsum_eq_sum_of_support_subset _ h3, sum_congr rfl fun z _ => h1 z, sum_comm, L.prob_succ_R]
    refine sum_congr rfl fun s _ => ?_
    have hm : y * (L.g s)⁻¹ ∈ univ.image fun s => y * (L.g s)⁻¹ :=
      mem_image_of_mem (fun s => y * (L.g s)⁻¹) (mem_univ s)
    refine (sum_eq_single_of_mem _ hm fun z _ hz => ?_).trans ?_
    · rw [h2 s z hz, mul_zero, mul_zero]
    have h5 : (L.g s)⁻¹ * ((y * (L.g s)⁻¹)⁻¹ * y) = 1 := by
      rw [mul_inv_rev, inv_inv, inv_mul_cancel_right, inv_mul_cancel]
    rw [h5, dirac_one, mul_one, mul_comm, mul_assoc]

theorem finsum_prob_one : ∑ᶠ x, L.prob 1 x = 1 := by
  classical
  have h3 : (Function.support fun z => L.prob 1 z) ⊆
      ((univ.image fun s => L.g s : Finset G) : Set G) := by
    intro z hz
    by_contra h4
    refine hz ?_
    show L.prob 1 z = 0
    rw [L.prob_one_apply]
    refine sum_eq_zero fun s _ => ?_
    rw [dirac_of_ne, mul_zero]
    intro h; apply h4
    rw [← inv_mul_eq_one.1 h]; exact mem_coe.2 (mem_image_of_mem _ (mem_univ s))
  rw [finsum_eq_sum_of_support_subset _ h3, sum_congr rfl fun z _ => L.prob_one_apply z, sum_comm]
  have h4 : ∀ s, ∑ z ∈ univ.image (fun s => L.g s), L.w s * dirac ((L.g s)⁻¹ * z) = L.w s := by
    intro s
    rw [sum_eq_single_of_mem (L.g s) (mem_image_of_mem _ (mem_univ s)), inv_mul_cancel, dirac_one,
      mul_one]
    intro z _ hz
    rw [dirac_of_ne fun h => hz (inv_mul_eq_one.1 h).symm, mul_zero]
  rw [sum_congr rfl fun s _ => h4 s, L.w_sum]

/-- The steps contain `1` and generate the group as a monoid. -/
structure Full : Prop where
  one : ∃ s, L.g s = 1
  gen : Submonoid.closure (Set.range L.g) = ⊤

variable {L}

theorem prob_one_step_pos (L : Law G) (s : L.ι) : 0 < L.prob 1 (L.g s) := by
  rw [L.prob_one_apply]
  have h := single_le_sum (f := fun s' => L.w s' * dirac ((L.g s')⁻¹ * L.g s))
    (fun s' _ => mul_nonneg (L.w_pos s').le (dirac_nonneg _)) (mem_univ s)
  refine lt_of_lt_of_le ?_ h
  show 0 < L.w s * dirac ((L.g s)⁻¹ * L.g s)
  rw [inv_mul_cancel, dirac_one, mul_one]; exact L.w_pos s

theorem Full.isStepLaw (h : L.Full) : IsStepLaw (L.prob 1) where
  nonneg := L.prob_nonneg 1
  finite_support := by
    obtain ⟨S, hS⟩ := Fin0.prob L 1
    refine S.finite_toSet.subset fun x hx => ?_
    by_contra h2
    exact hx (hS x h2)
  sum_eq_one := L.finsum_prob_one
  generates := by
    have hmem : ∀ s, L.g s ∈ Subsemigroup.closure (Function.support (L.prob 1)) := fun s =>
      Subsemigroup.subset_closure (L.prob_one_step_pos s).ne'
    obtain ⟨s₁, hs₁⟩ := h.one
    rw [eq_top_iff]
    intro x hx0
    clear hx0
    have hx : x ∈ Submonoid.closure (Set.range L.g) := by rw [h.gen]; exact Submonoid.mem_top x
    induction hx using Submonoid.closure_induction with
    | mem x hx => obtain ⟨s, rfl⟩ := hx; exact hmem s
    | one => rw [← hs₁]; exact hmem s₁
    | mul x y _ _ h1 h2 => exact mul_mem h1 h2

theorem Full.isAperiodic (h : L.Full) : IsAperiodic (L.prob 1) := by
  intro x d hd
  obtain ⟨s, hs⟩ := h.one
  have h1 := hd 1 le_rfl (by rw [L.stepProb_eq, inv_mul_cancel]; exact L.prob_one_pos hs 1)
  exact Nat.dvd_one.1 h1

theorem Symm.prob_one_inv (h : L.Symm) (x : G) : L.prob 1 x⁻¹ = L.prob 1 x := by
  obtain ⟨e, he⟩ := h
  rw [L.prob_one_apply, L.prob_one_apply]
  refine (Fintype.sum_equiv e _ _ fun s => ?_).symm
  rw [(he s).1, (he s).2, inv_inv]
  congr 1
  refine dirac_congr ?_
  rw [inv_mul_eq_one, mul_inv_eq_one]

/-- A homomorphism maps generated elements to generated elements. -/
theorem map_mem_closure {A H : Type*} [Group A] [Group H] (φ : A →* H) {S : Set A} {T : Set H}
    (hS : Submonoid.closure S = ⊤) (h : ∀ x ∈ S, φ x ∈ Submonoid.closure T) (x : A) :
    φ x ∈ Submonoid.closure T := by
  have h1 : Submonoid.closure S ≤ (Submonoid.closure T).comap φ := Submonoid.closure_le.2 h
  have h2 : x ∈ Submonoid.closure S := by rw [hS]; exact Submonoid.mem_top x
  exact h1 h2

variable {H : Type*} [Group H]

theorem Full.map (h : L.Full) {φ : G →* H} (hφ : Function.Surjective φ) : (L.map φ).Full := by
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs⟩ := h.one
    exact ⟨s, by show φ (L.g s) = 1; rw [hs, map_one]⟩
  · rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := hφ y
    refine map_mem_closure φ h.gen ?_ x
    rintro _ ⟨s, rfl⟩
    exact Submonoid.subset_closure ⟨s, rfl⟩

theorem Full.prod {K : Law H} (h : L.Full) (h' : K.Full) : (L.prod K).Full := by
  obtain ⟨s, hs⟩ := h.one
  obtain ⟨s', hs'⟩ := h'.one
  refine ⟨⟨(s, s'), ?_⟩, ?_⟩
  · show (L.g s, K.g s') = 1
    rw [hs, hs']; rfl
  · rw [eq_top_iff]
    rintro ⟨x, y⟩ _
    have h1 := map_mem_closure (MonoidHom.inl G H) (T := Set.range (L.prod K).g) h.gen (by
      rintro _ ⟨r, rfl⟩
      refine Submonoid.subset_closure ⟨(r, s'), ?_⟩
      show (L.g r, K.g s') = (L.g r, 1)
      rw [hs']) x
    have h2 := map_mem_closure (MonoidHom.inr G H) (T := Set.range (L.prod K).g) h'.gen (by
      rintro _ ⟨r, rfl⟩
      refine Submonoid.subset_closure ⟨(s, r), ?_⟩
      show (L.g s, K.g r) = (1, K.g r)
      rw [hs]) y
    have h3 := mul_mem h1 h2
    have h4 : MonoidHom.inl G H x * MonoidHom.inr G H y = (x, y) := by simp
    rwa [h4] at h3

end Law

namespace FreeProduct

variable {M : Bool → Type*} [∀ i, Group (M i)] {L : ∀ i, Law (M i)} {α : Bool → ℝ}
  (hα : ∀ i, 0 < α i) (hs : α false + α true = 1)

theorem mix_full (h : ∀ i, (L i).Full) : (mix L α hα hs).Full := by
  refine ⟨?_, ?_⟩
  · obtain ⟨s, h1⟩ := (h false).one
    refine ⟨⟨false, s⟩, ?_⟩
    show Monoid.CoprodI.of ((L false).g s) = 1
    rw [h1, map_one]
  · rw [eq_top_iff]
    intro x hx0
    clear hx0
    induction x using Monoid.CoprodI.induction_on with
    | one => exact one_mem _
    | of i m =>
      refine Law.map_mem_closure (Monoid.CoprodI.of : M i →* _) (h i).gen ?_ m
      rintro _ ⟨s, rfl⟩
      exact Submonoid.subset_closure ⟨⟨i, s⟩, rfl⟩
    | mul x y hx hy => exact mul_mem hx hy

theorem mix_symm (h : ∀ i, (L i).Symm) : (mix L α hα hs).Symm := by
  choose e he using h
  refine ⟨Equiv.sigmaCongrRight e, fun p => ⟨?_, ?_⟩⟩
  · show α p.1 * (L p.1).w (e p.1 p.2) = α p.1 * (L p.1).w p.2
    rw [(he _ _).1]
  · show Monoid.CoprodI.of ((L p.1).g (e p.1 p.2)) = (Monoid.CoprodI.of ((L p.1).g p.2))⁻¹
    rw [(he _ _).2, map_inv]

end FreeProduct

end RatioLimit
