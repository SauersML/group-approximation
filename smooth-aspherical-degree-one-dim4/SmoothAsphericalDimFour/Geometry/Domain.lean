/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.Thicken
public import SmoothAsphericalDimFour.Smooth.Cone

/-!
# The smooth neighbourhood of a cubical complex, with its cone

For a finite cubical complex `K` in `R^d` the set `N = {F >= 1/2}` is a compact smooth domain that
contains `K`, and it has an open neighbourhood `O` with a conical structure whose core is `N` and
whose flip is smooth (`exists_conical_thicken`).
-/

@[expose] public section

open Set Topology Filter
open scoped Manifold ContDiff NNReal

noncomputable section

namespace SmoothAsphericalDimFour.Thicken

open SmoothAsphericalDimFour.Aspherical

variable {d : ℕ} {ε : ℝ} {K : Finset (Cell d)}

/-- `a` lies in the closed cube `σ`. -/
def InCell (a : Fin d → ℝ) (σ : Cell d) : Prop :=
  ∀ i, if (σ i).2 then ((σ i).1 : ℝ) ≤ a i ∧ a i ≤ (σ i).1 + 1 else a i = (σ i).1

/-- A cell whose coordinates are those of `σ` or faces of them belongs to the complex. -/
theorem mem_of_faces (hK : IsComplex K) {σ τ : Cell d} (hσ : σ ∈ K)
    (h : ∀ i, τ i = σ i ∨ ((σ i).2 = true ∧ (τ i = ((σ i).1, false) ∨ τ i = ((σ i).1 + 1, false)))) :
    τ ∈ K := by
  classical
  have key : ∀ T : Finset (Fin d), (fun i => if i ∈ T then τ i else σ i) ∈ K := by
    intro T
    induction T using Finset.induction with
    | empty => simpa using hσ
    | @insert j T hj ih =>
      have e : (fun i => if i ∈ insert j T then τ i else σ i)
          = Function.update (fun i => if i ∈ T then τ i else σ i) j (τ j) := by
        funext i
        by_cases hi : i = j
        · rw [hi, Function.update_self, if_pos (Finset.mem_insert_self _ _)]
        · rw [Function.update_of_ne hi]
          simp only [Finset.mem_insert, hi, false_or]
      rw [e]
      have hj' : (fun i => if i ∈ T then τ i else σ i) j = σ j := if_neg hj
      rcases h j with h1 | ⟨h2, h3⟩
      · rw [h1, ← hj', Function.update_eq_self]
        exact ih
      · have hf := hK.face _ ih j (by simpa only [if_neg hj] using h2)
        simp only [if_neg hj] at hf ⊢
        rcases h3 with h3 | h3 <;> rw [h3]
        · exact hf.1
        · exact hf.2
  simpa using key Finset.univ

/-- `F` is `1` on the complex. -/
theorem F_eq_one (h0 : 0 < ε) (h1 : ε < 1 / 8) (hK : IsComplex K) {σ : Cell d} (hσ : σ ∈ K)
    {a : Fin d → ℝ} (ha : InCell a σ) : F ε K a = 1 := by
  classical
  rw [F_eq h0 h1]
  have : ∀ S, mass ε a S * chi K (cellAt a S) = mass ε a S := by
    intro S
    rcases eq_or_ne (mass ε a S) 0 with hm | hm
    · rw [hm, zero_mul]
    have hmem : cellAt a S ∈ K := by
      refine mem_of_faces hK hσ fun i => ?_
      rw [mass, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff] at hm
      have hai := ha i
      rcases hc : σ i with ⟨k, b⟩
      rw [hc] at hai
      unfold cellAt
      split_ifs with hiS
      · have hp := hm.1 i hiS
        cases b
        · simp only [Bool.false_eq_true, if_false] at hai
          refine absurd (prob_int h0 (by linarith) (x := a i) (k := k) ?_) hp
          rw [hai, sub_self, abs_zero]
          exact h0.le
        · simp only [if_true] at hai
          have h2 : a i ≠ k + 1 := fun h => hp (prob_int h0 (by linarith) (k := k + 1)
            (by push_cast; rw [h, sub_self, abs_zero]; exact h0.le))
          have h3 : ⌊a i⌋ = k := Int.floor_eq_iff.2 ⟨hai.1, lt_of_le_of_ne hai.2 h2⟩
          exact Or.inl (by rw [h3])
      · have hp := hm.2 i (Finset.mem_compl.2 hiS)
        have hp1 : prob ε (a i) ≠ 1 := fun h => hp (by rw [h, sub_self])
        cases b
        · simp only [Bool.false_eq_true, if_false] at hai
          refine Or.inl ?_
          rw [hai, round_intCast]
        · simp only [if_true] at hai
          refine Or.inr ⟨rfl, ?_⟩
          have h2 : |a i - round (a i)| < 2 * ε := by
            by_contra h
            exact hp1 (prob_eq_one h0 (by linarith) (not_lt.1 h))
          have h3 := abs_lt.1 h2
          have h4 : k ≤ round (a i) := by
            by_contra h
            have : (round (a i) : ℝ) + 1 ≤ k := by exact_mod_cast (not_le.1 h)
            linarith [h3.2, hai.1]
          have h5 : round (a i) ≤ k + 1 := by
            by_contra h
            have : (k : ℝ) + 2 ≤ round (a i) := by
              exact_mod_cast (show k + 2 ≤ round (a i) by omega)
            linarith [h3.1, hai.2]
          have h6 : round (a i) = k ∨ round (a i) = k + 1 := by omega
          rcases h6 with h6 | h6
          · exact Or.inl (by rw [h6])
          · exact Or.inr (by rw [h6])
    rw [chi, if_pos hmem, mul_one]
  rw [Finset.sum_congr rfl fun S _ => this S, sum_mass]

/-- `F` vanishes far away. -/
theorem abs_lt_of_F_ne_zero (a : Fin d → ℝ) (ha : F ε K a ≠ 0) (i : Fin d) :
    |a i| < ∑ σ ∈ K, (|((σ i).1 : ℝ)| + 2) := by
  obtain ⟨σ, hσ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  have hi : weight ε (σ i) (a i) ≠ 0 := fun h => hne (Finset.prod_eq_zero (Finset.mem_univ i) h)
  have h1 : |a i - (σ i).1| < 1 := by
    unfold weight at hi
    split_ifs at hi with hb h2 h2
    · rw [abs_lt]
      constructor <;> linarith [h2.1, h2.2]
    · exact absurd rfl hi
    · exact h2.trans (by norm_num)
    · exact absurd rfl hi
  have h2 : |a i| < |((σ i).1 : ℝ)| + 2 := by
    have := abs_sub_abs_le_abs_sub (a i) ((σ i).1 : ℝ)
    linarith
  exact h2.trans_le (Finset.single_le_sum (f := fun σ : Cell d => |((σ i).1 : ℝ)| + 2)
    (fun _ _ => by positivity) hσ)

/-- The function of the complex on Euclidean space. -/
def G (ε : ℝ) (K : Finset (Cell d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  F ε K (EuclideanSpace.equiv (Fin d) ℝ x)

theorem contDiff_G (h0 : 0 < ε) (h1 : ε < 1 / 8) (K : Finset (Cell d)) : ContDiff ℝ ∞ (G ε K) :=
  (contDiff_F h0 h1 K).comp (EuclideanSpace.equiv (Fin d) ℝ).contDiff

theorem isCompact_domain (h0 : 0 < ε) (h1 : ε < 1 / 8) (K : Finset (Cell d)) :
    IsCompact {x : EuclideanSpace ℝ (Fin d) | 1 / 2 ≤ G ε K x} := by
  set e := EuclideanSpace.equiv (Fin d) ℝ with he
  have hcl : IsClosed {a : Fin d → ℝ | 1 / 2 ≤ F ε K a} :=
    isClosed_le continuous_const (contDiff_F h0 h1 K).continuous
  have hsub : {a : Fin d → ℝ | 1 / 2 ≤ F ε K a}
      ⊆ univ.pi fun i => Icc (-(∑ σ ∈ K, (|((σ i).1 : ℝ)| + 2)))
        (∑ σ ∈ K, (|((σ i).1 : ℝ)| + 2)) := by
    intro a (ha : 1 / 2 ≤ F ε K a) i _
    have h := abs_lt_of_F_ne_zero a (ε := ε) (K := K) (by linarith) i
    have h' := abs_lt.1 h
    exact ⟨h'.1.le, h'.2.le⟩
  have hc : IsCompact {a : Fin d → ℝ | 1 / 2 ≤ F ε K a} :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub
  exact e.toHomeomorph.isCompact_preimage.2 hc

theorem gradient_G_ne_zero (h0 : 0 < ε) (h1 : ε < 1 / 8) (hK : IsComplex K)
    (p : EuclideanSpace ℝ (Fin d)) (hp : G ε K p = 1 / 2) : gradient (G ε K) p ≠ 0 := by
  intro hg
  set e := EuclideanSpace.equiv (Fin d) ℝ with he
  have h2 : fderiv ℝ (G ε K) p = 0 := by
    unfold gradient at hg
    exact (LinearIsometryEquiv.map_eq_zero_iff _).1 hg
  have h3 : fderiv ℝ (G ε K) p = (fderiv ℝ (F ε K) (e p)).comp (e : _ →L[ℝ] (Fin d → ℝ)) := by
    have h4 : HasFDerivAt (F ε K) (fderiv ℝ (F ε K) (e p)) (e p) :=
      ((contDiff_F h0 h1 K).differentiable (by simp) _).hasFDerivAt
    exact (h4.comp p e.hasFDerivAt).fderiv
  have hp' : F ε K (e p) = 1 / 2 := hp
  refine fderiv_ne_zero h0 h1 hK (e p) (by rw [hp']; norm_num) (by rw [hp']; norm_num) ?_
  refine ContinuousLinearMap.ext fun v => ?_
  have h5 := DFunLike.congr_fun (h3.symm.trans h2) (e.symm v)
  simpa using h5

/-- **The smooth neighbourhood of a cubical complex, with its cone.** -/
theorem exists_conical_thicken (h0 : 0 < ε) (h1 : ε < 1 / 8) (hK : IsComplex K) :
    ∃ (O : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) (_ : MulAction ℝ≥0 O)
      (ρ : O → ℝ≥0), IsConical ρ ∧
      (∀ x : O, ρ x = 0 ↔ 1 / 2 ≤ G ε K x.1) ∧ {x | 1 / 2 ≤ G ε K x} ⊆ O ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
        (fun x : O => (ρ x)⁻¹ ^ 2 • x) {x | ρ x ≠ 0} :=
  Smooth.exists_conical (contDiff_G h0 h1 K) (isCompact_domain h0 h1 K)
    (gradient_G_ne_zero h0 h1 hK)

end SmoothAsphericalDimFour.Thicken
