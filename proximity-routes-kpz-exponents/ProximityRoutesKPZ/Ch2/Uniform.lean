/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Above

/-!
# Chapter 2, §3: a uniform excess

Suppose that the cost over the distance `L` rarely stays below `L + A / 8`. Then, outside an event of
small probability, **every** cost between the two ends of a long thin box exceeds the distance of its
ends by `A / 16`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

/-- The elementary comparison of the two distances. -/
lemma dist_compare {A L p σ σ' c Δa Δb δ E : ℝ} (hA : 0 ≤ A) (hL : 0 < L) (hp : L / 2 ≤ p)
    (hσ : L ≤ σ) (hσ' : σ ≤ σ') (hsq : σ' ^ 2 = σ ^ 2 + c ^ 2) (hc : c ^ 2 ≤ 4 * (L * A))
    (hd : Δb ^ 2 - c ^ 2 ≤ 4 * δ * (L * A)) (hδ : 0 ≤ δ) (hE : 0 ≤ E) (hpd : p = σ + Δa)
    (hsum : σ + σ' - 2 * p ≤ E * A) :
    √(p ^ 2 + Δb ^ 2) ≤ σ' + Δa + 4 * δ * A + 2 * E * A ^ 2 / L := by
  have hp0 : 0 < p := by linarith
  have hσσ : 0 < σ + σ' := by linarith
  have h1 : √(p ^ 2 + Δb ^ 2) ≤ p + Δb ^ 2 / (2 * p) := by
    rw [sqrt_le_left (by positivity)]
    have e : (p + Δb ^ 2 / (2 * p)) ^ 2 = p ^ 2 + Δb ^ 2 + (Δb ^ 2 / (2 * p)) ^ 2 := by
      field_simp
      ring
    nlinarith [sq_nonneg (Δb ^ 2 / (2 * p))]
  have h2 : σ' - σ = c ^ 2 / (σ + σ') := by
    rw [eq_div_iff hσσ.ne']
    linear_combination hsq
  have h3 : Δb ^ 2 / (2 * p) = (Δb ^ 2 - c ^ 2) / (2 * p) + c ^ 2 / (σ + σ')
      + c ^ 2 * (σ + σ' - 2 * p) / (2 * p * (σ + σ')) := by
    field_simp
    ring
  have h4 : (Δb ^ 2 - c ^ 2) / (2 * p) ≤ 4 * δ * A := by
    rw [div_le_iff₀ (by positivity)]
    refine hd.trans ?_
    have := mul_le_mul_of_nonneg_left hp (show 0 ≤ 8 * δ * A by positivity)
    nlinarith
  have h5 : c ^ 2 * (σ + σ' - 2 * p) / (2 * p * (σ + σ')) ≤ 2 * E * A ^ 2 / L := by
    rw [div_le_div_iff₀ (by positivity) hL]
    have h6 : c ^ 2 * (σ + σ' - 2 * p) ≤ 4 * (L * A) * (E * A) := by
      rcases le_or_gt 0 (σ + σ' - 2 * p) with h | h
      · exact mul_le_mul hc hsum h (by positivity)
      · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) h.le).trans (by positivity)
    have h7 : L * L ≤ p * (σ + σ') := by
      have := mul_le_mul hp (show 2 * L ≤ σ + σ' by linarith) (by positivity) hp0.le
      nlinarith
    calc c ^ 2 * (σ + σ' - 2 * p) * L ≤ 4 * (L * A) * (E * A) * L :=
          mul_le_mul_of_nonneg_right h6 hL.le
      _ = 4 * E * A ^ 2 * (L * L) := by ring
      _ ≤ 4 * E * A ^ 2 * (p * (σ + σ')) := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = 2 * E * A ^ 2 * (2 * p * (σ + σ')) := by ring
  linarith

set_option maxHeartbeats 3200000 in
/-- **Uniform excess.** -/
theorem exists_uniform (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ)
    (hα : 0 < α) (hα3 : α ≤ 1 / 3) (μ : ℝ) (hμ : 1 ≤ μ) (k N : ℕ) (ε0 : ℝ) (hε0 : 0 < ε0) :
    ∃ p η L0 : ℝ, 0 < p ∧ 0 < η ∧ 1 ≤ L0 ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ L A : ℝ, Setting E μ P ω α L A → L0 ≤ L →
          A ≤ η * L → P {a | cst E μ (ω a) 0 (L : ℂ) ≤ L + A / 8} ≤ ENNReal.ofReal p →
          ∀ x e : ℂ, ‖e‖ = 1 →
            P {a | ∃ m < k, ∃ α1 β1 α2 β2 : ℝ, |α1| ≤ A ∧ |α2| ≤ A ∧ |β1| ≤ N * √(L * A) ∧
                |β2| ≤ N * √(L * A) ∧ x + e * ⟨m * L + α1, β1⟩ ∈ ω a ∧
                x + e * ⟨(m + 1) * L + α2, β2⟩ ∈ ω a ∧
                cst E μ (ω a) (x + e * ⟨m * L + α1, β1⟩) (x + e * ⟨(m + 1) * L + α2, β2⟩)
                  < dist (x + e * ⟨m * L + α1, β1⟩) (x + e * ⟨(m + 1) * L + α2, β2⟩) + A / 16}
              ≤ ENNReal.ofReal ε0 := by
  have hμ0 : 0 < μ := one_pos.trans_le hμ
  set M : ℝ := 2 * (N + 1) with hM
  have hM2 : 2 ≤ M := by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [hM]; linarith
  set D1 : ℝ := M + 2 with hD1
  set D2 : ℝ := M ^ 2 / 2 + 2 with hD2
  set F : ℕ := k * (2 * N + 3) ^ 2 with hF
  set γ1 : ℝ := ε0 / (4 * (F + 1)) with hγ1
  have hγ10 : 0 < γ1 := by positivity
  obtain ⟨δ0, η1, L1, hδ0, hδ01, hη1, hL1, hmv⟩ :=
    exists_move.{u} E hE α hα hα3 μ hμ D1 (1 / 1000) γ1 (by rw [hD1]; linarith) (by norm_num) hγ10
  set δ : ℝ := min δ0 (1 / 1000) with hδ
  have hδp : 0 < δ := lt_min hδ0 (by norm_num)
  have hδ1 : δ ≤ 1 / 1000 := min_le_right _ _
  set J : ℕ := ⌈1 / δ⌉₊ + 1 with hJ
  set G : ℕ := F * (2 * J + 1) ^ 2 with hG
  set γ2 : ℝ := ε0 / (4 * (G + 1)) with hγ2
  have hγ20 : 0 < γ2 := by positivity
  obtain ⟨δ2, η2, L2, hδ2, -, hη2, hL2, hmv2⟩ :=
    exists_move.{u} E hE α hα hα3 μ hμ D2 (1 / 1000) γ2 (by
      rw [hD2]; have := sq_nonneg M; linarith) (by norm_num) hγ20
  set Ec : ℝ := 4 * M + 8 with hEc
  have hEc0 : 0 < Ec := by rw [hEc]; linarith
  set η : ℝ := min (min η1 η2) (min (1 / (4 * M ^ 2 + 8 * M + 8)) (1 / (2000 * Ec))) with hη
  have hη0 : 0 < η := lt_min (lt_min hη1 hη2) (lt_min (by positivity) (by positivity))
  refine ⟨γ2, η, max L1 L2, hγ20, hη0, hL1.trans (le_max_left _ _),
    fun Ω _ P _ ω hω L A hS hL hA hlow x e he => ?_⟩
  have hLL1 : L1 ≤ L := (le_max_left _ _).trans hL
  have hLL2 : L2 ≤ L := (le_max_right _ _).trans hL
  have hL1' : (1 : ℝ) ≤ L := hL1.trans hLL1
  have hL0 : (0 : ℝ) < L := one_pos.trans_le hL1'
  have hA0 : 0 < A := (rpow_pos_of_pos hL0 _).trans_le hS.rpow_le
  have hA1 : A ≤ η1 * L :=
    hA.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hL0.le)
  have hA2 : A ≤ η2 * L :=
    hA.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hL0.le)
  have hAM : (4 * M ^ 2 + 8 * M + 8) * A ≤ L := by
    have h := hA.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) hL0.le)
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at h
    linarith
  have hAE : 2000 * Ec * A ≤ L := by
    have h := hA.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) hL0.le)
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at h
    linarith
  have hMA : M * A ≤ L / 8 ∧ M ^ 2 * A ≤ L / 4 ∧ 8 * A ≤ L := by
    have h1 : 0 ≤ M * A := by positivity
    have h2 : 0 ≤ M ^ 2 * A := by positivity
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  set W : ℝ := √(L * A) with hW
  have hW2 : W ^ 2 = L * A := sq_sqrt (by positivity)
  have hW0 : 0 < W := sqrt_pos.2 (by positivity)
  -- the frames
  set g : ℕ → ℤ → ℂ := fun m n => x + e * ⟨m * L, n * W⟩ with hg
  set σ : ℤ → ℝ := fun d => ‖(⟨L, d * W⟩ : ℂ)‖ with hσ
  set f : ℤ → ℂ := fun d => e * ⟨L / σ d, d * W / σ d⟩ with hf
  set I : Finset (ℕ × ℤ × ℤ) := Finset.range k ×ˢ
    (Finset.Icc (-(N + 1 : ℤ)) (N + 1) ×ˢ Finset.Icc (-(N + 1 : ℤ)) (N + 1)) with hI
  set Jg : Finset (ℤ × ℤ) := Finset.Icc (-(J : ℤ)) J ×ˢ Finset.Icc (-(J : ℤ)) J with hJg
  have hIcard : I.card = F := by
    rw [hI, Finset.card_product, Finset.card_product, Finset.card_range, Int.card_Icc, hF, pow_two]
    have : ((N + 1 : ℤ) + 1 - -(N + 1 : ℤ)).toNat = 2 * N + 3 := by omega
    rw [this]
  have hJcard : Jg.card = (2 * J + 1) ^ 2 := by
    rw [hJg, Finset.card_product, Int.card_Icc, pow_two]
    have : ((J : ℤ) + 1 - -(J : ℤ)).toNat = 2 * J + 1 := by omega
    rw [this]
  -- the bad moves of a frame
  set Mv : ℂ → ℂ → ℝ → Set Ω := fun z h s => {a | ∃ a0 b0 a1 b1 : ℝ, ∃ z' : ℂ,
    |a0| ≤ D1 * A ∧ |a1| ≤ D1 * A ∧ |b0| ≤ D1 * W ∧ |b1| ≤ D1 * W ∧ |b1 - b0| ≤ δ0 * W ∧
    dist z' (z + h * (s : ℂ)) ≤ W ∧ (nearest (ω a) (z + h * ⟨a0, b0⟩)).Subsingleton ∧
    (nearest (ω a) (z + h * ⟨a1, b1⟩)).Subsingleton ∧ (nearest (ω a) z').Subsingleton ∧
    cst E μ (ω a) (z + h * ⟨a1, b1⟩) z' + (a1 - a0) + 1 / 1000 * A
      < cst E μ (ω a) (z + h * ⟨a0, b0⟩) z'} with hMv
  set u0 : ℕ × ℤ × ℤ → ℤ → ℂ := fun i j =>
    g i.1 i.2.1 + f (i.2.2 - i.2.1) * ⟨0, δ * W * j⟩ with hu0
  set v0 : ℕ × ℤ × ℤ → ℤ → ℂ := fun i j =>
    g (i.1 + 1) i.2.2 + f (i.2.2 - i.2.1) * ⟨0, δ * W * j⟩ with hv0
  set Pt : ℕ × ℤ × ℤ → ℤ × ℤ → Set Ω := fun i j => {a | dist (u0 i j.1) (v0 i j.2)
    ≤ L + D2 * A → cst E μ (ω a) (u0 i j.1) (v0 i j.2) < dist (u0 i j.1) (v0 i j.2) + A / 10}
    with hPt
  set Pt' : ℕ × ℤ × ℤ → ℤ × ℤ → Set Ω := fun i j => {a | dist (u0 i j.1) (v0 i j.2) ∈
      Icc L (L + D2 * A) ∧
    cst E μ (ω a) (u0 i j.1) (v0 i j.2) < dist (u0 i j.1) (v0 i j.2) + A / 10} with hPt'
  -- the frames are frames
  have hσL : ∀ d, L ≤ σ d := fun d => by
    refine le_trans (le_abs_self _) (Complex.abs_re_le_norm (⟨L, d * W⟩ : ℂ))
  have hσ0 : ∀ d, 0 < σ d := fun d => hL0.trans_le (hσL d)
  have hσsq : ∀ d, σ d ^ 2 = L ^ 2 + (d * W) ^ 2 := fun d => by
    simp only [hσ]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hfn : ∀ d, ‖f d‖ = 1 := fun d => by
    have e1 : (⟨L / σ d, d * W / σ d⟩ : ℂ) = (⟨L, d * W⟩ : ℂ) / ((σ d : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im]
    simp only [hf]
    rw [norm_mul, he, one_mul, e1, norm_div, Complex.norm_real, norm_of_nonneg (hσ0 d).le]
    exact div_self (hσ0 d).ne'
  have hdW : ∀ n n' : ℤ, n ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1) →
      n' ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1) → |((n' - n : ℤ) : ℝ) * W| ≤ M * W := by
    intro n n' hn hn'
    rw [abs_mul, abs_of_pos hW0]
    refine mul_le_mul_of_nonneg_right ?_ hW0.le
    rw [Finset.mem_Icc] at hn hn'
    have : |n' - n| ≤ 2 * ((N : ℤ) + 1) := by
      rw [abs_le]; omega
    rw [hM]
    exact_mod_cast this
  have hend : ∀ (m : ℕ) (n n' : ℤ), g m n + f (n' - n) * ((σ (n' - n) : ℝ) : ℂ) = g (m + 1) n' := by
    intro m n n'
    have e1 : (⟨L / σ (n' - n), ((n' - n : ℤ) : ℝ) * W / σ (n' - n)⟩ : ℂ) * ((σ (n' - n) : ℝ) : ℂ)
        = ⟨L, ((n' - n : ℤ) : ℝ) * W⟩ := by
      have := (hσ0 (n' - n)).ne'
      apply Complex.ext <;> simp [this]
    simp only [hg, hf]
    rw [mul_assoc, e1, add_assoc, ← mul_add]
    congr 2
    apply Complex.ext <;> simp <;> push_cast <;> ring
  -- probabilities of the bad moves
  have hMvP : ∀ (z h : ℂ) (s : ℝ), ‖h‖ = 1 → L ≤ s → s ≤ 2 * L →
      P (Mv z h s) ≤ ENNReal.ofReal γ1 := fun z h s hh h1 h2 =>
    hmv Ω P ω hω L A hS hLL1 hA1 z h hh s h1 h2
  have hσ2 : ∀ d : ℤ, |(d : ℝ) * W| ≤ M * W → σ d ≤ L + M ^ 2 * A / 2 ∧ σ d ≤ 2 * L := by
    intro d hd
    have h1 : (d * W) ^ 2 ≤ M ^ 2 * (L * A) := by
      have := pow_le_pow_left₀ (abs_nonneg _) hd 2
      rwa [sq_abs, mul_pow, hW2] at this
    have h2 : σ d ≤ L + M ^ 2 * A / 2 := by
      have h3 : 0 ≤ L + M ^ 2 * A / 2 := by positivity
      refine (pow_le_pow_iff_left₀ (hσ0 d).le h3 two_ne_zero).1 ?_
      rw [hσsq]
      nlinarith [sq_nonneg (M ^ 2 * A / 2)]
    exact ⟨h2, by linarith [hMA.2.1]⟩
  -- the pointwise estimate
  have hPtP : ∀ i j, P (Pt' i j) ≤ ENNReal.ofReal (γ2 + γ2) := by
    intro i j
    set s : ℝ := dist (u0 i j.1) (v0 i j.2) with hs
    by_cases hsI : s ∈ Icc L (L + D2 * A)
    swap
    · have : Pt' i j = ∅ := by
        ext a; simp only [hPt', mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
        exact fun h => absurd h hsI
      rw [this, measure_empty]
      exact zero_le _
    set t : ℝ := s - L with ht
    have ht0 : 0 ≤ t := by rw [ht]; linarith [hsI.1]
    have htD : t ≤ D2 * A := by rw [ht]; linarith [hsI.2]
    have hlaw : P {a | cst E μ (ω a) (u0 i j.1) (v0 i j.2) < s + A / 10}
        = P {a | cst E μ (ω a) ((-t : ℝ) : ℂ) (L : ℂ) < s + A / 10} := by
      have hd : dist ((-t : ℝ) : ℂ) (L : ℂ) = s := by
        have e1 : ((-t : ℝ) : ℂ) - (L : ℂ) = ((-s : ℝ) : ℂ) := by
          rw [ht]; push_cast; ring
        rw [dist_eq_norm, e1, Complex.norm_real, norm_neg, norm_of_nonneg (by linarith [hsI.1])]
      have m1 := map_T_eq hω hE (u0 i j.1) (v0 i j.2)
      have m2 := map_T_eq hω hE ((-t : ℝ) : ℂ) (L : ℂ)
      rw [← hs] at m1
      rw [hd] at m2
      have hB : MeasurableSet {y : ℝ | y / μ < s + A / 10} :=
        measurableSet_lt (measurable_id.div_const μ) measurable_const
      have := congrArg (fun ν : Measure ℝ => ν {y : ℝ | y / μ < s + A / 10}) (m1.trans m2.symm)
      simp only at this
      rw [Measure.map_apply (Rate.measurable_T hω hE _ _) hB,
        Measure.map_apply (Rate.measurable_T hω hE _ _) hB] at this
      exact this
    have hm := hmv2 Ω P ω hω L A hS hLL2 hA2 0 1 norm_one L le_rfl (by linarith)
    refine (measure_mono (show Pt' i j ⊆ {a | cst E μ (ω a) (u0 i j.1) (v0 i j.2) < s + A / 10}
      from fun a ha => ha.2)).trans ?_
    rw [hlaw, ENNReal.ofReal_add hγ20.le hγ20.le]
    set Bm : Set Ω := {a | ∃ a0 b0 a1 b1 : ℝ, ∃ z' : ℂ, |a0| ≤ D2 * A ∧ |a1| ≤ D2 * A ∧
      |b0| ≤ D2 * √(L * A) ∧ |b1| ≤ D2 * √(L * A) ∧ |b1 - b0| ≤ δ2 * √(L * A) ∧
      dist z' (0 + 1 * (L : ℂ)) ≤ √(L * A) ∧
      (nearest (ω a) (0 + 1 * ⟨a0, b0⟩)).Subsingleton ∧
      (nearest (ω a) (0 + 1 * ⟨a1, b1⟩)).Subsingleton ∧ (nearest (ω a) z').Subsingleton ∧
      cst E μ (ω a) (0 + 1 * ⟨a1, b1⟩) z' + (a1 - a0) + 1 / 1000 * A
        < cst E μ (ω a) (0 + 1 * ⟨a0, b0⟩) z'} with hBm
    refine le_trans ?_ (add_le_add hlow hm)
    refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
    filter_upwards [Rate.ae_nearest_unique hω 0, Rate.ae_nearest_unique hω (L : ℂ),
      Rate.ae_nearest_unique hω ((-t : ℝ) : ℂ)] with a n0 nL nt
    intro ha
    change cst E μ (ω a) ((-t : ℝ) : ℂ) (L : ℂ) < s + A / 10 at ha
    by_contra hcon
    change a ∉ {a | cst E μ (ω a) 0 (L : ℂ) ≤ L + A / 8} ∪ Bm at hcon
    rw [mem_union, not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have h1' : L + A / 8 < cst E μ (ω a) 0 (L : ℂ) := not_le.1 h1
    have e0 : (0 : ℂ) + 1 * ⟨0, 0⟩ = 0 := by
      rw [zero_add, one_mul]; rfl
    have e1 : (0 : ℂ) + 1 * ⟨-t, 0⟩ = ((-t : ℝ) : ℂ) := by
      rw [zero_add, one_mul]; rfl
    have z0 : |(0 : ℝ)| ≤ D2 * A := by
      rw [abs_zero]; exact (ht0.trans htD)
    have zb : |(0 : ℝ)| ≤ D2 * √(L * A) := by
      rw [abs_zero, hD2]; positivity
    have k1 : cst E μ (ω a) 0 (L : ℂ)
        ≤ cst E μ (ω a) ((-t : ℝ) : ℂ) (L : ℂ) + (-t) + 1 / 1000 * A := by
      by_contra h
      refine h2 ⟨0, 0, -t, 0, (L : ℂ), z0, by rwa [abs_neg, abs_of_nonneg ht0], zb, zb, ?_, ?_,
        by rwa [e0], by rwa [e1], nL, ?_⟩
      · rw [sub_zero, abs_zero]; positivity
      · rw [zero_add, one_mul, dist_self]; positivity
      · rw [e0, e1, sub_zero]
        exact not_le.1 h
    have : s = L + t := by rw [ht]; ring
    linarith
  -- the whole bad event
  set Bad : Set Ω := ⋃ i ∈ I, ((Mv (g i.1 i.2.1) (f (i.2.2 - i.2.1)) (σ (i.2.2 - i.2.1))
      ∪ Mv (g (i.1 + 1) i.2.2) (-f (i.2.2 - i.2.1)) (σ (i.2.2 - i.2.1)))
      ∪ ⋃ j ∈ Jg, Pt' i j) with hBad
  have hBadP : P Bad ≤ ENNReal.ofReal ε0 := by
    set c : ℝ := γ1 + γ1 + ((2 * J + 1) ^ 2 : ℕ) * (γ2 + γ2) with hc
    have hc0 : 0 ≤ c := by positivity
    have one : ∀ i ∈ I, P ((Mv (g i.1 i.2.1) (f (i.2.2 - i.2.1)) (σ (i.2.2 - i.2.1))
        ∪ Mv (g (i.1 + 1) i.2.2) (-f (i.2.2 - i.2.1)) (σ (i.2.2 - i.2.1)))
        ∪ ⋃ j ∈ Jg, Pt' i j) ≤ ENNReal.ofReal c := by
      intro i hi
      simp only [hI, Finset.mem_product] at hi
      obtain ⟨-, hn, hn'⟩ := hi
      have hd := hdW _ _ hn hn'
      have h1 := hσ2 _ hd
      have m1 := hMvP (g i.1 i.2.1) (f (i.2.2 - i.2.1)) (σ (i.2.2 - i.2.1)) (hfn _) (hσL _) h1.2
      have m2 := hMvP (g (i.1 + 1) i.2.2) (-f (i.2.2 - i.2.1)) (σ (i.2.2 - i.2.1))
        (by rw [norm_neg]; exact hfn _) (hσL _) h1.2
      have m3 : P (⋃ j ∈ Jg, Pt' i j)
          ≤ ENNReal.ofReal (((2 * J + 1) ^ 2 : ℕ) * (γ2 + γ2)) := by
        refine (measure_biUnion_finset_le _ _).trans ?_
        refine (Finset.sum_le_sum fun j _ => hPtP i j).trans_eq ?_
        rw [Finset.sum_const, hJcard, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
      rw [hc, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add hγ10.le hγ10.le]
      exact (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
        (add_le_add m1 m2)) m3)
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum one).trans ?_)
    rw [Finset.sum_const, hIcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (F : ℝ) * (γ1 + γ1) ≤ ε0 / 2 := by
      have e1 : (F : ℝ) * (γ1 + γ1) = ε0 / 2 * ((F : ℝ) / (F + 1)) := by
        rw [hγ1]; field_simp; ring
      rw [e1]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [div_le_one (by positivity)]
      linarith
    have h2 : (F : ℝ) * (((2 * J + 1) ^ 2 : ℕ) * (γ2 + γ2)) ≤ ε0 / 2 := by
      have eG : (G : ℝ) = (F : ℝ) * ((2 * J + 1) ^ 2 : ℕ) := by
        rw [hG, Nat.cast_mul]
      have e1 : (F : ℝ) * (((2 * J + 1) ^ 2 : ℕ) * (γ2 + γ2)) = ε0 / 2 * ((G : ℝ) / (G + 1)) := by
        rw [← mul_assoc, ← eG, hγ2]; field_simp; ring
      rw [e1]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [div_le_one (by positivity)]
      linarith
    rw [hc, mul_add]
    linarith
  refine le_trans (measure_mono_ae ?_) hBadP
  have huq : ∀ᵐ a ∂P, ∀ i : ℕ × ℤ × ℤ, ∀ j : ℤ, (nearest (ω a) (u0 i j)).Subsingleton ∧
      (nearest (ω a) (v0 i j)).Subsingleton :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
      (Rate.ae_nearest_unique hω _).and (Rate.ae_nearest_unique hω _)
  filter_upwards [huq] with a hq
  intro ha
  obtain ⟨m, hm, α1, β1, α2, β2, hα1, hα2, hβ1, hβ2, hu, hv, hlt⟩ := ha
  change a ∈ Bad
  by_contra hcon
  -- the frame
  have round : ∀ β : ℝ, |β| ≤ N * W → ∃ n : ℤ, n ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1) ∧
      |β - n * W| ≤ W / 2 := by
    intro β hβ
    have h1 : |β / W| ≤ N := by
      rw [abs_div, abs_of_pos hW0, div_le_iff₀ hW0]; exact hβ
    have h2 := abs_le.1 h1
    have h3 := abs_le.1 (abs_sub_round (β / W))
    refine ⟨round (β / W), ?_, ?_⟩
    · rw [Finset.mem_Icc]
      constructor
      · have : (-(N + 1 : ℝ)) ≤ (round (β / W) : ℝ) := by linarith
        exact_mod_cast this
      · have : (round (β / W) : ℝ) ≤ N + 1 := by linarith
        exact_mod_cast this
    · have e : β - (round (β / W) : ℝ) * W = (β / W - round (β / W)) * W := by
        field_simp
      rw [e, abs_mul, abs_of_pos hW0]
      have := mul_le_mul_of_nonneg_right (abs_sub_round (β / W)) hW0.le
      linarith
  obtain ⟨n, hn, hnβ⟩ := round β1 hβ1
  obtain ⟨n', hn', hnβ'⟩ := round β2 hβ2
  set d : ℤ := n' - n with hd
  have hdm := hdW n n' hn hn'
  rw [← hd] at hdm
  have hσd := hσ2 d hdm
  set i : ℕ × ℤ × ℤ := (m, n, n') with hi
  have hiI : i ∈ I := by
    simp only [hI, hi, Finset.mem_product, Finset.mem_range]
    exact ⟨hm, hn, hn'⟩
  have hnot : a ∉ Mv (g m n) (f d) (σ d) ∧ a ∉ Mv (g (m + 1) n') (-f d) (σ d) ∧
      ∀ j ∈ Jg, a ∉ Pt' i j := by
    refine ⟨fun h => hcon ?_, fun h => hcon ?_, fun j hj h => hcon ?_⟩
    · exact mem_biUnion hiI (Or.inl (Or.inl h))
    · exact mem_biUnion hiI (Or.inl (Or.inr h))
    · exact mem_biUnion hiI (Or.inr (mem_biUnion hj h))
  -- coordinates in the frame
  set c1 : ℝ := L / σ d with hc1
  set c2 : ℝ := d * W / σ d with hc2
  have hc12 : c1 ^ 2 + c2 ^ 2 = 1 := by
    have := (hσ0 d).ne'
    rw [hc1, hc2, div_pow, div_pow, ← add_div, ← hσsq, div_self (pow_ne_zero 2 this)]
  have hc1abs : |c1| ≤ 1 := by
    rw [hc1, abs_of_nonneg (div_nonneg hL0.le (hσ0 d).le), div_le_one (hσ0 d)]
    exact hσL d
  have hc2abs : |c2| ≤ M * W / L := by
    rw [hc2, abs_div, abs_of_pos (hσ0 d)]
    exact (div_le_div_of_nonneg_right hdm (hσ0 d).le).trans
      (div_le_div_of_nonneg_left (by positivity) hL0 (hσL d))
  have offs : ∀ α β : ℝ, |α| ≤ A → |β| ≤ W / 2 →
      |c1 * α + c2 * β| ≤ (M + 1) * A ∧ |c1 * β - c2 * α| ≤ 3 / 4 * W ∧
      f d * ⟨c1 * α + c2 * β, c1 * β - c2 * α⟩ = e * ⟨α, β⟩ := by
    intro α β hα hβ
    have h1 : |c2| * |β| ≤ M * A := by
      refine (mul_le_mul hc2abs hβ (abs_nonneg _) (by positivity)).trans ?_
      have e1 : M * W / L * (W / 2) = M * A / 2 := by
        have e2 : M * W / L * (W / 2) = M * W ^ 2 / L / 2 := by ring
        rw [e2, hW2]; field_simp
      rw [e1]
      have : 0 ≤ M * A := by positivity
      linarith
    have h2 : |c2| * |α| ≤ W / 4 := by
      refine (mul_le_mul hc2abs hα (abs_nonneg _) (by positivity)).trans ?_
      have e1 : M * W / L * A = M * A * W / L := by ring
      rw [e1, div_le_iff₀ hL0]
      have := mul_le_mul_of_nonneg_right hMA.1 hW0.le
      have : 0 ≤ L * W := by positivity
      linarith
    refine ⟨?_, ?_, ?_⟩
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have := mul_le_mul hc1abs hα (abs_nonneg _) zero_le_one
      linarith
    · refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have := mul_le_mul hc1abs hβ (abs_nonneg _) zero_le_one
      linarith
    · have e1 : (⟨c1, c2⟩ : ℂ) * ⟨c1 * α + c2 * β, c1 * β - c2 * α⟩ = ⟨α, β⟩ := by
        apply Complex.ext
        · simp only [Complex.mul_re]
          linear_combination α * hc12
        · simp only [Complex.mul_im]
          linear_combination β * hc12
      simp only [hf, ← hc1, ← hc2]
      rw [mul_assoc, e1]
  obtain ⟨ha1, hb1, hz1⟩ := offs α1 (β1 - n * W) hα1 hnβ
  obtain ⟨ha2, hb2, hz2⟩ := offs α2 (β2 - n' * W) hα2 hnβ'
  set a1 : ℝ := c1 * α1 + c2 * (β1 - n * W) with haa1
  set b1 : ℝ := c1 * (β1 - n * W) - c2 * α1 with hbb1
  set a2 : ℝ := c1 * α2 + c2 * (β2 - n' * W) with haa2
  set b2 : ℝ := c1 * (β2 - n' * W) - c2 * α2 with hbb2
  set u : ℂ := x + e * ⟨m * L + α1, β1⟩ with huu
  set v : ℂ := x + e * ⟨(m + 1) * L + α2, β2⟩ with hvv
  have eu : u = g m n + f d * ⟨a1, b1⟩ := by
    rw [hz1, huu]
    simp only [hg]
    rw [add_assoc, ← mul_add]
    congr 2
    apply Complex.ext <;> simp
  have ev : v = g (m + 1) n' + f d * ⟨a2, b2⟩ := by
    rw [hz2, hvv]
    simp only [hg]
    rw [add_assoc, ← mul_add]
    congr 2
    apply Complex.ext <;> simp
  -- the grid points
  have grid : ∀ b : ℝ, |b| ≤ 3 / 4 * W → ∃ j : ℤ, j ∈ Finset.Icc (-(J : ℤ)) J ∧
      |b - δ * W * j| ≤ δ * W / 2 ∧ |δ * W * j| ≤ W := by
    intro b hb
    have hδW : 0 < δ * W := by positivity
    set j : ℤ := round (b / (δ * W)) with hj
    have h1 : |b - δ * W * j| ≤ δ * W / 2 := by
      have e : b - δ * W * j = (b / (δ * W) - j) * (δ * W) := by
        have := hδp.ne'
        have := hW0.ne'
        field_simp
      rw [e, abs_mul, abs_of_pos hδW]
      have := mul_le_mul_of_nonneg_right (abs_sub_round (b / (δ * W))) hδW.le
      rw [← hj] at this
      linarith
    have h2 : |δ * W * j| ≤ W := by
      have h3 := abs_sub_abs_le_abs_sub (δ * W * j) b
      rw [abs_sub_comm] at h3
      have h4 := mul_le_mul_of_nonneg_right hδ1 hW0.le
      linarith
    refine ⟨j, ?_, h1, h2⟩
    have h5 : |(j : ℝ)| ≤ J := by
      have h6 : δ * W * |(j : ℝ)| ≤ W := by
        rwa [abs_mul, abs_of_pos hδW] at h2
      have h7 : |(j : ℝ)| ≤ 1 / δ := by
        rw [le_div_iff₀ hδp]
        refine le_of_mul_le_mul_right ?_ hW0
        linarith
      refine h7.trans ((Nat.le_ceil _).trans ?_)
      rw [hJ]; push_cast; linarith
    rw [Finset.mem_Icc]
    have h8 := abs_le.1 h5
    constructor
    · exact_mod_cast h8.1
    · exact_mod_cast h8.2
  obtain ⟨j1, hj1, hj1b, hj1W⟩ := grid b1 hb1
  obtain ⟨j2, hj2, hj2b, hj2W⟩ := grid b2 hb2
  set β1' : ℝ := δ * W * j1 with hβ1'
  set β2' : ℝ := δ * W * j2 with hβ2'
  have eu0 : u0 i j1 = g m n + f d * ⟨0, β1'⟩ := rfl
  have ev0 : v0 i j2 = g (m + 1) n' + f d * ⟨0, β2'⟩ := rfl
  have su : (nearest (ω a) u).Subsingleton := by
    rw [nearest_self hu]; exact subsingleton_singleton
  have sv : (nearest (ω a) v).Subsingleton := by
    rw [nearest_self hv]; exact subsingleton_singleton
  have hD1A : (M + 1) * A ≤ D1 * A := by
    refine mul_le_mul_of_nonneg_right ?_ hA0.le
    rw [hD1]; linarith
  have hD1W : ∀ t : ℝ, |t| ≤ W → |t| ≤ D1 * W := fun t ht =>
    ht.trans (le_mul_of_one_le_left hW0.le (by rw [hD1]; linarith))
  have hz0 : |(0 : ℝ)| ≤ D1 * A := by
    rw [abs_zero]; exact mul_nonneg (by rw [hD1]; linarith) hA0.le
  have hδ00 : δ * W / 2 ≤ δ0 * W := by
    have h1 := mul_le_mul_of_nonneg_right (show δ ≤ δ0 from min_le_left _ _) hW0.le
    have : 0 ≤ δ * W := by positivity
    linarith
  -- move the near end
  have k1 : cst E μ (ω a) (u0 i j1) v ≤ cst E μ (ω a) u v + a1 + 1 / 1000 * A := by
    by_contra h
    refine hnot.1 ⟨0, β1', a1, b1, v, hz0, ha1.trans hD1A, hD1W _ hj1W,
      hD1W _ (hb1.trans (by linarith)), hj1b.trans hδ00, ?_, ?_, ?_, sv, ?_⟩
    · rw [hend, ev, dist_eq_norm, add_sub_cancel_left, norm_mul, hfn, one_mul]
      have h1 : ‖(⟨a2, b2⟩ : ℂ)‖ = ‖(⟨α2, β2 - n' * W⟩ : ℂ)‖ := by
        have := congrArg norm hz2
        rwa [norm_mul, norm_mul, hfn, he, one_mul, one_mul] at this
      rw [h1]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      change |α2| + |β2 - n' * W| ≤ W
      have h2 : A ≤ W / 2 := by
        refine (pow_le_pow_iff_left₀ hA0.le (by positivity) two_ne_zero).1 ?_
        rw [div_pow, hW2]
        have := mul_le_mul_of_nonneg_right hMA.2.2 hA0.le
        have : 0 ≤ L * A := by positivity
        nlinarith
      linarith
    · rw [← eu0]; exact (hq i j1).1
    · rwa [← eu]
    · rw [← eu, ← eu0, sub_zero]
      exact not_le.1 h
  -- move the far end
  have nf : ∀ a' b' : ℝ, g (m + 1) n' + -f d * ⟨-a', -b'⟩ = g (m + 1) n' + f d * ⟨a', b'⟩ := by
    intro a' b'
    have e1 : (⟨-a', -b'⟩ : ℂ) = -⟨a', b'⟩ := by apply Complex.ext <;> simp
    rw [e1, neg_mul_neg]
  have k2 : cst E μ (ω a) (v0 i j2) (u0 i j1)
      ≤ cst E μ (ω a) v (u0 i j1) + (-a2) + 1 / 1000 * A := by
    by_contra h
    have en0 : g (m + 1) n' + -f d * ⟨0, -β2'⟩ = v0 i j2 := by
      have := nf 0 β2'
      rwa [neg_zero] at this
    have en1 : g (m + 1) n' + -f d * ⟨-a2, -b2⟩ = v := by rw [nf, ← ev]
    refine hnot.2.1 ⟨0, -β2', -a2, -b2, u0 i j1, hz0, by rw [abs_neg]; exact ha2.trans hD1A,
      by rw [abs_neg]; exact hD1W _ hj2W, by rw [abs_neg]; exact hD1W _ (hb2.trans (by linarith)),
      ?_, ?_, by rw [en0]; exact (hq i j2).2, by rwa [en1], (hq i j1).1, ?_⟩
    · have e1 : -b2 - -β2' = -(b2 - β2') := by ring
      rw [e1, abs_neg]
      exact hj2b.trans hδ00
    · have e1 : g (m + 1) n' + -f d * ((σ d : ℝ) : ℂ) = g m n := by
        rw [← hend m n n', ← hd]; ring
      rw [e1, eu0, dist_eq_norm, add_sub_cancel_left, norm_mul, hfn, one_mul]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      change |(0 : ℝ)| + |β1'| ≤ W
      rw [abs_zero, zero_add]; exact hj1W
    · rw [en0, en1, sub_zero]
      exact not_le.1 h
  -- the distance between the grid points
  set σ' : ℝ := dist (u0 i j1) (v0 i j2) with hσ'
  have hσ'n : σ' = ‖(⟨σ d, β2' - β1'⟩ : ℂ)‖ := by
    have e1 : v0 i j2 - u0 i j1 = f d * ⟨σ d, β2' - β1'⟩ := by
      have e2 : (⟨σ d, β2' - β1'⟩ : ℂ) = ((σ d : ℝ) : ℂ) + ⟨0, β2'⟩ - ⟨0, β1'⟩ := by
        apply Complex.ext <;> simp
      rw [ev0, eu0, ← hend m n n', ← hd, e2]; ring
    rw [hσ', dist_comm, dist_eq_norm, e1, norm_mul, hfn, one_mul]
  have hsq : σ' ^ 2 = σ d ^ 2 + (β2' - β1') ^ 2 := by
    rw [hσ'n, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hσσ' : σ d ≤ σ' := by
    rw [hσ'n]
    exact le_trans (le_abs_self _) (Complex.abs_re_le_norm (⟨σ d, β2' - β1'⟩ : ℂ))
  have hc2W : (β2' - β1') ^ 2 ≤ 4 * (L * A) := by
    have h1 : |β2' - β1'| ≤ 2 * W := (abs_sub _ _).trans (by linarith)
    have := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow, hW2] at this
    linarith
  have hσ'hi : σ' ≤ σ d + 2 * A := by
    refine (pow_le_pow_iff_left₀ (dist_nonneg) (by linarith [hσ0 d]) two_ne_zero).1 ?_
    rw [hsq]
    have := mul_le_mul_of_nonneg_right (hσL d) hA0.le
    nlinarith [sq_nonneg A]
  have hσ'I : σ' ∈ Icc L (L + D2 * A) := by
    refine ⟨(hσL d).trans hσσ', ?_⟩
    have e1 : D2 * A = M ^ 2 * A / 2 + 2 * A := by rw [hD2]; ring
    linarith [hσd.1]
  have k3 : σ' + A / 10 ≤ cst E μ (ω a) (u0 i j1) (v0 i j2) := by
    by_contra h
    exact hnot.2.2 (j1, j2) (Finset.mem_product.2 ⟨hj1, hj2⟩) ⟨hσ'I, not_le.1 h⟩
  -- the distance between the two points
  have duv : dist u v ≤ σ' + (a2 - a1) + 4 * δ * A + 2 * Ec * A ^ 2 / L := by
    have e1 : v - u = f d * ⟨σ d + (a2 - a1), b2 - b1⟩ := by
      have e2 : (⟨σ d + (a2 - a1), b2 - b1⟩ : ℂ) = ((σ d : ℝ) : ℂ) + ⟨a2, b2⟩ - ⟨a1, b1⟩ := by
        apply Complex.ext <;> simp; ring
      rw [ev, eu, ← hend m n n', ← hd, e2]; ring
    have e3 : dist u v = √((σ d + (a2 - a1)) ^ 2 + (b2 - b1) ^ 2) := by
      rw [dist_comm, dist_eq_norm, e1, norm_mul, hfn, one_mul, Complex.norm_def,
        Complex.normSq_apply]
      congr 1; ring
    have ha12 : |a2 - a1| ≤ 2 * (M + 1) * A := (abs_sub _ _).trans (by linarith)
    have ha12' := abs_le.1 ha12
    rw [e3]
    refine dist_compare (c := β2' - β1') hA0.le hL0 ?_ (hσL d) hσσ' hsq hc2W ?_ hδp.le hEc0.le rfl ?_
    · have := hσL d
      linarith [hMA.1, hMA.2.2]
    · have h1 : |(b2 - b1) - (β2' - β1')| ≤ δ * W := by
        have e4 : (b2 - b1) - (β2' - β1') = (b2 - β2') - (b1 - β1') := by ring
        rw [e4]
        exact (abs_sub _ _).trans (by linarith)
      have h2 : |(b2 - b1) + (β2' - β1')| ≤ 4 * W := by
        refine (abs_add_le _ _).trans ?_
        have h3 : |b2 - b1| ≤ 3 / 2 * W := (abs_sub _ _).trans (by linarith)
        have h4 : |β2' - β1'| ≤ 2 * W := (abs_sub _ _).trans (by linarith)
        linarith
      have h5 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      rw [← abs_mul] at h5
      have e5 : δ * W * (4 * W) = 4 * δ * (L * A) := by rw [← hW2]; ring
      have e6 : (b2 - b1) ^ 2 - (β2' - β1') ^ 2
          = ((b2 - b1) - (β2' - β1')) * ((b2 - b1) + (β2' - β1')) := by ring
      rw [e6, ← e5]
      exact (le_abs_self _).trans h5
    · have e7 : Ec * A = 2 * A + 4 * (M + 1) * A + 2 * A := by rw [hEc]; ring
      linarith [ha12'.1]
  have small : 2 * Ec * A ^ 2 / L ≤ A / 1000 := by
    rw [div_le_iff₀ hL0]
    have := mul_le_mul_of_nonneg_right hAE hA0.le
    have e1 : 2000 * Ec * A * A = 1000 * (2 * Ec * A ^ 2) := by ring
    linarith
  have hsmall : 4 * δ * A ≤ A / 250 := by
    have := mul_le_mul_of_nonneg_right hδ1 hA0.le
    linarith
  rw [cst_comm hE μ (v0 i j2), cst_comm hE μ v] at k2
  change cst E μ (ω a) u v < dist u v + A / 16 at hlt
  linarith

end Ch2
end ProximityRoutesKPZ
