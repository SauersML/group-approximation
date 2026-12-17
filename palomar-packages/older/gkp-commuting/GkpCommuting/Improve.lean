/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GkpCommuting.Averaging
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic

/-!
# Improving an almost invariant set

* `exists_threshold`: a level that is crossed by few of finitely many short intervals.
* `exists_improvement`: a finite set with a small enough boundary, that feels little of the bad
  points, can be changed at a quarter of its points so that its boundary becomes as small as one
  likes. The bound `ε₀` on the first boundary does not depend on how small the second one is.
-/

@[expose] public section

set_option autoImplicit false

namespace GkpCommuting

open MeasureTheory
open scoped InnerProductSpace Finset

/-- **A level that few intervals contain.** Among the levels between `α` and `β` there is one that
lies in few of the intervals `[u a, v a)`. -/
theorem exists_threshold {I : Type*} [Fintype I] {α β : ℝ} (hαβ : α < β) (u v l : I → ℝ)
    (h0 : ∀ a, 0 ≤ l a) (h : ∀ a, v a - u a ≤ l a ∨ β - α ≤ l a ∨ v a ≤ α) :
    ∃ θ : ℝ, α < θ ∧ θ < β ∧
      (β - α) * ∑ a, (if u a ≤ θ ∧ θ < v a then (1 : ℝ) else 0) ≤ ∑ a, l a := by
  have hpos : 0 < β - α := sub_pos.mpr hαβ
  have hvol : (volume : Measure ℝ).real (Set.Ioo α β) = β - α :=
    Real.volume_real_Ioo_of_le hαβ.le
  have hint : ∀ a, IntegrableOn ((Set.Ico (u a) (v a)).indicator fun _ => (1 : ℝ))
      (Set.Ioo α β) volume := fun a =>
    IntegrableOn.indicator (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ico
  have hne : (volume : Measure ℝ) (Set.Ioo α β) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr hpos).ne'
  have hsumint : IntegrableOn
      (fun θ => ∑ a, (Set.Ico (u a) (v a)).indicator (fun _ => (1 : ℝ)) θ)
      (Set.Ioo α β) volume := integrable_finsetSum _ fun a _ => hint a
  obtain ⟨θ, hθ, hle⟩ := exists_le_setAverage hne measure_Ioo_lt_top.ne hsumint
  have hterm : ∀ a, ∫ x in Set.Ioo α β,
      (Set.Ico (u a) (v a)).indicator (fun _ => (1 : ℝ)) x ≤ l a := by
    intro a
    rw [setIntegral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one]
    rcases h a with h1 | h1 | h1
    · calc (volume : Measure ℝ).real (Set.Ioo α β ∩ Set.Ico (u a) (v a))
          ≤ (volume : Measure ℝ).real (Set.Ico (u a) (v a)) :=
            measureReal_mono Set.inter_subset_right measure_Ico_lt_top.ne
        _ = max (v a - u a) 0 := Real.volume_real_Ico
        _ ≤ l a := max_le h1 (h0 a)
    · calc (volume : Measure ℝ).real (Set.Ioo α β ∩ Set.Ico (u a) (v a))
          ≤ (volume : Measure ℝ).real (Set.Ioo α β) :=
            measureReal_mono Set.inter_subset_left measure_Ioo_lt_top.ne
        _ = β - α := hvol
        _ ≤ l a := h1
    · have h2 : Set.Ioo α β ∩ Set.Ico (u a) (v a) = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x hx => ?_
        have h3 : α < x := hx.1.1
        have h4 : x < v a := hx.2.2
        linarith
      rw [h2, measureReal_empty]
      exact h0 a
  have hcount : ∑ a, (Set.Ico (u a) (v a)).indicator (fun _ => (1 : ℝ)) θ =
      ∑ a, (if u a ≤ θ ∧ θ < v a then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hh : u a ≤ θ ∧ θ < v a
    · rw [Set.indicator_of_mem (Set.mem_Ico.mpr hh), if_pos hh]
    · rw [Set.indicator_of_notMem (fun h' => hh (Set.mem_Ico.mp h')), if_neg hh]
  refine ⟨θ, hθ.1, hθ.2, ?_⟩
  rw [setAverage_eq, hvol, integral_finsetSum _ (fun a _ => hint a), smul_eq_mul, hcount,
    le_inv_mul_iff₀ hpos] at hle
  exact hle.trans (Finset.sum_le_sum fun a _ => hterm a)

section Finite

variable {A : Type} [Fintype A] [DecidableEq A]

theorem card_le_of_far {U S : Finset A} {f : EuclideanSpace ℝ A}
    (hf : ‖f - ind U‖ ^ 2 ≤ (#U : ℝ) / 36) (hS : ∀ a ∈ S, 1 / 9 ≤ (f a - ind U a) ^ 2) :
    (#S : ℝ) ≤ #U / 4 := by
  have h1 : (#S : ℝ) * (1 / 9) ≤ ‖f - ind U‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc (#S : ℝ) * (1 / 9) = ∑ _a ∈ S, (1 / 9 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ S, (f - ind U) a ^ 2 := Finset.sum_le_sum fun a ha => hS a ha
      _ ≤ ∑ a, (f - ind U) a ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun a _ _ => sq_nonneg _
  linarith

/-- The superlevel sets of a function close to the indicator function of `U`. -/
theorem superlevel_close {U : Finset A} {f : EuclideanSpace ℝ A}
    (hf : ‖f - ind U‖ ^ 2 ≤ (#U : ℝ) / 36) {θ : ℝ} (h1 : 1 / 3 ≤ θ) (h2 : θ ≤ 2 / 3) :
    (#(U \ ({a | θ < f a} : Finset A)) : ℝ) ≤ #U / 4 ∧
      (#({a | θ < f a} : Finset A) : ℝ) ≤ 5 / 4 * #U := by
  have h3 : (#(U \ ({a | θ < f a} : Finset A)) : ℝ) ≤ #U / 4 := by
    refine card_le_of_far hf fun a ha => ?_
    rw [Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt] at ha
    have h4 := ha.2 (Finset.mem_univ a)
    rw [ind_apply, if_pos ha.1]
    nlinarith
  have h5 : (#(({a | θ < f a} : Finset A) \ U) : ℝ) ≤ #U / 4 := by
    refine card_le_of_far hf fun a ha => ?_
    rw [Finset.mem_sdiff, Finset.mem_filter] at ha
    have h4 := ha.1.2
    rw [ind_apply, if_neg ha.2]
    nlinarith
  have h6 : (#({a | θ < f a} : Finset A) : ℝ) ≤ #(({a | θ < f a} : Finset A) \ U) + #U := by
    exact_mod_cast Finset.card_le_card_sdiff_add_card
  exact ⟨h3, by linarith⟩

/-- A function moves little under `σ i` if it is close to its average. -/
theorem System.sum_sq_move_le {p m : ℕ} (D : System p m A) (i : Fin m) (f : EuclideanSpace ℝ A) :
    ∑ a, (f a - f (D.σ i a)) ^ 2 ≤ 4 * ‖f - D.proj i f‖ ^ 2 := by
  have h1 : ∀ a, (f a - f (D.σ i a)) ^ 2 ≤
      2 * (f - D.proj i f) a ^ 2 + 2 * (f - D.proj i f) (D.σ i a) ^ 2 := by
    intro a
    have h2 : D.proj i f (D.σ i a) = D.proj i f a := mean_shift (D.order i) f a
    rw [PiLp.sub_apply, PiLp.sub_apply, h2]
    nlinarith [sq_nonneg ((f a - D.proj i f a) + (f (D.σ i a) - D.proj i f a))]
  have h3 : ∑ a, (f - D.proj i f) (D.σ i a) ^ 2 = ∑ a, (f - D.proj i f) a ^ 2 :=
    Equiv.sum_comp (D.σ i) fun a => (f - D.proj i f) a ^ 2
  calc ∑ a, (f a - f (D.σ i a)) ^ 2
      ≤ ∑ a, (2 * (f - D.proj i f) a ^ 2 + 2 * (f - D.proj i f) (D.σ i a) ^ 2) :=
        Finset.sum_le_sum fun a _ => h1 a
    _ = 4 * ‖f - D.proj i f‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3,
          EuclideanSpace.real_norm_sq_eq]
        ring

/-- **Rounding.** If `f` is close to the indicator function of `U` and has small energy, one of its
superlevel sets has a small boundary. -/
theorem System.exists_superlevel {p m : ℕ} (D : System p m A) {U : Finset A}
    {f : EuclideanSpace ℝ A} (hf : ‖f - ind U‖ ^ 2 ≤ (#U : ℝ) / 36) {s : ℝ} (hs : 0 < s) :
    ∃ θ : ℝ, 1 / 3 ≤ θ ∧ θ ≤ 2 / 3 ∧
      (boundary D.σ ({a | θ < f a} : Finset A) : ℝ) ≤
        3 * (m * s * (5 / 4 * #U) + 4 * energy D.proj f / s) := by
  obtain ⟨l, hl⟩ : ∃ l : Fin m × A → ℝ, ∀ x, l x =
      if 1 / 3 < f x.2 then |f x.2 - f (D.σ x.1 x.2)| else 0 := ⟨_, fun _ => rfl⟩
  have hl0 : ∀ x, 0 ≤ l x := by
    intro x
    rw [hl]
    split_ifs
    · exact abs_nonneg _
    · exact le_rfl
  obtain ⟨θ, hθ1, hθ2, hθ⟩ := exists_threshold (α := 1 / 3) (β := 2 / 3) (by norm_num)
    (fun x : Fin m × A => f (D.σ x.1 x.2)) (fun x => f x.2) l hl0 (by
      intro x
      rw [hl]
      by_cases hx : 1 / 3 < f x.2
      · rw [if_pos hx]
        exact Or.inl (le_abs_self _)
      · exact Or.inr (Or.inr (not_lt.mp hx)))
  refine ⟨θ, hθ1.le, hθ2.le, ?_⟩
  -- the boundary counts the crossings of the level `θ`
  have hb : (boundary D.σ ({a | θ < f a} : Finset A) : ℝ) =
      ∑ x : Fin m × A, (if f (D.σ x.1 x.2) ≤ θ ∧ θ < f x.2 then (1 : ℝ) else 0) := by
    rw [boundary, Nat.cast_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_boole]
    refine congrArg (fun S : Finset A => (#S : ℝ)) (Finset.ext fun a => ?_)
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, not_and, not_lt]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h3 (Finset.mem_univ _), h2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h3⟩, fun _ => h2⟩
  -- the total length of the jumps
  have hsum : ∑ x, l x ≤ m * s * (5 / 4 * #U) + 4 * energy D.proj f / s := by
    have h1 : ∀ i a, l (i, a) ≤ (if 1 / 3 < f a then s else 0) +
        (f a - f (D.σ i a)) ^ 2 / s := by
      intro i a
      have h2 : 0 ≤ (f a - f (D.σ i a)) ^ 2 / s := div_nonneg (sq_nonneg _) hs.le
      rw [hl]
      show (if 1 / 3 < f a then |f a - f (D.σ i a)| else 0) ≤ _
      by_cases ha : 1 / 3 < f a
      · rw [if_pos ha, if_pos ha]
        have h3 : |f a - f (D.σ i a)| - s ≤ (f a - f (D.σ i a)) ^ 2 / s := by
          rw [le_div_iff₀ hs, ← sq_abs (f a - f (D.σ i a))]
          nlinarith [sq_nonneg (|f a - f (D.σ i a)| - s), abs_nonneg (f a - f (D.σ i a))]
        linarith
      · rw [if_neg ha, if_neg ha]
        linarith
    have h4 : ∀ i, ∑ a, l (i, a) ≤ s * (5 / 4 * #U) + 4 * ‖f - D.proj i f‖ ^ 2 / s := by
      intro i
      have h5 : ∑ a, (if 1 / 3 < f a then s else 0) =
          s * (#({a | 1 / 3 < f a} : Finset A) : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have h6 := (superlevel_close hf le_rfl (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)).2
      calc ∑ a, l (i, a) ≤ ∑ a, ((if 1 / 3 < f a then s else 0) +
            (f a - f (D.σ i a)) ^ 2 / s) := Finset.sum_le_sum fun a _ => h1 i a
        _ = s * (#({a | 1 / 3 < f a} : Finset A) : ℝ) +
            (∑ a, (f a - f (D.σ i a)) ^ 2) / s := by
            rw [Finset.sum_add_distrib, h5, Finset.sum_div]
        _ ≤ s * (5 / 4 * #U) + 4 * ‖f - D.proj i f‖ ^ 2 / s :=
            add_le_add (mul_le_mul_of_nonneg_left h6 hs.le)
              (div_le_div_of_nonneg_right (D.sum_sq_move_le i f) hs.le)
    calc ∑ x, l x = ∑ i, ∑ a, l (i, a) := Fintype.sum_prod_type _
      _ ≤ ∑ i, (s * (5 / 4 * #U) + 4 * ‖f - D.proj i f‖ ^ 2 / s) :=
          Finset.sum_le_sum fun i _ => h4 i
      _ = m * s * (5 / 4 * #U) + 4 * energy D.proj f / s := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum, energy]
          ring
  rw [← hb] at hθ
  linarith

end Finite

/-- **Improvement.** There is `ε₀ > 0`, depending only on `p` and `m`, such that every finite set
whose boundary is at most `ε₀` times its size, and which feels little of the bad points, is close to
a set whose boundary is at most `δ` times its size. -/
theorem exists_improvement {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hmp : ((m : ℝ) - 1) ^ 2 < p) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ δ : ℝ, 0 < δ → ∃ (K : ℕ) (η : ℝ), 0 < η ∧
      ∀ (A : Type) [Fintype A] [DecidableEq A] (D : System p m A) (U : Finset A),
        (boundary D.σ U : ℝ) ≤ ε₀ * #U → ∑ a ∈ U, D.weight K a ≤ η * #U →
        ∃ U' : Finset A, (#(U \ U') : ℝ) ≤ #U / 4 ∧ (#U' : ℝ) ≤ 5 / 4 * #U ∧
          (boundary D.σ U' : ℝ) ≤ δ * #U := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hm0 : (0 : ℝ) < m := by linarith
  obtain ⟨q, hq0, hq⟩ : ∃ q : ℝ, 0 < q ∧ q ^ 2 = (p : ℝ)⁻¹ :=
    ⟨(√p)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hp0), by rw [inv_pow, Real.sq_sqrt hp0.le]⟩
  have hq1 : q < 1 := by
    by_contra hcon
    rw [not_lt] at hcon
    have h4 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    nlinarith
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 1 + q - m * q := ⟨_, rfl⟩
  have hc : 0 < c := by
    by_contra hcon
    rw [not_lt, hcdef] at hcon
    have h4 : (((m : ℝ) - 1) * q) ^ 2 < 1 := by
      rw [mul_pow, hq, mul_inv_lt_iff₀ hp0, one_mul]
      exact hmp
    nlinarith
  have hcm : c ≤ m := by
    rw [hcdef]
    nlinarith
  -- the rate of decay
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = 1 - c / m := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [htdef, sub_nonneg, div_le_one hm0]
    exact hcm
  have ht1 : t < 1 := by
    rw [htdef]
    have := div_pos hc hm0
    linarith
  have hst : √t < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact ht1
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = (1 - √t) / 12 := ⟨_, rfl⟩
  have hr : 0 < r := by
    rw [hrdef]
    linarith
  refine ⟨r ^ 2 / p, div_pos (pow_pos hr 2) hp0, fun δ hδ => ?_⟩
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = δ / (8 * m) := ⟨_, rfl⟩
  have hs : 0 < s := by
    rw [hsdef]
    exact div_pos hδ (by linarith)
  have hsm : m * s = δ / 8 := by
    rw [hsdef]
    field_simp
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = δ * s / 24 := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by
    rw [hlam]
    exact div_pos (mul_pos hδ hs) (by norm_num)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one
    (div_pos hlam0 (by linarith [pow_pos hr 2] : 0 < 2 * r ^ 2)) ht1
  rw [lt_div_iff₀ (by linarith [pow_pos hr 2] : 0 < 2 * r ^ 2)] at hK
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((K : ℝ) ^ 2 + K + 1) * (2 * (m : ℝ) ^ 2) := ⟨_, rfl⟩
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hmm : (0 : ℝ) < 2 * (m : ℝ) ^ 2 := by linarith [pow_pos hm0 2]
  have hN0 : 0 < N := by
    rw [hN]
    exact mul_pos (by linarith [sq_nonneg (K : ℝ)]) hmm
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min (lam / 2) (r ^ 2) / N := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηdef]
    exact div_pos (lt_min (by linarith) (pow_pos hr 2)) hN0
  have hηN : N * η = min (lam / 2) (r ^ 2) := by
    rw [hηdef]
    field_simp
  have hη1 : K * (2 * (m : ℝ) ^ 2 * η) ≤ lam / 2 := by
    calc K * (2 * (m : ℝ) ^ 2 * η) = K * (2 * (m : ℝ) ^ 2) * η := by ring
      _ ≤ N * η := by
          refine mul_le_mul_of_nonneg_right ?_ hη.le
          rw [hN]
          exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (K : ℝ)]) hmm.le
      _ ≤ lam / 2 := hηN.le.trans (min_le_left _ _)
  have hη2 : (K : ℝ) ^ 2 * (2 * (m : ℝ) ^ 2 * η) ≤ r ^ 2 := by
    calc (K : ℝ) ^ 2 * (2 * (m : ℝ) ^ 2 * η) = (K : ℝ) ^ 2 * (2 * (m : ℝ) ^ 2) * η := by ring
      _ ≤ N * η := by
          refine mul_le_mul_of_nonneg_right ?_ hη.le
          rw [hN]
          exact mul_le_mul_of_nonneg_right (by linarith) hmm.le
      _ ≤ r ^ 2 := hηN.le.trans (min_le_right _ _)
  refine ⟨K, η, hη, ?_⟩
  intro A _ _ D U hbU hwU
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (#U : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by
    rw [hu]
    exact Nat.cast_nonneg _
  rw [← hu] at hbU hwU
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 2 * (m : ℝ) ^ 2 * η * u := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by
    rw [he]
    exact mul_nonneg (mul_pos hmm hη).le hu0
  obtain ⟨f, hfdef⟩ : ∃ f : ℕ → EuclideanSpace ℝ A, ∀ k, f k = (mix D.proj ^ k) (ind U) :=
    ⟨_, fun _ => rfl⟩
  have hf0 : f 0 = ind U := by
    rw [hfdef, pow_zero]
    rfl
  have hfs : ∀ k, f (k + 1) = mix D.proj (f k) := by
    intro k
    rw [hfdef, hfdef, pow_succ']
    rfl
  have hfb : ∀ k a, 0 ≤ f k a ∧ f k a ≤ 1 := by
    intro k a
    rw [hfdef]
    exact D.pow_mix_bounds hp hm U k a
  have hfw : ∀ k ≤ K, ∑ a ∈ D.bad, f k a ≤ η * u := by
    intro k hk
    rw [hfdef]
    exact (D.sum_bad_le_weight hp hm U hk).trans hwU
  have hgap : ∀ k < K, c * energy D.proj (f k) ≤ ‖gap D.proj (f k)‖ ^ 2 + e := by
    intro k hk
    have h1 := D.norm_gap_lower hp hq0 hq1 hq (f k)
    have h2 := D.sum_loss_le hp hm (hfb k)
    rw [← hfs k] at h2
    have h3 := hfw k hk.le
    have h4 := hfw (k + 1) hk
    have h5 : m * ∑ i, D.loss (f k) i ≤ e := by
      calc m * ∑ i, D.loss (f k) i
          ≤ m * (m * (∑ a ∈ D.bad, f k a + ∑ a ∈ D.bad, f (k + 1) a)) :=
            mul_le_mul_of_nonneg_left h2 hm0.le
        _ ≤ m * (m * (η * u + η * u)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h3 h4) hm0.le) hm0.le
        _ = e := by rw [he]; ring
    rw [← hcdef] at h1
    linarith
  obtain ⟨hE, hD⟩ := iterate_bounds (D.adj_proj hp) (D.proj_idem hp) hm hc hcm he0 f hfs K hgap
  have hE0 : energy D.proj (f 0) ≤ r ^ 2 * u := by
    rw [hf0]
    refine (D.energy_ind_le hp U).trans ?_
    calc (p : ℝ) * (boundary D.σ U : ℝ) ≤ p * (r ^ 2 / p * u) :=
          mul_le_mul_of_nonneg_left hbU hp0.le
      _ = r ^ 2 * u := by field_simp
  rw [← htdef] at hE hD
  -- the energy after `K` steps
  have hE1 : energy D.proj (f K) ≤ lam * u := by
    have h1 : t ^ K * energy D.proj (f 0) ≤ t ^ K * (r ^ 2 * u) :=
      mul_le_mul_of_nonneg_left hE0 (pow_nonneg ht0 K)
    have h2 : t ^ K * (r ^ 2 * u) ≤ lam / 2 * u := by
      calc t ^ K * (r ^ 2 * u) = t ^ K * (2 * r ^ 2) / 2 * u := by ring
        _ ≤ lam / 2 * u := mul_le_mul_of_nonneg_right (by linarith) hu0
    have h3 : K * e ≤ lam / 2 * u := by
      calc K * e = K * (2 * (m : ℝ) ^ 2 * η) * u := by rw [he]; ring
        _ ≤ lam / 2 * u := mul_le_mul_of_nonneg_right hη1 hu0
    linarith
  -- the distance from the first function
  have hD1 : ‖f K - ind U‖ ^ 2 ≤ u / 36 := by
    have hsu : √u ^ 2 = u := Real.sq_sqrt hu0
    have hru : 0 ≤ r * √u := mul_nonneg hr.le (Real.sqrt_nonneg _)
    have hru2 : (r * √u) ^ 2 = r ^ 2 * u := by rw [mul_pow, hsu]
    have h1 : √(energy D.proj (f 0)) ≤ r * √u :=
      Real.sqrt_le_iff.mpr ⟨hru, by rw [hru2]; exact hE0⟩
    have h2 : K * √e ≤ r * √u := by
      refine le_of_sq_le_sq ?_ hru
      rw [hru2, mul_pow, Real.sq_sqrt he0]
      calc (K : ℝ) ^ 2 * e = (K : ℝ) ^ 2 * (2 * (m : ℝ) ^ 2 * η) * u := by rw [he]; ring
        _ ≤ r ^ 2 * u := mul_le_mul_of_nonneg_right hη2 hu0
    have h3 : ‖f K - ind U‖ ≤ √u / 6 := by
      rw [← hf0]
      refine hD.trans ?_
      have h4 : 0 < 1 - √t := by linarith
      rw [div_le_iff₀ h4]
      have h5 : r * √u = √u * (1 - √t) / 12 := by rw [hrdef]; ring
      linarith
    calc ‖f K - ind U‖ ^ 2 ≤ (√u / 6) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ = u / 36 := by rw [div_pow, hsu]; norm_num
  rw [hu] at hD1
  obtain ⟨θ, hθ1, hθ2, hθ⟩ := D.exists_superlevel hD1 hs
  obtain ⟨h1, h2⟩ := superlevel_close hD1 hθ1 hθ2
  refine ⟨_, h1, h2, hθ.trans ?_⟩
  rw [← hu]
  have h3 : 4 * energy D.proj (f K) / s ≤ δ / 6 * u := by
    rw [div_le_iff₀ hs]
    calc 4 * energy D.proj (f K) ≤ 4 * (lam * u) := by linarith
      _ = δ / 6 * u * s := by rw [hlam]; ring
  have h4 : 0 ≤ δ * u := mul_nonneg hδ.le hu0
  rw [hsm]
  linarith

end GkpCommuting
