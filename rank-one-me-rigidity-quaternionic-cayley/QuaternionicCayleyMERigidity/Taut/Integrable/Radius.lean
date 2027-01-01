/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Integrable.Change
public import QuaternionicCayleyMERigidity.Taut.Integrable.Rounding

/-!
# The distance to a nearly fixed section has a small tail

Let `z` and `o` be two sections of a cocycle over an action with a spectral gap. Suppose that at the
scale `lam` the section `o` is moved little, that `z` is moved by more than `2 ^ i * lam` on a set
of measure at most `ε / d ^ i` for each `i`, and that `z` and `o` are at distance at least `lam /
16` on a set of measure at most `C₀ * ε`. Then their distance is at most `R * lam` outside of a set
of measure `ε / (4 (|S| + 1))`, and `R` does not depend on the sections (`exists_radius`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open QuaternionicCayleyMERigidity.Lib.WordMetric

namespace QuaternionicCayleyMERigidity.Lib.Taut.Integrable

variable {G X H : Type*} [Group G] [MulAction G X] [Group H]

/-- The distance between two sections changes from `x` to `s x` by at most the sum of their
displacements. -/
theorem abs_wordDist_sub_le {S : Finset G} {T : Set H} (hT : IsSymmetricGeneratingSet T)
    {c : G → X → H} (z o : X → H) {s : G} (hs : s ∈ S) (x : X) :
    |(wordDist T (o (s • x)) (z (s • x)) : ℝ) - wordDist T (o x) (z x)| ≤
      disp S T c z x + disp S T c o x := by
  have h1 := le_disp (T := T) (c := c) z hs x
  have h2 := le_disp (T := T) (c := c) o hs x
  have h3 := wordDist_triangle hT (o (s • x)) (c s x * o x) (z (s • x))
  have h4 := wordDist_triangle hT (c s x * o x) (c s x * z x) (z (s • x))
  have h5 := wordDist_triangle hT (c s x * o x) (o (s • x)) (c s x * z x)
  have h6 := wordDist_triangle hT (o (s • x)) (z (s • x)) (c s x * z x)
  have h7 := wordDist_left_invariant T (c s x) (o x) (z x)
  have h8 := wordDist_comm hT (c s x * z x) (z (s • x))
  have h9 := wordDist_comm hT (c s x * o x) (o (s • x))
  have h10 : wordDist T (o (s • x)) (z (s • x)) ≤
      wordDist T (o x) (z x) + (disp S T c z x + disp S T c o x) := by omega
  have h11 : wordDist T (o x) (z x) ≤
      wordDist T (o (s • x)) (z (s • x)) + (disp S T c z x + disp S T c o x) := by omega
  have h12 : (wordDist T (o (s • x)) (z (s • x)) : ℝ) ≤
      wordDist T (o x) (z x) + (disp S T c z x + disp S T c o x) := by exact_mod_cast h10
  have h13 : (wordDist T (o x) (z x) : ℝ) ≤
      wordDist T (o (s • x)) (z (s • x)) + (disp S T c z x + disp S T c o x) := by
    exact_mod_cast h11
  rw [abs_le]
  constructor <;> linarith

/-- The truncated distance. -/
noncomputable def cut (R t : ℝ) : ℝ := min (max (t - R) 0 / R) 1

theorem cut_nonneg {R : ℝ} (hR : 0 < R) (t : ℝ) : 0 ≤ cut R t :=
  le_min (div_nonneg (le_max_right _ _) hR.le) zero_le_one

theorem cut_le_one (R t : ℝ) : cut R t ≤ 1 := min_le_right _ _

theorem cut_of_le {R t : ℝ} (h : t ≤ R) : cut R t = 0 := by
  rw [cut, max_eq_right (by linarith), zero_div]
  exact min_eq_left zero_le_one

theorem cut_of_ge {R t : ℝ} (hR : 0 < R) (h : 2 * R ≤ t) : cut R t = 1 := by
  refine min_eq_right ?_
  rw [le_div_iff₀ hR, one_mul]
  exact le_max_of_le_left (by linarith)

theorem abs_cut_sub_le {R : ℝ} (hR : 0 < R) (t t' : ℝ) : |cut R t - cut R t'| ≤ |t - t'| / R := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), ← sub_div, abs_div, abs_of_pos hR]
  refine div_le_div_of_nonneg_right ?_ hR.le
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), sub_sub_sub_cancel_right]

theorem measurable_cut (R : ℝ) : Measurable (cut R) :=
  (((measurable_id.sub_const R).max measurable_const).div_const R).min measurable_const

variable [MeasurableSpace X] [MeasurableConstSMul G X] [Countable H]

theorem exists_radius {S : Finset G} {T : Set H} {c : G → X → H} (hsys : IsSystem S T c)
    {μ : Measure X} [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ] {K C₀ d : ℝ}
    (hK : 0 ≤ K) (hgap : HasGap μ S K) (hC₀ : 0 ≤ C₀) (hd1 : 1 < d) (hd2 : d ≤ 2) :
    ∃ (R : ℕ) (τ₁ η : ℝ), 1 ≤ R ∧ 0 < τ₁ ∧ τ₁ ≤ 1 ∧ 0 < η ∧
      ∀ (z o : X → H) (lam ε : ℝ), HasLevels z → HasLevels o → 0 < lam → 0 < ε → ε ≤ η →
        (∀ i : ℕ, μ.real {x | 2 ^ i * lam < disp S T c z x} ≤ ε / d ^ i) →
        μ.real {x | τ₁ * lam < disp S T c o x} ≤ τ₁ * ε →
        μ.real {x | lam / 16 < wordDist T (o x) (z x)} ≤ C₀ * ε →
        μ.real {x | R * lam < wordDist T (o x) (z x)} ≤ ε / (4 * (S.card + 1)) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = S.card + 1 := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  have hb : 0 < 1 / (12 * m) := by positivity
  have hd0 : 0 < d := by linarith
  -- the constants
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (K * S.card * (8 * C₀ + 1) * (12 * m)) hd1
  have hdi : 0 < d ^ i := pow_pos hd0 i
  have hi' : K * S.card * (8 * C₀ + 1) / d ^ i ≤ 1 / (12 * m) := by
    rw [div_le_div_iff₀ hdi (by positivity), one_mul]
    exact hi.le
  obtain ⟨τ₁, h1τ, h2τ, h3τ⟩ := exists_small_factor (A := K * S.card) (by positivity) hb
  obtain ⟨η, h1η, _, h3η⟩ := exists_small_factor (A := C₀ ^ 2) (by positivity) hb
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 2 ^ i := ⟨_, rfl⟩
  have hw1 : 1 ≤ w := by rw [hw]; exact one_le_pow₀ (by norm_num)
  have hw0 : 0 < w := by linarith
  have hw2 : 1 / w ^ 2 ≤ 1 / d ^ i := by
    refine one_div_le_one_div_of_le hdi ?_
    calc d ^ i ≤ 2 ^ i := pow_le_pow_left₀ hd0.le hd2 i
      _ = w := hw.symm
      _ ≤ w ^ 2 := by nlinarith
  refine ⟨2 * (2 ^ i) ^ 2, τ₁, η, Nat.one_le_iff_ne_zero.2 (by positivity), h1τ, h2τ, h1η, ?_⟩
  intro z o lam ε hz ho hlam hε hεη htail hoτ hzo
  have hRcast : ((2 * (2 ^ i) ^ 2 : ℕ) : ℝ) = 2 * w ^ 2 := by
    rw [hw]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hRcast, ← hm]
  have hwsq : 0 < w ^ 2 := by positivity
  -- the function
  let u : X → ℝ := fun x => wordDist T (o x) (z x)
  have hu : Measurable u := ho.measurable₂ hz fun a b => (wordDist T a b : ℝ)
  let f : X → ℝ := fun x => cut (w ^ 2) (u x / lam)
  have hfm : Measurable f := (measurable_cut _).comp (hu.div_const lam)
  have hf0 : ∀ x, 0 ≤ f x := fun x => cut_nonneg hwsq _
  have hf1 : ∀ x, f x ≤ 1 := fun x => cut_le_one _ _
  have hfb : ∀ x, |f x| ≤ 1 := fun x => by rw [abs_of_nonneg (hf0 x)]; exact hf1 x
  have hfB : IsBdd f := ⟨hfm, 1, hfb⟩
  have hfz : ∀ x, u x ≤ lam / 16 → f x = 0 := fun x hx => by
    refine cut_of_le ?_
    rw [div_le_iff₀ hlam]
    have h1 := mul_le_mul_of_nonneg_right (one_le_pow₀ hw1 : 1 ≤ w ^ 2) hlam.le
    linarith
  have hDz := measurable_disp_real S T hsys.levels hz
  have hDo := measurable_disp_real S T hsys.levels ho
  have hsm : ∀ s : G, Measurable fun x : X => s • x := fun s => measurable_const_smul s
  have hEμ : μ.real {x | lam / 16 < u x} ≤ C₀ * ε := hzo
  -- its integral
  have hfint : ∫ x, f x ∂μ ≤ C₀ * ε := by
    have h1 : ∫ x, f x ∂μ ≤ ∫ x, above (lam / 16) (u x) ∂μ := by
      refine integral_mono (hfB.integrable μ) ((isBdd_above hu _).integrable μ) fun x => ?_
      by_cases hx : lam / 16 < u x
      · simp only [above_of_lt hx]
        exact hf1 x
      · simp only [above_of_le (not_lt.1 hx), hfz x (not_lt.1 hx), le_refl]
    rw [integral_above hu] at h1
    exact h1.trans hEμ
  -- its change
  have hdf : ∀ s ∈ S, ∫ x, (f (s • x) - f x) ^ 2 ∂μ ≤ ((8 * C₀ + 1) / d ^ i + τ₁) * ε := by
    intro s hs
    have hpt : ∀ x, (f (s • x) - f x) ^ 2 ≤ 4 / w ^ 2 * (above (lam / 16) (u x) +
        above (lam / 16) (u (s • x))) + (above (2 ^ i * lam) (disp S T c z x) +
          above (τ₁ * lam) (disp S T c o x)) := by
      intro x
      have p1 := above_nonneg (lam / 16) (u x)
      have p2 := above_nonneg (lam / 16) (u (s • x))
      have p3 := above_nonneg (2 ^ i * lam) (disp S T c z x)
      have p4 := above_nonneg (τ₁ * lam) (disp S T c o x)
      have p5 : 0 ≤ 4 / w ^ 2 * (above (lam / 16) (u x) + above (lam / 16) (u (s • x))) := by
        positivity
      have hbig : (f (s • x) - f x) ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one, abs_le]
        constructor <;> linarith [hf0 x, hf1 x, hf0 (s • x), hf1 (s • x)]
      by_cases h1 : 2 ^ i * lam < disp S T c z x
      · rw [above_of_lt h1] at p3 ⊢
        linarith
      by_cases h2 : τ₁ * lam < disp S T c o x
      · rw [above_of_lt h2] at p4 ⊢
        linarith
      by_cases h3 : lam / 16 < u x ∨ lam / 16 < u (s • x)
      · have h4 : |f (s • x) - f x| ≤ 2 / w := by
          refine (abs_cut_sub_le hwsq _ _).trans ?_
          have h5 := abs_wordDist_sub_le (c := c) hsys.gen' z o hs x
          have h6 : |u (s • x) / lam - u x / lam| ≤ 2 * w := by
            rw [← sub_div, abs_div, abs_of_pos hlam, div_le_iff₀ hlam]
            refine h5.trans ?_
            rw [← hw] at h1
            have h7 := not_lt.1 h1
            have h8 := not_lt.1 h2
            have h9 := mul_le_mul_of_nonneg_right (h2τ.trans hw1) hlam.le
            linarith
          rw [div_le_div_iff₀ hwsq hw0]
          nlinarith
        have h5 : (f (s • x) - f x) ^ 2 ≤ 4 / w ^ 2 := by
          rw [← sq_abs]
          refine (pow_le_pow_left₀ (abs_nonneg _) h4 2).trans (le_of_eq ?_)
          rw [div_pow]
          norm_num
        have h6 : 1 ≤ above (lam / 16) (u x) + above (lam / 16) (u (s • x)) := by
          rcases h3 with h | h
          · rw [above_of_lt h]
            linarith
          · rw [above_of_lt h]
            linarith
        have h7 : 4 / w ^ 2 ≤
            4 / w ^ 2 * (above (lam / 16) (u x) + above (lam / 16) (u (s • x))) :=
          le_mul_of_one_le_right (by positivity) h6
        linarith
      · rw [not_or, not_lt, not_lt] at h3
        rw [hfz x h3.1, hfz (s • x) h3.2, sub_zero, zero_pow two_ne_zero]
        linarith
    have b1 := (isBdd_above hu (lam / 16)).add ((isBdd_above hu (lam / 16)).comp (hsm s))
    have b2 := (isBdd_above hDz (2 ^ i * lam)).add (isBdd_above hDo (τ₁ * lam))
    have b3 : IsBdd fun x => (f (s • x) - f x) ^ 2 := by
      have h1 := (hfB.comp (hsm s)).sub hfB
      simp only [sq]
      exact h1.mul h1
    have h1 := integral_mono (b3.integrable μ) (((b1.const_mul _).add b2).integrable μ) hpt
    have hshift : ∫ x, above (lam / 16) (u (s • x)) ∂μ = μ.real {x | lam / 16 < u x} := by
      rw [integral_smul_eq_self (fun x => above (lam / 16) (u x)), integral_above hu]
    rw [integral_add ((b1.const_mul _).integrable μ) (b2.integrable μ), integral_const_mul,
      integral_add ((isBdd_above hu _).integrable μ)
        (((isBdd_above hu (lam / 16)).comp (hsm s)).integrable μ), hshift, integral_above hu,
      integral_add ((isBdd_above hDz _).integrable μ) ((isBdd_above hDo _).integrable μ),
      integral_above hDz, integral_above hDo] at h1
    have h2 := htail i
    have h3 : 4 / w ^ 2 * (μ.real {x | lam / 16 < u x} + μ.real {x | lam / 16 < u x}) ≤
        4 / w ^ 2 * (C₀ * ε + C₀ * ε) := by gcongr
    have h4 : 4 / w ^ 2 * (C₀ * ε + C₀ * ε) ≤ 8 * C₀ / d ^ i * ε := by
      have h5 : 4 / w ^ 2 * (C₀ * ε + C₀ * ε) = 8 * C₀ * ε * (1 / w ^ 2) := by ring
      have h6 : 8 * C₀ / d ^ i * ε = 8 * C₀ * ε * (1 / d ^ i) := by ring
      rw [h5, h6]
      exact mul_le_mul_of_nonneg_left hw2 (by positivity)
    calc _ ≤ _ := h1
      _ ≤ 8 * C₀ / d ^ i * ε + (ε / d ^ i + τ₁ * ε) := add_le_add (h3.trans h4) (add_le_add h2 hoτ)
      _ = _ := by ring
  -- the gap
  have h1 := hgap f 1 hfm hfb
  have h2 : K * ∑ s ∈ S, ∫ x, (f (s • x) - f x) ^ 2 ∂μ ≤
      (K * S.card * (8 * C₀ + 1) / d ^ i + K * S.card * τ₁) * ε := by
    have h3 := Finset.sum_le_sum hdf
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    refine (mul_le_mul_of_nonneg_left h3 hK).trans (le_of_eq ?_)
    ring
  have h3 : (∫ x, f x ∂μ) ^ 2 ≤ C₀ ^ 2 * ε * ε := by
    refine (pow_le_pow_left₀ (integral_nonneg hf0) hfint 2).trans (le_of_eq ?_)
    ring
  have h4 : ∫ x, f x ^ 2 ∂μ ≤ ε / (4 * m) := by
    have h5 := h3τ τ₁ h1τ.le le_rfl
    have h6 := h3η ε hε.le hεη
    calc ∫ x, f x ^ 2 ∂μ ≤ _ := h1
      _ ≤ (K * S.card * (8 * C₀ + 1) / d ^ i + K * S.card * τ₁) * ε + C₀ ^ 2 * ε * ε :=
          add_le_add h2 h3
      _ ≤ (1 / (12 * m) + 1 / (12 * m)) * ε + 1 / (12 * m) * ε :=
          add_le_add (mul_le_mul_of_nonneg_right (add_le_add hi' h5) hε.le)
            (mul_le_mul_of_nonneg_right h6 hε.le)
      _ = ε / (4 * m) := by ring
  have h5 : μ.real {x | 2 * w ^ 2 * lam < u x} ≤ ∫ x, f x ^ 2 ∂μ := by
    rw [← integral_above hu]
    have b : IsBdd fun x => f x ^ 2 := by
      simp only [sq]
      exact hfB.mul hfB
    refine integral_mono ((isBdd_above hu _).integrable μ) (b.integrable μ) fun x => ?_
    by_cases hx : 2 * w ^ 2 * lam < u x
    · have h6 : f x = 1 := by
        refine cut_of_ge hwsq ?_
        rw [le_div_iff₀ hlam]
        exact hx.le
      simp only [above_of_lt hx, h6, one_pow, le_refl]
    · simp only [above_of_le (not_lt.1 hx)]
      exact sq_nonneg _
  exact h5.trans h4

end QuaternionicCayleyMERigidity.Lib.Taut.Integrable
