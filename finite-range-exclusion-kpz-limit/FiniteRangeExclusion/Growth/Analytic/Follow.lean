/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Analytic.Tests

/-!
# Two rules with the same correlations in the limit

The theorems in `Blend` and `Tests` take two limits one after the other, first in the size of the
system and then in the time, and they assume that the first limit exists for every mixture of the
two rules.  Here there is one index `i` for everything, the size, the time and the test functions,
and one filter.  No limit has to exist, only differences go to zero.

* `Analytic.tendsto_of_small_along`: functions of `k` that are analytic and bounded near `[0, 1]`
  and converge to `a` for small `k` converge to `a` for all `k` in `[0, 1]`.  This is Vitali's
  theorem and the identity theorem.
* `Rings.tendsto_sub_of_small_blend`: if `c i` times the correlation of the mixture
  `(1 - k) A + k B` differs from some numbers `b i` by something that goes to zero for small `k`,
  then it does so for `k = 1`.
* `Rings.tendsto_sub_of_small_tests`: let `R` be a third rule.  If for small `k` the values of `J`
  for the mixture and for `R`, times `c i`, differ by something that goes to zero, for all choices
  of the test functions, then the correlations of `B` and of `R`, times `c i`, differ by something
  that goes to zero.  In the use the test functions are increasing.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology

namespace FiniteRangeExclusion.Growth.Analytic

/-- **Convergence for small real arguments is convergence on `[0, 1]`**, along any filter.  The
functions `F i` are analytic and bounded by `C` on a connected open set `U` that contains `[0, 1]`,
for late `i`. -/
theorem tendsto_of_small_along {ι : Type*} {l : Filter ι} [l.NeBot] {U : Set ℂ} (hU : IsOpen U)
    (hc : IsPreconnected U) (h01 : ∀ k ∈ Set.Icc (0 : ℝ) 1, (k : ℂ) ∈ U) {F : ι → ℂ → ℂ} {C : ℝ}
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U ∧ ∀ z ∈ U, ‖F i z‖ ≤ C) {a : ℂ} {k₁ : ℝ}
    (hk₁ : 0 < k₁) (ha : ∀ k ∈ Set.Icc (0 : ℝ) k₁, Tendsto (fun i ↦ F i k) l (𝓝 a)) :
    ∀ k ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun i ↦ F i k) l (𝓝 a) := by
  have h0 : (0 : ℂ) ∈ U := by simpa using h01 0 ⟨le_rfl, zero_le_one⟩
  have hk₂ : 0 < min k₁ 1 := lt_min hk₁ zero_lt_one
  have hsmall : ∀ k ∈ Set.Icc (0 : ℝ) (min k₁ 1), Tendsto (fun i ↦ F i k) l (𝓝 a) := fun k hk ↦
    ha k ⟨hk.1, hk.2.trans (min_le_left _ _)⟩
  obtain ⟨f, hf, -, hlim⟩ := exists_limit hU hc hF h0
    (frequently_ofReal hk₂ fun k hk ↦ ⟨a, hsmall k hk⟩)
  have hfa : Set.EqOn f (fun _ ↦ a) U := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (hf.analyticOnNhd hU)
      analyticOnNhd_const hc h0 (frequently_ofReal hk₂ fun k hk ↦ ?_)
    exact tendsto_nhds_unique
      (hlim.tendsto_at (h01 k ⟨hk.1, hk.2.trans (min_le_right _ _)⟩)) (hsmall k hk)
  intro k hk
  have h2 : f k = a := hfa (h01 k hk)
  have h3 := hlim.tendsto_at (h01 k hk)
  rw [h2] at h3
  exact h3

end FiniteRangeExclusion.Growth.Analytic

namespace FiniteRangeExclusion.Growth.Rings

open Analytic
open Sign (Bdd Factor J)

/-- **From a small part of a rule to the whole rule**, along any filter.  For each `i` there are two
rules `A i` and `B i` on the states `Ω i` with the energy bounds of `tendsto_of_small_blend`, where
the constants do not depend on `i`.  For late `i` the correlations are bounded.  If for all `k` in
some interval `[0, k₁]` the number `c i` times the correlation of the mixture, minus `b i`, goes to
zero, then it does so for all `k` in `[0, 1]`.  For `k = 1` the mixture is the rule `B i`. -/
theorem tendsto_sub_of_small_blend {ι : Type*} {l : Filter ι} [l.NeBot] {Ω E E' K K' : ι → Type*}
    [∀ i, Fintype (E i)] [∀ i, Fintype (E' i)] [∀ i, Fintype (K i)] [∀ i, Fintype (K' i)]
    {A : ∀ i, Rings (Ω i) (E i)} {A' : ∀ i, Rings (Ω i) (E' i)} {B : ∀ i, Rings (Ω i) (K i)}
    {B' : ∀ i, Rings (Ω i) (K' i)} (adjA : ∀ i, IsAdjoint (fun _ ↦ 1) (A i) (A' i) 0)
    (adjB : ∀ i, IsAdjoint (fun _ ↦ 1) (B i) (B' i) 0) {D : ∀ i, (Ω i → ℂ) → ℝ} {ε C M k₁ : ℝ}
    (hε : 0 < ε) (hC : 0 < C)
    (hA : ∀ i (G : Ω i → ℂ), (Summable fun x ↦ ‖G x‖ ^ 2) →
      ε * D i G ≤ 1 / 2 * ∑' p : Ω i × Ω i, (A i).kernel p.1 p.2 * ‖G p.2 - G p.1‖ ^ 2)
    (hB : ∀ i (G : Ω i → ℂ), (Summable fun x ↦ ‖G x‖ ^ 2) →
      ε * D i G ≤ 1 / 2 * ∑' p : Ω i × Ω i, (B i).kernel p.1 p.2 * ‖G p.2 - G p.1‖ ^ 2)
    (hAB : ∀ i (G : Ω i → ℂ), (Summable fun x ↦ ‖G x‖ ^ 2) →
      ‖∑' x, inner ℂ (G x) (∑ j, ((B i).rate j : ℂ) * (G ((B i).move j x) - G x) -
        ∑ e, ((A i).rate e : ℂ) * (G ((A i).move e x) - G x))‖ ≤ C * D i G)
    {c b : ι → ℝ} {f g : ∀ i, Ω i → ℝ} {s : ∀ i, List (ℝ × (Ω i → ℝ))}
    (hs : ∀ i, ∀ p ∈ s i, 0 ≤ p.1 ∧ ∀ x, |p.2 x| ≤ 1) (hf : ∀ i, Summable fun x ↦ f i x ^ 2)
    (hg : ∀ i, Summable fun x ↦ g i x ^ 2)
    (hM : ∀ᶠ i in l, |c i| * (√(∑' x, f i x ^ 2) * √(∑' x, g i x ^ 2)) ≤ M) (hk₁ : 0 < k₁)
    (ha : ∀ k ∈ Set.Icc (0 : ℝ) k₁, Tendsto (fun i ↦
      c i * ∑' x, f i x * ((A i).blend (B i) k).later (s i) (g i) x - b i) l (𝓝 0)) :
    ∀ k ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun i ↦
      c i * ∑' x, f i x * ((A i).blend (B i) k).later (s i) (g i) x - b i) l (𝓝 0) := by
  choose P hP hPE _ using fun i ↦ exists_generator (adjA i)
  choose Q hQ hQE _ using fun i ↦ exists_generator (adjB i)
  choose F hF hFn using fun i ↦ exists_l2 (hf i)
  choose G hG hGn using fun i ↦ exists_l2 (hg i)
  choose r hr hprod hev using fun i ↦ exists_operators (I := E i ⊕ K i) (s i) (hs i)
  have hbounds : ∀ i, EnergyBounds (P i) (Q i) (fun u ↦ D i fun x ↦ u x) ε C := by
    intro i
    refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
    · rw [(hPE i u).2]
      exact neg_le_neg (hA i (fun x ↦ u x) (summable_norm_sq u))
    · rw [(hQE i u).2]
      exact neg_le_neg (hB i (fun x ↦ u x) (summable_norm_sq u))
    · refine le_of_eq_of_le (congrArg norm ?_) (hAB i (fun x ↦ u x) (summable_norm_sq u))
      refine (lp.inner_eq_tsum u (Q i u - P i u)).trans (tsum_congr fun x ↦ ?_)
      change inner ℂ (u x) (Q i u x - P i u x) =
        inner ℂ (u x) (∑ j, ((B i).rate j : ℂ) * (u ((B i).move j x) - u x) -
          ∑ e, ((A i).rate e : ℂ) * (u ((A i).move e x) - u x))
      rw [hQ, hP]
  -- the correlations, written with the operators
  have hcorr : ∀ i (k : ℝ),
      (c i : ℂ) * inner ℂ (F i) (evolve (mix (P i) (Q i) k) (r i) (G i)) =
        ((c i * ∑' x, f i x * ((A i).blend (B i) k).later (s i) (g i) x : ℝ) : ℂ) := by
    intro i k
    rw [Complex.ofReal_mul, Complex.ofReal_tsum]
    refine congrArg ((c i : ℂ) * ·) ((lp.inner_eq_tsum _ _).trans (tsum_congr fun x ↦ ?_))
    have h1 := hev i ((A i).blend (B i) k) (mix (P i) (Q i) k) (mix_apply (hP i) (hQ i) k)
      (G i) (g i) (hG i) x
    rw [h1, hF i x, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]
  have hbound : ∀ᶠ i in l, ∀ z ∈ strip (ε / C),
      ‖(c i : ℂ) * inner ℂ (F i) (evolve (mix (P i) (Q i) z) (r i) (G i))‖ ≤ M := by
    filter_upwards [hM] with i hi z hz
    refine (norm_correlation_le hC (hbounds i) (hr i) (c i) (F i) (G i) hz).trans
      (le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hi)
    rw [hFn, hGn]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (hprod i)
  -- the numbers `b i` are close to correlations, so they are bounded too
  have hb : ∀ᶠ i in l, |b i| ≤ M + 1 := by
    filter_upwards [hbound, Metric.tendsto_nhds.1 (ha 0 ⟨le_rfl, hk₁.le⟩) 1 one_pos] with i h1 h2
    have h3 := h1 ((0 : ℝ) : ℂ) (ofReal_mem_strip (div_pos hε hC) ⟨le_rfl, zero_le_one⟩)
    rw [hcorr i 0, Complex.norm_real, Real.norm_eq_abs] at h3
    rw [Real.dist_eq, sub_zero] at h2
    have h4 := abs_le.1 h3
    have h5 := abs_lt.1 h2
    exact abs_le.2 ⟨by linarith [h4.1, h5.2], by linarith [h4.2, h5.1]⟩
  have han : ∀ᶠ i in l, DifferentiableOn ℂ (fun z : ℂ ↦
      (c i : ℂ) * inner ℂ (F i) (evolve (mix (P i) (Q i) z) (r i) (G i)) - (b i : ℂ))
        (strip (ε / C)) ∧ ∀ z ∈ strip (ε / C),
      ‖(c i : ℂ) * inner ℂ (F i) (evolve (mix (P i) (Q i) z) (r i) (G i)) - (b i : ℂ)‖ ≤
        M + (M + 1) := by
    filter_upwards [hbound, hb] with i h1 h2
    have hd := differentiable_correlation (P i) (Q i) (r i) (c i : ℂ) (F i) (G i)
    refine ⟨(hd.sub_const (b i : ℂ)).differentiableOn, fun z hz ↦
      (norm_sub_le _ _).trans (add_le_add (h1 z hz) ?_)⟩
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact h2
  have e : ∀ i (k : ℝ),
      (c i : ℂ) * inner ℂ (F i) (evolve (mix (P i) (Q i) k) (r i) (G i)) - (b i : ℂ) =
        ((c i * ∑' x, f i x * ((A i).blend (B i) k).later (s i) (g i) x - b i : ℝ) : ℂ) := by
    intro i k
    rw [hcorr, ← Complex.ofReal_sub]
  have hmain := tendsto_of_small_along (isOpen_strip (ε / C)) (isPreconnected_strip (ε / C))
    (fun k hk ↦ ofReal_mem_strip (div_pos hε hC) hk)
    (F := fun i z ↦
      (c i : ℂ) * inner ℂ (F i) (evolve (mix (P i) (Q i) z) (r i) (G i)) - (b i : ℂ))
    han (a := ((0 : ℝ) : ℂ)) hk₁ fun k hk ↦ (ha k hk).ofReal.congr fun i ↦ (e i k).symm
  exact fun k hk ↦ tendsto_ofReal_iff.1 ((hmain k hk).congr fun i ↦ e i k)

/-- Two sums over a list, times a number. -/
theorem mul_list_sum_sub {κ : Type*} (c : ℝ) (u v : κ → ℝ) (s : List κ) :
    c * (s.map u).sum - c * (s.map v).sum = (s.map fun w ↦ c * (u w - v w)).sum := by
  induction s with
  | nil => simp only [List.map_nil, List.sum_nil, mul_zero, sub_zero]
  | cons w s ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    ring

/-- **If the comparison closes for small `k` and all choices of the test functions, the two rules
have the same correlations in the limit.**  `A i`, `B i` and `R i` are rules with nonnegative
rates; `A i` and `B i` have the energy bounds of `tendsto_of_small_blend`.  The test functions at
the times are the differences `H - H'` and those in the list `L`, the last one is `G - G'`.  In the
use all of them are differences of increasing functions.

* `ha`, `haR`: the generators send the reference function `a` to a summable function.
* `ht`, `hL0`: the times are at least `0`, and the differences in the list `L` are at most `1`.
* `hL`: all functions at the times are bounded, and equal to `1` where `a` is not `0`, up to
  something summable.
* `hG`, `hG'`, `hGa`, `hGa'`: `G` and `G'` are bounded and equal to `a` up to something summable.
* `hf`, `hg`, `hM`: the first and the last difference are square summable, and `|c i|` times the
  product of their norms is at most `M` for late `i`.
* `hj`, `hj'`: for each `k` in some interval `[0, k₁]` and each choice `w` of the test functions,
  `c i` times the difference of `J` for `R i` and for the mixture goes to zero.

Then for all `k` in `[0, 1]`, `c i` times the difference of the correlations of the mixture and of
`R i` goes to zero. -/
theorem tendsto_sub_of_small_tests {ι : Type*} {l : Filter ι} [l.NeBot]
    {Ω E E' K K' S S' : ι → Type*} [∀ i, Fintype (E i)] [∀ i, Fintype (E' i)]
    [∀ i, Fintype (K i)] [∀ i, Fintype (K' i)] [∀ i, Fintype (S i)] [∀ i, Fintype (S' i)]
    {A : ∀ i, Rings (Ω i) (E i)} {A' : ∀ i, Rings (Ω i) (E' i)} {B : ∀ i, Rings (Ω i) (K i)}
    {B' : ∀ i, Rings (Ω i) (K' i)} {R : ∀ i, Rings (Ω i) (S i)} {R' : ∀ i, Rings (Ω i) (S' i)}
    (adjA : ∀ i, IsAdjoint (fun _ ↦ 1) (A i) (A' i) 0)
    (adjB : ∀ i, IsAdjoint (fun _ ↦ 1) (B i) (B' i) 0)
    (adjR : ∀ i, IsAdjoint (fun _ ↦ 1) (R i) (R' i) 0) (hA0 : ∀ i, (A i).Nonneg)
    (hB0 : ∀ i, (B i).Nonneg) (hR0 : ∀ i, (R i).Nonneg) {D : ∀ i, (Ω i → ℂ) → ℝ} {ε C M k₁ : ℝ}
    (hε : 0 < ε) (hC : 0 < C)
    (hA : ∀ i (G : Ω i → ℂ), (Summable fun x ↦ ‖G x‖ ^ 2) →
      ε * D i G ≤ 1 / 2 * ∑' p : Ω i × Ω i, (A i).kernel p.1 p.2 * ‖G p.2 - G p.1‖ ^ 2)
    (hB : ∀ i (G : Ω i → ℂ), (Summable fun x ↦ ‖G x‖ ^ 2) →
      ε * D i G ≤ 1 / 2 * ∑' p : Ω i × Ω i, (B i).kernel p.1 p.2 * ‖G p.2 - G p.1‖ ^ 2)
    (hAB : ∀ i (G : Ω i → ℂ), (Summable fun x ↦ ‖G x‖ ^ 2) →
      ‖∑' x, inner ℂ (G x) (∑ j, ((B i).rate j : ℂ) * (G ((B i).move j x) - G x) -
        ∑ e, ((A i).rate e : ℂ) * (G ((A i).move e x) - G x))‖ ≤ C * D i G)
    {a : ∀ i, Ω i → ℝ} (ha : ∀ i k, Summable fun x ↦ 1 * ((A i).blend (B i) k).gen (a i) x)
    (haR : ∀ i, Summable fun x ↦ 1 * (R i).gen (a i) x) {n : ℕ} {H H' : ∀ i, Ω i → ℝ} {t : ι → ℝ}
    {L : ∀ i, List ((Ω i → ℝ) × (Ω i → ℝ) × ℝ)} (hn : ∀ i, (L i).length = n) (ht : ∀ i, 0 ≤ t i)
    (hL0 : ∀ i, ∀ p ∈ L i, 0 ≤ p.2.2 ∧ ∀ x, |p.1 x - p.2.1 x| ≤ 1)
    (hL : ∀ i, ∀ p ∈ (H i, H' i, t i) :: L i,
      Factor (fun _ ↦ 1) (a i) p.1 ∧ Factor (fun _ ↦ 1) (a i) p.2.1)
    {G G' : ∀ i, Ω i → ℝ} (hG : ∀ i, Bdd (G i)) (hG' : ∀ i, Bdd (G' i))
    (hGa : ∀ i, Summable fun x ↦ 1 * (G i x - a i x))
    (hGa' : ∀ i, Summable fun x ↦ 1 * (G' i x - a i x)) {c : ι → ℝ}
    (hf : ∀ i, Summable fun x ↦ (H i - H' i) x ^ 2)
    (hg : ∀ i, Summable fun x ↦ (G i - G' i) x ^ 2)
    (hM : ∀ᶠ i in l, |c i| *
      (√(∑' x, (H i - H' i) x ^ 2) * √(∑' x, (G i - G' i) x ^ 2)) ≤ M) (hk₁ : 0 < k₁)
    (hj : ∀ k ∈ Set.Icc (0 : ℝ) k₁, ∀ w ∈ words (n + 1), Tendsto (fun i ↦ c i *
      (J (fun _ ↦ 1) (a i) (R i).gen (pick w ((H i, H' i, t i) :: L i)) (G i) -
        J (fun _ ↦ 1) (a i) ((A i).blend (B i) k).gen (pick w ((H i, H' i, t i) :: L i)) (G i)))
        l (𝓝 0))
    (hj' : ∀ k ∈ Set.Icc (0 : ℝ) k₁, ∀ w ∈ words (n + 1), Tendsto (fun i ↦ c i *
      (J (fun _ ↦ 1) (a i) (R i).gen (pick w ((H i, H' i, t i) :: L i)) (G' i) -
        J (fun _ ↦ 1) (a i) ((A i).blend (B i) k).gen (pick w ((H i, H' i, t i) :: L i)) (G' i)))
        l (𝓝 0)) :
    ∀ k ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun i ↦
      c i * ∑' x, Sign.chain ((A i).blend (B i) k).gen (diff ((H i, H' i, t i) :: L i))
          (G i - G' i) x -
        c i * ∑' x, Sign.chain (R i).gen (diff ((H i, H' i, t i) :: L i)) (G i - G' i) x)
      l (𝓝 0) := by
  have hT : ∀ i k, ((A i).blend (B i) k).Tame (G i - G' i) := fun i k ↦ by
    obtain ⟨M', hM'⟩ := bdd_sub (hG i) (hG' i)
    exact tame_of_bounded hM'
  have hb : ∀ i, ∀ q ∈ diff (L i), Bdd q.1 := fun i ↦ bdd_diff fun p hp ↦
    ⟨(hL i p (List.mem_cons_of_mem _ hp)).1.1, (hL i p (List.mem_cons_of_mem _ hp)).2.1⟩
  have hnonneg : ∀ i, ∀ k ∈ Set.Icc (0 : ℝ) 1, ((A i).blend (B i) k).Nonneg := by
    intro i k hk e
    rcases e with e | e
    · exact mul_nonneg (sub_nonneg.2 hk.2) (hA0 i e)
    · exact mul_nonneg hk.1 (hB0 i e)
  have hlen : ∀ i, ((H i, H' i, t i) :: L i).length = n + 1 := fun i ↦ congrArg (· + 1) (hn i)
  -- the correlation as a chain and with what comes later
  have e : ∀ i k, ∑' x, Sign.chain ((A i).blend (B i) k).gen (diff ((H i, H' i, t i) :: L i))
      (G i - G' i) x = ∑' x, (H i - H' i) x *
        ((A i).blend (B i) k).later (delay (t i) (diff (L i))) (G i - G' i) x := fun i k ↦
    tsum_congr fun x ↦ chain_eq_later (hT i k) (diff (L i)) (hb i) (H i - H' i) (t i) x
  have hsmall : ∀ k ∈ Set.Icc (0 : ℝ) (min k₁ 1), Tendsto (fun i ↦
      c i * ∑' x, Sign.chain ((A i).blend (B i) k).gen (diff ((H i, H' i, t i) :: L i))
          (G i - G' i) x -
        c i * ∑' x, Sign.chain (R i).gen (diff ((H i, H' i, t i) :: L i)) (G i - G' i) x)
      l (𝓝 0) := by
    intro k hk
    have hk1 : k ∈ Set.Icc (0 : ℝ) 1 := ⟨hk.1, hk.2.trans (min_le_right _ _)⟩
    have hk2 : k ∈ Set.Icc (0 : ℝ) k₁ := ⟨hk.1, hk.2.trans (min_le_left _ _)⟩
    have h1 : Tendsto (fun i ↦ ((words (n + 1)).map fun w ↦ sign w *
        (c i * (J (fun _ ↦ 1) (a i) (R i).gen (pick w ((H i, H' i, t i) :: L i)) (G' i) -
          J (fun _ ↦ 1) (a i) ((A i).blend (B i) k).gen (pick w ((H i, H' i, t i) :: L i))
            (G' i)) -
        c i * (J (fun _ ↦ 1) (a i) (R i).gen (pick w ((H i, H' i, t i) :: L i)) (G i) -
          J (fun _ ↦ 1) (a i) ((A i).blend (B i) k).gen (pick w ((H i, H' i, t i) :: L i))
            (G i)))).sum) l (𝓝 ((words (n + 1)).map fun w ↦ sign w * ((0 : ℝ) - 0)).sum) :=
      tendsto_list_sum (words (n + 1)) fun w hw ↦
        ((hj' k hk2 w hw).sub (hj k hk2 w hw)).const_mul (sign w)
    have h2 : ((words (n + 1)).map fun w ↦ sign w * ((0 : ℝ) - 0)).sum = 0 := by simp
    rw [h2] at h1
    refine h1.congr fun i ↦ ?_
    have h3 := (hasSum_diff (blend_isAdjoint (adjA i) (adjB i) k) (hnonneg i k hk1) (ha i k)
      (hL i) (hG i) (hG' i) (hGa i) (hGa' i)).tsum_eq
    have h4 := (hasSum_diff (adjR i) (hR0 i) (haR i) (hL i) (hG i) (hG' i) (hGa i)
      (hGa' i)).tsum_eq
    rw [hlen i] at h3 h4
    rw [h3, h4, mul_list_sum_sub]
    refine congrArg List.sum (List.map_congr_left fun w _ ↦ ?_)
    ring
  have hmain := tendsto_sub_of_small_blend adjA adjB hε hC hA hB hAB (M := M) (c := c)
    (b := fun i ↦ c i *
      ∑' x, Sign.chain (R i).gen (diff ((H i, H' i, t i) :: L i)) (G i - G' i) x)
    (f := fun i ↦ H i - H' i) (g := fun i ↦ G i - G' i)
    (s := fun i ↦ delay (t i) (diff (L i)))
    (fun i ↦ forall_delay (ht i) fun q hq ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      exact hL0 i p hp)
    hf hg hM (lt_min hk₁ one_pos) fun k hk ↦ (hsmall k hk).congr fun i ↦ by rw [e i k]
  exact fun k hk ↦ (hmain k hk).congr fun i ↦ by rw [e i k]

end FiniteRangeExclusion.Growth.Rings
