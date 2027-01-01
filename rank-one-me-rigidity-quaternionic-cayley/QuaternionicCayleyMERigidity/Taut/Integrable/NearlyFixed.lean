/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Integrable.ExpFamily
public import QuaternionicCayleyMERigidity.Taut.Integrable.Gap

/-!
# Nearly fixed sections

`nearlyFixed_of_fixed` derives `NearlyFixedStatement` from `FixedStatement`. If the constants did
not exist, there would be a sequence of sections `z n` with numbers `lam n → ∞` and `ε n → 0`. The
kernels `exp (-d / lam n)` give a seminorm in the limit (`exists_limit_norm`). An almost invariant
convex combination for the limit is one for some `n`, and it can be rounded to a section
(`exists_rounding`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open QuaternionicCayleyMERigidity.Lib.WordMetric QuaternionicCayleyMERigidity.Lib.Hyperbolic
open scoped Topology

namespace QuaternionicCayleyMERigidity.Lib.Taut.Integrable

universe u v w

/-- A lower bound for `1 - exp (-n / lam)`. -/
theorem le_of_one_sub_expBase_pow_le {lam v : ℝ} (hl : 0 < lam) (hv : v ≤ 1 / 2) {n : ℕ}
    (h : 1 - expBase lam ^ n ≤ v) : (n : ℝ) ≤ 2 * v * lam := by
  rw [expBase_pow] at h
  have hy : 0 ≤ (n : ℝ) / lam := div_nonneg (Nat.cast_nonneg n) hl.le
  have h1 := Real.add_one_le_exp ((n : ℝ) / lam)
  have h2 : (1 - v) * ((n : ℝ) / lam + 1) ≤ 1 := by
    have h3 : Real.exp (-(n / lam)) * Real.exp (n / lam) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    refine le_trans ?_ h3.le
    exact mul_le_mul (by linarith) h1 (by linarith) (Real.exp_pos _).le
  have h4 : (n : ℝ) / lam ≤ 2 * v := by nlinarith
  rwa [div_le_iff₀ hl] at h4

/-- A convex combination, its translates and the point `1` have supports in one finite set. -/
theorem exists_supportsIn {G : Type*} [Group G] (S : Finset G) (a : G →₀ ℝ) :
    ∃ F, SupportsIn S a F := by
  classical
  refine ⟨a.support ∪ (S.biUnion fun s => (translate s a).support) ∪ {1}, ?_, fun s hs => ?_, ?_⟩
  · exact Finset.subset_union_left.trans Finset.subset_union_left
  · exact (Finset.subset_biUnion_of_mem (fun s => (translate s a).support) hs).trans
      (Finset.subset_union_right.trans Finset.subset_union_left)
  · exact Finset.mem_union_right _ (Finset.mem_singleton_self 1)

theorem nearlyFixed_of_fixed (hfixed : FixedStatement.{u}) : NearlyFixedStatement.{u, v, w} := by
  classical
  intro G _ S hS hT
  obtain ⟨r₀, hr₀, C, hfix⟩ := hfixed G S hS hT
  obtain ⟨r, hr2⟩ : ∃ r, 2 * r = r₀ := ⟨r₀ / 2, by ring⟩
  have hr1 : 1 < r := by linarith
  refine ⟨r, hr1, ?_⟩
  intro H _ T δ hT' hδ X _ _ _ μ _ _ c hcm hc B
  have hr : 1 ≤ r := hr1.le
  have hr0 : 0 < r := lt_trans one_pos hr1
  haveI : Countable G := countable_of_generatingSet hS
  haveI : Countable H := countable_of_generatingSet hT'
  have hcs : IsStrict c := hc
  have hcl : ∀ g, HasLevels (c g) := hcm
  obtain ⟨K, hK0, hK⟩ := exists_gap.{u, w} hT hS
  have hgap : HasGap μ S K := fun f D hf hD => hK X μ f D hf hD
  -- the constants
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = max B 0 ^ r⁻¹ := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by rw [hβ]; exact Real.rpow_nonneg (le_max_right _ _) _
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = |C| * (S.card * √(2 * β)) := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = m ^ 2 + 1 := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  refine ⟨1 + ((2 * (1 / 64 : ℝ)) ^ r)⁻¹ * C₁ ^ r, fun τ hτ => ?_⟩
  obtain ⟨τ', hτ'0, h1τ', h2τ', h3τ'⟩ : ∃ τ' : ℝ, 0 < τ' ∧ τ' ≤ 1 / 128 ∧ 8 * τ' ≤ τ ∧
      S.card * (3 * τ') ≤ τ := by
    have hcard : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    obtain ⟨τ₁, h1, _, h3⟩ := exists_small_factor (A := 8 + S.card * 3) (by positivity) hτ
    refine ⟨min (1 / 128) τ₁, lt_min (by norm_num) h1, min_le_left _ _, ?_, ?_⟩
    · have h4 := h3 (min (1 / 128) τ₁) (le_min (by norm_num) h1.le) (min_le_right _ _)
      have h5 : 0 ≤ min (1 / 128) τ₁ := le_min (by norm_num) h1.le
      nlinarith [mul_nonneg hcard h5]
    · have h4 := h3 (min (1 / 128) τ₁) (le_min (by norm_num) h1.le) (min_le_right _ _)
      have h5 : 0 ≤ min (1 / 128) τ₁ := le_min (by norm_num) h1.le
      nlinarith [mul_nonneg hcard h5]
  obtain ⟨η, hη0, _, hround⟩ := exists_rounding (X := X) S hK0 hr hC₁0 hτ'0
  -- a sequence of counterexamples
  by_contra hcon
  have hcon' : ∀ n : ℕ, ∃ (z : X → H) (lam ε : ℝ), HasLevels z ∧ 0 < lam ∧ 0 < ε ∧
      ε ≤ 1 / ((n : ℝ) + 1) ∧ lam⁻¹ ≤ 1 / ((n : ℝ) + 1) ∧
      ∫ x, min (disp S (T : Set H) c z x / lam) 1 ^ r ∂μ ≤ B * ε ∧
      (lam ^ r)⁻¹ * μ.real {x | 1 ≤ disp S (T : Set H) c z x} ≤ 1 / ((n : ℝ) + 1) * ε ∧
      ¬ ∃ o : X → H, (∀ h, MeasurableSet {x | o x = h}) ∧
        μ.real {x | τ * lam < disp S (T : Set H) c o x} ≤ τ * ε ∧
        μ.real {x | lam / 16 < wordDist (T : Set H) (z x) (o x)} ≤
          (1 + ((2 * (1 / 64 : ℝ)) ^ r)⁻¹ * C₁ ^ r) * ε := by
    intro n
    by_contra h
    refine hcon ⟨1 / ((n : ℝ) + 1), by positivity, fun z lam ε h1 h2 h3 h4 h5 h6 h7 => ?_⟩
    by_contra h8
    exact h ⟨z, lam, ε, h1, h2, h3, h4, h5, h6, h7, h8⟩
  choose z lam ε hz hl hε hεκ hlκ hB hμ hno using hcon'
  have hκ1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hκ0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let k : ℕ → X → G → G → ℝ := fun n => expKernel (T : Set H) c (z n) (lam n)
  have hfam : ∀ n, IsCloseFamily (k n) := fun n => isCloseFamily_expKernel hcs hcl hT' (hz n) (hl n)
  have hnear : ∀ F : Finset G, ∃ e : ℕ → X → ℝ, (∀ n, IsBdd (e n)) ∧ (∀ n x, 0 ≤ e n x) ∧
      (∀ n x, NearPSD F (k n x) (e n x)) ∧
      Tendsto (fun n => lrNorm μ r (ε n) (e n)) atTop (𝓝 0) := by
    intro F
    obtain ⟨A, _, hA⟩ := exists_error (μ := μ) hcs hcl hT' hδ hS hr F
    choose e he he0 hn hle using fun n =>
      hA (z n) (lam n) (ε n) _ (hz n) (hl n) (hε n) ((hlκ n).trans (hκ1 n)) (hμ n)
    refine ⟨e, he, he0, hn, ?_⟩
    have h1 : Tendsto (fun n : ℕ => (A * (1 / ((n : ℝ) + 1))) ^ r⁻¹) atTop (𝓝 0) := by
      have h2 := (hκ0.const_mul A).rpow_const (p := r⁻¹) (Or.inr (inv_nonneg.2 hr0.le))
      rwa [mul_zero, Real.zero_rpow (inv_ne_zero hr0.ne')] at h2
    exact squeeze_zero (fun n => lrNorm_nonneg (hε n)) hle h1
  -- the limit seminorm and its almost invariant convex combination
  obtain ⟨N, hN, hNlim⟩ := exists_limit_norm μ hr hε (k := k) (fun n g h => (hfam n).isBdd g h)
    (fun n x g h => ((hfam n).isClose x).symm g h) (fun n => (hfam n).equivariant)
    (fun g h => by
      obtain ⟨D, hD⟩ := exists_lrNorm_bound (μ := μ) hcs hcl hT' hS hr B g h
      exact ⟨D, fun n => hD (z n) (lam n) (ε n) (hz n) (hl n) (hε n) (hB n)⟩)
    (fun F => by
      obtain ⟨e, h1, _, h3, h4⟩ := hnear F
      exact ⟨e, h1, h3, h4⟩)
  rw [hr2] at hN
  obtain ⟨a, ha, haS, ha1⟩ := hfix r₀ hr₀.le le_rfl N hN (√(η / 2)) (Real.sqrt_pos.2 (by linarith))
  have htot : ∀ s, total (Finsupp.single s (1 : ℝ) - Finsupp.single (1 : G) 1) = 0 := fun s => by
    rw [map_sub, total_pointMass, total_pointMass, sub_self]
  have hgen : ∀ s ∈ S, N (Finsupp.single s 1 - Finsupp.single 1 1) ≤ √(2 * β) := by
    intro s hs
    refine Real.le_sqrt_of_sq_le
      (le_of_tendsto (hNlim _ (htot s)) (Eventually.of_forall fun n => ?_))
    have h1 : ∀ x, form (k n x) (Finsupp.single s 1 - Finsupp.single 1 1)
        (Finsupp.single s 1 - Finsupp.single 1 1) = -2 * (k n x 1 s - 1) := fun x => by
      have hx := (hfam n).isClose x
      rw [form_sub_sub hx.symm, hx.form_single_self, hx.form_single_self, form_single_single,
        hx.symm s 1]
      ring
    simp only [h1]
    rw [lrNorm_const_mul hr0 (hε n), abs_neg, abs_two, hβ]
    exact mul_le_mul_of_nonneg_left
      (lrNorm_generator hcs hcl hT' hS (hz n) (hl n) hr (hε n) (hB n) hs) zero_le_two
  have ham : N (a - Finsupp.single 1 1) ≤ m := by
    have h1 : 0 ≤ ∑ s ∈ S, N (Finsupp.single s 1 - Finsupp.single 1 1) :=
      Finset.sum_nonneg fun s _ => hN.nonneg _
    have h2 : ∑ s ∈ S, N (Finsupp.single s 1 - Finsupp.single 1 1) ≤ S.card * √(2 * β) := by
      refine (Finset.sum_le_sum hgen).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hm]
    exact ha1.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) h1).trans
      (mul_le_mul_of_nonneg_left h2 (abs_nonneg C)))
  obtain ⟨F, hF⟩ := exists_supportsIn S a
  obtain ⟨e, he, he0, hn, helim⟩ := hnear F
  -- one index for which everything is close to the limit
  have ev1 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ s ∈ S, lrNorm μ r (ε n)
      (fun x => form (k n x) (translate s a - a) (translate s a - a)) ≤ η := by
    refine (eventually_all_finset S).2 fun s hs => ?_
    have h1 : total (translate s a - a) = 0 := by rw [map_sub, total_translated, sub_self]
    have h2 : N (translate s a - a) ^ 2 < η := by
      have h3 := pow_le_pow_left₀ (hN.nonneg _) (haS s hs) 2
      rw [Real.sq_sqrt (by linarith)] at h3
      linarith
    exact ((hNlim _ h1).eventually_lt_const h2).mono fun n hn => hn.le
  have ev2 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), lrNorm μ r (ε n)
      (fun x => form (k n x) (a - Finsupp.single 1 1) (a - Finsupp.single 1 1)) ≤ C₁ := by
    have h1 : total (a - Finsupp.single (1 : G) 1) = 0 := by
      rw [map_sub, total_pointMass, ha.total_eq, sub_self]
    have h2 : N (a - Finsupp.single 1 1) ^ 2 < C₁ := by
      have h3 := pow_le_pow_left₀ (hN.nonneg _) ham 2
      rw [hC₁]
      linarith
    exact ((hNlim _ h1).eventually_lt_const h2).mono fun n hn => hn.le
  have ev3 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), lrNorm μ r (ε n) (e n) ≤ η :=
    Nat.hyperfilter_le_atTop ((helim.eventually_lt_const hη0).mono fun n hn => hn.le)
  have ev4 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ε n ≤ η :=
    Nat.hyperfilter_le_atTop
      ((hκ0.eventually_lt_const hη0).mono fun n hn => (hεκ n).trans hn.le)
  obtain ⟨n, h1n, h2n, h3n, h4n⟩ := (ev1.and (ev2.and (ev3.and ev4))).exists
  obtain ⟨γ, hγ, hγ1, hγ2⟩ := hround μ hgap (k n) (hfam n) (ε n) (hε n) h4n a ha F hF (e n) (he n)
    (he0 n) (hn n) h3n h1n h2n
  -- the section
  refine hno n ⟨fun x => moved c (z n) (γ x) x, hasLevels_move_choice hcl (hz n) hγ, ?_, ?_⟩
  · have h1 : {x | τ * lam n < disp S (T : Set H) c (fun x => moved c (z n) (γ x) x) x} ⊆
        ⋃ s ∈ S, {x | 4 * τ' < 1 - k n (s • x) (γ (s • x)) (s * γ x)} := by
      intro x hx
      by_contra hcon2
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop, not_exists, not_and,
        not_lt] at hcon2
      have hx' : τ * lam n < disp S (T : Set H) c (fun x => moved c (z n) (γ x) x) x := hx
      have h2 : disp S (T : Set H) c (fun x => moved c (z n) (γ x) x) x ≤ ⌊τ * lam n⌋₊ := by
        refine disp_le fun s hs => Nat.le_floor ?_
        rw [wordDist_move hcs]
        have h3 := le_of_one_sub_expBase_pow_le (hl n) (by linarith) (hcon2 s hs)
        refine h3.trans ?_
        exact mul_le_mul_of_nonneg_right (by linarith) (hl n).le
      have h4 : ((⌊τ * lam n⌋₊ : ℕ) : ℝ) ≤ τ * lam n :=
        Nat.floor_le (mul_nonneg hτ.le (hl n).le)
      have h5 : (disp S (T : Set H) c (fun x => moved c (z n) (γ x) x) x : ℝ) ≤
          (⌊τ * lam n⌋₊ : ℕ) := Nat.cast_le.2 h2
      linarith
    calc _ ≤ _ := measureReal_mono h1 (measure_ne_top μ _)
      _ ≤ ∑ s ∈ S, μ.real {x | 4 * τ' < 1 - k n (s • x) (γ (s • x)) (s * γ x)} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _s ∈ S, 3 * τ' * ε n := Finset.sum_le_sum hγ1
      _ = S.card * (3 * τ') * ε n := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ τ * ε n := mul_le_mul_of_nonneg_right h3τ' (hε n).le
  · have h1 : {x | lam n / 16 < wordDist (T : Set H) (z n x) (moved c (z n) (γ x) x)} ⊆
        {x | 2 * τ' + 1 / 64 < 1 - k n x 1 (γ x)} := by
      intro x hx
      by_contra hcon2
      have h2 : 1 - k n x 1 (γ x) ≤ 1 / 32 := by
        have h3 : 1 - k n x 1 (γ x) ≤ 2 * τ' + 1 / 64 := not_lt.1 hcon2
        linarith
      have h3 := le_of_one_sub_expBase_pow_le (hl n) (by norm_num) h2
      have h4 : orbitDist (T : Set H) c (z n) x 1 (γ x) =
          wordDist (T : Set H) (z n x) (moved c (z n) (γ x) x) := by
        rw [orbitDist, move_one hcs]
      rw [h4] at h3
      have hx' : lam n / 16 < wordDist (T : Set H) (z n x) (moved c (z n) (γ x) x) := hx
      linarith
    refine (measureReal_mono h1).trans ((hγ2 (1 / 64) (by norm_num)).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (hε n).le

end QuaternionicCayleyMERigidity.Lib.Taut.Integrable
