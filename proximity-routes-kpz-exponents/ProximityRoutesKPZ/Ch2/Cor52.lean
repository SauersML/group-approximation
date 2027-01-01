/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Cross

/-!
# Chapter 2, Corollary 5.2

`E F(0) ≥ n - C n^δ` for every `δ > 0`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Cut
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

/-- A sequence which is nearly additive from above and nearly linear is linear up to `n^δ`. -/
lemma linear_of_subadditive {b : ℕ → ℝ} {δ C3 : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hC : 0 ≤ C3) {n0 : ℕ}
    (hstep : ∀ n, n0 ≤ n → b (2 * n + ⌈(n : ℝ) ^ δ⌉₊) ≤ 2 * b n + C3 * ⌈(n : ℝ) ^ δ⌉₊)
    (hlow : ∀ ε > (0 : ℝ), ∃ n1 : ℕ, ∀ n, n1 ≤ n → (1 - ε) * n ≤ b n) :
    ∀ n : ℕ, max n0 4 ≤ n → n - 16 * C3 * (n : ℝ) ^ δ ≤ b n := by
  intro n hn
  have n4 : 4 ≤ n := (le_max_right _ _).trans hn
  have nR : (4 : ℝ) ≤ n := by exact_mod_cast n4
  have n00 : (0 : ℝ) < n := by linarith
  set g : ℕ → ℕ := fun k => ⌈(k : ℝ) ^ δ⌉₊ with hg
  set s : ℕ → ℕ := fun t => Nat.rec n (fun _ k => 2 * k + g k) t with hs
  have s0 : s 0 = n := rfl
  have sS : ∀ t, s (t + 1) = 2 * s t + g (s t) := fun t => rfl
  have gle : ∀ k : ℕ, 4 ≤ k → g k ≤ k ∧ (g k : ℝ) ≤ 2 * (k : ℝ) ^ δ ∧ g k + 0 ≤ k := by
    intro k hk
    have kR : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (by norm_num : 1 ≤ 4) hk
    have p : (k : ℝ) ^ δ ≤ k := by
      have := rpow_le_rpow_of_exponent_le kR (show δ ≤ 1 by linarith)
      rwa [rpow_one] at this
    have p1 : 1 ≤ (k : ℝ) ^ δ := one_le_rpow kR hδ.le
    have c := Nat.ceil_lt_add_one (zero_le_one.trans p1)
    have le : g k ≤ k := Nat.ceil_le.2 p
    refine ⟨le, ?_, le⟩
    change (⌈(k : ℝ) ^ δ⌉₊ : ℝ) ≤ 2 * (k : ℝ) ^ δ
    linarith
  have bounds : ∀ t, 4 ≤ s t ∧ max n0 4 ≤ s t ∧ 2 ^ t * n ≤ s t ∧ s t ≤ 3 ^ t * n := by
    intro t
    induction t with
    | zero => rw [s0]; exact ⟨n4, hn, by simp, by simp⟩
    | succ t ih =>
      obtain ⟨a, b', c, d⟩ := ih
      have := (gle _ a).1
      rw [sS]
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [pow_succ]
        have e : 2 ^ t * 2 * n = 2 * (2 ^ t * n) := by ring
        omega
      · rw [pow_succ]
        have e : 3 ^ t * 3 * n = 3 * (3 ^ t * n) := by ring
        omega
  have gs : ∀ t, (g (s t) : ℝ) ≤ 2 * (7 / 4) ^ t * (n : ℝ) ^ δ := by
    intro t
    obtain ⟨a, -, -, d⟩ := bounds t
    refine (gle _ a).2.1.trans ?_
    have h1 : (s t : ℝ) ≤ 3 ^ t * n := by exact_mod_cast d
    have h2 := rpow_le_rpow (Nat.cast_nonneg _) h1 hδ.le
    rw [mul_rpow (by positivity) n00.le] at h2
    have h3 : ((3 : ℝ) ^ t) ^ δ ≤ (7 / 4) ^ t := by
      rw [← rpow_natCast (3 : ℝ) t, ← rpow_mul (by norm_num), mul_comm,
        rpow_mul (by norm_num), rpow_natCast]
      refine pow_le_pow_left₀ (rpow_nonneg (by norm_num) _) ?_ t
      refine (rpow_le_rpow_of_exponent_le (by norm_num) hδ2).trans ?_
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
      norm_num
    have h4 := mul_le_mul_of_nonneg_right h3 (rpow_nonneg n00.le δ)
    have e : 2 * (7 / 4 : ℝ) ^ t * (n : ℝ) ^ δ = 2 * ((7 / 4) ^ t * (n : ℝ) ^ δ) := by ring
    linarith
  set Q : ℝ := (n : ℝ) ^ δ with hQ
  have Q0 : 0 ≤ Q := rpow_nonneg n00.le _
  have geo : ∀ t, ∑ i ∈ Finset.range t, (7 / 8 : ℝ) ^ i = 8 - 8 * (7 / 8) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have up : ∀ t, b (s t) ≤ 2 ^ t * (b n + C3 * Q * ∑ i ∈ Finset.range t, (7 / 8 : ℝ) ^ i) := by
    intro t
    induction t with
    | zero => simp [s0]
    | succ t ih =>
      rw [sS]
      refine (hstep _ (le_trans (le_max_left _ _) (bounds t).2.1)).trans ?_
      have h1 := mul_le_mul_of_nonneg_left (gs t) hC
      have e : C3 * (2 * (7 / 4) ^ t * Q) = 2 * 2 ^ t * (C3 * Q * (7 / 8) ^ t) := by
        have e2 : (7 / 4 : ℝ) ^ t = 2 ^ t * (7 / 8) ^ t := by
          rw [← mul_pow]
          norm_num
        rw [e2]
        ring
      rw [e] at h1
      rw [Finset.sum_range_succ, pow_succ]
      have e3 : (2 : ℝ) ^ t * 2 * (b n + C3 * Q *
          (∑ i ∈ Finset.range t, (7 / 8 : ℝ) ^ i + (7 / 8) ^ t))
          = 2 * (2 ^ t * (b n + C3 * Q * ∑ i ∈ Finset.range t, (7 / 8 : ℝ) ^ i))
            + 2 * 2 ^ t * (C3 * Q * (7 / 8) ^ t) := by ring
      rw [e3]
      exact add_le_add (mul_le_mul_of_nonneg_left ih zero_le_two) h1
  have main : ∀ ε > (0 : ℝ), ε ≤ 1 → (1 - ε) * n ≤ b n + 8 * C3 * Q := by
    intro ε hε hε1
    obtain ⟨n1, h1⟩ := hlow ε hε
    have tn : n1 ≤ s n1 := by
      have h2 := (bounds n1).2.2.1
      have h3 : n1 < 2 ^ n1 := Nat.lt_two_pow_self
      have h4 : 2 ^ n1 ≤ 2 ^ n1 * n := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have L := h1 _ tn
    have U := up n1
    have size : (2 : ℝ) ^ n1 * n ≤ s n1 := by exact_mod_cast (bounds n1).2.2.1
    have L' := (mul_le_mul_of_nonneg_left size (sub_nonneg.2 hε1)).trans (L.trans U)
    have sum : ∑ i ∈ Finset.range n1, (7 / 8 : ℝ) ^ i ≤ 8 := by
      rw [geo]
      have : 0 ≤ (7 / 8 : ℝ) ^ n1 := by positivity
      linarith
    have m := mul_le_mul_of_nonneg_left sum (mul_nonneg hC Q0)
    have p : (0 : ℝ) < 2 ^ n1 := by positivity
    refine le_of_mul_le_mul_left ?_ p
    have e : (1 - ε) * (2 ^ n1 * n) = 2 ^ n1 * ((1 - ε) * n) := by ring
    rw [e] at L'
    refine L'.trans (mul_le_mul_of_nonneg_left ?_ p.le)
    linarith
  have key : (n : ℝ) ≤ b n + 8 * C3 * Q := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    set ε : ℝ := min (η / n) 1 with hε
    have h1 := main ε (lt_min (div_pos hη n00) one_pos) (min_le_right _ _)
    have h2 : ε * n ≤ η := by
      have := mul_le_mul_of_nonneg_right (min_le_left (η / n) 1) n00.le
      rwa [div_mul_cancel₀ _ n00.ne'] at this
    have e : (1 - ε) * n = n - ε * n := by ring
    linarith
  have h8 : 0 ≤ C3 * Q := mul_nonneg hC Q0
  linarith [show 16 * C3 * Q = 16 * (C3 * Q) by ring, show 8 * C3 * Q = 8 * (C3 * Q) by ring]

/-- A polynomial times a stretched exponential is small. -/
lemma eventually_poly_exp (p : ℕ) (C : ℝ) {c e : ℝ} (hc : 0 < c) (he : 0 < e) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ n : ℝ in atTop, C * n ^ p * exp (-c * n ^ e) ≤ η := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p / e) c hc).comp
    (tendsto_rpow_atTop he)
  have h' := h.const_mul C
  rw [mul_zero] at h'
  filter_upwards [h'.eventually_le_const hη, eventually_gt_atTop (0 : ℝ)] with n hn n0
  have e1 : (n ^ e) ^ ((p : ℝ) / e) = n ^ p := by
    rw [← rpow_mul n0.le, mul_div_cancel₀ _ he.ne', rpow_natCast]
  rw [Function.comp_apply, e1, ← mul_assoc] at hn
  exact hn

set_option maxHeartbeats 2000000 in
/-- **Corollary 5.2.** The mean cost across the strip of width `n` is at least `n - C n^δ`. -/
theorem exists_mean_cross (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ)
    (hα : 0 < α) (hα3 : α ≤ 1 / 3) (μ : ℝ) (hμ : 1 ≤ μ) (K : ℝ) (hK : 1 ≤ K)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ω : Ω → Set ℂ)
    (hω : IsPoissonProcess P ω)
    (hr : ∃ Cr : ℝ, 0 < Cr ∧ ∀ s t : ℝ, 1 ≤ s → s ≤ t →
      Rq (fun n : ℕ => qdev E μ P ω n) α t
        ≤ Cr * (t / s) ^ (7 / 10 : ℝ) * Rq (fun n : ℕ => qdev E μ P ω n) α s)
    (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∃ C : ℝ, ∃ n2 : ℕ, 0 < C ∧ ∀ n : ℕ, n2 ≤ n →
      ENNReal.ofReal (n - C * (n : ℝ) ^ δ)
        ≤ ∫⁻ a, ENNReal.ofReal (toRight ⟨E, ω a, n, μ, K⟩ 0) ∂P := by
  obtain ⟨K2, Cc, cc, h0, hK2, hCc, hcc, hconn⟩ := exists_conn.{u} K hK
  have μ0 : 0 < μ := one_pos.trans_le hμ
  set C1 : ℝ := 100 * μ * (K2 + 1) with hC1
  have hC11 : 1 ≤ C1 := by
    have h1 : 1 ≤ μ * (K2 + 1) := one_le_mul_of_one_le_of_one_le hμ (by linarith)
    linarith [show C1 = 100 * (μ * (K2 + 1)) by rw [hC1]; ring]
  obtain ⟨Cl, cl, rl, hCl, hcl, hlow⟩ :=
    exists_low.{u} E hE α hα hα3 μ hμ Ω P ω hω hr C1 hC11
  obtain ⟨Cd, cd, Rd, hCd, hcd, hdirs⟩ :=
    exists_directions.{u} E hE α hα hα3 μ hμ K hK Ω P ω hω hr
  set C0 : ℝ := 4 * K2 + 2 with hC0
  set b : ℕ → ℝ := fun n =>
    (∫⁻ a, ENNReal.ofReal (min (acr E μ K n 0 (ω a)) (C0 * n)) ∂P).toReal with hb
  have bfin : ∀ n : ℕ, ∫⁻ a, ENNReal.ofReal (min (acr E μ K n 0 (ω a)) (C0 * n)) ∂P ≠ ∞ := by
    intro n
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C0 * n)) ?_
    refine (lintegral_mono fun a => ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  have bm : ∀ n : ℕ, Measurable fun a =>
      ENNReal.ofReal (min (acr E μ K n 0 (ω a)) (C0 * n)) := fun n =>
    ((measurable_acr hω hE hμ hK n Complex.zero_re).min measurable_const).ennreal_ofReal
  have con : ∀ n : ℕ, ∀ᵐ a ∂P, Connected ⟨E, ω a, n, μ, K⟩ := fun n =>
    ae_connected hω hE ⟨hμ, hK, Nat.cast_nonneg _⟩
  have src0 : src 0 = 0 := by apply Complex.ext <;> simp [src]
  -- the lower bound
  have lower : ∀ ε > (0 : ℝ), ∃ n1 : ℕ, ∀ n, n1 ≤ n → (1 - ε) * n ≤ b n := by
    intro ε hε
    set η : ℝ := min (ε / 4) (1 / 4) with hη
    have η0 : 0 < η := lt_min (by linarith) (by norm_num)
    have ev : ∀ᶠ n : ℝ in atTop, 1 ≤ n ∧ rl ≤ n ∧ h0 ≤ n ∧ Big C1 n ∧
        μ * (2 * K2 * n + 2 * K2 + 1) ≤ C1 * n ∧ 2 * n ^ (24 / 25 : ℝ) ≤ η * n ∧
        1 ≤ η * n ∧ Cl * n ^ 0 * exp (-cl * n ^ (1 / 30 : ℝ)) ≤ η / 2 ∧
        Cc * 13 ^ 4 * n ^ 4 * exp (-cc * n ^ (1 / 25 : ℝ)) ≤ η / 2 := by
      have t := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 25 by norm_num)).eventually_ge_atTop
        (2 / η)
      filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop rl, eventually_ge_atTop h0,
        eventually_big hC11, t, eventually_ge_atTop (1 / η),
        eventually_poly_exp 0 Cl hcl (show (0 : ℝ) < 1 / 30 by norm_num) (half_pos η0),
        eventually_poly_exp 4 (Cc * 13 ^ 4) hcc (show (0 : ℝ) < 1 / 25 by norm_num)
          (half_pos η0)] with n a1 a2 a3 a4 a5 a6 a7 a8
      have n0 : 0 < n := one_pos.trans_le a1
      refine ⟨a1, a2, a3, a4, ?_, ?_, ?_, a7, a8⟩
      · have h1 : 2 * K2 * n + 2 * K2 + 1 ≤ 100 * (K2 + 1) * n := by
          have h2 : 2 * K2 + 1 ≤ (2 * K2 + 1) * n := le_mul_of_one_le_right (by linarith) a1
          have h3 : 0 ≤ K2 * n := mul_nonneg hK2.le n0.le
          have e1 : (2 * K2 + 1) * n = 2 * (K2 * n) + n := by ring
          have e2 : 100 * (K2 + 1) * n = 100 * (K2 * n) + 100 * n := by ring
          have e3 : 2 * K2 * n = 2 * (K2 * n) := by ring
          linarith
        refine (mul_le_mul_of_nonneg_left h1 μ0.le).trans_eq ?_
        rw [hC1]
        ring
      · have e : n ^ (1 / 25 : ℝ) * n ^ (24 / 25 : ℝ) = n := by
          rw [← rpow_add n0]; norm_num
        have h1 := mul_le_mul_of_nonneg_right a5 (rpow_nonneg n0.le (24 / 25))
        rw [e, div_mul_eq_mul_div, div_le_iff₀ η0] at h1
        linarith
      · rw [div_le_iff₀ η0] at a6
        linarith
    obtain ⟨x1, hx1⟩ := eventually_atTop.1 ev
    refine ⟨⌈x1⌉₊, fun n hn => ?_⟩
    obtain ⟨n1, nl, nh, nb, nC, n96, n1η, Pl, Pc⟩ :=
      hx1 n ((Nat.le_ceil x1).trans (by exact_mod_cast hn))
    have nn : 1 ≤ n := by exact_mod_cast n1
    have n00 : (0 : ℝ) < n := one_pos.trans_le n1
    set m : ℕ := n + 4 with hm
    set Bad : Set Ω := {a | ¬ Low E (ω a) μ C1 0 n} ∪ {a | ¬ Conn ⟨E, ω a, n, μ, K⟩ K2 m n}
      with hBad
    have PB : P Bad ≤ ENNReal.ofReal η := by
      have h1 := hlow n nl 0
      have h2 := hconn Ω P ω hω E hE n μ hμ m n nh
      rw [pow_zero, mul_one] at Pl
      refine (measure_union_le _ _).trans ((add_le_add (h1.trans (ENNReal.ofReal_le_ofReal Pl))
        (h2.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ Pc)))).trans_eq ?_)
      · have h3 : (2 * (m : ℝ) + 1) ≤ 13 * n := by
          rw [hm]; push_cast; linarith
        have h4 := pow_le_pow_left₀ (by positivity) h3 4
        have h5 := mul_le_mul_of_nonneg_right h4
          (show 0 ≤ Cc * exp (-cc * (n : ℝ) ^ (1 / 25 : ℝ)) from
            mul_nonneg hCc.le (exp_pos _).le)
        refine h5.trans_eq ?_
        ring
      · rw [← ENNReal.ofReal_add (half_pos η0).le (half_pos η0).le, add_halves]
    set c : ℝ := (1 - 2 * η) * n with hc
    have η4 : η ≤ 1 / 4 := min_le_right _ _
    have c0 : 0 ≤ c := mul_nonneg (by linarith) n00.le
    have good : ∀ᵐ a ∂P, a ∉ Bad → c ≤ min (acr E μ K n 0 (ω a)) (C0 * n) := by
      filter_upwards [hω.ae_generalPosition, con n] with a gp cn hbad
      rw [hBad, mem_union, not_or] at hbad
      have L : Low E (ω a) μ C1 0 n := not_not.1 hbad.1
      have Cn : Conn ⟨E, ω a, n, μ, K⟩ K2 m n := not_not.1 hbad.2
      set M : Map := ⟨E, ω a, n, μ, K⟩ with hM
      have v : Valid M := ⟨hμ, hK, Nat.cast_nonneg _⟩
      have o : OnMap M 0 := ⟨⟨le_rfl, Nat.cast_nonneg _⟩, Or.inr (Or.inl rfl)⟩
      have e : OnMap M (n : ℂ) := by
        have h0' : (0 : ℝ) ≤ (n : ℂ).re := by rw [Complex.natCast_re]; exact Nat.cast_nonneg _
        have h1' : (n : ℂ).re = n := Complex.natCast_re n
        exact ⟨⟨h0', h1'.le⟩, Or.inr (Or.inr h1')⟩
      have dn : dist (n : ℂ) 0 = n := by rw [dist_zero_right, Complex.norm_natCast]
      have mR : (m : ℝ) = n + 4 := by rw [hm]; push_cast; ring
      have C := Cn.cheap nn hK2.le o e (by rw [dist_self, mR]; linarith) (by rw [dn, mR])
      rw [dist_comm, dn] at C
      have Fup : toRight M 0 ≤ K2 * (2 * n + 2) := by
        have es : (n : ℂ) ∈ strip M := e.1
        refine (toRight_le v 0 es (Complex.natCast_re n)).trans (C.2.trans (le_of_eq ?_))
        ring
      obtain ⟨y, l, w, yre, cl'⟩ := exists_near_opt v cn o one_pos
      have near : ∀ p ∈ l, dist p 0 ≤ C1 * n := by
        intro p hp
        rw [dist_comm]
        refine (dist_start_le v w hp).trans (le_trans (mul_le_mul_of_nonneg_left ?_ μ0.le) nC)
        linarith [show K2 * (2 * n + 2) = 2 * K2 * n + 2 * K2 by ring]
      have cr := cross_lower hE v nn gp hC11 nb L w Complex.zero_re yre near
      rw [acr_eq hμ hK Complex.zero_re cn]
      refine le_min ?_ ?_
      · have e2 : c = n - 2 * (η * n) := by rw [hc]; ring
        linarith
      · have h1 : c ≤ n := mul_le_of_le_one_left n00.le (by linarith)
        refine h1.trans (le_mul_of_one_le_left n00.le ?_)
        rw [hC0]
        linarith
    set T := toMeasurable P Bad with hT
    have Tm : MeasurableSet T := measurableSet_toMeasurable _ _
    have main : ENNReal.ofReal c ≤
        (∫⁻ a, ENNReal.ofReal (min (acr E μ K n 0 (ω a)) (C0 * n)) ∂P)
          + ENNReal.ofReal c * P Bad := by
      have pw : ∀ᵐ a ∂P, ENNReal.ofReal c ≤
          ENNReal.ofReal (min (acr E μ K n 0 (ω a)) (C0 * n))
            + T.indicator (fun _ => ENNReal.ofReal c) a := by
        filter_upwards [good] with a ha
        by_cases h : a ∈ T
        · rw [indicator_of_mem h]
          exact le_add_self
        · have : a ∉ Bad := fun h' => h (subset_toMeasurable _ _ h')
          exact le_add_right (ENNReal.ofReal_le_ofReal (ha this))
      have := lintegral_mono_ae pw
      rwa [lintegral_const, measure_univ, mul_one, lintegral_add_left (bm n),
        lintegral_indicator_const Tm, hT, measure_toMeasurable] at this
    have main' : ENNReal.ofReal c ≤ ENNReal.ofReal (b n + c * η) := by
      have b0 : 0 ≤ b n := ENNReal.toReal_nonneg
      rw [ENNReal.ofReal_add b0 (mul_nonneg c0 η0.le), ENNReal.ofReal_mul c0, hb]
      rw [ENNReal.ofReal_toReal (bfin n)]
      exact main.trans (add_le_add le_rfl (mul_le_mul' le_rfl PB))
    have fin := (ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg
      (mul_nonneg c0 η0.le))).1 main'
    have h1 : c * η ≤ n * η := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left n00.le (by linarith)) η0.le
    have h2 : (4 * η) * n ≤ ε * n := by
      refine mul_le_mul_of_nonneg_right ?_ n00.le
      have := min_le_left (ε / 4) (1 / 4)
      rw [← hη] at this
      linarith
    have e1 : c = n - 2 * (η * n) := by rw [hc]; ring
    have e2 : (1 - ε) * n = n - ε * n := by ring
    have e3 : 4 * η * n = 4 * (η * n) := by ring
    have e4 : (n : ℝ) * η = η * n := mul_comm _ _
    have e5 : 0 ≤ η * n := mul_nonneg η0.le n00.le
    linarith
  -- the step
  set Λ : ℝ := 10 * μ * (K2 + K + 1) with hΛ
  have Λ10 : 10 ≤ Λ := by
    have h1 : 1 ≤ μ * (K2 + K + 1) := one_le_mul_of_one_le_of_one_le hμ (by linarith)
    linarith [show Λ = 10 * (μ * (K2 + K + 1)) by rw [hΛ]; ring]
  set C3 : ℝ := K + 4 + K2 * (μ * (K + 2) + 5) with hC3
  have hC30 : 0 < C3 := by positivity
  have step : ∃ n0 : ℕ, ∀ n, n0 ≤ n →
      b (2 * n + ⌈(n : ℝ) ^ δ⌉₊) ≤ 2 * b n + C3 * ⌈(n : ℝ) ^ δ⌉₊ := by
    set D : ℝ := 2 * (Cd * 30 * Λ) + 3 * (Cc * (13 * Λ) ^ 4) + 2 * (41 ^ 2 * (13 * Λ) ^ 2)
      with hD
    have ev : ∀ᶠ n : ℝ in atTop, 1000 ≤ n ∧ 1000 ≤ n ^ δ ∧ μ * (K + 2) ≤ n ^ δ ∧
        h0 ≤ n ^ δ ∧ Rd ≤ n ^ δ ∧
        (C0 * 3) * D * n ^ 5 * exp (-(min cc (min cd 1)) * n ^ (δ / 60)) ≤ 1 := by
      have t := tendsto_rpow_atTop hδ
      filter_upwards [eventually_ge_atTop (1000 : ℝ), t.eventually_ge_atTop 1000,
        t.eventually_ge_atTop (μ * (K + 2)), t.eventually_ge_atTop h0, t.eventually_ge_atTop Rd,
        eventually_poly_exp 5 (C0 * 3 * D) (c := min cc (min cd 1)) (e := δ / 60)
          (lt_min hcc (lt_min hcd one_pos)) (by linarith) one_pos] with n a1 a2 a3 a4 a5 a6
      exact ⟨a1, a2, a3, a4, a5, a6⟩
    obtain ⟨x0, hx0⟩ := eventually_atTop.1 ev
    refine ⟨⌈x0⌉₊, fun n hn => ?_⟩
    obtain ⟨n1000, g1000, gK, gh0, gRd, small⟩ :=
      hx0 n ((Nat.le_ceil x0).trans (by exact_mod_cast hn))
    set g : ℕ := ⌈(n : ℝ) ^ δ⌉₊ with hg
    have n00 : (0 : ℝ) < n := by linarith
    have n1 : (1 : ℝ) ≤ n := by linarith
    have gge : (n : ℝ) ^ δ ≤ g := Nat.le_ceil _
    have g1000' : 1000 ≤ g := by exact_mod_cast g1000.trans gge
    have gn : g ≤ n := by
      refine Nat.ceil_le.2 ?_
      have := rpow_le_rpow_of_exponent_le n1 (show δ ≤ 1 by linarith)
      rwa [rpow_one] at this
    have gR : (1000 : ℝ) ≤ g := by exact_mod_cast g1000'
    have gnR : (g : ℝ) ≤ n := by exact_mod_cast gn
    have nn : 1 ≤ n := by omega
    set N : ℕ := 2 * n + g with hN
    have NR : (N : ℝ) = 2 * n + g := by rw [hN]; push_cast; ring
    set L : ℕ := n + g with hL
    set U : Set ℂ := {z | z.re < n + g / 2} with hU
    have Um : MeasurableSet U := measurableSet_lt Complex.measurable_re measurable_const
    set ωL : Ω → Set ℂ := fun a => (fun z => z + ((L : ℕ) : ℂ)) '' ω a with hωL
    have hωLP : IsPoissonProcess P ωL := by
      have := Law.translate hω (-((L : ℕ) : ℂ))
      have e : (fun a => (fun z => z - -((L : ℕ) : ℂ)) '' ω a) = ωL := by
        funext a
        simp only [sub_neg_eq_add, hωL]
      rwa [e] at this
    set Wp : Ω × Ω → Set ℂ := fun p => Law.mix U (ω p.1) (ωL p.2) with hWp
    have hWP : IsPoissonProcess (P.prod P) Wp := Law.isPoisson_mix2 hω hωLP Um
    set B : ℕ := ⌈Λ * n⌉₊ with hB
    have Blo : Λ * n ≤ B := Nat.le_ceil _
    have Bhi : (B : ℝ) ≤ Λ * n + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    set m : ℕ := ⌈4 * Λ * n⌉₊ + 10 with hm
    have mlo : 4 * Λ * n + 10 ≤ m := by
      have := Nat.le_ceil (4 * Λ * n)
      rw [hm]; push_cast; linarith
    have Λn : 10 * (n : ℝ) ≤ Λ * n := mul_le_mul_of_nonneg_right Λ10 n00.le
    have mhi : (2 * m + 1 : ℝ) ≤ 13 * Λ * n := by
      have h1 := (Nat.ceil_lt_add_one (show 0 ≤ 4 * Λ * n by positivity)).le
      have h2 : (m : ℝ) = (⌈4 * Λ * n⌉₊ : ℝ) + 10 := by rw [hm]; push_cast; ring
      have e1 : 4 * Λ * n = 4 * (Λ * n) := by ring
      have e2 : 13 * Λ * n = 13 * (Λ * n) := by ring
      linarith
    clear_value m B
    set S : Finset ℤ := Finset.Icc (-(B : ℤ)) B with hS
    have Sne : S.Nonempty := ⟨0, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
    have vn : Valid ⟨E, ∅, n, μ, K⟩ := ⟨hμ, hK, Nat.cast_nonneg _⟩
    -- the height at which the first strip is left
    set X : ℤ → Ω → ℝ := fun j a => level ⟨E, ω a, n, μ, K⟩ same 0 ⟨n, j⟩ with hX
    have Xm : ∀ j, Measurable (X j) := fun j =>
      measurable_level ⟨hω.locallyFinite, hω.measurable_count⟩ hE vn isClosed_same
        measurable_id measurable_const measurable_const
        fun _ => ⟨le_rfl, Nat.cast_nonneg _⟩
    set Ej : ℤ → Set Ω := fun j =>
      {a | (∀ i ∈ S, X j a ≤ X i a) ∧ ∀ i ∈ S, i < j → X j a < X i a} with hEj
    have Ejm : ∀ j, MeasurableSet (Ej j) := by
      intro j
      have e : Ej j = (⋂ i ∈ S, {a | X j a ≤ X i a}) ∩
          ⋂ i ∈ S, ⋂ _ : i < j, {a | X j a < X i a} := by
        ext a
        simp only [hEj, mem_setOf_eq, mem_inter_iff, mem_iInter]
      rw [e]
      refine (Finset.measurableSet_biInter _ fun i _ => measurableSet_le (Xm j) (Xm i)).inter
        (Finset.measurableSet_biInter _ fun i _ => MeasurableSet.iInter fun _ =>
          measurableSet_lt (Xm j) (Xm i))
    have Ejc : ∀ a, ∃ j ∈ S, a ∈ Ej j := by
      intro a
      classical
      obtain ⟨i, hi, hmin⟩ := S.exists_min_image (fun j => X j a) Sne
      set T := S.filter fun j => X j a = X i a with hT
      have Tne : T.Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, rfl⟩⟩
      set j := T.min' Tne with hj
      have jT := Finset.mem_filter.1 (T.min'_mem Tne)
      rw [← hj] at jT
      refine ⟨j, jT.1, fun k hk => jT.2 ▸ hmin k hk, fun k hk hkj => ?_⟩
      rw [jT.2]
      refine lt_of_le_of_ne (hmin k hk) fun h => ?_
      have := T.min'_le k (Finset.mem_filter.2 ⟨hk, h.symm⟩)
      omega
    have Ejd : (S : Set ℤ).PairwiseDisjoint Ej := by
      intro i hi j hj hij
      rw [Function.onFun, disjoint_left]
      intro a ha ha'
      rcases lt_or_gt_of_ne hij with h | h
      · exact absurd (ha'.2 i hi h) (not_lt.2 (ha.1 j hj))
      · exact absurd (ha.2 j hj h) (not_lt.2 (ha'.1 i hi))
    have Ejs : ∑ j ∈ S, P (Ej j) = 1 := by
      rw [← measure_biUnion_finset Ejd fun j _ => Ejm j]
      have e : (⋃ j ∈ S, Ej j) = univ := by
        refine eq_univ_of_forall fun a => ?_
        obtain ⟨j, hj, h⟩ := Ejc a
        exact mem_iUnion₂.2 ⟨j, hj, h⟩
      rw [e, measure_univ]
    -- the bad events
    set σ : ℝ := g / 100 with hσ
    have σ1 : 1 ≤ σ := by rw [hσ]; linarith
    set Bx : Set Ω := {a | ¬ AllOcc (ω a) 0 m σ} ∪ {a | ¬ Conn ⟨E, ω a, n, μ, K⟩ K2 m g}
      with hBx
    set By : Set Ω := {a | ¬ AllOcc (ωL a) 0 m σ} ∪ {a | ¬ Conn ⟨E, ω a, n, μ, K⟩ K2 m g}
      ∪ ⋃ j ∈ S, {a | ¬ Dirs ⟨E, ω a, n, μ, K⟩ j g} with hBy
    set Bw : Set (Ω × Ω) := {p | ¬ Conn ⟨E, Wp p, N, μ, K⟩ K2 m g} with hBw
    set e : ℝ := exp (-(min cc (min cd 1)) * (n : ℝ) ^ (δ / 60)) with he
    have e0 : 0 ≤ e := (exp_pos _).le
    have expo : ∀ c t : ℝ, min cc (min cd 1) ≤ c → (n : ℝ) ^ (δ / 60) ≤ t →
        exp (-c * t) ≤ e := by
      intro c t h1 h2
      rw [he, neg_mul, neg_mul]
      exact exp_le_exp.2 (neg_le_neg (mul_le_mul h1 h2 (rpow_nonneg n00.le _)
        ((lt_min hcc (lt_min hcd one_pos)).le.trans h1)))
    have nδ : ∀ f : ℝ, 1 / 60 ≤ f → (n : ℝ) ^ (δ / 60) ≤ (g : ℝ) ^ f := by
      intro f hf
      have h1 : (n : ℝ) ^ (δ / 60) = ((n : ℝ) ^ δ) ^ (1 / 60 : ℝ) := by
        rw [← rpow_mul n00.le]
        congr 1
        ring
      rw [h1]
      refine (rpow_le_rpow (rpow_nonneg n00.le _) gge (by norm_num)).trans ?_
      exact rpow_le_rpow_of_exponent_le (by linarith) hf
    have Pocc : ∀ (ν : Ω → Set ℂ), IsPoissonProcess P ν →
        P {a | ¬ AllOcc (ν a) 0 m σ}
          ≤ ENNReal.ofReal (41 ^ 2 * (13 * Λ) ^ 2 * n ^ 2 * e) := by
      intro ν hν
      refine (measure_not_allOcc hν 0 m σ1).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 := pow_le_pow_left₀ (by positivity) mhi 2
      have h2 : exp (-σ ^ 2) ≤ e := by
        have h5 : (n : ℝ) ^ (δ / 60) ≤ σ ^ 2 := by
          refine (nδ (1 / 2) (by norm_num)).trans ?_
          rw [← sqrt_eq_rpow, hσ, div_pow, le_div_iff₀ (by norm_num)]
          have s1 : (30 : ℝ) ≤ √(g : ℝ) := by
            rw [le_sqrt' (by norm_num)]
            linarith
          have s2 : √(g : ℝ) ^ 2 = g := sq_sqrt (Nat.cast_nonneg _)
          have s3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) s1 3)
            (sqrt_nonneg (g : ℝ))
          have e4 : √(g : ℝ) ^ 3 * √(g : ℝ) = (√(g : ℝ) ^ 2) ^ 2 := by ring
          rw [e4, s2] at s3
          have s4 := sqrt_nonneg (g : ℝ)
          linarith
        have := expo 1 (σ ^ 2) ((min_le_right _ _).trans (min_le_right _ _)) h5
        rwa [neg_one_mul] at this
      refine (mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
        (by positivity)).trans_eq ?_
      ring
    have Pconn : ∀ {Ω' : Type u} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (ν : Ω' → Set ℂ), IsPoissonProcess P' ν → ∀ N' : ℕ,
          P' {a | ¬ Conn ⟨E, ν a, N', μ, K⟩ K2 m g}
            ≤ ENNReal.ofReal (Cc * (13 * Λ) ^ 4 * n ^ 4 * e) := by
      intro Ω' _ P' _ ν hν N'
      refine (hconn Ω' P' ν hν E hE N' μ hμ m g (gh0.trans gge)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have h1 := pow_le_pow_left₀ (by positivity) mhi 4
      have h2 : exp (-cc * (g : ℝ) ^ (1 / 25 : ℝ)) ≤ e :=
        expo _ _ (min_le_left _ _) (nδ _ (by norm_num))
      refine (mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hCc.le)
        (mul_nonneg hCc.le (exp_pos _).le) (by positivity)).trans_eq ?_
      ring
    have Pdirs : P (⋃ j ∈ S, {a | ¬ Dirs ⟨E, ω a, n, μ, K⟩ j g})
        ≤ ENNReal.ofReal (Cd * 30 * Λ * n * e) := by
      have one : ∀ j ∈ S, P {a | ¬ Dirs ⟨E, ω a, n, μ, K⟩ j g} ≤ ENNReal.ofReal (Cd * e) := by
        intro j _
        refine (hdirs g (gRd.trans gge) n j).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hCd.le))
        exact expo _ _ ((min_le_right _ _).trans (min_le_left _ _)) (nδ _ le_rfl)
      refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ one).trans ?_)
      rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have card : (S.card : ℝ) ≤ 30 * Λ * n := by
        have c1 : S.card = 2 * B + 1 := by
          rw [hS, Int.card_Icc]
          omega
        rw [c1]
        push_cast
        have e1 : 30 * Λ * n = 30 * (Λ * n) := by ring
        linarith
      refine (mul_le_mul_of_nonneg_right card (mul_nonneg hCd.le e0)).trans_eq ?_
      ring
    set Bad : Set (Ω × Ω) := (Bx ×ˢ univ) ∪ (univ ×ˢ By) ∪ Bw with hBad
    have PB : (P.prod P) Bad ≤ ENNReal.ofReal (D * n ^ 4 * e) := by
      have hx : (P.prod P) (Bx ×ˢ univ) ≤ ENNReal.ofReal (41 ^ 2 * (13 * Λ) ^ 2 * n ^ 2 * e
          + Cc * (13 * Λ) ^ 4 * n ^ 4 * e) := by
        rw [Measure.prod_prod, measure_univ, mul_one,
          ENNReal.ofReal_add (by positivity) (by positivity)]
        exact (measure_union_le _ _).trans (add_le_add (Pocc ω hω) (Pconn P ω hω n))
      have hy : (P.prod P) (univ ×ˢ By) ≤ ENNReal.ofReal (41 ^ 2 * (13 * Λ) ^ 2 * n ^ 2 * e
          + Cc * (13 * Λ) ^ 4 * n ^ 4 * e + Cd * 30 * Λ * n * e) := by
        rw [Measure.prod_prod, measure_univ, one_mul,
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
        exact (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add (Pocc ωL hωLP) (Pconn P ω hω n))) Pdirs)
      have hw := Pconn (P.prod P) Wp hWP N
      refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
        (add_le_add hx hy)) hw).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have p1 : (n : ℝ) ≤ n ^ 4 := le_self_pow₀ n1 (by norm_num)
      have p2 : (n : ℝ) ^ 2 ≤ n ^ 4 := pow_le_pow_right₀ n1 (by norm_num)
      have m1 := mul_le_mul_of_nonneg_left p2
        (show 0 ≤ 41 ^ 2 * (13 * Λ) ^ 2 * e by positivity)
      have m2 := mul_le_mul_of_nonneg_left p1 (show 0 ≤ Cd * 30 * Λ * e by positivity)
      have m3 : 0 ≤ Cd * 30 * Λ * e * n ^ 4 := by positivity
      rw [hD]
      linarith
    -- the inequality on the good event
    set F : Ω → ℝ≥0∞ := fun a => ENNReal.ofReal (min (acr E μ K n 0 (ω a)) (C0 * n)) with hF
    set G : ℤ → Ω → ℝ≥0∞ := fun j a =>
      ENNReal.ofReal (min (acr E μ K n (src j) (ω a)) (C0 * n)) with hG
    set FW : Ω × Ω → ℝ≥0∞ := fun p =>
      ENNReal.ofReal (min (acr E μ K N 0 (Wp p)) (C0 * N)) with hFW
    have Fm : Measurable F := bm n
    have Gm : ∀ j : ℤ, Measurable (G j) := fun j =>
      ((measurable_acr hω hE hμ hK n (x := src j) rfl).min measurable_const).ennreal_ofReal
    have FWm : Measurable FW :=
      ((measurable_acr hWP hE hμ hK N Complex.zero_re).min measurable_const).ennreal_ofReal
    set H : Ω × Ω → ℝ≥0∞ := fun p =>
      F p.1 + ∑ j ∈ S, (Ej j).indicator (fun _ => (1 : ℝ≥0∞)) p.1 * G j p.2
        + ENNReal.ofReal (C3 * g - 1) with hH
    set T := toMeasurable (P.prod P) Bad with hT
    have Tm : MeasurableSet T := measurableSet_toMeasurable _ _
    have conW : ∀ᵐ p ∂(P.prod P), Connected ⟨E, Wp p, N, μ, K⟩ :=
      ae_connected hWP hE ⟨hμ, hK, Nat.cast_nonneg _⟩
    have good : ∀ᵐ p ∂(P.prod P),
        FW p ≤ H p + T.indicator (fun _ => ENNReal.ofReal (C0 * N)) p := by
      have c1 := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := P)).ae (con n)
      have c2 := (Measure.quasiMeasurePreserving_snd (μ := P) (ν := P)).ae (con n)
      filter_upwards [c1, c2, conW] with p con0 con1 conw
      by_cases hp : p ∈ T
      · rw [indicator_of_mem hp]
        exact le_add_left (ENNReal.ofReal_le_ofReal (min_le_right _ _))
      rw [indicator_of_notMem hp, add_zero]
      have hbad : p ∉ Bad := fun h => hp (subset_toMeasurable _ _ h)
      rw [hBad, mem_union, mem_union, not_or, not_or] at hbad
      obtain ⟨⟨bx, by'⟩, bw⟩ := hbad
      have bx' : p.1 ∉ Bx := fun h => bx ⟨h, mem_univ _⟩
      have by'' : p.2 ∉ By := fun h => by' ⟨mem_univ _, h⟩
      rw [hBx, mem_union, not_or] at bx'
      rw [hBy, mem_union, mem_union, not_or, not_or] at by''
      have occ0 : AllOcc (ω p.1) 0 m σ := not_not.1 bx'.1
      have cn0 : Conn ⟨E, ω p.1, n, μ, K⟩ K2 m g := not_not.1 bx'.2
      have occ1 : AllOcc (ωL p.2) 0 m σ := not_not.1 by''.1.1
      have cn1 : Conn ⟨E, ω p.2, n, μ, K⟩ K2 m g := not_not.1 by''.1.2
      have cnw : Conn ⟨E, Wp p, N, μ, K⟩ K2 m g := not_not.1 bw
      obtain ⟨j, hj, hEa⟩ := Ejc p.1
      have dj : Dirs ⟨E, ω p.2, n, μ, K⟩ j g := by
        by_contra hcon
        exact by''.2 (mem_iUnion₂.2 ⟨j, hj, hcon⟩)
      set M0 : Map := ⟨E, ω p.1, n, μ, K⟩ with hM0
      set M1 : Map := ⟨E, ω p.2, n, μ, K⟩ with hM1
      have v0 : Valid M0 := ⟨hμ, hK, Nat.cast_nonneg _⟩
      have v1 : Valid M1 := ⟨hμ, hK, Nat.cast_nonneg _⟩
      -- costs from the sources
      have bound : ∀ (M : Map), M.n = n → Valid M → Conn ⟨M.E, M.V, n, M.μ, M.K⟩ K2 m g →
          ∀ t : ℝ, |t| ≤ Λ * n + 2 → toRight M (src t) ≤ K2 * (2 * n + 2) := by
        intro M en v c t ht
        have eM : (⟨M.E, M.V, n, M.μ, M.K⟩ : Map) = M := by
          cases M
          simp only at en
          rw [en]
        rw [eM] at c
        have o : OnMap M (src t) :=
          ⟨⟨le_rfl, v.n_nonneg⟩, Or.inr (Or.inl rfl)⟩
        set f : ℂ := ⟨n, t⟩ with hf
        have fre : f.re = M.n := by rw [en]
        have fo : OnMap M f := by
          have h0' : (0 : ℝ) ≤ f.re := Nat.cast_nonneg _
          exact ⟨⟨h0', fre.le⟩, Or.inr (Or.inr fre)⟩
        have dsrc : dist (src t) 0 ≤ Λ * n + 2 := by
          have e1 : src t = (t : ℂ) * Complex.I := by apply Complex.ext <;> simp [src]
          rw [dist_zero_right, e1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs]
          exact ht
        have dsf : dist (src t) f = n := by
          have e1 : src t - f = ((-n : ℝ) : ℂ) := by
            apply Complex.ext <;> simp [src, hf]
          rw [dist_eq_norm, e1, Complex.norm_real, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (Nat.cast_nonneg _)]
        have dfz : dist f 0 ≤ Λ * n + 2 + n := by
          have := dist_triangle f (src t) 0
          rw [dist_comm f (src t), dsf] at this
          linarith
        have eq : (⟨M.E, M.V, n, M.μ, M.K⟩ : Map) = M := eM
        have C := Conn.cheap (E := M.E) (V := M.V) (N := n) (μ := M.μ) (K := M.K)
          (u := src t) (u' := f) (by rwa [eq]) nn hK2.le (by rwa [eq]) (by rwa [eq])
          (by
            have : 4 * Λ * n = 4 * (Λ * n) := by ring
            linarith)
          (by
            have : 4 * Λ * n = 4 * (Λ * n) := by ring
            linarith)
        rw [eq, dsf] at C
        refine (toRight_le v (src t) fo.1 fre).trans (C.2.trans ?_)
        exact mul_le_mul_of_nonneg_left (by linarith) hK2.le
      have zero2 : |(0 : ℝ)| ≤ Λ * n + 2 := by
        rw [abs_zero]
        positivity
      have Fb : toRight M0 (src 0) ≤ K2 * (2 * n + 2) := bound M0 rfl v0 cn0 0 zero2
      have jB : |(j : ℝ)| ≤ Λ * n + 2 := by
        have h1 := Finset.mem_Icc.1 hj
        have h2 : (-(B : ℝ)) ≤ j := by exact_mod_cast h1.1
        have h3 : (j : ℝ) ≤ B := by exact_mod_cast h1.2
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have Gb : toRight M1 (src j) ≤ K2 * (2 * n + 2) := bound M1 rfl v1 cn1 j jB
      -- the height is nearly the best
      have o0 : OnMap M0 (src 0) := ⟨⟨le_rfl, Nat.cast_nonneg _⟩, Or.inr (Or.inl rfl)⟩
      have face : ∀ t : ℤ, OnMap M0 (⟨n, t⟩ : ℂ) := by
        intro t
        have h0' : (0 : ℝ) ≤ (⟨n, t⟩ : ℂ).re := Nat.cast_nonneg _
        exact ⟨⟨h0', le_rfl⟩, Or.inr (Or.inr rfl)⟩
      have Xd : ∀ t : ℤ, X t p.1 = d M0 (src 0) ⟨n, t⟩ := by
        intro t
        rw [src0] at o0 ⊢
        exact level_same v0 (con0 _ _ o0 (face t))
      have Xbest : d M0 (src 0) ⟨n, j⟩ ≤ toRight M0 (src 0) + K + 1 := by
        obtain ⟨y, l, w, yre, cl'⟩ := exists_near_opt v0 con0 o0 one_pos
        set t : ℤ := ⌊y.im⌋ with ht
        have ys : y ∈ strip M0 := by
          have h0' : (0 : ℝ) ≤ y.re := by rw [yre]; exact Nat.cast_nonneg _
          exact ⟨h0', le_of_eq yre⟩
        have yfar : |y.im| ≤ Λ * n := by
          have h1 := dist_start_le v0 w (List.mem_of_getLast? w.last)
          have h2 : |y.im| ≤ dist (src 0) y := by
            rw [src0, dist_zero_left]
            exact Complex.abs_im_le_norm y
          refine h2.trans (h1.trans ?_)
          have h3 : cost M0 l ≤ K2 * (2 * n + 2) + 1 := by linarith
          refine (mul_le_mul_of_nonneg_left h3 μ0.le).trans ?_
          have h4 : K2 * (2 * n + 2) + 1 ≤ 10 * (K2 + K + 1) * n := by
            have h5 : K2 * (2 * n + 2) ≤ K2 * (4 * n) :=
              mul_le_mul_of_nonneg_left (by linarith) hK2.le
            have h6 : 0 ≤ K2 * n := mul_nonneg hK2.le n00.le
            have h7 : 0 ≤ K * n := mul_nonneg (by linarith) n00.le
            have e1 : K2 * (4 * n) = 4 * (K2 * n) := by ring
            have e2 : 10 * (K2 + K + 1) * n = 10 * (K2 * n) + 10 * (K * n) + 10 * n := by ring
            linarith
          refine (mul_le_mul_of_nonneg_left h4 μ0.le).trans_eq ?_
          rw [hΛ]
          ring
        have yb := abs_le.1 yfar
        have tS : t ∈ S := by
          refine Finset.mem_Icc.2 ⟨?_, ?_⟩
          · refine Int.le_floor.2 ?_
            push_cast
            linarith
          · refine Int.floor_le_iff.2 ?_
            push_cast
            linarith
        have walk : Cheap M0 (src 0) ⟨n, t⟩ (toRight M0 (src 0) + 1 + K) := by
          have st : Step M0 y ⟨n, t⟩ := ⟨ys, (face t).1, Or.inr ⟨yre, Or.inr yre⟩⟩
          have dy : dist y ⟨n, t⟩ ≤ 1 := by
            have e1 : y - ⟨n, t⟩ = ((y.im - t : ℝ) : ℂ) * Complex.I := by
              apply Complex.ext
              · simp [yre, M0]
              · simp
            rw [dist_eq_norm, e1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
              Real.norm_eq_abs]
            have a1 := Int.floor_le y.im
            have a2 := Int.lt_floor_add_one y.im
            rw [← ht] at a1 a2
            exact abs_le.2 ⟨by linarith, by linarith⟩
          have c1 : Cheap M0 (src 0) y (toRight M0 (src 0) + 1) :=
            ⟨⟨l, w⟩, (d_le_cost v0 w).trans cl'.le⟩
          refine c1.trans v0 ((Cheap.of_step v0 st).mono ?_)
          exact mul_le_of_le_one_right (by change 0 ≤ K; linarith) dy
        have m1 : X j p.1 ≤ X t p.1 := hEa.1 t tS
        rw [Xd, Xd] at m1
        linarith [walk.2]
      have U0 : ω p.1 ∩ U = Wp p ∩ U := (Law.mix_inter_of_subset (subset_refl U)).symm
      have U1 : ωL p.2 ∩ Uᶜ = Wp p ∩ Uᶜ :=
        (Law.mix_inter_of_disjoint disjoint_compl_left).symm
      have main := glue (W := Wp p) (V0 := ω p.1) (V1 := ω p.2) (U := U) hE hμ hK hK2 hΛ
        (fun z => Iff.rfl) U0 U1 g1000' gn (gK.trans gge) mlo occ0 occ1 con0 con1 cnw jB Xbest
        Fb Gb dj
      change toRight ⟨E, Wp p, N, μ, K⟩ (src 0) ≤ _ at main
      rw [src0] at main Fb
      have Fa : acr E μ K n 0 (ω p.1) = toRight M0 0 := acr_eq hμ hK Complex.zero_re con0
      have Ga : acr E μ K n (src j) (ω p.2) = toRight M1 (src j) := acr_eq hμ hK rfl con1
      have Wa : acr E μ K N 0 (Wp p) = toRight ⟨E, Wp p, N, μ, K⟩ 0 :=
        acr_eq hμ hK Complex.zero_re conw
      have C0n : K2 * (2 * n + 2) ≤ C0 * n := by
        have h1 : 2 * K2 ≤ 2 * K2 * n := le_mul_of_one_le_right (by linarith) n1
        have e1 : C0 * n = 2 * K2 * n + 2 * K2 * n + 2 * n := by rw [hC0]; ring
        have e2 : K2 * (2 * n + 2) = 2 * K2 * n + 2 * K2 := by ring
        linarith
      have gap : (K + 3) + K2 * (μ * (K + 2) + 2 + 3 * g) ≤ C3 * g - 1 := by
        have g1 : (1 : ℝ) ≤ g := by linarith
        have h1 : K2 * (μ * (K + 2) + 2 + 3 * g) ≤ K2 * ((μ * (K + 2) + 5) * g) := by
          refine mul_le_mul_of_nonneg_left ?_ hK2.le
          have h2 : μ * (K + 2) + 2 ≤ (μ * (K + 2) + 2) * g :=
            le_mul_of_one_le_right (by positivity) g1
          have e1 : (μ * (K + 2) + 5) * g = (μ * (K + 2) + 2) * g + 3 * g := by ring
          linarith
        have h3 : K + 4 ≤ (K + 4) * g := le_mul_of_one_le_right (by linarith) g1
        have e1 : C3 * g = (K + 4) * g + K2 * ((μ * (K + 2) + 5) * g) := by rw [hC3]; ring
        linarith
      have F0' : 0 ≤ toRight M0 0 := toRight_nonneg v0 _
      have G0' : 0 ≤ toRight M1 (src j) := toRight_nonneg v1 _
      have gap0 : 0 ≤ C3 * g - 1 := le_trans (by positivity) gap
      have pw : FW p ≤ F p.1 + G j p.2 + ENNReal.ofReal (C3 * g - 1) := by
        have e1 : F p.1 = ENNReal.ofReal (toRight M0 0) := by
          rw [hF]
          dsimp only
          rw [Fa, min_eq_left (Fb.trans C0n)]
        have e2 : G j p.2 = ENNReal.ofReal (toRight M1 (src j)) := by
          rw [hG]
          dsimp only
          rw [Ga, min_eq_left (Gb.trans C0n)]
        rw [e1, e2, ← ENNReal.ofReal_add F0' G0',
          ← ENNReal.ofReal_add (add_nonneg F0' G0') gap0]
        refine ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans ?_)
        rw [Wa]
        linarith
      refine pw.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
      refine le_trans ?_ (Finset.single_le_sum (fun i _ => zero_le) hj)
      rw [indicator_of_mem hEa, one_mul]
    -- integrate
    have Wint : ∫⁻ p, FW p ∂(P.prod P) = ∫⁻ a, ENNReal.ofReal
        (min (acr E μ K N 0 (ω a)) (C0 * N)) ∂P :=
      lintegral_acr hω hWP hE hμ hK N Complex.zero_re
        (fun t => ENNReal.ofReal (min t (C0 * N)))
        (measurable_id.min measurable_const).ennreal_ofReal
    have Gint : ∀ j : ℤ, ∫⁻ a, G j a ∂P = ∫⁻ a, F a ∂P := fun j =>
      lintegral_acr hω hω hE hμ hK n (x := src j) rfl
        (fun t => ENNReal.ofReal (min t (C0 * n)))
        (measurable_id.min measurable_const).ennreal_ofReal
    have Im : ∀ j : ℤ, Measurable ((Ej j).indicator fun _ => (1 : ℝ≥0∞)) := fun j =>
      measurable_const.indicator (Ejm j)
    have termm : ∀ j : ℤ, Measurable fun p : Ω × Ω =>
        (Ej j).indicator (fun _ => (1 : ℝ≥0∞)) p.1 * G j p.2 := fun j =>
      ((Im j).comp measurable_fst).mul ((Gm j).comp measurable_snd)
    have Fint : ∫⁻ p, F p.1 ∂(P.prod P) = ∫⁻ a, F a ∂P := by
      rw [lintegral_prod (fun p : Ω × Ω => F p.1) (Fm.comp measurable_fst).aemeasurable]
      exact lintegral_congr fun a => by rw [lintegral_const, measure_univ, mul_one]
    have Sint : ∫⁻ p, ∑ j ∈ S, (Ej j).indicator (fun _ => (1 : ℝ≥0∞)) p.1 * G j p.2 ∂(P.prod P)
        = ∫⁻ a, F a ∂P := by
      rw [lintegral_finsetSum _ fun j _ => termm j]
      have one : ∀ j ∈ S, ∫⁻ p, (Ej j).indicator (fun _ => (1 : ℝ≥0∞)) p.1 * G j p.2 ∂(P.prod P)
          = P (Ej j) * ∫⁻ a, F a ∂P := by
        intro j _
        rw [lintegral_prod_mul (Im j).aemeasurable (Gm j).aemeasurable, Gint j,
          lintegral_indicator_const (Ejm j), one_mul]
      rw [Finset.sum_congr rfl one, ← Finset.sum_mul, Ejs, one_mul]
    have Hint : ∫⁻ p, H p ∂(P.prod P)
        = (∫⁻ a, F a ∂P) + (∫⁻ a, F a ∂P) + ENNReal.ofReal (C3 * g - 1) := by
      have m1 : Measurable fun p : Ω × Ω => F p.1 := Fm.comp measurable_fst
      have m2 : Measurable fun p : Ω × Ω =>
          ∑ j ∈ S, (Ej j).indicator (fun _ => (1 : ℝ≥0∞)) p.1 * G j p.2 :=
        Finset.measurable_sum _ fun j _ => termm j
      rw [hH, lintegral_add_right _ measurable_const, lintegral_add_left m1, Fint, Sint,
        lintegral_const, measure_univ, mul_one]
    have Hm : Measurable H :=
      ((Fm.comp measurable_fst).add (Finset.measurable_sum _ fun j _ => termm j)).add
        measurable_const
    have main := lintegral_mono_ae good
    rw [Wint, lintegral_add_left Hm, Hint, lintegral_indicator_const Tm, hT,
      measure_toMeasurable] at main
    have tail : ENNReal.ofReal (C0 * N) * (P.prod P) Bad ≤ ENNReal.ofReal 1 := by
      refine (mul_le_mul' le_rfl PB).trans ?_
      have C00 : 0 ≤ C0 := by positivity
      rw [← ENNReal.ofReal_mul (mul_nonneg C00 (Nat.cast_nonneg _))]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ small)
      have N3 : (N : ℝ) ≤ 3 * n := by rw [NR]; linarith
      have D0 : 0 ≤ D := by positivity
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left N3 C00)
        (show 0 ≤ D * n ^ 4 * e by positivity)
      refine h1.trans_eq ?_
      ring
    have fin := main.trans (add_le_add le_rfl tail)
    have b0 : 0 ≤ b n := ENNReal.toReal_nonneg
    have Fb : ∫⁻ a, F a ∂P = ENNReal.ofReal (b n) := (ENNReal.ofReal_toReal (bfin n)).symm
    have gap0 : 0 ≤ C3 * g - 1 := by
      have h1 : 1 ≤ C3 := by
        rw [hC3]
        have : 0 ≤ K2 * (μ * (K + 2) + 5) := by positivity
        linarith
      have h2 : 1 ≤ C3 * g := one_le_mul_of_one_le_of_one_le h1 (by linarith)
      linarith
    rw [Fb, ← ENNReal.ofReal_add b0 b0, ← ENNReal.ofReal_add (add_nonneg b0 b0) gap0,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg b0 b0) gap0) zero_le_one] at fin
    have := ENNReal.toReal_le_of_le_ofReal (add_nonneg (add_nonneg (add_nonneg b0 b0) gap0)
      zero_le_one) fin
    change b N ≤ _ at this
    linarith
  obtain ⟨n0, hstep⟩ := step
  have res := linear_of_subadditive hδ hδ2 hC30.le hstep lower
  refine ⟨16 * C3, max n0 4, by positivity, fun n hn => ?_⟩
  refine (ENNReal.ofReal_le_ofReal (res n hn)).trans ?_
  rw [hb]
  dsimp only
  rw [ENNReal.ofReal_toReal (bfin n)]
  refine lintegral_mono_ae ?_
  filter_upwards [con n] with a ha
  refine ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (le_of_eq ?_))
  exact acr_eq hμ hK Complex.zero_re ha

end Ch2
end ProximityRoutesKPZ
