/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Integrable.Form
public import QuaternionicCayleyMERigidity.Taut.Integrable.LrNorm
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# A limit of integrated kernels is a Clarkson seminorm

Let `G` act on a probability space `X` and preserve the measure. For each `n` let `k n x` be an
equivariant family of symmetric kernels on `G` that are almost positive semidefinite, with an error
that tends to `0` in the weighted `L ^ r` seminorm. Then the numbers

  `(ε n)⁻¹ * ∫ |∑ g, ∑ h, a g * a h * k n x g h| ^ r`

converge along an ultrafilter to `N a ^ (2 r)`, where `N` is a translation invariant seminorm that
satisfies Clarkson's inequality for the exponent `2 r` (`exists_limit_norm`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace QuaternionicCayleyMERigidity.Lib.Taut.Integrable

/-- An optimization over `t`. -/
theorem le_add_of_forall_sq_le {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ∀ t, 0 < t → t < 1 → w ^ 2 ≤ u ^ 2 / t + v ^ 2 / (1 - t)) : w ≤ u + v := by
  refine le_of_forall_pos_le_add fun d hd => ?_
  have hu' : 0 < u + d / 2 := by linarith
  have hv' : 0 < v + d / 2 := by linarith
  have hs : 0 < u + v + d := by linarith
  have h1 := h ((u + d / 2) / (u + v + d)) (div_pos hu' hs) (by rw [div_lt_one hs]; linarith)
  have h2 : 1 - (u + d / 2) / (u + v + d) = (v + d / 2) / (u + v + d) := by
    field_simp
    ring
  rw [h2] at h1
  have h3 : u ^ 2 / ((u + d / 2) / (u + v + d)) ≤ (u + d / 2) * (u + v + d) := by
    rw [div_div_eq_mul_div, div_le_iff₀ hu']
    have : u ^ 2 ≤ (u + d / 2) ^ 2 := pow_le_pow_left₀ hu (by linarith) 2
    nlinarith
  have h4 : v ^ 2 / ((v + d / 2) / (u + v + d)) ≤ (v + d / 2) * (u + v + d) := by
    rw [div_div_eq_mul_div, div_le_iff₀ hv']
    have : v ^ 2 ≤ (v + d / 2) ^ 2 := pow_le_pow_left₀ hv (by linarith) 2
    nlinarith
  have h5 : w ^ 2 ≤ (u + v + d) ^ 2 := by nlinarith
  exact le_of_sq_le_sq h5 hs.le

/-- A bounded sequence of real numbers converges along an ultrafilter. -/
theorem exists_tendsto_of_bounded (ω : Ultrafilter ℕ) {u : ℕ → ℝ} {C : ℝ}
    (h0 : ∀ n, 0 ≤ u n) (hC : ∀ n, u n ≤ C) : ∃ l, Tendsto u ω (𝓝 l) := by
  have h1 : ((ω.map u : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Set.Icc 0 C) := by
    rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
    exact Filter.univ_mem' fun n => ⟨h0 n, hC n⟩
  obtain ⟨l, _, hl⟩ := isCompact_iff_ultrafilter_le_nhds.1 (isCompact_Icc (a := (0 : ℝ)) (b := C))
    (ω.map u) h1
  exact ⟨l, hl⟩

variable {G X : Type*} [MeasurableSpace X]

theorem isBdd_form {k : X → G → G → ℝ} (hk : ∀ g h, IsBdd fun x => k x g h) (a b : G →₀ ℝ) :
    IsBdd fun x => form (k x) a b := by
  classical
  have ha : a.support ⊆ a.support ∪ b.support := Finset.subset_union_left
  have hb : b.support ⊆ a.support ∪ b.support := Finset.subset_union_right
  simp only [fun x => form_eq_sum (k x) ha hb]
  exact IsBdd.sum _ fun g _ => IsBdd.sum _ fun h _ => (hk g h).const_mul _

theorem form_sub_one_of_total {k : G → G → ℝ} {a : G →₀ ℝ} (ha : total a = 0) :
    form k a a = form (fun g h => k g h - 1) a a := by
  rw [form_sub_kernel k fun _ _ => (1 : ℝ), form_one, ha, mul_zero, sub_zero]

variable [Group G] [MulAction G X] [MeasurableConstSMul G X]

/-- **The limit seminorm.** -/
theorem exists_limit_norm (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
    {r : ℝ} (hr : 1 ≤ r) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) {k : ℕ → X → G → G → ℝ}
    (hk : ∀ n g h, IsBdd fun x => k n x g h) (hsym : ∀ n x g h, k n x g h = k n x h g)
    (heq : ∀ n x s g h, k n (s • x) (s * g) (s * h) = k n x g h)
    (hbd : ∀ g h, ∃ C, ∀ n, lrNorm μ r (ε n) (fun x => k n x g h - 1) ≤ C)
    (hnear : ∀ F : Finset G, ∃ e : ℕ → X → ℝ, (∀ n, IsBdd (e n)) ∧
      (∀ n x, NearPSD F (k n x) (e n x)) ∧
      Tendsto (fun n => lrNorm μ r (ε n) (e n)) atTop (𝓝 0)) :
    ∃ N : (G →₀ ℝ) → ℝ, IsClarksonSeminorm (2 * r) N ∧ ∀ a, total a = 0 →
      Tendsto (fun n => lrNorm μ r (ε n) fun x => form (k n x) a a) (hyperfilter ℕ)
        (𝓝 (N a ^ 2)) := by
  classical
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  let L : ℕ → (G →₀ ℝ) → ℝ := fun n a => lrNorm μ r (ε n) fun x => form (k n x) a a
  have hL0 : ∀ n a, 0 ≤ L n a := fun n a => lrNorm_nonneg (hε n)
  have hQ : ∀ n a, IsBdd fun x => form (k n x) a a := fun n a => isBdd_form (hk n) a a
  -- the sequences are bounded
  have hLb : ∀ a, total a = 0 → ∃ C, ∀ n, L n a ≤ C := by
    intro a ha
    choose C hC using hbd
    refine ⟨∑ g ∈ a.support, ∑ h ∈ a.support, |a g * a h| * C g h, fun n => ?_⟩
    have h1 : ∀ x, form (k n x) a a =
        ∑ g ∈ a.support, ∑ h ∈ a.support, a g * a h * (k n x g h - 1) := fun x => by
      rw [form_sub_one_of_total ha, form_eq_sum _ subset_rfl subset_rfl]
    have h2 : ∀ g h, IsBdd fun x => a g * a h * (k n x g h - 1) := fun g h =>
      ((hk n g h).sub (IsBdd.const 1)).const_mul _
    simp only [L, h1]
    refine (lrNorm_sum_le hr (hε n) _ fun g _ => IsBdd.sum _ fun h _ => h2 g h).trans
      (Finset.sum_le_sum fun g _ => ?_)
    refine (lrNorm_sum_le hr (hε n) _ fun h _ => h2 g h).trans (Finset.sum_le_sum fun h _ => ?_)
    rw [lrNorm_const_mul hr0 (hε n)]
    exact mul_le_mul_of_nonneg_left (hC g h n) (abs_nonneg _)
  -- the limits
  have hlim : ∀ a, ∃ l, total a = 0 → Tendsto (fun n => L n a) (hyperfilter ℕ) (𝓝 l) := by
    intro a
    by_cases ha : total a = 0
    · obtain ⟨C, hC⟩ := hLb a ha
      obtain ⟨l, hl⟩ := exists_tendsto_of_bounded (hyperfilter ℕ) (fun n => hL0 n a) hC
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose l hl using hlim
  have hl0 : ∀ a, total a = 0 → 0 ≤ l a := fun a ha =>
    ge_of_tendsto (hl a ha) (Eventually.of_forall fun n => hL0 n a)
  have hsq : ∀ a, total a = 0 → √(l a) ^ 2 = l a := fun a ha => Real.sq_sqrt (hl0 a ha)
  have hpow : ∀ a, total a = 0 → √(l a) ^ (2 * r) = l a ^ r := fun a ha => by
    rw [Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_two, hsq a ha]
  -- the errors
  have hnear' : ∀ a b : G →₀ ℝ, ∃ (F : Finset G) (e : ℕ → X → ℝ), a.support ⊆ F ∧
      b.support ⊆ F ∧ (∀ n, IsBdd (e n)) ∧ (∀ n x, NearPSD F (k n x) (e n x)) ∧
      Tendsto (fun n => lrNorm μ r (ε n) (e n)) (hyperfilter ℕ) (𝓝 0) := by
    intro a b
    obtain ⟨e, h1, h2, h3⟩ := hnear (a.support ∪ b.support)
    exact ⟨_, e, Finset.subset_union_left, Finset.subset_union_right, h1, h2,
      h3.mono_left Nat.hyperfilter_le_atTop⟩
  refine ⟨fun a => √(l a), ⟨fun a => Real.sqrt_nonneg _, fun t a ha => ?_, fun a b ha hb => ?_,
    fun a b ha hb => ?_, fun s a ha => ?_⟩, fun a ha => ?_⟩
  · -- multiples
    have hta : total (t • a) = 0 := by rw [map_smul, ha, smul_zero]
    have h1 : ∀ n, L n (t • a) = t ^ 2 * L n a := fun n => by
      have h2 : ∀ x, form (k n x) (t • a) (t • a) = t ^ 2 * form (k n x) a a := fun x => by
        rw [map_smul (form (k n x)) t a, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
        ring
      simp only [L, h2]
      rw [lrNorm_const_mul hr0 (hε n), abs_of_nonneg (sq_nonneg t)]
    have h3 : l (t • a) = t ^ 2 * l a := by
      refine tendsto_nhds_unique (hl _ hta) ?_
      simp only [h1]
      exact (hl a ha).const_mul _
    simp only [h3]
    rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]
  · -- sums
    have hab : total (a + b) = 0 := by rw [map_add, ha, hb, add_zero]
    obtain ⟨F, e, haF, hbF, he, hn, he0⟩ := hnear' a b
    refine le_add_of_forall_sq_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) fun t ht0 ht1 => ?_
    rw [hsq _ hab, hsq _ ha, hsq _ hb]
    have ht' : 0 < 1 - t := by linarith
    set C : ℝ := massOn F (a + b) ^ 2 + massOn F a ^ 2 / t + massOn F b ^ 2 / (1 - t) with hC
    have h1 : ∀ n, L n (a + b) ≤
        t⁻¹ * L n a + (1 - t)⁻¹ * L n b + |C| * lrNorm μ r (ε n) (e n) := by
      intro n
      have b1 := (hQ n a).abs.const_mul t⁻¹
      have b2 := (hQ n b).abs.const_mul (1 - t)⁻¹
      have b3 := (he n).const_mul C
      calc L n (a + b) ≤ lrNorm μ r (ε n) (fun x => t⁻¹ * |form (k n x) a a| +
            (1 - t)⁻¹ * |form (k n x) b b| + C * e n x) := by
            refine lrNorm_mono hr0 (hε n) ((b1.add b2).add b3) fun x => ?_
            refine le_trans ?_ (le_abs_self _)
            have h2 := (hn n x).abs_form_add_le haF hbF ht0 ht1
            rw [← hC, div_eq_inv_mul, div_eq_inv_mul] at h2
            exact h2
        _ ≤ lrNorm μ r (ε n) (fun x => t⁻¹ * |form (k n x) a a|) +
            lrNorm μ r (ε n) (fun x => (1 - t)⁻¹ * |form (k n x) b b|) +
            lrNorm μ r (ε n) (fun x => C * e n x) :=
            (lrNorm_add_le hr (hε n) (b1.add b2) b3).trans
              (add_le_add (lrNorm_add_le hr (hε n) b1 b2) le_rfl)
        _ = _ := by
            rw [lrNorm_const_mul hr0 (hε n), lrNorm_const_mul hr0 (hε n),
              lrNorm_const_mul hr0 (hε n), lrNorm_abs, lrNorm_abs, abs_of_pos (inv_pos.2 ht0),
              abs_of_pos (inv_pos.2 ht')]
    have h2 := (((hl a ha).const_mul t⁻¹).add ((hl b hb).const_mul (1 - t)⁻¹)).add
      (he0.const_mul |C|)
    have h3 := le_of_tendsto_of_tendsto (hl _ hab) h2 (Eventually.of_forall h1)
    rw [mul_zero, add_zero] at h3
    rw [div_eq_inv_mul, div_eq_inv_mul]
    exact h3
  · -- Clarkson's inequality
    have hab : total (a + b) = 0 := by rw [map_add, ha, hb, add_zero]
    have hab' : total (a - b) = 0 := by rw [map_sub, ha, hb, sub_zero]
    obtain ⟨F, e, haF, hbF, he, hn, he0⟩ := hnear' a b
    rw [hpow _ hab, hpow _ hab', hpow _ ha, hpow _ hb]
    set C : ℝ := 2 * (massOn F (a + b) ^ 2 + massOn F (a - b) ^ 2) with hC
    have h1 : ∀ n, L n (a + b) ^ r + L n (a - b) ^ r ≤
        ((2 ^ (2 * r - 1) * (L n a ^ r + L n b ^ r)) ^ r⁻¹ +
          |C| * lrNorm μ r (ε n) (e n)) ^ r := by
      intro n
      have h2 := lrNorm_clarkson (μ := μ) hr (hε n) (hQ n (a + b)) (hQ n (a - b)) (hQ n a)
        (hQ n b) ((he n).const_mul C) fun x => (hn n x).parallelogram (hsym n x) haF hbF
      rw [lrNorm_const_mul hr0 (hε n)] at h2
      exact h2
    have t1 : ∀ c, total c = 0 → Tendsto (fun n => L n c ^ r) (hyperfilter ℕ) (𝓝 (l c ^ r)) :=
      fun c hc => (hl c hc).rpow_const (Or.inr hr0.le)
    have t2 := ((((t1 a ha).add (t1 b hb)).const_mul (2 ^ (2 * r - 1))).rpow_const
      (p := r⁻¹) (Or.inr (inv_nonneg.2 hr0.le))).add (he0.const_mul |C|)
    have t3 := t2.rpow_const (p := r) (Or.inr hr0.le)
    have h3 := le_of_tendsto_of_tendsto ((t1 _ hab).add (t1 _ hab')) t3 (Eventually.of_forall h1)
    have h4 : 0 ≤ (2 : ℝ) ^ (2 * r - 1) * (l a ^ r + l b ^ r) :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (add_nonneg (Real.rpow_nonneg (hl0 a ha) _) (Real.rpow_nonneg (hl0 b hb) _))
    rw [mul_zero, add_zero, Real.rpow_inv_rpow h4 hr0.ne'] at h3
    exact h3
  · -- translations
    have hsa : total (translate s a) = 0 := by rw [total_translated, ha]
    have h1 : ∀ n, L n (translate s a) = L n a := fun n => by
      have h2 : ∀ x, form (k n (s • x)) (translate s a) (translate s a) = form (k n x) a a :=
        fun x => form_translate (heq n x s) a a
      have h3 := lrNorm_smul (μ := μ) (r := r) (ε := ε n)
        (f := fun x => form (k n x) (translate s a) (translate s a)) s
      simp only [h2] at h3
      exact h3.symm
    have h4 : l (translate s a) = l a := by
      refine tendsto_nhds_unique (hl _ hsa) ?_
      simp only [h1]
      exact hl a ha
    simp only [h4]
  · simp only [hsq a ha]
    exact hl a ha

end QuaternionicCayleyMERigidity.Lib.Taut.Integrable
