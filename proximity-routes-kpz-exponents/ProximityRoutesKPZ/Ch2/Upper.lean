/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Short
public import ProximityRoutesKPZ.Ch2.Indep
public import ProximityRoutesKPZ.Ch2.LittleO

/-!
# Chapter 2, §2: many steps from above, statement (2.3)

`E exp (θ (T_(k a) - k a)⁺ / Q_a) ≤ C ^ k` for `k ≤ a ^ (α/2)`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open ProximityRoutesKPZ.Grid ProximityRoutesKPZ.Good ProximityRoutesKPZ.Cells
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}
  {E : Set ℂ → ℂ → ℂ → Prop} {V : Set ℂ} {μ α L A : ℝ}

/-- The exponential moment of a route length, for small exponents. -/
lemma exists_mgf : ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ E, IsNetworkRule E →
      ∀ (x y : ℂ) (l : ℝ), 0 ≤ l → l ≤ c →
        ∫⁻ a, ENNReal.ofReal (exp (l * Rate.T E (ω a) x y)) ∂P
          ≤ ENNReal.ofReal (2 * exp (l * (K * dist x y))) := by
  obtain ⟨K, B, c, hK, hB, hc, hb⟩ := Linear.exists_linear_bound
  obtain ⟨C, hC, h⟩ := exists_expBound_of_tail.{u} hK hB.le hc
  refine ⟨K, C⁻¹, hK, inv_pos.2 hC, fun Ω _ P _ ω hω E hE x y l hl hlc => ?_⟩
  set X : Ω → ℝ := fun a => max (Rate.T E (ω a) x y - K * dist x y) 0 with hX
  have hXm : Measurable X := ((Rate.measurable_T hω hE x y).sub_const _).max measurable_const
  have hXe : ExpBound P X (C * (0 + 1)) := by
    refine h Ω P X 0 hXm (fun a => le_max_right _ _) le_rfl fun t ht => ?_
    refine (measure_mono fun a ha => ?_).trans (hb Ω P ω hω E hE x y t ht)
    change K * (0 + t) < max (Rate.T E (ω a) x y - K * dist x y) 0 at ha
    change K * (dist x y + t) < Rate.T E (ω a) x y
    rcases lt_max_iff.1 ha with h1 | h1
    · linarith
    · have : 0 < K * (0 + t) := mul_pos hK (by linarith)
      linarith
  rw [zero_add, mul_one] at hXe
  have key : ∀ a, exp (l * Rate.T E (ω a) x y)
      ≤ exp (l * (K * dist x y)) * exp (|X a| / C) := by
    intro a
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    have h1 : Rate.T E (ω a) x y - K * dist x y ≤ X a := le_max_left _ _
    have h2 : 0 ≤ X a := le_max_right _ _
    have h3 := mul_le_mul_of_nonneg_left h1 hl
    have h4 := mul_le_mul_of_nonneg_right hlc h2
    rw [abs_of_nonneg h2, div_eq_inv_mul]
    linarith
  refine (lintegral_mono fun a => ENNReal.ofReal_le_ofReal (key a)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hXe.integrable.const_mul _)
    (ae_of_all _ fun a => by positivity), integral_const_mul, mul_comm 2]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hXe.le_two (exp_pos _).le)

/-- The probability of a hole around a place. -/
lemma measure_not_allOcc [IsProbabilityMeasure P] (h : IsPoissonProcess P ω) (x : ℂ) (n : ℕ)
    {σ : ℝ} (hσ : 1 ≤ σ) :
    P {a | ¬ AllOcc (ω a) x n σ}
      ≤ ENNReal.ofReal ((2 * n + 1) ^ 2 * (41 ^ 2 * exp (-σ ^ 2))) := by
  have sub : {a | ¬ AllOcc (ω a) x n σ} ⊆ ⋃ i ∈ sqr n, {a | ¬ Occ (ω a) (cellAt x i) σ} := by
    intro a ha
    by_contra hcon
    exact ha fun i hi => by_contra fun ho => hcon (mem_iUnion₂.2 ⟨i, hi, ho⟩)
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (41 ^ 2 * exp (-σ ^ 2)))
    fun i _ => Irregular.measure_not_occ h _ (by linarith)).trans (le_of_eq ?_)
  rw [card_sqr, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  push_cast
  ring_nf

/-- The localized cost is the route length, when there is no hole and the route is short. -/
lemma locCost_eq_T {x y : ℂ} {M σ : ℝ} {n : ℕ} (hocc : AllOcc V x n σ)
    (hne : ∃ l, Connects E V (nearest V x) (nearest V y) l) (hT : Rate.T E V x y ≤ M) :
    locCost E V x y M n σ = Rate.T E V x y := by
  unfold locCost cut
  rw [if_pos hocc]
  have hne' : (pathLength '' {l | Connects E V (nearest V x) (nearest V y) l}).Nonempty := by
    obtain ⟨l, hl⟩ := hne
    exact ⟨_, l, hl, rfl⟩
  have hbdd : BddBelow (pathLength '' {l | Connects E V (nearest V x) (nearest V y) l}) :=
    ⟨0, by rintro _ ⟨l, -, rfl⟩; exact pathLength_nonneg l⟩
  rw [csInf_insert hbdd hne']
  exact min_eq_right hT

/-- Almost surely there is a route between the points nearest to any two places. -/
lemma ae_connects [IsProbabilityMeasure P] (h : IsPoissonProcess P ω) (hE : IsNetworkRule E) :
    ∀ᵐ a ∂P, ∀ x y : ℂ, ∃ l, Connects E (ω a) (nearest (ω a) x) (nearest (ω a) y) l := by
  filter_upwards [h.ae_exists_shortest hE, h.ae_nearest] with a ha hn x y
  have := ha ∅ finite_empty (nearest (ω a) x) (nearest (ω a) y) (hn x).2
    (fun w hw => Or.inl hw.1) (fun w hw => Or.inl hw.1) (hn x).1 (hn y).1
  rw [union_empty] at this
  obtain ⟨l, hl, -⟩ := this
  exact ⟨l, hl⟩

/-- A power is eventually beaten by a linear function. -/
lemma sub_linear_le {b c p a : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hp : 0 < p) (hp1 : p ≤ 1)
    (ha : 1 ≤ a) : b * a ^ (1 - p) - c * a ≤ b * max ((b / c) ^ p⁻¹) 1 := by
  have ha0 : 0 < a := one_pos.trans_le ha
  set m : ℝ := max ((b / c) ^ p⁻¹) 1 with hm
  have hm1 : 1 ≤ m := le_max_right _ _
  rcases le_total m a with h | h
  · have h1 : b / c ≤ a ^ p := by
      have h2 := rpow_le_rpow (rpow_nonneg (div_nonneg hb hc.le) _) ((le_max_left _ _).trans h)
        hp.le
      rwa [← rpow_mul (div_nonneg hb hc.le), inv_mul_cancel₀ hp.ne', rpow_one] at h2
    have h3 : b ≤ c * a ^ p := by
      rw [div_le_iff₀ hc] at h1
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (rpow_nonneg ha0.le (1 - p))
    have e : c * a ^ p * a ^ (1 - p) = c * a := by
      rw [mul_assoc, ← rpow_add ha0, add_sub_cancel, rpow_one]
    have : 0 ≤ b * m := mul_nonneg hb (zero_le_one.trans hm1)
    linarith
  · have h1 : a ^ (1 - p) ≤ a := by
      have := rpow_le_rpow_of_exponent_le ha (show 1 - p ≤ 1 by linarith)
      rwa [rpow_one] at this
    have h2 := mul_le_mul_of_nonneg_left (h1.trans h) hb
    have : 0 ≤ c * a := mul_nonneg hc.le ha0.le
    linarith

set_option maxHeartbeats 1600000 in
/-- **Statement (2.3).** -/
theorem exists_upper (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ) (hα : 0 < α)
    (hα3 : α ≤ 1 / 3) :
    ∃ θ C : ℝ, 0 < θ ∧ 1 ≤ C ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ μ : ℝ, 1 ≤ μ →
        ∀ L A : ℝ, Setting E μ P ω α L A → ∀ (x e : ℂ), ‖e‖ = 1 → ∀ (s : ℝ) (k : ℕ),
          10 ≤ s → s ≤ L → 1 ≤ k → (k : ℝ) ≤ s ^ (α / 2) →
            ∫⁻ a, ENNReal.ofReal (exp (θ * max (cst E μ (ω a) x (x + e * ((k * s : ℝ) : ℂ))
                - k * s) 0 / Qs α L A s)) ∂P
              ≤ ENNReal.ofReal (C ^ k) := by
  obtain ⟨K1, c1, hK1, hc1, hmgf⟩ := exists_mgf.{u}
  obtain ⟨K, B, c, hK, hB, hc, hlin⟩ := Linear.exists_linear_bound
  obtain ⟨C2, hC2, hdb⟩ := exists_dist_bound.{u} E hE α hα.le
  set R : ℝ := 6 * K + 44 with hR
  set b : ℕ := ⌈2 * R⌉₊ + 1 with hb
  have hb0 : 0 < b := Nat.succ_pos _
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
  have hb2R : 2 * R < b := by
    have := Nat.le_ceil (2 * R)
    rw [hb]; push_cast; linarith
  set θ : ℝ := min (1 / (2 * C2 * b)) (c1 / 2) with hθ
  have hθ0 : 0 < θ := lt_min (by positivity) (by positivity)
  set c0 : ℝ := min c 1 with hc0
  have hc00 : 0 < c0 := lt_min hc one_pos
  set κ : ℝ := 3 * K / (2 * C2) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set N0 : ℝ := 6 * K + 17 with hN0
  set G : ℝ := 2 + N0 ^ 2 * 41 ^ 2 * (2 * exp ((κ + 1) ^ 2 / 4)) with hG
  have hG1 : 1 ≤ G := by
    have : 0 ≤ N0 ^ 2 * 41 ^ 2 * (2 * exp ((κ + 1) ^ 2 / 4)) := by positivity
    linarith
  set D : ℝ := N0 ^ 2 * 41 ^ 2 + B with hD
  have hD0 : 0 ≤ D := by positivity
  set F1 : ℝ := D * (48 / c0 ^ 3) with hF1
  set F2 : ℝ := 2 * exp (2 * θ * K1 * max ((2 * θ * K1 / (c0 / 2)) ^ (α / 2)⁻¹) 1) with hF2
  have hF10 : 0 ≤ F1 := by positivity
  have hF20 : 0 ≤ F2 := by positivity
  clear_value R b θ c0 κ N0 G D F1 F2
  refine ⟨θ, G + F1 + F2, hθ0, by linarith, fun Ω _ P _ ω hω μ hμ L A hS x e he s k hs hsL hk
    hks => ?_⟩
  have hμ0 : 0 < μ := one_pos.trans_le hμ
  have hL0 : 0 < L := one_pos.trans_le hS.one_le
  have hA0 : 0 < A := (rpow_pos_of_pos hL0 _).trans_le hS.rpow_le
  have hs0 : (0 : ℝ) < s := by linarith
  have hs1 : (1 : ℝ) ≤ s := by linarith
  set Q : ℝ := Qs α L A s with hQ
  have hsQ : s ^ α ≤ Q := rpow_le_Qs hL0 hS.rpow_le hs0.le
  have hQ1 : 1 ≤ Q := (one_le_rpow hs1 hα.le).trans hsQ
  have hQ0 : 0 < Q := one_pos.trans_le hQ1
  clear_value Q
  have hsdiv : s / Q ≤ s ^ (1 - α) := by
    rw [div_le_iff₀ hQ0]
    have h1 := mul_le_mul_of_nonneg_left hsQ (rpow_nonneg hs0.le (1 - α))
    rwa [← rpow_add hs0, sub_add_cancel, rpow_one] at h1
  have hsa : s ^ (1 - α) ≤ s := by
    have := rpow_le_rpow_of_exponent_le hs1 (show 1 - α ≤ 1 by linarith)
    rwa [rpow_one] at this
  set M : ℝ := 3 * K * s with hM
  have hM0 : 0 ≤ M := by positivity
  set n : ℕ := ⌈M + 3 * s + 3⌉₊ with hn
  have hnlo : M + 3 * s + 3 ≤ n := Nat.le_ceil _
  have hnhi : (n : ℝ) ≤ M + 3 * s + 4 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ M + 3 * s + 3 by positivity)
    rw [← hn] at this
    linarith
  clear_value M n
  have h2n : (2 * n + 1 : ℝ) ≤ N0 * s := by
    have e1 : N0 * s = 2 * M + 17 * s := by rw [hN0, hM]; ring
    linarith
  set ρ : ℝ := 2 * n + 4 + 22 * s with hρ
  have hρR : ρ ≤ R * s := by
    have e1 : R * s = 2 * M + 44 * s := by rw [hR, hM]; ring
    linarith
  set p : ℕ → ℂ := fun i => x + e * ((i * s : ℝ) : ℂ) with hp
  have hpd : ∀ i j : ℕ, dist (p i) (p j) = |(i : ℝ) - j| * s := by
    intro i j
    rw [hp, norm_unit_mul he, ← Complex.ofReal_sub, Complex.norm_real, norm_eq_abs, ← sub_mul,
      abs_mul, abs_of_pos hs0]
  have hp1 : ∀ i, dist (p i) (p (i + 1)) = s := by
    intro i
    rw [hpd]
    push_cast
    rw [sub_add_cancel_left, abs_neg, abs_one, one_mul]
  have hp0 : p 0 = x := by simp [hp]
  clear_value ρ p
  set F : ℕ → Set ℂ → ℝ≥0∞ := fun i V =>
    ENNReal.ofReal (exp (θ * max (locCost E V (p i) (p (i + 1)) M n s / μ - s) 0 / Q)) with hF
  clear_value F
  have hFm : ∀ i, Measurable fun W : Law.Config => F i W.1 := by
    intro i
    have h1 := measurable_locCost Law.randomPoints hE (p i) (p (i + 1)) hM0 n hs0
    simp only [hF]
    exact ENNReal.measurable_ofReal.comp (measurable_exp.comp
      ((((h1.div_const μ).sub_const s).max measurable_const).const_mul θ |>.div_const Q))
  have hFloc : ∀ i, ∀ V : Set ℂ, F i (V ∩ closedBall (p i) ρ) = F i V := by
    intro i V
    have h1 : locCost E V (p i) (p (i + 1)) M n s
        = locCost E (V ∩ closedBall (p i) ρ) (p i) (p (i + 1)) M n s := by
      refine locCost_of_agree hE hs hρ.ge (by rw [inter_assoc, inter_self]) hM0 ?_
      rw [hp1]
      linarith
    simp only [hF, ← h1]
  -- one factor
  have factor : ∀ i, ∫⁻ a, F i (ω a) ^ (b : ℝ) ∂P ≤ ENNReal.ofReal G := by
    intro i
    have hdist := hdb Ω P ω hω μ hμ L A hS (p i) (p (i + 1)) (by rw [hp1]; exact hsL)
    rw [hp1, ← hQ] at hdist
    have hd2 := hdist.mono (show C2 * (Q + 1) ≤ 2 * C2 * Q by
      have := mul_le_mul_of_nonneg_left hQ1 hC2.le
      linarith)
    set f : Ω → ℝ := fun a => exp (|cst E μ (ω a) (p i) (p (i + 1)) - s| / (2 * C2 * Q)) with hf
    set bad : Set Ω := {a | ¬ AllOcc (ω a) (p i) n s} with hbad
    have hbm : MeasurableSet bad :=
      (measurableSet_allOcc (ω := ω) ⟨hω.locallyFinite, hω.measurable_count⟩ _ n hs0).compl
    set w : ℝ := exp (κ * s) with hw
    have hbθ : b * θ ≤ 1 / (2 * C2) := by
      have h1 := mul_le_mul_of_nonneg_left (show θ ≤ 1 / (2 * C2 * b) by rw [hθ]; exact min_le_left _ _) hbR.le
      have e1 : (b : ℝ) * (1 / (2 * C2 * b)) = 1 / (2 * C2) := by field_simp
      linarith
    have key : ∀ᵐ a ∂P, F i (ω a) ^ (b : ℝ)
        ≤ ENNReal.ofReal (f a) + bad.indicator (fun _ => ENNReal.ofReal w) a := by
      filter_upwards [ae_connects hω hE] with a hcon
      simp only [hF]
      rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul]
      set X := locCost E (ω a) (p i) (p (i + 1)) M n s with hX
      have e1 : θ * max (X / μ - s) 0 / Q * b = b * θ * (max (X / μ - s) 0 / Q) := by ring
      rw [e1]
      by_cases hocc : AllOcc (ω a) (p i) n s
      · refine le_trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)) le_self_add
        have hXT : X ≤ Rate.T E (ω a) (p i) (p (i + 1)) := by
          rw [hX]
          unfold locCost cut
          rw [if_pos hocc]
          have hne' : (pathLength '' {l | Connects E (ω a) (nearest (ω a) (p i))
              (nearest (ω a) (p (i + 1))) l}).Nonempty := by
            obtain ⟨l, hl⟩ := hcon (p i) (p (i + 1))
            exact ⟨_, l, hl, rfl⟩
          have hbdd : BddBelow (pathLength '' {l | Connects E (ω a) (nearest (ω a) (p i))
              (nearest (ω a) (p (i + 1))) l}) :=
            ⟨0, by rintro _ ⟨l, -, rfl⟩; exact pathLength_nonneg l⟩
          rw [csInf_insert hbdd hne']
          exact min_le_right _ _
        have h1 : max (X / μ - s) 0 ≤ |cst E μ (ω a) (p i) (p (i + 1)) - s| := by
          refine max_le (le_trans ?_ (le_abs_self _)) (abs_nonneg _)
          exact sub_le_sub_right (div_le_div_of_nonneg_right hXT hμ0.le) _
        have h2 := mul_le_mul hbθ (div_le_div_of_nonneg_right h1 hQ0.le)
          (div_nonneg (le_max_right _ _) hQ0.le) (by positivity)
        refine h2.trans_eq ?_
        rw [div_mul_div_comm, one_mul]
      · refine le_trans ?_ le_add_self
        rw [indicator_of_mem (show a ∈ bad from hocc)]
        refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
        have hXM : X ≤ M := by rw [hX]; exact locCost_le hM0 _ _ _ _
        have h1 : max (X / μ - s) 0 ≤ M := by
          refine max_le ?_ hM0
          have h3 : X / μ ≤ M :=
            (div_le_div_of_nonneg_right hXM hμ0.le).trans (div_le_self hM0 hμ)
          linarith
        have h2 := mul_le_mul hbθ (div_le_div_of_nonneg_right h1 hQ0.le)
          (div_nonneg (le_max_right _ _) hQ0.le) (by positivity)
        refine h2.trans ?_
        have e2 : 1 / (2 * C2) * (M / Q) = κ * (s / Q) := by rw [hκ, hM]; ring
        rw [e2]
        exact mul_le_mul_of_nonneg_left (hsdiv.trans hsa) hκ0
    have hfi : ∫⁻ a, ENNReal.ofReal (f a) ∂P ≤ ENNReal.ofReal 2 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hd2.integrable (ae_of_all _ fun _ => (exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal hd2.le_two
    have hfm : Measurable fun a => ENNReal.ofReal (f a) := by
      have h1 := measurable_cst (P := P) hω hE μ (p i) (p (i + 1))
      exact ENNReal.measurable_ofReal.comp (measurable_exp.comp
        ((measurable_norm.comp (h1.sub_const s)).div_const _))
    refine (lintegral_mono_ae key).trans ?_
    rw [lintegral_add_left hfm, lintegral_indicator_const hbm]
    have hbP : ENNReal.ofReal w * P bad
        ≤ ENNReal.ofReal (N0 ^ 2 * 41 ^ 2 * (2 * exp ((κ + 1) ^ 2 / 4))) := by
      refine (mul_le_mul_right (measure_not_allOcc hω (p i) n hs1) _).trans ?_
      rw [← ENNReal.ofReal_mul (exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (2 * n + 1 : ℝ) ^ 2 ≤ (N0 * s) ^ 2 := pow_le_pow_left₀ (by positivity) h2n 2
      have h2 : s ^ 2 ≤ 2 * exp s := by
        have := quadratic_le_exp_of_nonneg hs0.le
        linarith
      have h3 : exp s * (w * exp (-s ^ 2)) ≤ exp ((κ + 1) ^ 2 / 4) := by
        rw [hw, ← exp_add, ← exp_add]
        refine exp_le_exp.2 ?_
        have e : (κ + 1) ^ 2 / 4 - (s + (κ * s + -s ^ 2)) = (s - (κ + 1) / 2) ^ 2 := by ring
        linarith [sq_nonneg (s - (κ + 1) / 2)]
      have h4 : s ^ 2 * (w * exp (-s ^ 2)) ≤ 2 * exp ((κ + 1) ^ 2 / 4) := by
        refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h3 two_pos.le
      have h5 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ w * (41 ^ 2 * exp (-s ^ 2)) by positivity)
      have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ N0 ^ 2 * 41 ^ 2 by positivity)
      calc w * ((2 * n + 1) ^ 2 * (41 ^ 2 * exp (-s ^ 2)))
          = (2 * n + 1) ^ 2 * (w * (41 ^ 2 * exp (-s ^ 2))) := by ring
        _ ≤ (N0 * s) ^ 2 * (w * (41 ^ 2 * exp (-s ^ 2))) := h5
        _ = N0 ^ 2 * 41 ^ 2 * (s ^ 2 * (w * exp (-s ^ 2))) := by ring
        _ ≤ _ := h6
    refine (add_le_add hfi hbP).trans ?_
    rw [← ENNReal.ofReal_add two_pos.le (by positivity), ← hG]
  -- the product
  have prod : ∫⁻ a, ∏ i ∈ Finset.range k, F i (ω a) ∂P ≤ ENNReal.ofReal (G ^ k) := by
    refine (lintegral_prod_classes hω hb0 (fun i => closedBall (p i) ρ)
      (fun _ => measurableSet_closedBall) (fun i _ j _ hij hmod => ?_) F (fun i _ => hFm i)
      (fun i _ => hFloc i)).trans ?_
    · refine closedBall_disjoint_closedBall ?_
      rw [hpd]
      have h1 : (b : ℝ) ≤ |(i : ℝ) - j| := by
        have h2 : (b : ℤ) ∣ (i : ℤ) - j := by
          have : (i : ℤ) % b = (j : ℤ) % b := by exact_mod_cast hmod
          exact Int.ModEq.dvd (Int.ModEq.symm this)
        have h3 : (i : ℤ) - j ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hij)
        have h4 := Int.le_of_dvd (abs_pos.2 h3) ((dvd_abs _ _).2 h2)
        exact_mod_cast h4
      have h5 := mul_le_mul_of_nonneg_right h1 hs0.le
      have h6 := mul_lt_mul_of_pos_right hb2R hs0
      linarith
    · have h1 : ∀ i ∈ Finset.range k, (∫⁻ a, F i (ω a) ^ (b : ℝ) ∂P) ^ (1 / b : ℝ)
          ≤ ENNReal.ofReal G := by
        intro i _
        refine (ENNReal.rpow_le_rpow (factor i) (by positivity)).trans ?_
        have h2 := ENNReal.rpow_le_rpow_of_exponent_le
          (x := ENNReal.ofReal G) (y := 1 / b) (z := 1) (ENNReal.one_le_ofReal.2 hG1) (by
          rw [div_le_one hbR]
          exact_mod_cast hb0)
        rwa [ENNReal.rpow_one] at h2
      refine (Finset.prod_le_prod' h1).trans_eq ?_
      rw [Finset.prod_const, Finset.card_range, ENNReal.ofReal_pow (zero_le_one.trans hG1)]
  -- the bad event
  set bad : ℕ → Set Ω := fun i =>
    {a | ¬ AllOcc (ω a) (p i) n s} ∪ {a | K * (dist (p i) (p (i + 1)) + s) < Rate.T E (ω a) (p i)
      (p (i + 1))} with hbadd
  set Bd : Set Ω := ⋃ i ∈ Finset.range k, bad i with hBd
  have hBm : MeasurableSet Bd := by
    refine Finset.measurableSet_biUnion _ fun i _ => ?_
    exact (measurableSet_allOcc (ω := ω) ⟨hω.locallyFinite, hω.measurable_count⟩ _ n hs0).compl.union
      (measurableSet_lt measurable_const (Rate.measurable_T hω hE _ _))
  have hks' : (k : ℝ) ≤ s := by
    refine hks.trans ?_
    have := rpow_le_rpow_of_exponent_le hs1 (show α / 2 ≤ 1 by linarith)
    rwa [rpow_one] at this
  have hBP : P Bd ≤ ENNReal.ofReal (D * s ^ 3 * exp (-c0 * s)) := by
    have h1 : ∀ i ∈ Finset.range k, P (bad i) ≤ ENNReal.ofReal (D * s ^ 2 * exp (-c0 * s)) := by
      intro i _
      refine (measure_union_le _ _).trans ?_
      refine (add_le_add (measure_not_allOcc hω (p i) n hs1)
        (hlin Ω P ω hω E hE (p i) (p (i + 1)) s hs1)).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : (2 * n + 1 : ℝ) ^ 2 ≤ (N0 * s) ^ 2 := pow_le_pow_left₀ (by positivity) h2n 2
      have h3 : exp (-s ^ 2) ≤ exp (-c0 * s) := by
        refine exp_le_exp.2 ?_
        have h4 := mul_le_mul_of_nonneg_right (show c0 ≤ s by rw [hc0]; exact (min_le_right _ _).trans hs1) hs0.le
        rw [pow_two, neg_mul]
        exact neg_le_neg h4
      have h5 : exp (-c * s) ≤ exp (-c0 * s) :=
        exp_le_exp.2 (mul_le_mul_of_nonneg_right
          (neg_le_neg (show c0 ≤ c by rw [hc0]; exact min_le_left _ _)) hs0.le)
      have h6 : (1 : ℝ) ≤ s ^ 2 := one_le_pow₀ hs1
      have h7 := mul_le_mul h2 (mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 41 ^ 2 by positivity))
        (by positivity) (by positivity)
      have h8 : B * exp (-c * s) ≤ B * s ^ 2 * exp (-c0 * s) := by
        refine mul_le_mul (le_mul_of_one_le_right hB.le h6) h5 (exp_pos _).le (by positivity)
      have e1 : D * s ^ 2 * exp (-c0 * s)
          = (N0 * s) ^ 2 * (41 ^ 2 * exp (-c0 * s)) + B * s ^ 2 * exp (-c0 * s) := by
        rw [hD]; ring
      linarith
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h1).trans ?_)
    rw [Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_right hks' (show 0 ≤ D * s ^ 2 * exp (-c0 * s) by positivity)
    exact this.trans_eq (by ring)
  set w : ℝ := exp (c0 / 2 * s) with hw
  have hw0 : 0 < w := exp_pos _
  set y : ℂ := x + e * ((k * s : ℝ) : ℂ) with hy
  have hyp : p k = y := by rw [hp, hy]
  have hdxy : dist x y = k * s := by
    rw [← hp0, ← hyp, hpd]
    rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  set g : Ω → ℝ := fun a => exp (θ * cst E μ (ω a) x y / Q) with hg
  have hg2 : ∫⁻ a, ENNReal.ofReal (g a ^ 2) ∂P
      ≤ ENNReal.ofReal (2 * exp (2 * θ * K1 * (k * s / Q))) := by
    set l : ℝ := 2 * θ / (μ * Q) with hl
    have hl0 : 0 ≤ l := by positivity
    have hlc : l ≤ c1 := by
      have h1 : 1 ≤ μ * Q := one_le_mul_of_one_le_of_one_le hμ hQ1
      refine (div_le_self (by positivity) h1).trans ?_
      have := min_le_right (1 / (2 * C2 * b)) (c1 / 2)
      rw [← hθ] at this
      linarith
    have e1 : ∀ a, g a ^ 2 = exp (l * Rate.T E (ω a) x y) := by
      intro a
      simp only [hg]
      rw [← exp_nat_mul]
      congr 1
      simp only [hl, cst]
      push_cast
      field_simp
    simp only [e1]
    refine (hmgf Ω P ω hω E hE x y l hl0 hlc).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hdxy]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) two_pos.le
    have h1 : l ≤ 2 * θ / Q :=
      div_le_div_of_nonneg_left (by positivity) hQ0 (le_mul_of_one_le_left hQ0.le hμ)
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ K1 * (k * s) by positivity)
    refine h2.trans_eq (by ring)
  have key : ∀ᵐ a ∂P, ENNReal.ofReal (exp (θ * max (cst E μ (ω a) x y - k * s) 0 / Q))
      ≤ (∏ i ∈ Finset.range k, F i (ω a))
        + (Bd.indicator (fun _ => ENNReal.ofReal (w / 2)) a
          + ENNReal.ofReal (g a ^ 2 / (2 * w))) := by
    have tri : ∀ᵐ a ∂P, ∀ i ∈ Finset.range (k + 1), ∀ u v : ℂ,
        Rate.T E (ω a) u v ≤ Rate.T E (ω a) u (p i) + Rate.T E (ω a) (p i) v := by
      rw [eventually_all_finset]
      exact fun i _ => Rate.ae_triangle_all hω hE _
    filter_upwards [tri, ae_connects hω hE, hω.ae_nearest] with a htri hcon hnear
    by_cases hB' : a ∈ Bd
    · refine le_trans ?_ le_add_self
      rw [indicator_of_mem hB', ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : exp (θ * max (cst E μ (ω a) x y - k * s) 0 / Q) ≤ g a := by
        refine exp_le_exp.2 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hθ0.le) hQ0.le)
        refine max_le (sub_le_self _ (by positivity)) (cst_nonneg hμ0.le _ _)
      refine h1.trans ?_
      have h2 : g a * (2 * w) ≤ w ^ 2 + g a ^ 2 := by
        have := two_mul_le_add_sq w (g a)
        linarith
      have e1 : w / 2 + g a ^ 2 / (2 * w) = (w ^ 2 + g a ^ 2) / (2 * w) := by
        field_simp
      rw [e1, le_div_iff₀ (by positivity)]
      exact h2
    · refine le_trans ?_ le_self_add
      have good : ∀ i < k, locCost E (ω a) (p i) (p (i + 1)) M n s
          = Rate.T E (ω a) (p i) (p (i + 1)) := by
        intro i hi
        have hni : a ∉ bad i := fun h => hB' (mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi, h⟩)
        simp only [hbadd, mem_union, mem_setOf_eq, not_or, not_not, not_lt] at hni
        refine locCost_eq_T hni.1 (hcon _ _) (hni.2.trans ?_)
        rw [hp1, hM]
        have : 0 ≤ K * s := by positivity
        linarith
      have chain : ∀ j ≤ k, cst E μ (ω a) x (p j)
          ≤ ∑ i ∈ Finset.range j, cst E μ (ω a) (p i) (p (i + 1)) := by
        intro j
        induction j with
        | zero =>
          intro _
          rw [hp0, Finset.sum_range_zero, cst, T_self (hnear x).1, zero_div]
        | succ j ih =>
          intro hj
          have h1 := htri j (Finset.mem_range.2 (by omega)) x (p (j + 1))
          have h2 : cst E μ (ω a) x (p (j + 1))
              ≤ cst E μ (ω a) x (p j) + cst E μ (ω a) (p j) (p (j + 1)) := by
            unfold cst
            rw [← add_div]
            exact div_le_div_of_nonneg_right h1 hμ0.le
          rw [Finset.sum_range_succ]
          linarith [ih (by omega)]
      have h1 : max (cst E μ (ω a) x y - k * s) 0
          ≤ ∑ i ∈ Finset.range k, max (cst E μ (ω a) (p i) (p (i + 1)) - s) 0 := by
        refine max_le ?_ (Finset.sum_nonneg fun _ _ => le_max_right _ _)
        have h2 := chain k le_rfl
        have h3 : ∑ i ∈ Finset.range k, (cst E μ (ω a) (p i) (p (i + 1)) - s)
            ≤ ∑ i ∈ Finset.range k, max (cst E μ (ω a) (p i) (p (i + 1)) - s) 0 :=
          Finset.sum_le_sum fun _ _ => le_max_left _ _
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
        rw [hyp] at h2
        linarith
      have e1 : ∏ i ∈ Finset.range k, F i (ω a)
          = ENNReal.ofReal (exp (∑ i ∈ Finset.range k,
              θ * max (cst E μ (ω a) (p i) (p (i + 1)) - s) 0 / Q)) := by
        rw [exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
        refine Finset.prod_congr rfl fun i hi => ?_
        simp only [hF]
        rw [good i (Finset.mem_range.1 hi)]
        rfl
      rw [e1, ← Finset.sum_div, ← Finset.mul_sum]
      exact ENNReal.ofReal_le_ofReal (exp_le_exp.2
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hθ0.le) hQ0.le))
  have hprodm : Measurable fun a => ∏ i ∈ Finset.range k, F i (ω a) :=
    Finset.measurable_prod _ fun i _ => (hFm i).comp (Law.measurable_conf hω)
  have T1 : ∫⁻ a, Bd.indicator (fun _ => ENNReal.ofReal (w / 2)) a ∂P ≤ ENNReal.ofReal F1 := by
    rw [lintegral_indicator_const hBm]
    refine (mul_le_mul_right hBP _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := pow_div_factorial_le_exp (c0 / 2 * s) (by positivity) 3
    have h2 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h2] at h1
    have h3 : s ^ 3 * exp (-(c0 / 2 * s)) ≤ 48 / c0 ^ 3 := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by positivity)]
      have e1 : (c0 / 2 * s) ^ 3 / 6 = s ^ 3 * c0 ^ 3 / 48 := by ring
      linarith
    have e2 : w * exp (-c0 * s) = exp (-(c0 / 2 * s)) := by
      rw [hw, ← exp_add]; congr 1; ring
    have e3 : w / 2 * (D * s ^ 3 * exp (-c0 * s)) = D / 2 * (s ^ 3 * (w * exp (-c0 * s))) := by
      ring
    rw [e3, e2, hF1]
    refine mul_le_mul (by linarith) h3 (by positivity) hD0
  have T2 : ∫⁻ a, ENNReal.ofReal (g a ^ 2 / (2 * w)) ∂P ≤ ENNReal.ofReal F2 := by
    have e1 : ∀ a, ENNReal.ofReal (g a ^ 2 / (2 * w))
        = ENNReal.ofReal (2 * w)⁻¹ * ENNReal.ofReal (g a ^ 2) := by
      intro a
      rw [← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]
    simp only [e1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right hg2 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : k * s / Q ≤ s ^ (1 - α / 2) := by
      rw [mul_div_assoc]
      refine (mul_le_mul hks hsdiv (by positivity) (by positivity)).trans_eq ?_
      rw [← rpow_add hs0]
      congr 1
      ring
    have h2 := sub_linear_le (b := 2 * θ * K1) (c := c0 / 2) (p := α / 2) (by positivity)
      (by positivity) (by positivity) (by linarith) hs1
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * θ * K1 by positivity)
    have e2 : (2 * w)⁻¹ * (2 * exp (2 * θ * K1 * (k * s / Q)))
        = exp (2 * θ * K1 * (k * s / Q) - c0 / 2 * s) := by
      rw [exp_sub, ← hw]
      field_simp
    rw [e2, hF2]
    refine le_trans (exp_le_exp.2 (le_trans (sub_le_sub_right h3 _) h2)) ?_
    exact le_mul_of_one_le_left (exp_pos _).le one_le_two
  refine (lintegral_mono_ae key).trans ?_
  have hindm : Measurable fun a => Bd.indicator (fun _ => ENNReal.ofReal (w / 2)) a :=
    measurable_const.indicator hBm
  rw [lintegral_add_left hprodm, lintegral_add_left hindm]
  refine (add_le_add prod (add_le_add T1 T2)).trans ?_
  have hGk : 0 ≤ G ^ k := pow_nonneg (zero_le_one.trans hG1) _
  rw [← ENNReal.ofReal_add hF10 hF20, ← ENNReal.ofReal_add hGk (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : F1 + F2 ≤ (F1 + F2) * G ^ (k - 1) * k := by
    have h2 : (1 : ℝ) ≤ G ^ (k - 1) := one_le_pow₀ hG1
    have h3 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h4 := le_mul_of_one_le_right (add_nonneg hF10 hF20) h2
    exact h4.trans (le_mul_of_one_le_right (by positivity) h3)
  have h5 : G ^ k + (F1 + F2) * G ^ (k - 1) * k ≤ (G + (F1 + F2)) ^ k := by
    have ind : ∀ m : ℕ, G ^ (m + 1) + (F1 + F2) * G ^ m * (m + 1 : ℕ) ≤ (G + (F1 + F2)) ^ (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hF0 : 0 ≤ F1 + F2 := add_nonneg hF10 hF20
        have hG0 : 0 ≤ G := zero_le_one.trans hG1
        have h6 := mul_le_mul_of_nonneg_right ih (add_nonneg hG0 hF0)
        rw [← pow_succ] at h6
        refine le_trans ?_ h6
        have h7 : 0 ≤ (F1 + F2) ^ 2 * G ^ m * (m + 1 : ℕ) := by positivity
        have e1 : (G ^ (m + 1) + (F1 + F2) * G ^ m * (m + 1 : ℕ)) * (G + (F1 + F2))
            = G ^ (m + 1 + 1) + (F1 + F2) * G ^ (m + 1) * (m + 1 + 1 : ℕ)
              + (F1 + F2) ^ 2 * G ^ m * (m + 1 : ℕ) := by
          push_cast; ring
        linarith
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    exact ind m
  rw [show G + F1 + F2 = G + (F1 + F2) by ring]
  linarith

end Ch2
end ProximityRoutesKPZ
