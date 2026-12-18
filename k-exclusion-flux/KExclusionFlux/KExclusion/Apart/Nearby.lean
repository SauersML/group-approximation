/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Contact
public import KExclusionFlux.KExclusion.Price.Moments
public import KExclusionFlux.KExclusion.Price.Near

set_option autoImplicit false

/-!
# Prices near a place

* `price_congr_near`: a price is the same for two readings of the clocks that agree at all places to
  which the steps alone cost less than `l`, if to wait at the start and then to go costs less than
  `l`.
* `exists_heard_tail`: the number of rings at one place in `n` units of time has an exponential
  tail.
* `TypicalPrices.dev_le`: let `δ` and `C₀` be positive.  Look at a way of at most `C₀ * Q` units of
  time to a distance of at most `C₀ * Q`.  Its price differs from the typical value by more than
  `δ * Q` with a probability of at most `C * exp (-(c * Q))`.  For long ways this is
  `TypicalPrices`.  For ways that are short compared with `Q` both numbers are small, unless there
  are many rings.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

open Growth.Line (Reading)

variable {a b : ℝ} {ω ω' : Blocks}

/-! ### Only near clocks matter -/

theorem min_cost_le_cost (ha : 0 ≤ a) (hb : 0 ≤ b) {l : ℝ} {m : ℕ} {x : ℤ} : ∀ n,
    (∀ e : ℤ × ℕ, m ≤ e.2 → e.2 < m + n → toll a b x e.1 < l → ω e = ω' e) → ∀ y,
      min (cost a b Set.univ ω' m n x y) (ENNReal.ofReal l) ≤ cost a b Set.univ ω m n x y := by
  intro n
  induction n with
  | zero => exact fun _ y ↦ min_le_left _ _
  | succ n ih =>
    intro h y
    have ih' := ih fun e h1 h2 ↦ h e h1 (by omega)
    rw [cost_succ a b Set.univ ω]
    refine le_iInf fun z ↦ ?_
    unfold unitCost
    rw [ENNReal.add_iInf]
    refine le_iInf fun w ↦ ?_
    by_cases hw : ∀ j, toll a b x (w.1.2 j) < l
    · have h0 : wayPrice a b (fun i ↦ ω (i, m + n)) z y w.1 =
          wayPrice a b (fun i ↦ ω' (i, m + n)) z y w.1 :=
        wayPrice_congr (fun j ↦ h (w.1.2 j, m + n) (Nat.le_add_right m n)
          (Nat.lt_succ_self (m + n)) (hw j)) z y
      have h1 : cost a b Set.univ ω' m (n + 1) x y ≤ cost a b Set.univ ω' m n x z +
          ENNReal.ofReal (wayPrice a b (fun i ↦ ω' (i, m + n)) z y w.1) := by
        rw [cost_succ]
        exact iInf_le_of_le z (add_le_add le_rfl (iInf_le_of_le w le_rfl))
      rw [h0]
      rcases le_total (cost a b Set.univ ω' m n x z) (ENNReal.ofReal l) with h2 | h2
      · have h3 := ih' z
        rw [min_eq_left h2] at h3
        exact (min_le_left _ _).trans (h1.trans (add_le_add h3 le_rfl))
      · have h3 := ih' z
        rw [min_eq_right h2] at h3
        exact (min_le_right _ _).trans (h3.trans le_self_add)
    · obtain ⟨j, hj⟩ := not_forall.1 hw
      refine (min_le_right _ _).trans ?_
      have h1 : l ≤ toll a b x (w.1.2 j) := not_lt.1 hj
      have h2 := toll_triangle a b x z (w.1.2 j)
      have h3 := toll_le_wayPrice_at ha hb (fun i ↦ ω (i, m + n)) z y w.1 j
      have h5 : l ≤ toll a b x z + wayPrice a b (fun i ↦ ω (i, m + n)) z y w.1 := by linarith
      have h6 : 0 ≤ wayPrice a b (fun i ↦ ω (i, m + n)) z y w.1 :=
        (toll_nonneg ha hb z y).trans (toll_le_wayPrice a b _ z y w.1)
      refine (ENNReal.ofReal_le_ofReal h5).trans ?_
      rw [ENNReal.ofReal_add (toll_nonneg ha hb x z) h6]
      exact add_le_add (toll_le_cost ha hb Set.univ ω m n x z) le_rfl

/-- **Only near clocks matter.** -/
theorem price_congr_near (ha : 0 ≤ a) (hb : 0 ≤ b) {l : ℝ} {m n : ℕ} {x y : ℤ}
    (h : ∀ e : ℤ × ℕ, m ≤ e.2 → e.2 < m + n → toll a b x e.1 < l → ω e = ω' e)
    (hl : heard ω x m n + toll a b x y < l) :
    price a b Set.univ ω m n x y = price a b Set.univ ω' m n x y := by
  have h1 : price a b Set.univ ω m n x y < l := by
    have g1 := price_le_stay (z := x) (m := m) (n := n) ha hb
      (fun _ _ ↦ Set.mem_univ _ : ∀ k < n, (x, m + k) ∈ (Set.univ : Set (ℤ × ℕ))) ω x y
    rw [toll_self, zero_add] at g1
    exact g1.trans_lt hl
  have h2 : cost a b Set.univ ω m n x y < ENNReal.ofReal l :=
    (ENNReal.lt_ofReal_iff_toReal_lt
      (cost_ne_top (fun _ ↦ ⟨0, Set.mem_univ _⟩) ω m n x y)).2 h1
  have h3 := min_cost_le_cost ha hb n h y
  have h4 : cost a b Set.univ ω' m n x y ≤ cost a b Set.univ ω m n x y :=
    (min_le_iff.1 h3).resolve_right h2.not_ge
  have h5 := min_cost_le_cost ha hb n (fun e g1 g2 g3 ↦ (h e g1 g2 g3).symm) y
  have h6 : cost a b Set.univ ω m n x y ≤ cost a b Set.univ ω' m n x y :=
    (min_le_iff.1 h5).resolve_right (h4.trans_lt h2).not_ge
  exact congrArg ENNReal.toReal (le_antisymm h6 h4)

/-! ### Rings at one place -/

theorem heard_eq_sum_Ico (ω : Blocks) (z : ℤ) (m n : ℕ) :
    heard ω z m n = ∑ k ∈ Finset.Ico m (m + n), ((ω (z, k)).1 : ℝ) := by
  unfold heard
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

theorem heard_mono (ω : Blocks) (z : ℤ) {m n m' n' : ℕ} (h : m ≤ m') (h' : m' + n' ≤ m + n) :
    heard ω z m' n' ≤ heard ω z m n := by
  rw [heard_eq_sum_Ico, heard_eq_sum_Ico]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico h h')
    fun _ _ _ ↦ Nat.cast_nonneg _

/-- **The number of rings at one place has an exponential tail.** -/
theorem exists_heard_tail : ∃ g : ℝ, 0 ≤ g ∧ ∀ (z : ℤ) (m n : ℕ) (s : ℝ),
    blockLaw.real {ω | s ≤ heard ω z m n} ≤ Real.exp (g * n - s) := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = ∫ r, Real.exp (1 * (r.1 : ℝ)) ∂clock := ⟨_, rfl⟩
  have hG1 : 1 ≤ G := by
    have h1 : ∫ _r : Reading, (1 : ℝ) ∂clock = 1 := by simp
    have h2 : ∫ _r : Reading, (1 : ℝ) ∂clock ≤ ∫ r, Real.exp (1 * (r.1 : ℝ)) ∂clock :=
      integral_mono (integrable_const 1) (integrable_exp_number 1) fun r ↦
        Real.one_le_exp (mul_nonneg zero_le_one (Nat.cast_nonneg _))
    rw [hG]
    exact h1.symm.trans_le h2
  refine ⟨Real.log G, Real.log_nonneg hG1, fun z m n s ↦ ?_⟩
  have h1 : iIndepFun (fun (k : ℕ) (ω : Blocks) ↦ ((ω (z, m + k)).1 : ℝ)) blockLaw := by
    refine iIndepFun_of_disjoint (A := fun k ↦ {(z, m + k)}) (fun i j hij ↦ ?_)
      (fun k ↦ measurable_number_at (z, m + k)) fun k ω ω' h ↦ ?_
    · refine Set.disjoint_singleton.2 fun h ↦ hij ?_
      exact Nat.add_left_cancel (congrArg Prod.snd h)
    · exact congrArg (fun r : Reading ↦ (r.1 : ℝ)) (h (z, m + k) (Set.mem_singleton _))
  have h2 : ∀ k ∈ Finset.range n,
      mgf (fun ω : Blocks ↦ ((ω (z, m + k)).1 : ℝ)) blockLaw 1 = G := by
    intro k _
    have g1 : AEStronglyMeasurable (fun r : Reading ↦ Real.exp (1 * (r.1 : ℝ)))
        (blockLaw.map fun ω : Blocks ↦ ω (z, m + k)) :=
      (Real.measurable_exp.comp (measurable_number.const_mul 1)).aestronglyMeasurable
    have g2 : ∫ r, Real.exp (1 * (r.1 : ℝ)) ∂(blockLaw.map fun ω : Blocks ↦ ω (z, m + k)) =
        ∫ ω, Real.exp (1 * ((ω (z, m + k)).1 : ℝ)) ∂blockLaw :=
      integral_map (measurable_pi_apply (z, m + k)).aemeasurable g1
    rw [map_clock (z, m + k), ← hG] at g2
    exact g2.symm
  have h3 : (∑ k ∈ Finset.range n, fun ω : Blocks ↦ ((ω (z, m + k)).1 : ℝ)) =
      fun ω ↦ heard ω z m n := funext fun ω ↦ Finset.sum_apply ω _ _
  have h4 : mgf (fun ω ↦ heard ω z m n) blockLaw 1 = G ^ n := by
    rw [← h3]
    refine (h1.mgf_sum (fun k ↦ measurable_number_at (z, m + k)) (Finset.range n)).trans ?_
    rw [Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_range]
  have h5 : Real.exp (Real.log G * n) = G ^ n := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by linarith)]
  refine (measure_ge_le_exp_mul_mgf (X := fun ω ↦ heard ω z m n) s zero_le_one
    (integrable_exp_heard z m n 1)).trans (le_of_eq ?_)
  rw [h4, ← h5, ← Real.exp_add]
  exact congrArg Real.exp (by ring)

/-! ### Bounds for the steps and for the typical price -/

variable {K p : ℝ}

theorem toll_le_sum_mul_abs (hp : 0 ≤ p) (hpK : p ≤ K) (x y : ℤ) :
    toll (K - p) p x y ≤ K * |(y : ℝ) - x| := by
  have hK : 0 ≤ K := hp.trans hpK
  unfold toll
  rcases le_total (x : ℝ) y with h | h
  · have h1 := mul_nonneg hp (sub_nonneg.2 h)
    have h2 := mul_nonneg hK (sub_nonneg.2 h)
    rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact max_le (by linarith) (by linarith)
  · have h1 := mul_nonneg hp (sub_nonneg.2 h)
    have h2 := mul_nonneg hK (sub_nonneg.2 h)
    have h3 := mul_nonneg (sub_nonneg.2 hpK) (sub_nonneg.2 h)
    rw [abs_of_nonpos (sub_nonpos.2 h), neg_sub]
    exact max_le (by linarith) (by linarith)

/-- The typical price of a way of `n` units of time to the distance `y` is not negative and at most
`K * (n + |y|)`. -/
theorem speed_add_gap_le {f : ℝ → ℝ} (hf : Shape f K) (hp : p ∈ Set.Icc 0 K) {n : ℕ} (hn : 1 ≤ n)
    (y : ℝ) : 0 ≤ n * (f p + gap f K p (y / n)) ∧
      n * (f p + gap f K p (y / n)) ≤ K * (n + |y|) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine ⟨mul_nonneg hn0.le (add_nonneg (hf.nonneg p hp) (gap_nonneg hf hp _)), ?_⟩
  have h1 : gap f K p (y / n) ≤ K - f p + K * |y / n| := by
    refine gap_le hp fun u hu ↦ ?_
    have g1 := (hf.le_left u hu).trans hu.2
    have g2 : |u - p| ≤ K := abs_le.2 ⟨by linarith [hu.1, hp.2], by linarith [hu.2, hp.1]⟩
    have g3 : (u - p) * (y / n) ≤ K * |y / n| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right g2 (abs_nonneg _)
    linarith
  have h2 : (n : ℝ) * |y / n| = |y| := by
    rw [abs_div, Nat.abs_cast, mul_div_cancel₀ _ hn0.ne']
  calc (n : ℝ) * (f p + gap f K p (y / n)) ≤ n * (K + K * |y / n|) :=
        mul_le_mul_of_nonneg_left (by linarith) hn0.le
    _ = K * (n + n * |y / n|) := by ring
    _ = K * (n + |y|) := by rw [h2]

/-! ### One price -/

/-- The price of a way from the place `0` at the time `0` is untypical by more than `δ * Q` with an
exponentially small probability, if the way isn't longer than `C₀ * Q`. -/
theorem TypicalPrices.dev_zero_le (H : TypicalPrices K p) (hf : Shape (speed K) K)
    (hp : p ∈ Set.Icc 0 K) {δ C₀ : ℝ} (hδ : 0 < δ) (hC₀ : 0 < C₀) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ Q : ℝ, 0 ≤ Q → ∀ (n : ℕ) (y : ℤ), 1 ≤ n → (n : ℝ) ≤ C₀ * Q →
      |(y : ℝ)| ≤ C₀ * Q → blockLaw.real {ω | δ * Q < |price (K - p) p Set.univ ω 0 n 0 y -
        n * (speed K p + gap (speed K) K p (y / n))|} ≤ C * Real.exp (-(c * Q)) := by
  have hK : 0 ≤ K := hp.1.trans hp.2
  obtain ⟨g, hg, hg'⟩ := exists_heard_tail
  obtain ⟨c₁, C₁, hc₁, h1⟩ := H (δ / (2 * C₀)) (div_pos hδ (mul_pos two_pos hC₀))
  have hKg : 0 < 4 * (K + g + 1) := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = δ / (4 * (K + g + 1)) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ]
    exact div_pos hδ hKg
  have hθ1 : θ * (4 * (K + g + 1)) = δ := by
    rw [hθ]
    exact div_mul_cancel₀ δ hKg.ne'
  have hθK : 0 ≤ θ * K := mul_nonneg hθ0.le hK
  have hθg : 0 ≤ θ * g := mul_nonneg hθ0.le hg
  have hmax : (0 : ℝ) ≤ max C₁ 1 := zero_le_one.trans (le_max_right _ _)
  refine ⟨min (c₁ * θ) (δ / 4), max C₁ 1, lt_min (mul_pos hc₁ hθ0) (by linarith), hmax,
    fun Q hQ n y hn hnQ hyQ ↦ ?_⟩
  rcases le_total (θ * Q) (n + |(y : ℝ)|) with h | h
  · have h2 : δ / (2 * C₀) * (n + |(y : ℝ)|) ≤ δ * Q := by
      calc δ / (2 * C₀) * (n + |(y : ℝ)|) ≤ δ / (2 * C₀) * (2 * C₀ * Q) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_pos hδ (mul_pos two_pos hC₀)).le
        _ = δ * Q := by
            rw [← mul_assoc, div_mul_cancel₀ δ (mul_pos two_pos hC₀).ne']
    refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans ((h1 n y hn).trans ?_)
    · exact h2.trans (le_of_lt hω)
    · refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le
        hmax
      calc min (c₁ * θ) (δ / 4) * Q ≤ c₁ * θ * Q := mul_le_mul_of_nonneg_right (min_le_left _ _) hQ
        _ = c₁ * (θ * Q) := mul_assoc _ _ _
        _ ≤ c₁ * (n + |(y : ℝ)|) := mul_le_mul_of_nonneg_left h hc₁.le
  · have h2 : 4 * (θ * K * Q) + 4 * (θ * g * Q) ≤ δ * Q := by
      rw [← hθ1]
      have g1 := mul_nonneg hθ0.le hQ
      linarith
    have h3 : 0 ≤ θ * K * Q := mul_nonneg hθK hQ
    have h4 : 0 ≤ θ * g * Q := mul_nonneg hθg hQ
    refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans
      ((hg' 0 0 n (δ * Q / 2)).trans ?_)
    · have g1 : δ * Q < |price (K - p) p Set.univ ω 0 n 0 y -
          n * (speed K p + gap (speed K) K p (y / n))| := hω
      have g2 := price_nonneg (K - p) p Set.univ ω 0 n 0 y
      have g3 := speed_add_gap_le hf hp hn (y : ℝ)
      have g4 := price_le_stay (z := 0) (m := 0) (n := n) (sub_nonneg.2 hp.2) hp.1
        (fun _ _ ↦ Set.mem_univ _ : ∀ k < n, ((0 : ℤ), 0 + k) ∈ (Set.univ : Set (ℤ × ℕ))) ω 0 y
      have g5 := toll_le_sum_mul_abs hp.1 hp.2 0 y
      rw [toll_self, zero_add] at g4
      rw [Int.cast_zero, sub_zero] at g5
      have g6 : |price (K - p) p Set.univ ω 0 n 0 y -
          n * (speed K p + gap (speed K) K p (y / n))| ≤ price (K - p) p Set.univ ω 0 n 0 y +
            n * (speed K p + gap (speed K) K p (y / n)) :=
        abs_le.2 ⟨by linarith [g3.1], by linarith [g3.1]⟩
      have g7 : K * (n + |(y : ℝ)|) ≤ θ * K * Q := by
        calc K * (n + |(y : ℝ)|) ≤ K * (θ * Q) := mul_le_mul_of_nonneg_left h hK
          _ = θ * K * Q := by ring
      have g8 : K * |(y : ℝ)| ≤ K * (n + |(y : ℝ)|) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg n)) hK
      change δ * Q / 2 ≤ heard ω 0 0 n
      linarith [g3.2]
    · have g1 : g * n ≤ θ * g * Q := by
        calc g * n ≤ g * (θ * Q) :=
              mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (y : ℝ)]) hg
          _ = θ * g * Q := by ring
      have g2 : min (c₁ * θ) (δ / 4) * Q ≤ δ / 4 * Q :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hQ
      have g3 : Real.exp (g * n - δ * Q / 2) ≤ Real.exp (-(min (c₁ * θ) (δ / 4) * Q)) :=
        Real.exp_le_exp.2 (by linarith)
      exact g3.trans (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_right _ _))

/-- **One price is untypical with an exponentially small probability.** -/
theorem TypicalPrices.dev_le (H : TypicalPrices K p) (hf : Shape (speed K) K)
    (hp : p ∈ Set.Icc 0 K) {δ C₀ : ℝ} (hδ : 0 < δ) (hC₀ : 0 < C₀) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ Q : ℝ, 0 ≤ Q → ∀ (m n : ℕ) (u v : ℤ), 1 ≤ n →
      (n : ℝ) ≤ C₀ * Q → |(v : ℝ) - u| ≤ C₀ * Q →
        blockLaw.real {ω | δ * Q < |price (K - p) p Set.univ ω m n u v -
          n * (speed K p + gap (speed K) K p (((v : ℝ) - u) / n))|} ≤ C * Real.exp (-(c * Q)) := by
  obtain ⟨c, C, hc, hC, h⟩ := H.dev_zero_le hf hp hδ hC₀
  refine ⟨c, C, hc, hC, fun Q hQ m n u v hn hnQ hv ↦ ?_⟩
  have h1 : (((v - u : ℤ)) : ℝ) = (v : ℝ) - u := Int.cast_sub v u
  have h2 := h Q hQ n (v - u) hn hnQ (by rwa [h1])
  rw [h1] at h2
  have h3 : MeasurableSet {ω | δ * Q < |price (K - p) p Set.univ ω 0 n 0 (v - u) -
      n * (speed K p + gap (speed K) K p (((v : ℝ) - u) / n))|} :=
    measurableSet_lt measurable_const
      (measurable_norm.comp ((measurable_price _ _ _ _ _ _ _).sub measurable_const))
  have h5 : MeasurePreserving (shift u m) blockLaw blockLaw :=
    ⟨measurable_pi_iff.2 fun e ↦ measurable_pi_apply (e.1 + u, e.2 + m), map_shift u m⟩
  rw [← h5.measureReal_preimage h3.nullMeasurableSet] at h2
  refine le_trans (le_of_eq (congrArg blockLaw.real (Set.ext fun ω ↦ ?_))) h2
  have h4 : price (K - p) p Set.univ (shift u m ω) 0 n 0 (v - u) =
      price (K - p) p Set.univ ω m n u v := by
    have g1 := price_shift (K - p) p Set.univ ω u m 0 n 0 (v - u)
    rw [Nat.zero_add, zero_add, sub_add_cancel] at g1
    exact g1
  rw [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_setOf_eq, h4]

end KExclusionFlux.KExclusion.Price
