import GroupApproximation.Stirring.Close.Statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Endless loops: absorbing the interaction, and the expected leakage

Proposition 7.4 of OpenAI, *Spontaneous magnetization in the quantum Heisenberg ferromagnet*
(24 September 2026). The loss of squared norm is averaged over the elapsed times between `s` and
`2 s` with a density that vanishes linearly at the end. The energy collected up to a time then
dominates the pairing at the same time, by Young's inequality.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace GroupApproximation.Stirring.Close

/-! ## The averaging density -/

/-- The density on `[s, 2 s]`. -/
private noncomputable def weight (s u : ℝ) : ℝ := 2 * (2 * s - u) / s ^ 2

/-- The mass of the density above `v`. -/
private noncomputable def tail (s v : ℝ) : ℝ := (2 * s - v) ^ 2 / s ^ 2

private theorem continuous_weight (s : ℝ) : Continuous (weight s) := by
  change Continuous fun u : ℝ => 2 * (2 * s - u) / s ^ 2
  fun_prop

private theorem continuous_tail (s : ℝ) : Continuous (tail s) := by
  change Continuous fun v : ℝ => (2 * s - v) ^ 2 / s ^ 2
  fun_prop

private theorem weight_nonneg {s u : ℝ} (hu : u ≤ 2 * s) : 0 ≤ weight s u :=
  div_nonneg (by linarith) (sq_nonneg s)

private theorem weight_integrableOn (s : ℝ) : IntegrableOn (weight s) (Ioc s (2 * s)) :=
  (continuous_weight s).integrableOn_Icc.mono_set Ioc_subset_Icc_self

private theorem tail_self {s : ℝ} (hs : 0 < s) : tail s s = 1 := by
  rw [tail, show 2 * s - s = s by ring]
  exact div_self (pow_ne_zero 2 hs.ne')

private theorem integral_weight (s v : ℝ) : ∫ u in v..(2 * s), weight s u = tail s v := by
  have h : ∀ x ∈ uIcc v (2 * s),
      HasDerivAt (fun y : ℝ => -((2 * s - y) ^ 2) / s ^ 2) (weight s x) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => 2 * s - y) (-1) x := (hasDerivAt_id x).const_sub (2 * s)
    have h2 : HasDerivAt (fun y : ℝ => -((2 * s - y) ^ 2) / s ^ 2)
        (-(((2 : ℕ) : ℝ) * (2 * s - x) ^ (2 - 1) * -1) / s ^ 2) x :=
      ((h1.pow 2).neg).div_const (s ^ 2)
    refine h2.congr_deriv ?_
    rw [weight, show (2 - 1 : ℕ) = 1 from rfl]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((continuous_weight s).intervalIntegrable _ _), tail]
  ring

/-! ## Exchanging the order of integration -/

private noncomputable def kern (s : ℝ) (D : ℝ → ℝ) (u v : ℝ) : ℝ :=
  (Iic u).indicator (fun v => weight s u * D v) v

private theorem weighted_energy {s : ℝ} (hs : 0 < s) {D : ℝ → ℝ}
    (hD : IntervalIntegrable D volume s (2 * s)) :
    ∫ u in s..(2 * s), (weight s u * ∫ v in s..u, D v) =
      ∫ v in s..(2 * s), tail s v * D v := by
  have hle : s ≤ 2 * s := by linarith
  have hDi : IntegrableOn D (Ioc s (2 * s)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hD
  have hF : Integrable (Function.uncurry (kern s D))
      ((volume.restrict (Ioc s (2 * s))).prod (volume.restrict (Ioc s (2 * s)))) := by
    have h1 : Integrable (fun z : ℝ × ℝ => weight s z.1 * D z.2)
        ((volume.restrict (Ioc s (2 * s))).prod (volume.restrict (Ioc s (2 * s)))) :=
      Integrable.mul_prod (weight_integrableOn s) hDi
    have h2 : MeasurableSet {z : ℝ × ℝ | z.2 ≤ z.1} := measurableSet_le measurable_snd measurable_fst
    refine (h1.indicator h2).congr (Filter.Eventually.of_forall ?_)
    rintro ⟨u, v⟩
    by_cases hvu : v ≤ u <;> simp [kern, Function.uncurry, indicator, hvu]
  have hL : ∀ u ∈ Ioc s (2 * s),
      ∫ v in Ioc s (2 * s), kern s D u v = weight s u * ∫ v in s..u, D v := by
    intro u hu
    have e : Iic u ∩ Ioc s (2 * s) = Ioc s u := by
      ext v
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2.1, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1, h2.trans hu.2⟩
    calc ∫ v in Ioc s (2 * s), kern s D u v
        = ∫ v in Iic u ∩ Ioc s (2 * s), weight s u * D v := by
          rw [← Measure.restrict_restrict measurableSet_Iic]
          exact integral_indicator measurableSet_Iic
      _ = weight s u * ∫ v in s..u, D v := by
          rw [e, integral_const_mul, intervalIntegral.integral_of_le hu.1.le]
  have hR : ∀ v ∈ Ioc s (2 * s), ∫ u in Ioc s (2 * s), kern s D u v = tail s v * D v := by
    intro v hv
    have e : Ici v ∩ Ioc s (2 * s) = Icc v (2 * s) := by
      ext u
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, lt_of_lt_of_le hv.1 h1, h2⟩
    have hFv : (fun u => kern s D u v) = (Ici v).indicator (fun u => weight s u * D v) := by
      funext u
      by_cases h : v ≤ u <;> simp [kern, indicator, h]
    calc ∫ u in Ioc s (2 * s), kern s D u v
        = ∫ u in Ici v ∩ Ioc s (2 * s), weight s u * D v := by
          rw [hFv, ← Measure.restrict_restrict measurableSet_Ici]
          exact integral_indicator measurableSet_Ici
      _ = tail s v * D v := by
          rw [e, integral_mul_const, integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le hv.2, integral_weight]
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  calc ∫ u in Ioc s (2 * s), (weight s u * ∫ v in s..u, D v)
      = ∫ u in Ioc s (2 * s), ∫ v in Ioc s (2 * s), kern s D u v :=
        (setIntegral_congr_fun measurableSet_Ioc hL).symm
    _ = ∫ v in Ioc s (2 * s), ∫ u in Ioc s (2 * s), kern s D u v := integral_integral_swap hF
    _ = ∫ v in Ioc s (2 * s), tail s v * D v := setIntegral_congr_fun measurableSet_Ioc hR

/-! ## The pairing is absorbed by the energy of the same time -/

private theorem young {s u A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    weight s u * (2 * √(A * D)) ≤ 2 * (tail s u * D) + 2 * A / s ^ 2 := by
  have hx := Real.sq_sqrt hA
  have hy := Real.sq_sqrt hD
  have h1 : 2 * ((2 * s - u) * (√A * √D)) ≤ (2 * s - u) ^ 2 * D + A := by
    calc 2 * ((2 * s - u) * (√A * √D)) ≤ (2 * s - u) ^ 2 * √D ^ 2 + √A ^ 2 := by
          nlinarith [sq_nonneg ((2 * s - u) * √D - √A)]
      _ = (2 * s - u) ^ 2 * D + A := by rw [hx, hy]
  have h2 : weight s u * (2 * √(A * D)) = 2 * (2 * ((2 * s - u) * (√A * √D))) / s ^ 2 := by
    rw [weight, Real.sqrt_mul hA]
    ring
  have h3 : 2 * (tail s u * D) + 2 * A / s ^ 2 = 2 * ((2 * s - u) ^ 2 * D + A) / s ^ 2 := by
    rw [tail]
    ring
  rw [h2, h3]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg s)

private theorem absorb {s A c l : ℝ} (hs : 0 < s) (hA : 0 ≤ A) {D irr : ℝ → ℝ}
    (hDnn : ∀ u ∈ Icc 0 (2 * s), 0 ≤ D u) (hDi : IntervalIntegrable D volume 0 (2 * s))
    (hirr : IntervalIntegrable (fun u => weight s u * irr u) volume s (2 * s))
    (h : ∀ u ∈ Icc s (2 * s),
      c - 2 * irr u - 2 * √(A * D u) + 2 * (∫ v in (0 : ℝ)..u, D v) ≤ l) :
    c - 2 * (∫ u in s..(2 * s), weight s u * irr u) - 2 * A / s ≤ l := by
  have hle : s ≤ 2 * s := by linarith
  have hsm : s ∈ uIcc 0 (2 * s) := mem_uIcc_of_le hs.le hle
  have hDs : IntervalIntegrable D volume s (2 * s) :=
    hDi.mono_set (uIcc_subset_uIcc hsm right_mem_uIcc)
  have hD0 : IntervalIntegrable D volume 0 s := hDi.mono_set (uIcc_subset_uIcc left_mem_uIcc hsm)
  have hwi : IntervalIntegrable (weight s) volume s (2 * s) :=
    (continuous_weight s).intervalIntegrable _ _
  have hPc : ContinuousOn (fun u => ∫ v in s..u, D v) (uIcc s (2 * s)) := by
    refine intervalIntegral.continuousOn_primitive_interval ?_
    rw [uIcc_of_le hle]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).1 hDs
  have hf5 : IntervalIntegrable (fun u => weight s u * ∫ v in s..u, D v) volume s (2 * s) :=
    ((continuous_weight s).continuousOn.mul hPc).intervalIntegrable
  have hf3 : IntervalIntegrable (fun u => tail s u * D u) volume s (2 * s) :=
    hDs.continuousOn_mul (continuous_tail s).continuousOn
  have hpt : ∀ u ∈ Icc s (2 * s),
      weight s u * c + 2 * (weight s u * ∫ v in s..u, D v) ≤
        weight s u * l + 2 * (weight s u * irr u) + 2 * (tail s u * D u) + 2 * A / s ^ 2 := by
    intro u hu
    have hw0 : 0 ≤ weight s u := weight_nonneg hu.2
    have hsplit : (∫ v in (0 : ℝ)..s, D v) + (∫ v in s..u, D v) = ∫ v in (0 : ℝ)..u, D v :=
      intervalIntegral.integral_add_adjacent_intervals hD0
        (hDs.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hu.1 hu.2)))
    have hnn : 0 ≤ ∫ v in (0 : ℝ)..s, D v :=
      intervalIntegral.integral_nonneg hs.le fun v hv => hDnn v ⟨hv.1, hv.2.trans hle⟩
    have h1 := h u hu
    have h2 : c + 2 * (∫ v in s..u, D v) ≤ l + 2 * irr u + 2 * √(A * D u) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hw0
    have h4 := young (s := s) (u := u) hA (hDnn u ⟨hs.le.trans hu.1, hu.2⟩)
    have e1 : weight s u * (c + 2 * (∫ v in s..u, D v)) =
        weight s u * c + 2 * (weight s u * ∫ v in s..u, D v) := by ring
    have e2 : weight s u * (l + 2 * irr u + 2 * √(A * D u)) =
        weight s u * l + 2 * (weight s u * irr u) + weight s u * (2 * √(A * D u)) := by ring
    rw [e1, e2] at h3
    linarith
  have g1 : IntervalIntegrable (fun u => weight s u * c) volume s (2 * s) := hwi.mul_const c
  have g2 : IntervalIntegrable (fun u => 2 * (weight s u * ∫ v in s..u, D v)) volume s (2 * s) :=
    hf5.const_mul 2
  have g3 : IntervalIntegrable (fun u => weight s u * l) volume s (2 * s) := hwi.mul_const l
  have g4 : IntervalIntegrable (fun u => 2 * (weight s u * irr u)) volume s (2 * s) :=
    hirr.const_mul 2
  have g5 : IntervalIntegrable (fun u => 2 * (tail s u * D u)) volume s (2 * s) := hf3.const_mul 2
  have g34 : IntervalIntegrable (fun u => weight s u * l + 2 * (weight s u * irr u)) volume s
      (2 * s) := g3.add g4
  have g345 : IntervalIntegrable
      (fun u => weight s u * l + 2 * (weight s u * irr u) + 2 * (tail s u * D u)) volume s
      (2 * s) := g34.add g5
  have g6 : IntervalIntegrable (fun _ : ℝ => 2 * A / s ^ 2) volume s (2 * s) :=
    intervalIntegrable_const
  have g12 : IntervalIntegrable
      (fun u => weight s u * c + 2 * (weight s u * ∫ v in s..u, D v)) volume s (2 * s) := g1.add g2
  have g3456 : IntervalIntegrable
      (fun u => weight s u * l + 2 * (weight s u * irr u) + 2 * (tail s u * D u)
        + 2 * A / s ^ 2) volume s (2 * s) := g345.add g6
  have hint := intervalIntegral.integral_mono_on hle g12 g3456 hpt
  have hconst : (2 * s - s) * (2 * A / s ^ 2) = 2 * A / s := by
    rw [show 2 * s - s = s by ring, pow_two, ← mul_div_assoc, mul_div_mul_left _ _ hs.ne']
  have I1 : ∫ u in s..(2 * s), (weight s u * c + 2 * (weight s u * ∫ v in s..u, D v)) =
      c + 2 * ∫ v in s..(2 * s), tail s v * D v := by
    rw [intervalIntegral.integral_add g1 g2, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul, weighted_energy hs hDs, integral_weight, tail_self hs,
      one_mul]
  have I2 : ∫ u in s..(2 * s), (weight s u * l + 2 * (weight s u * irr u) + 2 * (tail s u * D u)
        + 2 * A / s ^ 2) =
      l + 2 * (∫ u in s..(2 * s), weight s u * irr u) + 2 * (∫ v in s..(2 * s), tail s v * D v)
        + 2 * A / s := by
    rw [intervalIntegral.integral_add g345 g6, intervalIntegral.integral_add g34 g5,
      intervalIntegral.integral_add g3 g4, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_weight,
      tail_self hs, one_mul, intervalIntegral.integral_const, smul_eq_mul, hconst]
  rw [I1, I2] at hint
  linarith

/-! ## One exposure -/

section OneExposure

variable {ι V : Type} [Fintype ι] [Fintype V] {s A : ℝ} {loss energy : ℝ → ℝ}
  {heat rest : ℝ → V → ℝ} {loc : ℝ → ι → V → ℝ} {bad : ι → Set ℝ} {esc : ℝ}

/-- The pairing at one time: what the flows carry, the mass lost by localization, and one for each
anchor that is not regular at this time. This contains (7.20). -/
private theorem pairing_bound (h : Propagation s A loss energy heat rest loc bad esc) {u : ℝ}
    (hu : u ∈ Icc s (2 * s)) :
    ∑ k, heat u k * rest u k ≤
      √(A * energy u) + esc + ∑ i, (bad i).indicator (fun _ => (1 : ℝ)) u := by
  obtain ⟨b, hb⟩ : ∃ b : ι → ℝ, ∀ i, b i = (bad i).indicator (fun _ => (1 : ℝ)) u :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : V → ℝ, ∀ k, m k = ∑ i, (bad i)ᶜ.indicator (fun _ => loc u i k) u :=
    ⟨_, fun _ => rfl⟩
  have hb0 : ∀ i, 0 ≤ b i := fun i => by
    rw [hb i]
    exact indicator_nonneg (fun _ _ => zero_le_one) u
  have hm' : ∀ k, m k = ∑ i, loc u i k - ∑ i, b i * loc u i k := by
    intro k
    rw [hm k, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb i]
    by_cases hi : u ∈ bad i <;> simp [hi]
  have h4 : ∀ k, m k ≤ heat u k := by
    intro k
    have h1 : 0 ≤ ∑ i, b i * loc u i k :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hb0 i) (h.loc_nonneg u hu i k)
    have h2 := h.loc_le u hu k
    rw [hm' k]
    linarith
  have h5 : ∀ k, heat u k * rest u k ≤ m k * rest u k + (heat u k - m k) := by
    intro k
    have h1 := mul_nonneg (sub_nonneg.2 (h4 k)) (sub_nonneg.2 (h.rest_le_one u hu k))
    nlinarith
  have h6 : ∑ k, m k * rest u k ≤ √(A * energy u) := by
    calc ∑ k, m k * rest u k
        = ∑ k, (∑ i, (bad i)ᶜ.indicator (fun _ => loc u i k) u) * rest u k :=
          Finset.sum_congr rfl fun k _ => by rw [hm k]
      _ ≤ √(A * energy u) := h.pairing u hu
  have h7 : ∑ k, (heat u k - m k) ≤ esc + ∑ i, b i := by
    calc ∑ k, (heat u k - m k)
        = ∑ k, (heat u k - ∑ i, loc u i k) + ∑ k, ∑ i, b i * loc u i k := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by rw [hm' k]; ring
      _ ≤ esc + ∑ i, b i := by
          apply add_le_add (h.escape u hu)
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← Finset.mul_sum]
          exact mul_le_of_le_one_right (hb0 i) (h.loc_mass u hu i)
  calc ∑ k, heat u k * rest u k ≤ ∑ k, (m k * rest u k + (heat u k - m k)) :=
        Finset.sum_le_sum fun k _ => h5 k
    _ = ∑ k, m k * rest u k + ∑ k, (heat u k - m k) := Finset.sum_add_distrib
    _ ≤ √(A * energy u) + (esc + ∑ i, b i) := add_le_add h6 h7
    _ = √(A * energy u) + esc + ∑ i, (bad i).indicator (fun _ => (1 : ℝ)) u := by
        rw [← add_assoc, Finset.sum_congr rfl fun i _ => hb i]

/-- The loss after a double period of length `2 s`, for one exposure. -/
private theorem final_loss (h : Propagation s A loss energy heat rest loc bad esc) (hs : 0 < s)
    (hA : 0 ≤ A) (hbad : ∀ i, MeasurableSet (bad i)) :
    (Fintype.card ι : ℝ) - ∑ k, heat s k ^ 2 - 2 * esc
      - 2 * (∑ i, ∫ u in Ioc s (2 * s), (bad i).indicator (weight s) u) - 2 * A / s
      ≤ loss (2 * s) := by
  have hle : s ≤ 2 * s := by linarith
  have hind : ∀ i, Integrable ((bad i).indicator (weight s)) (volume.restrict (Ioc s (2 * s))) :=
    fun i => Integrable.indicator (weight_integrableOn s) (hbad i)
  have hsum : ∀ u, weight s u * ∑ i, (bad i).indicator (fun _ => (1 : ℝ)) u =
      ∑ i, (bad i).indicator (weight s) u := by
    intro u
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : u ∈ bad i <;> simp [hi]
  have hirr : IntervalIntegrable
      (fun u => weight s u * ∑ i, (bad i).indicator (fun _ => (1 : ℝ)) u) volume s (2 * s) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    simp only [hsum]
    exact integrable_finsetSum _ fun i _ => hind i
  have hpt : ∀ u ∈ Icc s (2 * s),
      (Fintype.card ι : ℝ) - ∑ k, heat s k ^ 2 - 2 * esc
        - 2 * (∑ i, (bad i).indicator (fun _ => (1 : ℝ)) u) - 2 * √(A * energy u)
        + 2 * (∫ v in (0 : ℝ)..u, energy v) ≤ loss (2 * s) := by
    intro u hu
    have h1 := h.loss_ge u hu
    have h2 := h.heat_le u hu
    have h3 := h.loss_le u hu
    have h4 := pairing_bound h hu
    linarith
  have key : (Fintype.card ι : ℝ) - ∑ k, heat s k ^ 2 - 2 * esc
      - 2 * (∫ u in s..(2 * s), weight s u * ∑ i, (bad i).indicator (fun _ => (1 : ℝ)) u)
      - 2 * A / s ≤ loss (2 * s) :=
    absorb hs hA h.energy_nonneg h.energy_int hirr hpt
  have hI : ∫ u in s..(2 * s), (weight s u * ∑ i, (bad i).indicator (fun _ => (1 : ℝ)) u) =
      ∑ i, ∫ u in Ioc s (2 * s), (bad i).indicator (weight s) u := by
    rw [intervalIntegral.integral_of_le hle]
    simp only [hsum]
    exact integral_finsetSum _ fun i _ => hind i
  rw [hI] at key
  exact key

end OneExposure

/-! ## The average over the exposures -/

/-- **Proposition 7.4.** -/
theorem expected_leakage : ExpectedLeakage := by
  intro Ω ι V _ _ _ μ _ s A e₁ e₂ δ loss energy heat rest loc bad esc hs hA hprop hbad hloss hesc
    hheat hE1 hE2 hδ
  have hle : s ≤ 2 * s := by linarith
  have hwi := weight_integrableOn s
  obtain ⟨G, hG⟩ : ∃ G : ι → Ω → ℝ, ∀ i ω, G i ω =
      ∫ u in Ioc s (2 * s), {u | (ω, u) ∈ bad i}.indicator (weight s) u :=
    ⟨_, fun _ _ => rfl⟩
  have hG' : ∀ i ω, G i ω =
      ∫ u in Ioc s (2 * s), (bad i).indicator (fun z : Ω × ℝ => weight s z.2) (ω, u) := by
    intro i ω
    rw [hG i ω]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    by_cases h : (ω, u) ∈ bad i <;> simp [indicator, h]
  have hK : ∀ i, Integrable ((bad i).indicator fun z : Ω × ℝ => weight s z.2)
      (μ.prod (volume.restrict (Ioc s (2 * s)))) := by
    intro i
    have h1 : Integrable (fun z : Ω × ℝ => (1 : ℝ) * weight s z.2)
        (μ.prod (volume.restrict (Ioc s (2 * s)))) :=
      Integrable.mul_prod (integrable_const (1 : ℝ)) hwi
    simp only [one_mul] at h1
    exact h1.indicator (hbad i)
  have hGi : ∀ i, Integrable (G i) μ := fun i =>
    (hK i).integral_prod_left.congr (Filter.Eventually.of_forall fun ω => (hG' i ω).symm)
  have hGb : ∀ i, ∫ ω, G i ω ∂μ ≤ δ := by
    intro i
    calc ∫ ω, G i ω ∂μ
        = ∫ ω, ∫ u in Ioc s (2 * s),
            (bad i).indicator (fun z : Ω × ℝ => weight s z.2) (ω, u) ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall (hG' i))
      _ = ∫ u in Ioc s (2 * s), ∫ ω,
            (bad i).indicator (fun z : Ω × ℝ => weight s z.2) (ω, u) ∂μ :=
          integral_integral_swap (hK i)
      _ ≤ ∫ u in Ioc s (2 * s), weight s u * δ := by
          refine setIntegral_mono_on (hK i).integral_prod_right (hwi.mul_const δ)
            measurableSet_Ioc fun u hu => ?_
          have hm : MeasurableSet {ω | (ω, u) ∈ bad i} := measurable_prodMk_right (hbad i)
          have e : ∫ ω, (bad i).indicator (fun z : Ω × ℝ => weight s z.2) (ω, u) ∂μ =
              ∫ ω, {ω | (ω, u) ∈ bad i}.indicator (fun _ => weight s u) ω ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
            by_cases h : (ω, u) ∈ bad i <;> simp [indicator, h]
          rw [e, integral_indicator_const _ hm, smul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (hδ i u ⟨hu.1.le, hu.2⟩) (weight_nonneg hu.2)
      _ = δ := by
          rw [integral_mul_const, ← intervalIntegral.integral_of_le hle, integral_weight,
            tail_self hs, one_mul]
  have hae : ∀ᵐ ω ∂μ, ((Fintype.card ι : ℝ) - 2 * A / s)
      - (∑ k, heat ω s k ^ 2 + 2 * esc ω + 2 * ∑ i, G i ω) ≤ loss ω (2 * s) := by
    filter_upwards [hprop] with ω hω
    have h1 := final_loss hω hs hA fun i => measurable_prodMk_left (hbad i)
    have h2 : ∑ i, G i ω =
        ∑ i, ∫ u in Ioc s (2 * s), {u | (ω, u) ∈ bad i}.indicator (weight s) u :=
      Finset.sum_congr rfl fun i _ => hG i ω
    rw [h2]
    linarith
  have hsumG : Integrable (fun ω => ∑ i, G i ω) μ := integrable_finsetSum _ fun i _ => hGi i
  have q1 : Integrable (fun ω => 2 * esc ω) μ := hesc.const_mul 2
  have q2 : Integrable (fun ω => 2 * ∑ i, G i ω) μ := hsumG.const_mul 2
  have q3 : Integrable (fun ω => ∑ k, heat ω s k ^ 2 + 2 * esc ω) μ := hheat.add q1
  have q4 : Integrable (fun ω => ∑ k, heat ω s k ^ 2 + 2 * esc ω + 2 * ∑ i, G i ω) μ := q3.add q2
  have q5 : Integrable (fun _ : Ω => (Fintype.card ι : ℝ) - 2 * A / s) μ := integrable_const _
  have q6 : Integrable (fun ω => ((Fintype.card ι : ℝ) - 2 * A / s)
      - (∑ k, heat ω s k ^ 2 + 2 * esc ω + 2 * ∑ i, G i ω)) μ := q5.sub q4
  have h1 := integral_mono_ae q6 hloss hae
  have h2 : ∫ ω, (((Fintype.card ι : ℝ) - 2 * A / s)
      - (∑ k, heat ω s k ^ 2 + 2 * esc ω + 2 * ∑ i, G i ω)) ∂μ =
      ((Fintype.card ι : ℝ) - 2 * A / s) - ((∫ ω, ∑ k, heat ω s k ^ 2 ∂μ)
        + 2 * (∫ ω, esc ω ∂μ) + 2 * ∑ i, ∫ ω, G i ω ∂μ) := by
    rw [integral_sub q5 q4, integral_add q3 q2, integral_add hheat q1, integral_const_mul,
      integral_const_mul, integral_finsetSum _ fun i _ => hGi i, integral_const, probReal_univ,
      one_smul]
  have h3 : ∑ i, ∫ ω, G i ω ∂μ ≤ Fintype.card ι * δ := by
    calc ∑ i, ∫ ω, G i ω ∂μ ≤ ∑ _i : ι, δ := Finset.sum_le_sum fun i _ => hGb i
      _ = Fintype.card ι * δ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [h2] at h1
  have h4 : (Fintype.card ι : ℝ) * (1 - (e₂ + 2 * e₁ + 2 * δ)) = (Fintype.card ι : ℝ)
      - (Fintype.card ι * e₂ + 2 * (Fintype.card ι * e₁) + 2 * (Fintype.card ι * δ)) := by ring
  rw [h4]
  linarith

end GroupApproximation.Stirring.Close
