import GroupApproximation.Growth.Sign.Duhamel
import GroupApproximation.Growth.Sign.Space

/-!
# Interpolation between two rules

Run one rule `R` up to the time `s` and another rule `Q` afterwards.  Moving `s` from `0` to `t` changes
`flow Q t G` into `flow R t G`, and the rate of change is `flow Q (t - s) (R - Q) (flow R s G)`.  With the
adjoint `Q'` of `Q` this gives (`hasIntegral_interpolation`)

  `∑ ν * (B * (flow R t G - flow Q t G)) = ∫ ∑ ν * (flow Q' (t - s) B * (R - Q) (flow R s G)) ds`

for bounded `B` and `G` near the reference function `a`.  Everything converges absolutely, and the
integrand is continuous in `s`.
-/

set_option autoImplicit false

namespace GroupApproximation.Growth.Sign

variable {X : Type*} {ν a : X → ℝ}

/-- The pair of a function near `a`. -/
theorem rep_near {G : X → ℝ} (hG : Summable fun h => ν h * (G h - a h)) :
    Rep ν a ((1, toL1 _ hG) : Pairs X) G := by
  intro h
  change ν h * G h = 1 * (ν h * a h) + ν h * (G h - a h)
  ring

/-- A function represented by a pair with first coordinate `1` is near `a`. -/
theorem Rep.near {e : Pairs X} {f : X → ℝ} (hf : Rep ν a e f) (he : e.1 = 1) :
    Summable fun h => ν h * (f h - a h) := by
  have e1 : ∀ h, ν h * (f h - a h) = e.2 h := by
    intro h
    rw [mul_sub, hf h, he]
    ring
  simp only [e1]
  exact summable_L1 e.2

/-- **The semigroup keeps the functions near `a`.** -/
theorem near_flow {R R' : Op X} (hR : Dual ν R R') (ha : Summable fun h => ν h * R a h) (t : ℝ)
    {G : X → ℝ} (hG : Summable fun h => ν h * (G h - a h)) :
    Summable fun h => ν h * (flow R t G h - a h) := by
  obtain ⟨T, hT⟩ := exists_lift hR.sum ha
  exact (hT.rep_exp t (rep_near hG)).near (hT.fst_exp t _)

/-- An operator sends functions near `a` to summable functions. -/
theorem summable_op {A A' : Op X} (hA : Dual ν A A') (ha : Summable fun h => ν h * A a h)
    {G : X → ℝ} (hG : Summable fun h => ν h * (G h - a h)) : Summable fun h => ν h * A G h := by
  obtain ⟨T, hT⟩ := exists_lift hA.sum ha
  have e1 : ∀ h, ν h * A G h = (T (1, toL1 _ hG)).2 h := by
    intro h
    rw [hT.rep _ _ (rep_near hG) h, hT.fst, zero_mul, zero_add]
  simp only [e1]
  exact summable_L1 _

/-- **Interpolation between two rules.** -/
theorem interpolation {R R' Q Q' : Op X} (hR : Dual ν R R') (hQ : Dual ν Q Q')
    (hRa : Summable fun h => ν h * R a h) (hQa : Summable fun h => ν h * Q a h) (t : ℝ)
    {B G : X → ℝ} (hB : Bdd B) (hG : Summable fun h => ν h * (G h - a h)) :
    (Continuous fun s : ℝ =>
      ∑' h, ν h * (flow Q' (t - s) B h * (R (flow R s G) h - Q (flow R s G) h))) ∧
    ∑' h, ν h * (B h * (flow R t G h - flow Q t G h)) =
      ∫ s in (0 : ℝ)..t,
        ∑' h, ν h * (flow Q' (t - s) B h * (R (flow R s G) h - Q (flow R s G) h)) := by
  obtain ⟨T, hT⟩ := exists_lift hR.sum hRa
  obtain ⟨S, hS⟩ := exists_lift hQ.sum hQa
  have hg := rep_near (a := a) hG
  -- the functional `f ↦ ∑ B * f`, applied to an operator at the pair of `G`
  let L : (Pairs X →L[ℝ] Pairs X) →L[ℝ] ℝ :=
    ((pair B hB).comp (ContinuousLinearMap.snd ℝ ℝ (L1 X))).comp
      (ContinuousLinearMap.apply ℝ (Pairs X) (1, toL1 _ hG))
  have hc : Continuous fun s : ℝ =>
      NormedSpace.exp ((t - s) • S) * (T - S) * NormedSpace.exp (s • T) :=
    (((continuous_exp_smul S).comp (continuous_const.sub continuous_id)).mul
      continuous_const).mul (continuous_exp_smul T)
  -- the integrand is the functional of the integrand in the algebra
  have hint : ∀ s : ℝ, L (NormedSpace.exp ((t - s) • S) * (T - S) * NormedSpace.exp (s • T)) =
      ∑' h, ν h * (flow Q' (t - s) B h * (R (flow R s G) h - Q (flow R s G) h)) := by
    intro s
    let e : Pairs X := NormedSpace.exp (s • T) (1, toL1 _ hG)
    have he : Rep ν a e (flow R s G) := hT.rep_exp s hg
    have h1 : ((T - S) e).1 = 0 := by
      change (T e).1 - (S e).1 = 0
      rw [hT.fst, hS.fst, sub_zero]
    have h2 : Rep ν a ((T - S) e) fun h => R (flow R s G) h - Q (flow R s G) h := by
      intro h
      have h3 := hT.rep e _ he h
      have h4 := hS.rep e _ he h
      change ν h * (R (flow R s G) h - Q (flow R s G) h) =
        ((T e).1 - (S e).1) * (ν h * a h) + ((T e).2 h - (S e).2 h)
      rw [mul_sub, h3, h4]
      ring
    have h5 := tsum_mul_flow hQ hS hB (t - s) h1 h2
    refine Eq.trans ?_ (h5.trans (tsum_congr fun h => ?_))
    · rfl
    · have h6 : ((T - S) e).2 h = ν h * (R (flow R s G) h - Q (flow R s G) h) := by
        have h7 := h2 h
        rw [h1, zero_mul, zero_add] at h7
        exact h7.symm
      rw [h6, mul_left_comm]
  have hdiff : L (NormedSpace.exp (t • T) - NormedSpace.exp (t • S)) =
      ∑' h, ν h * (B h * (flow R t G h - flow Q t G h)) := by
    have h1 := hT.rep_exp t hg
    have h2 := hS.rep_exp t hg
    have h3 := hT.fst_exp t ((1, toL1 _ hG) : Pairs X)
    have h4 := hS.fst_exp t ((1, toL1 _ hG) : Pairs X)
    change ∑' h, B h * ((NormedSpace.exp (t • T) (1, toL1 _ hG)).2 h -
      (NormedSpace.exp (t • S) (1, toL1 _ hG)).2 h) = _
    refine tsum_congr fun h => ?_
    have h5 := h1 h
    have h6 := h2 h
    rw [h3] at h5
    rw [h4] at h6
    have h7 : (NormedSpace.exp (t • T) (1, toL1 _ hG)).2 h -
        (NormedSpace.exp (t • S) (1, toL1 _ hG)).2 h =
        ν h * (flow R t G h - flow Q t G h) := by
      rw [mul_sub, h5, h6]
      ring
    rw [h7, mul_left_comm]
  -- Duhamel's formula with the roles of the two rules exchanged
  have hduh : NormedSpace.exp (t • T) - NormedSpace.exp (t • S) =
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • S) * (T - S) * NormedSpace.exp (s • T) := by
    have h1 := exp_sub_exp S T t
    have e1 : ∀ s : ℝ, NormedSpace.exp ((t - s) • S) * (T - S) * NormedSpace.exp (s • T) =
        -(NormedSpace.exp ((t - s) • S) * (S - T) * NormedSpace.exp (s • T)) := by
      intro s
      rw [← neg_sub S T, mul_neg, neg_mul]
    simp only [e1]
    rw [intervalIntegral.integral_neg, ← h1, neg_sub]
  constructor
  · have h1 := L.continuous.comp hc
    refine h1.congr fun s => ?_
    exact hint s
  · rw [← hdiff, hduh, ← L.intervalIntegral_comp_comm (hc.intervalIntegrable 0 t)]
    exact intervalIntegral.integral_congr fun s _ => hint s

end GroupApproximation.Growth.Sign
