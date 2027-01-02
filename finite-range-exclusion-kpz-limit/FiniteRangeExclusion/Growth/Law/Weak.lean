/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Law.Spread
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Products of smooth functions with compact support determine convergence in law

A coordinate times a product of smooth functions with compact support is again such a product.  So a
polynomial may be put in, and by the theorem of Stone and Weierstrass any continuous function.  The
product itself may be close to `1` on a large set, and no mass is lost, since the family that is
known to converge loses none.
-/

@[expose] public section


set_option autoImplicit false

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff

namespace FiniteRangeExclusion.Growth.Law

variable {Θ J S : Type} [Fintype J] [Fintype S]

lemma integrable_eval_mul_several {f : J → (S → ℝ) → ℝ} (hf : ∀ j, f j ∈ bumps S)
    (p : MvPolynomial (J × S) ℝ) (μ : Measure (J × S → ℝ)) [IsFiniteMeasure μ] :
    Integrable (fun z ↦ MvPolynomial.eval z p * several f z) μ :=
  ((MvPolynomial.continuous_eval p).mul
    (continuous_several fun j ↦ (hf j).1.continuous)).integrable_of_hasCompactSupport
    (HasCompactSupport.mul_left (hasCompactSupport_several fun j ↦ (hf j).2))

/-- A polynomial may be put in. -/
lemma tendsto_eval_mul_several {l : Filter Θ} {P P' : Θ → ProbabilityMeasure (J × S → ℝ)}
    (h : Agree l (bumps S) (fun _ _ ↦ 0) (fun T ↦ (P T : Measure (J × S → ℝ)))
      fun T ↦ (P' T : Measure (J × S → ℝ)))
    (p : MvPolynomial (J × S) ℝ) : ∀ f : J → (S → ℝ) → ℝ, (∀ j, f j ∈ bumps S) →
      Tendsto (fun T ↦ ∫ z, MvPolynomial.eval z p * several f z ∂(P T : Measure (J × S → ℝ)) -
        ∫ z, MvPolynomial.eval z p * several f z ∂(P' T : Measure (J × S → ℝ))) l (𝓝 0) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro f hf
    have h1 := (h f hf).2.const_mul a
    rw [mul_zero] at h1
    refine h1.congr fun T ↦ ?_
    simp only [MvPolynomial.eval_C, sub_zero, integral_const_mul, mul_sub]
  | add p q hp hq =>
    intro f hf
    have h1 := (hp f hf).add (hq f hf)
    rw [add_zero] at h1
    refine h1.congr fun T ↦ ?_
    simp only [map_add, add_mul]
    rw [integral_add (integrable_eval_mul_several hf p _) (integrable_eval_mul_several hf q _),
      integral_add (integrable_eval_mul_several hf p _) (integrable_eval_mul_several hf q _)]
    ring
  | mul_X p i hp =>
    intro f hf
    refine (hp (times i.1 i.2 id f) (times_mem_bumps i.1 i.2 contDiff_id hf)).congr fun T ↦ ?_
    have e : ∀ z : J × S → ℝ, MvPolynomial.eval z (p * MvPolynomial.X i) * several f z =
        MvPolynomial.eval z p * several (times i.1 i.2 id f) z := by
      intro z
      rw [several_times, map_mul, MvPolynomial.eval_X, id, mul_assoc]
    simp only [e]

omit [Fintype J] [Fintype S] in
/-- On a compact set a continuous function is close to a polynomial. -/
lemma exists_eval_near (φ : C(J × S → ℝ, ℝ)) {K : Set (J × S → ℝ)} (hK : IsCompact K) {δ : ℝ}
    (hδ : 0 < δ) : ∃ p : MvPolynomial (J × S) ℝ, ∀ z ∈ K, |MvPolynomial.eval z p - φ z| < δ := by
  let e : J × S → C(J × S → ℝ, ℝ) := fun i ↦ ⟨fun z ↦ z i, continuous_apply i⟩
  have he : ∀ (p : MvPolynomial (J × S) ℝ) (z : J × S → ℝ),
      (MvPolynomial.aeval e p : C(J × S → ℝ, ℝ)) z = MvPolynomial.eval z p := by
    intro p z
    induction p using MvPolynomial.induction_on with
    | C a => simp [Algebra.algebraMap_eq_smul_one]
    | add p q hp hq => simp only [map_add, ContinuousMap.add_apply, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, ContinuousMap.mul_apply, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]
      rfl
  have hA : (MvPolynomial.aeval e :
      MvPolynomial (J × S) ℝ →ₐ[ℝ] C(J × S → ℝ, ℝ)).range.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
    exact ⟨fun z ↦ z i, ⟨e i, (AlgHom.mem_range _).2 ⟨MvPolynomial.X i,
      MvPolynomial.aeval_X _ _⟩, rfl⟩, hi⟩
  obtain ⟨g, hg, hgK⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints hA φ hK hδ
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hg
  refine ⟨p, fun z hz ↦ ?_⟩
  have := hgK z hz
  rwa [he, Real.norm_eq_abs] at this

/-- Any continuous function may be put in. -/
lemma tendsto_mul_several {l : Filter Θ} {P P' : Θ → ProbabilityMeasure (J × S → ℝ)}
    (h : Agree l (bumps S) (fun _ _ ↦ 0) (fun T ↦ (P T : Measure (J × S → ℝ)))
      fun T ↦ (P' T : Measure (J × S → ℝ)))
    (φ : C(J × S → ℝ, ℝ)) {f : J → (S → ℝ) → ℝ} (hf : ∀ j, f j ∈ bumps S) :
    Tendsto (fun T ↦ ∫ z, φ z * several f z ∂(P T : Measure (J × S → ℝ)) -
      ∫ z, φ z * several f z ∂(P' T : Measure (J × S → ℝ))) l (𝓝 0) := by
  have hc : Continuous (several f) := continuous_several fun j ↦ (hf j).1.continuous
  have hs : HasCompactSupport (several f) := hasCompactSupport_several fun j ↦ (hf j).2
  obtain ⟨B, hB⟩ := HasCompactSupport.exists_bound_of_continuous hs hc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨p, hp⟩ := exists_eval_near φ (HasCompactSupport.isCompact hs)
    (show (0 : ℝ) < ε / (4 * (B + 1)) by positivity)
  have near : ∀ μ : Measure (J × S → ℝ), IsProbabilityMeasure μ →
      |∫ z, MvPolynomial.eval z p * several f z ∂μ - ∫ z, φ z * several f z ∂μ| ≤ ε / 4 := by
    intro μ hμ
    have I : Integrable (fun z ↦ φ z * several f z) μ :=
      (φ.continuous.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hs)
    rw [← integral_sub (integrable_eval_mul_several hf p μ) I, ← Real.norm_eq_abs]
    have h1 := norm_integral_le_of_norm_le_const (μ := μ) (C := ε / 4)
      (f := fun z ↦ MvPolynomial.eval z p * several f z - φ z * several f z)
      (ae_of_all _ fun z ↦ ?_)
    · rwa [probReal_univ, mul_one] at h1
    · rw [← sub_mul, norm_mul]
      by_cases hz : z ∈ tsupport (several f)
      · calc ‖MvPolynomial.eval z p - φ z‖ * ‖several f z‖
            ≤ ε / (4 * (B + 1)) * (B + 1) :=
              mul_le_mul (hp z hz).le ((hB z).trans (by linarith)) (norm_nonneg _) (by positivity)
          _ = ε / 4 := by field_simp
      · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero, mul_zero]
        positivity
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_eval_mul_several h p f hf) (ε / 2) (by positivity)]
    with T hT
  have k1 := near (P T) inferInstance
  have k2 := near (P' T) inferInstance
  rw [Real.dist_eq, sub_zero] at hT ⊢
  rw [abs_le] at k1 k2
  rw [abs_lt] at hT ⊢
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, hT.1, hT.2]

/-- There are products of smooth functions with compact support and values in `[0, 1]` that carry
nearly the whole mass of a given probability measure. -/
lemma exists_several_near_one (Q : Measure (J × S → ℝ)) [IsProbabilityMeasure Q] {δ : ℝ}
    (hδ : 0 < δ) : ∃ f : J → (S → ℝ) → ℝ, (∀ j, f j ∈ bumps S) ∧ (∀ z, 0 ≤ several f z) ∧
      (∀ z, several f z ≤ 1) ∧ 1 - δ < ∫ z, several f z ∂Q := by
  let χ : ℕ → ContDiffBump (0 : S → ℝ) := fun n ↦ ⟨n + 1, n + 2, by positivity, by linarith⟩
  let f : ℕ → J → (S → ℝ) → ℝ := fun n _ ↦ χ n
  have hf : ∀ n j, f n j ∈ bumps S := fun n _ ↦ ⟨(χ n).contDiff, (χ n).hasCompactSupport⟩
  have f0 : ∀ n z, 0 ≤ several (f n) z := fun n z ↦ Finset.prod_nonneg fun _ _ ↦ (χ n).nonneg
  have f1 : ∀ n z, several (f n) z ≤ 1 :=
    fun n z ↦ Finset.prod_le_one (fun _ _ ↦ (χ n).nonneg) fun _ _ ↦ (χ n).le_one
  have lim : Tendsto (fun n ↦ ∫ z, several (f n) z ∂Q) atTop (𝓝 (∫ _z, (1 : ℝ) ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ (continuous_several fun j ↦ (hf n j).1.continuous).aestronglyMeasurable)
      (integrable_const 1) (fun n ↦ ae_of_all _ fun z ↦ ?_) (ae_of_all _ fun z ↦ ?_)
    · rw [Real.norm_of_nonneg (f0 n z)]
      exact f1 n z
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈dist z 0⌉₊] with n hn
      refine (Finset.prod_eq_one fun j _ ↦ (χ n).one_of_mem_closedBall ?_).symm
      refine mem_closedBall.2 ((dist_pi_le_iff (χ n).rIn_pos.le).2 fun s ↦ ?_)
      have h1 : dist (z (j, s)) ((0 : J × S → ℝ) (j, s)) ≤ dist z 0 := dist_le_pi_dist z 0 (j, s)
      have h2 : dist z 0 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      change dist (z (j, s)) 0 ≤ (n : ℝ) + 1
      rw [Pi.zero_apply] at h1
      linarith
  rw [integral_const, probReal_univ, one_smul] at lim
  obtain ⟨n, hn⟩ := (lim.eventually (lt_mem_nhds (show 1 - δ < 1 by linarith))).exists
  exact ⟨f n, hf n, f0 n, f1 n, hn⟩

/-- **Convergence in law.**  If two families of laws agree in the limit on products of smooth
functions with compact support, and one of them converges in law, then the other one converges to
the same limit. -/
theorem tendsto_of_agree {l : Filter Θ} {P P' : Θ → ProbabilityMeasure (J × S → ℝ)}
    {Q : ProbabilityMeasure (J × S → ℝ)}
    (h : Agree l (bumps S) (fun _ _ ↦ 0) (fun T ↦ (P T : Measure (J × S → ℝ)))
      fun T ↦ (P' T : Measure (J × S → ℝ)))
    (hP' : Tendsto P' l (𝓝 Q)) : Tendsto P l (𝓝 Q) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hP' ⊢
  intro φ
  have main : Tendsto (fun T ↦ ∫ z, φ z ∂(P T : Measure (J × S → ℝ)) -
      ∫ z, φ z ∂(P' T : Measure (J × S → ℝ))) l (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have hC : (0 : ℝ) < ‖φ‖ + 1 := by positivity
    obtain ⟨f, hf, f0, f1, hQ⟩ := exists_several_near_one (Q : Measure (J × S → ℝ))
      (show (0 : ℝ) < ε / (8 * (‖φ‖ + 1)) by positivity)
    set δ : ℝ := ε / (8 * (‖φ‖ + 1)) with hδdef
    have hδ : 0 < δ := by positivity
    have hCδ : (‖φ‖ + 1) * δ = ε / 8 := by
      rw [hδdef]
      field_simp
    have hc : Continuous (several f) := continuous_several fun j ↦ (hf j).1.continuous
    have hs : HasCompactSupport (several f) := hasCompactSupport_several fun j ↦ (hf j).2
    have hq := hP' (BoundedContinuousFunction.ofNormedAddCommGroup (several f) hc 1 fun z ↦ by
      rw [Real.norm_of_nonneg (f0 z)]
      exact f1 z)
    change Tendsto (fun T ↦ ∫ z, several f z ∂(P' T : Measure (J × S → ℝ))) l
      (𝓝 (∫ z, several f z ∂(Q : Measure (J × S → ℝ)))) at hq
    have hq' := (h f hf).2
    change Tendsto (fun T ↦ ∫ z, (several f z - 0) ∂(P T : Measure (J × S → ℝ)) -
      ∫ z, (several f z - 0) ∂(P' T : Measure (J × S → ℝ))) l (𝓝 0) at hq'
    simp only [sub_zero] at hq'
    have cut : ∀ μ : Measure (J × S → ℝ), IsProbabilityMeasure μ →
        |∫ z, φ z ∂μ - ∫ z, φ z * several f z ∂μ| ≤ (‖φ‖ + 1) * (1 - ∫ z, several f z ∂μ) := by
      intro μ hμ
      have I : Integrable (fun z ↦ φ z * several f z) μ :=
        (φ.continuous.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hs)
      have Iq : Integrable (several f) μ := hc.integrable_of_hasCompactSupport hs
      have e : (‖φ‖ + 1) * (1 - ∫ z, several f z ∂μ) =
          ∫ z, (‖φ‖ + 1) * (1 - several f z) ∂μ := by
        rw [integral_const_mul, integral_sub (integrable_const 1) Iq, integral_const, probReal_univ,
          one_smul]
      rw [e, ← integral_sub (φ.integrable μ) I, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (((integrable_const 1).sub Iq).const_mul _)
        (ae_of_all _ fun z ↦ ?_)
      have e' : φ z - φ z * several f z = φ z * (1 - several f z) := by ring
      rw [e', norm_mul, Real.norm_of_nonneg (sub_nonneg.2 (f1 z))]
      exact mul_le_mul_of_nonneg_right ((φ.norm_coe_le_norm z).trans (by linarith))
        (sub_nonneg.2 (f1 z))
    filter_upwards [Metric.tendsto_nhds.1 (tendsto_mul_several h φ.toContinuousMap hf) (ε / 4)
      (by positivity), Metric.tendsto_nhds.1 hq' δ hδ, hq.eventually (lt_mem_nhds hQ)]
      with T h1 h2 h3
    have k1 := cut (P T) inferInstance
    have k2 := cut (P' T) inferInstance
    change dist (∫ z, φ z * several f z ∂(P T : Measure (J × S → ℝ)) -
      ∫ z, φ z * several f z ∂(P' T : Measure (J × S → ℝ))) 0 < ε / 4 at h1
    rw [Real.dist_eq, sub_zero] at h1 h2 ⊢
    have k3 : (‖φ‖ + 1) * (1 - ∫ z, several f z ∂(P T : Measure (J × S → ℝ))) ≤
        (‖φ‖ + 1) * (2 * δ) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_lt.1 h2).1]) hC.le
    have k4 : (‖φ‖ + 1) * (1 - ∫ z, several f z ∂(P' T : Measure (J × S → ℝ))) ≤
        (‖φ‖ + 1) * (1 * δ) :=
      mul_le_mul_of_nonneg_left (by linarith) hC.le
    have k5 : (‖φ‖ + 1) * (2 * δ) = ε / 4 := by linarith
    rw [one_mul, hCδ] at k4
    rw [k5] at k3
    have k6 := abs_le.1 (k1.trans k3)
    have k7 := abs_le.1 (k2.trans k4)
    rw [abs_lt] at h1 ⊢
    constructor <;> linarith [k6.1, k6.2, k7.1, k7.2, h1.1, h1.2]
  have h2 := main.add (hP' φ)
  simpa only [sub_add_cancel, zero_add] using h2

end FiniteRangeExclusion.Growth.Law
