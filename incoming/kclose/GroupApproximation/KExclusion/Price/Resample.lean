import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Basic

/-!
# Functions of independent variables are close to their means

Let `f` be a function of `n` independent variables with the same law.  Draw one variable twice,
independently, and keep all others.  Suppose that the difference `d` of the two values of `f` has a
mean of `exp d` that is at most `A`, whichever variable it is and whatever the others are.  Then `f`
is integrable, and for `|θ| ≤ 1` the mean of `exp (θ * (f - m))` is at most `exp (n * (A * θ ^ 2))`,
where `m` is the mean of `f` (`exp_moment_le`).  So `f` differs from `m` by at least `s` with a
probability of at most `2 * exp (-(s ^ 2 / (4 * (n * A))))`, for `0 ≤ s ≤ 2 * (n * A)`
(`measureReal_abs_ge_le_of_eexp`).

The changes of `f` need not be bounded.  This is the difference to the inequality of C. McDiarmid,
*On the method of bounded differences*, Surveys in Combinatorics 1989, 148-188.  The way is the
same, one variable after the other, as with W. Hoeffding and K. Azuma.

*Proof.*  For one variable, `d` and `-d` have the same law.  So the mean of `exp (θ * d)` is that of
`cosh (θ * d)`, and `cosh (θ * d) - 1 ≤ θ ^ 2 * (cosh d - 1)`, as one sees term by term in the power
series.  By Jensen's inequality the mean over the second drawing can go into the exponent
(`one_variable`).  For more variables let `h x` be the mean of `f` if the first variable is `x`.
Again by Jensen's inequality `h` satisfies the assumption, and `f - m = (f - h) + (h - m)`.
-/

set_option autoImplicit false

open Function MeasureTheory
open scoped ENNReal Nat

namespace GroupApproximation.KExclusion.Price

/-! ### Two inequalities for numbers -/

theorem cosh_mul_le {θ : ℝ} (hθ : |θ| ≤ 1) (t : ℝ) :
    Real.cosh (θ * t) ≤ θ ^ 2 * Real.cosh t + (1 - θ ^ 2) := by
  have h1 : θ ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one θ).2 hθ
  have h2 : HasSum (fun n : ℕ ↦ θ ^ 2 * (t ^ (2 * n) / ((2 * n)! : ℝ)) +
      (if n = 0 then 1 - θ ^ 2 else 0)) (θ ^ 2 * Real.cosh t + (1 - θ ^ 2)) :=
    ((Real.hasSum_cosh t).mul_left (θ ^ 2)).add (hasSum_ite_eq (0 : ℕ) (1 - θ ^ 2))
  have h3 : ∀ n : ℕ, (θ * t) ^ (2 * n) / ((2 * n)! : ℝ) ≤
      θ ^ 2 * (t ^ (2 * n) / ((2 * n)! : ℝ)) + (if n = 0 then 1 - θ ^ 2 else 0) := by
    intro n
    cases n with
    | zero => simp
    | succ n =>
      have h4 : (0 : ℝ) ≤ t ^ (2 * (n + 1)) / ((2 * (n + 1))! : ℝ) := by
        refine div_nonneg ?_ (Nat.cast_nonneg _)
        rw [pow_mul]
        exact pow_nonneg (sq_nonneg t) _
      have h5 : θ ^ (2 * (n + 1)) ≤ θ ^ 2 := by
        rw [pow_mul, pow_succ]
        exact mul_le_of_le_one_left (sq_nonneg θ) (pow_le_one₀ (sq_nonneg θ) h1)
      rw [if_neg (Nat.succ_ne_zero n), add_zero, mul_pow, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right h5 h4
  exact hasSum_le h3 (Real.hasSum_cosh (θ * t)) h2

theorem exp_add_exp_neg_le {θ : ℝ} (hθ : |θ| ≤ 1) (t : ℝ) :
    Real.exp (θ * t) + Real.exp (-(θ * t)) ≤ 2 + θ ^ 2 * (Real.exp t + Real.exp (-t)) := by
  have h1 := cosh_mul_le hθ t
  rw [Real.cosh_eq, Real.cosh_eq] at h1
  have h2 := sq_nonneg θ
  linarith

theorem abs_le_exp_add (t : ℝ) : |t| ≤ Real.exp t + Real.exp (-t) := by
  have h1 := Real.add_one_le_exp t
  have h2 := Real.add_one_le_exp (-t)
  have h3 := Real.exp_pos t
  have h4 := Real.exp_pos (-t)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### The exponential function with values in `[0, ∞]` -/

/-- The exponential function, as a number in `[0, ∞]`. -/
noncomputable def eexp (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp t)

theorem measurable_eexp : Measurable eexp :=
  Real.measurable_exp.ennreal_ofReal

theorem eexp_ne_top (t : ℝ) : eexp t ≠ ∞ :=
  ENNReal.ofReal_ne_top

theorem eexp_zero : eexp 0 = 1 := by
  rw [eexp, Real.exp_zero, ENNReal.ofReal_one]

theorem eexp_add (s t : ℝ) : eexp (s + t) = eexp s * eexp t := by
  rw [eexp, eexp, eexp, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos s).le]

theorem eexp_le_eexp {s t : ℝ} (h : s ≤ t) : eexp s ≤ eexp t :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)

theorem eexp_add_eexp_neg_le {θ : ℝ} (hθ : |θ| ≤ 1) (t : ℝ) :
    eexp (θ * t) + eexp (-(θ * t)) ≤
      ENNReal.ofReal 2 + ENNReal.ofReal (θ ^ 2) * (eexp t + eexp (-t)) := by
  have h1 := ENNReal.ofReal_le_ofReal (exp_add_exp_neg_le hθ t)
  have h2 : 0 ≤ Real.exp t + Real.exp (-t) := add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  rw [ENNReal.ofReal_add (Real.exp_pos (θ * t)).le (Real.exp_pos (-(θ * t))).le,
    ENNReal.ofReal_add zero_le_two (mul_nonneg (sq_nonneg θ) h2),
    ENNReal.ofReal_mul (sq_nonneg θ),
    ENNReal.ofReal_add (Real.exp_pos t).le (Real.exp_pos (-t)).le] at h1
  exact h1

section Space

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

theorem integrable_exp_of_eexp {u : S → ℝ} (hu : Measurable u) (h : ∫⁻ x, eexp (u x) ∂μ ≠ ∞) :
    Integrable (fun x ↦ Real.exp (u x)) μ :=
  ⟨(Real.measurable_exp.comp hu).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).2
      (lt_top_iff_ne_top.2 h)⟩

/-- A function is integrable if `exp` of it and `exp` of its negative have finite means. -/
theorem integrable_of_eexp {u : S → ℝ} (hu : Measurable u) (h1 : ∫⁻ x, eexp (u x) ∂μ ≠ ∞)
    (h2 : ∫⁻ x, eexp (-u x) ∂μ ≠ ∞) : Integrable u μ := by
  have h3 : Integrable (fun x ↦ Real.exp (u x) + Real.exp (-u x)) μ :=
    (integrable_exp_of_eexp hu h1).add (integrable_exp_of_eexp hu.neg h2)
  refine h3.mono' hu.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_le_exp_add (u x)

theorem integral_exp_le {u : S → ℝ} (hu : Measurable u) {c : ℝ}
    (h : ∫⁻ x, eexp (u x) ∂μ ≤ eexp c) : ∫ x, Real.exp (u x) ∂μ ≤ Real.exp c := by
  have h1 := integrable_exp_of_eexp hu (ne_top_of_le_ne_top (eexp_ne_top c) h)
  have h2 : ENNReal.ofReal (∫ x, Real.exp (u x) ∂μ) = ∫⁻ x, eexp (u x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  rw [← h2] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos c).le).1 h

/-- Jensen's inequality for the exponential function. -/
theorem eexp_integral_le [IsProbabilityMeasure μ] {u : S → ℝ} (hu : Measurable u)
    (hi : Integrable u μ) : eexp (∫ x, u x ∂μ) ≤ ∫⁻ x, eexp (u x) ∂μ := by
  by_cases h : ∫⁻ x, eexp (u x) ∂μ = ∞
  · rw [h]
    exact le_top
  have h1 := integrable_exp_of_eexp hu h
  have h2 : Real.exp (∫ x, u x ∂μ) ≤ ∫ x, Real.exp (u x) ∂μ :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ Set.mem_univ _) hi h1
  have h3 : ENNReal.ofReal (∫ x, Real.exp (u x) ∂μ) = ∫⁻ x, eexp (u x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  rw [← h3]
  exact ENNReal.ofReal_le_ofReal h2

/-- The mean of `exp (g z - g z')` for two independent values `z'` and `z`. -/
noncomputable def spread (μ : Measure S) (g : S → ℝ) : ℝ≥0∞ :=
  ∫⁻ z', ∫⁻ z, eexp (g z - g z') ∂μ ∂μ

/-! ### One variable -/

/-- **One variable:** the exponential moments of `g - m`, where `m` is the mean of `g`. -/
theorem one_variable [IsProbabilityMeasure μ] {g : S → ℝ} (hg : Measurable g) {A : ℝ} (hA : 0 ≤ A)
    (h : spread μ g ≤ ENNReal.ofReal A) :
    Integrable g μ ∧ ∀ θ : ℝ, |θ| ≤ 1 →
      ∫⁻ z, eexp (θ * (g z - ∫ w, g w ∂μ)) ∂μ ≤ eexp (A * θ ^ 2) := by
  obtain ⟨d, hd⟩ : ∃ d : S × S → ℝ, d = fun p ↦ g p.2 - g p.1 := ⟨_, rfl⟩
  have hdm : Measurable d := by
    rw [hd]
    exact (hg.comp measurable_snd).sub (hg.comp measurable_fst)
  have hem : ∀ c : ℝ, Measurable fun p : S × S ↦ eexp (c * d p) := fun c ↦
    measurable_eexp.comp (hdm.const_mul c)
  have hen : ∀ c : ℝ, Measurable fun p : S × S ↦ eexp (-(c * d p)) := fun c ↦
    measurable_eexp.comp (hdm.const_mul c).neg
  -- both drawings are alike
  have hsw : ∀ c : ℝ, ∫⁻ p, eexp (-(c * d p)) ∂μ.prod μ = ∫⁻ p, eexp (c * d p) ∂μ.prod μ := by
    intro c
    have h0 := lintegral_prod_swap (μ := μ) (ν := μ) fun p : S × S ↦ eexp (c * d p)
    refine Eq.trans (lintegral_congr fun p ↦ ?_) h0
    change eexp (-(c * d p)) = eexp (c * d p.swap)
    refine congrArg eexp ?_
    rw [hd]
    change -(c * (g p.2 - g p.1)) = c * (g p.1 - g p.2)
    ring
  have h1 : ∫⁻ p, eexp (1 * d p) ∂μ.prod μ ≤ ENNReal.ofReal A := by
    rw [lintegral_prod _ (hem 1).aemeasurable]
    refine le_trans (le_of_eq ?_) h
    refine lintegral_congr fun z' ↦ lintegral_congr fun z ↦ congrArg eexp ?_
    subst hd
    exact one_mul (g z - g z')
  have h1' : ∫⁻ p, eexp (-(1 * d p)) ∂μ.prod μ ≤ ENNReal.ofReal A := (hsw 1).le.trans h1
  -- the function is integrable
  have h2 : Integrable g μ := by
    have h3 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
    have h4 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1'
    rw [lintegral_prod _ (hem 1).aemeasurable] at h3
    rw [lintegral_prod _ (hen 1).aemeasurable] at h4
    have h5 := ae_lt_top (hem 1).lintegral_prod_right' h3
    have h6 := ae_lt_top (hen 1).lintegral_prod_right' h4
    obtain ⟨c, hc1, hc2⟩ := (h5.and h6).exists
    simp only [hd, one_mul] at hc1 hc2
    have h7 : Integrable (fun z ↦ g z - g c) μ :=
      integrable_of_eexp (hg.sub_const (g c)) hc1.ne hc2.ne
    refine (h7.add (integrable_const (g c))).congr (ae_of_all _ fun z ↦ ?_)
    exact sub_add_cancel (g z) (g c)
  refine ⟨h2, fun θ hθ ↦ ?_⟩
  -- the mean over the second drawing goes into the exponent
  have h3 : ∫⁻ z, eexp (θ * (g z - ∫ w, g w ∂μ)) ∂μ ≤ ∫⁻ p, eexp (-(θ * d p)) ∂μ.prod μ := by
    rw [lintegral_prod _ (hen θ).aemeasurable]
    refine lintegral_mono fun z ↦ ?_
    have h4 : θ * (g z - ∫ w, g w ∂μ) = ∫ w, θ * (g z - g w) ∂μ := by
      rw [integral_const_mul, integral_sub (integrable_const _) h2, integral_const, probReal_univ,
        one_smul]
    have h6 : Measurable fun w ↦ θ * (g z - g w) := (measurable_const.sub hg).const_mul θ
    have h7 : Integrable (fun w ↦ θ * (g z - g w)) μ := ((integrable_const _).sub h2).const_mul θ
    have h5 := eexp_integral_le h6 h7
    rw [← h4] at h5
    refine h5.trans (le_of_eq (lintegral_congr fun w ↦ congrArg eexp ?_))
    rw [hd]
    change θ * (g z - g w) = -(θ * (g w - g z))
    ring
  -- the two signs together
  have h4 : ∫⁻ p, eexp (θ * d p) ∂μ.prod μ + ∫⁻ p, eexp (-(θ * d p)) ∂μ.prod μ ≤
      ENNReal.ofReal (1 + A * θ ^ 2) + ENNReal.ofReal (1 + A * θ ^ 2) := by
    have h5 : ∀ p, eexp (θ * d p) + eexp (-(θ * d p)) ≤ ENNReal.ofReal 2 +
        ENNReal.ofReal (θ ^ 2) * (eexp (1 * d p) + eexp (-(1 * d p))) := fun p ↦ by
      rw [one_mul]
      exact eexp_add_eexp_neg_le hθ (d p)
    have h6 : 0 ≤ A * θ ^ 2 := mul_nonneg hA (sq_nonneg θ)
    have h7 : 0 ≤ 1 + A * θ ^ 2 := by linarith
    have h8 : Measurable fun p ↦ eexp (1 * d p) + eexp (-(1 * d p)) := (hem 1).add (hen 1)
    calc ∫⁻ p, eexp (θ * d p) ∂μ.prod μ + ∫⁻ p, eexp (-(θ * d p)) ∂μ.prod μ
        = ∫⁻ p, (eexp (θ * d p) + eexp (-(θ * d p))) ∂μ.prod μ :=
          (lintegral_add_left (hem θ) _).symm
      _ ≤ ∫⁻ p, (ENNReal.ofReal 2 + ENNReal.ofReal (θ ^ 2) *
            (eexp (1 * d p) + eexp (-(1 * d p)))) ∂μ.prod μ := lintegral_mono h5
      _ = ENNReal.ofReal 2 + ENNReal.ofReal (θ ^ 2) *
            (∫⁻ p, eexp (1 * d p) ∂μ.prod μ + ∫⁻ p, eexp (-(1 * d p)) ∂μ.prod μ) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ h8, lintegral_add_left (hem 1)]
      _ ≤ ENNReal.ofReal 2 + ENNReal.ofReal (θ ^ 2) * (ENNReal.ofReal A + ENNReal.ofReal A) :=
          add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add h1 h1'))
      _ = ENNReal.ofReal (1 + A * θ ^ 2) + ENNReal.ofReal (1 + A * θ ^ 2) := by
          rw [← ENNReal.ofReal_add hA hA, ← ENNReal.ofReal_mul (sq_nonneg θ),
            ← ENNReal.ofReal_add h7 h7,
            ← ENNReal.ofReal_add zero_le_two (mul_nonneg (sq_nonneg θ) (add_nonneg hA hA))]
          congr 1
          ring
  rw [← hsw θ] at h4
  have h5 : ∫⁻ p, eexp (-(θ * d p)) ∂μ.prod μ ≤ ENNReal.ofReal (1 + A * θ ^ 2) :=
    not_lt.1 fun h6 ↦ absurd (ENNReal.add_lt_add h6 h6) (not_lt.2 h4)
  refine h3.trans (h5.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [add_comm]
  exact Real.add_one_le_exp (A * θ ^ 2)

/-! ### Several variables -/

/-- The law of `n` independent variables with the law `μ`. -/
noncomputable abbrev copies (μ : Measure S) (n : ℕ) : Measure (Fin n → S) :=
  Measure.pi fun _ ↦ μ

theorem measurable_cons (n : ℕ) :
    Measurable fun p : S × (Fin n → S) ↦ (Fin.cons p.1 p.2 : Fin (n + 1) → S) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [Fin.cons_zero]
    exact measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

/-- One variable and `n` further ones are `n + 1` variables. -/
theorem map_cons (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
    (μ.prod (copies μ n)).map (fun p ↦ (Fin.cons p.1 p.2 : Fin (n + 1) → S)) =
      copies μ (n + 1) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have h1 : (fun p : S × (Fin n → S) ↦ (Fin.cons p.1 p.2 : Fin (n + 1) → S)) ⁻¹' Set.univ.pi s =
      s 0 ×ˢ Set.univ.pi fun j ↦ s j.succ := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod,
      Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
  rw [Measure.map_apply (measurable_cons n) (MeasurableSet.univ_pi hs), h1, Measure.prod_prod,
    Measure.pi_pi, Fin.prod_univ_succ]

/-- **Functions of independent variables:** if a new value of one variable changes `f` by an amount
`d` such that `exp d` has at most the mean `A`, then `f` is integrable, and the exponential moments
of `f - m`, where `m` is the mean of `f`, are at most those of a normal law with the variance
`2 * (n * A)`. -/
theorem exp_moment_le [IsProbabilityMeasure μ] {A : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    ∀ f : (Fin n → S) → ℝ, Measurable f →
      (∀ v k, spread μ (fun z ↦ f (update v k z)) ≤ ENNReal.ofReal A) →
      Integrable f (copies μ n) ∧ ∀ θ : ℝ, |θ| ≤ 1 →
        ∫⁻ v, eexp (θ * (f v - ∫ w, f w ∂copies μ n)) ∂copies μ n ≤ eexp (n * (A * θ ^ 2)) := by
  induction n with
  | zero =>
    intro f _ _
    obtain ⟨c, hc⟩ : ∃ c, f = fun _ ↦ c :=
      ⟨f fun i ↦ i.elim0, funext fun v ↦ congrArg f (Subsingleton.elim _ _)⟩
    subst hc
    refine ⟨integrable_const c, fun θ _ ↦ ?_⟩
    have h1 : ∫ _w : Fin 0 → S, c ∂copies μ 0 = c := by
      rw [integral_const, probReal_univ, one_smul]
    simp only [h1, sub_self, mul_zero, lintegral_const, measure_univ, mul_one, Nat.cast_zero,
      zero_mul, le_refl]
  | succ n ih =>
    intro f hf hs
    have hT := measurable_cons (S := S) n
    have hF : Measurable fun p : S × (Fin n → S) ↦ f (Fin.cons p.1 p.2) := hf.comp hT
    have hx : ∀ x, Measurable fun y : Fin n → S ↦ f (Fin.cons x y) := fun x ↦
      hF.comp measurable_prodMk_left
    -- the first variable is fixed
    have h1 : ∀ x, Integrable (fun y : Fin n → S ↦ f (Fin.cons x y)) (copies μ n) ∧
        ∀ θ : ℝ, |θ| ≤ 1 → ∫⁻ v, eexp (θ * (f (Fin.cons x v) -
          ∫ w, f (Fin.cons x w) ∂copies μ n)) ∂copies μ n ≤ eexp (n * (A * θ ^ 2)) := by
      intro x
      refine ih (fun y ↦ f (Fin.cons x y)) (hx x) fun v k ↦ ?_
      have h2 := hs (Fin.cons x v) k.succ
      simp only [← Fin.cons_update] at h2
      exact h2
    -- the mean, if the first variable is `x`
    obtain ⟨h, hh⟩ : ∃ h : S → ℝ, h = fun x ↦ ∫ y, f (Fin.cons x y) ∂copies μ n := ⟨_, rfl⟩
    have hhm : Measurable h := by
      rw [hh]
      exact hF.stronglyMeasurable.integral_prod_right'.measurable
    have h1' : ∀ x, ∀ θ : ℝ, |θ| ≤ 1 →
        ∫⁻ v, eexp (θ * (f (Fin.cons x v) - h x)) ∂copies μ n ≤ eexp (n * (A * θ ^ 2)) := by
      intro x θ hθ
      rw [hh]
      exact (h1 x).2 θ hθ
    have h2 : spread μ h ≤ ENNReal.ofReal A := by
      obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
      have h3 : ∀ z' z, eexp (h z - h z') ≤
          ∫⁻ y, eexp (f (Fin.cons z y) - f (Fin.cons z' y)) ∂copies μ n := by
        intro z' z
        have h4 : h z - h z' = ∫ y, (f (Fin.cons z y) - f (Fin.cons z' y)) ∂copies μ n := by
          rw [hh]
          exact (integral_sub (h1 z).1 (h1 z').1).symm
        rw [h4]
        exact eexp_integral_le ((hx z).sub (hx z')) ((h1 z).1.sub (h1 z').1)
      have h4 : ∀ z', Measurable (uncurry fun (z : S) (y : Fin n → S) ↦
          eexp (f (Fin.cons z y) - f (Fin.cons z' y))) := fun z' ↦
        measurable_eexp.comp (hF.sub ((hx z').comp measurable_snd))
      have h5 : Measurable fun q : (S × (Fin n → S)) × S ↦
          eexp (f (Fin.cons q.2 q.1.2) - f (Fin.cons q.1.1 q.1.2)) :=
        measurable_eexp.comp ((hF.comp (measurable_snd.prodMk
          (measurable_snd.comp measurable_fst))).sub (hF.comp measurable_fst))
      have h6 : Measurable (uncurry fun (z' : S) (y : Fin n → S) ↦
          ∫⁻ z, eexp (f (Fin.cons z y) - f (Fin.cons z' y)) ∂μ) := h5.lintegral_prod_right'
      calc spread μ h
          ≤ ∫⁻ z', ∫⁻ z, ∫⁻ y, eexp (f (Fin.cons z y) - f (Fin.cons z' y)) ∂copies μ n ∂μ ∂μ :=
            lintegral_mono fun z' ↦ lintegral_mono fun z ↦ h3 z' z
        _ = ∫⁻ z', ∫⁻ y, ∫⁻ z, eexp (f (Fin.cons z y) - f (Fin.cons z' y)) ∂μ ∂copies μ n ∂μ :=
            lintegral_congr fun z' ↦ lintegral_lintegral_swap (h4 z').aemeasurable
        _ = ∫⁻ y, ∫⁻ z', ∫⁻ z, eexp (f (Fin.cons z y) - f (Fin.cons z' y)) ∂μ ∂μ ∂copies μ n :=
            lintegral_lintegral_swap h6.aemeasurable
        _ ≤ ∫⁻ _y : Fin n → S, ENNReal.ofReal A ∂copies μ n := by
            refine lintegral_mono fun y ↦ ?_
            have h7 := hs (Fin.cons x₀ y) 0
            simp only [Fin.update_cons_zero] at h7
            exact h7
        _ = ENNReal.ofReal A := by rw [lintegral_const, measure_univ, mul_one]
    obtain ⟨h3, h4⟩ := one_variable hhm hA h2
    -- the function is integrable
    have hD : Measurable fun p : S × (Fin n → S) ↦ f (Fin.cons p.1 p.2) - h p.1 :=
      hF.sub (hhm.comp measurable_fst)
    have h5 : ∀ θ : ℝ, |θ| ≤ 1 → ∫⁻ p, eexp (θ * (f (Fin.cons p.1 p.2) - h p.1))
        ∂μ.prod (copies μ n) ≤ eexp (n * (A * θ ^ 2)) := by
      intro θ hθ
      have h6 : Measurable fun p : S × (Fin n → S) ↦ eexp (θ * (f (Fin.cons p.1 p.2) - h p.1)) :=
        measurable_eexp.comp (hD.const_mul θ)
      rw [lintegral_prod _ h6.aemeasurable]
      refine (lintegral_mono fun x ↦ h1' x θ hθ).trans (le_of_eq ?_)
      rw [lintegral_const, measure_univ, mul_one]
    have h6 : Integrable (fun p : S × (Fin n → S) ↦ f (Fin.cons p.1 p.2))
        (μ.prod (copies μ n)) := by
      have h7 := ne_top_of_le_ne_top (eexp_ne_top _) (h5 1 (by rw [abs_one]))
      have h8 := ne_top_of_le_ne_top (eexp_ne_top _) (h5 (-1) (by rw [abs_neg, abs_one]))
      simp only [one_mul] at h7
      simp only [neg_mul, one_mul] at h8
      have h9 := (integrable_of_eexp hD h7 h8).add (h3.comp_fst (copies μ n))
      refine h9.congr (ae_of_all _ fun p ↦ ?_)
      exact sub_add_cancel (f (Fin.cons p.1 p.2)) (h p.1)
    have h7 : Integrable f (copies μ (n + 1)) := by
      rw [← map_cons μ n]
      exact (integrable_map_measure hf.aestronglyMeasurable hT.aemeasurable).2 h6
    obtain ⟨m, hm⟩ : ∃ m, m = ∫ x, h x ∂μ := ⟨_, rfl⟩
    have h8 : ∫ w, f w ∂copies μ (n + 1) = m := by
      have h9 := integral_map (μ := μ.prod (copies μ n)) hT.aemeasurable
        (f := f) hf.aestronglyMeasurable
      rw [map_cons μ n] at h9
      refine h9.trans ((integral_prod _ h6).trans ?_)
      rw [hm]
      subst hh
      rfl
    refine ⟨h7, fun θ hθ ↦ ?_⟩
    have h9 := h4 θ hθ
    rw [← hm] at h9
    have h10 : Measurable fun v : Fin (n + 1) → S ↦ eexp (θ * (f v - m)) :=
      measurable_eexp.comp ((hf.sub_const m).const_mul θ)
    have h11 : Measurable fun x ↦ eexp (θ * (h x - m)) :=
      measurable_eexp.comp ((hhm.sub_const m).const_mul θ)
    have h12 : ∀ x, ∫⁻ y, eexp (θ * (f (Fin.cons x y) - m)) ∂copies μ n ≤
        eexp (θ * (h x - m)) * eexp (n * (A * θ ^ 2)) := by
      intro x
      have h13 : ∀ y : Fin n → S, eexp (θ * (f (Fin.cons x y) - m)) =
          eexp (θ * (h x - m)) * eexp (θ * (f (Fin.cons x y) - h x)) := by
        intro y
        rw [← eexp_add]
        congr 1
        ring
      have h14 : Measurable fun y : Fin n → S ↦ eexp (θ * (f (Fin.cons x y) - h x)) :=
        measurable_eexp.comp (((hx x).sub_const (h x)).const_mul θ)
      rw [lintegral_congr h13, lintegral_const_mul _ h14]
      exact mul_le_mul' le_rfl (h1' x θ hθ)
    have h15 : Measurable fun p : S × (Fin n → S) ↦ eexp (θ * (f (Fin.cons p.1 p.2) - m)) :=
      h10.comp hT
    rw [h8, ← map_cons μ n, lintegral_map h10 hT, lintegral_prod _ h15.aemeasurable]
    refine (lintegral_mono h12).trans ?_
    rw [lintegral_mul_const _ h11]
    refine (mul_le_mul' h9 le_rfl).trans (le_of_eq ?_)
    rw [← eexp_add]
    congr 1
    push_cast
    ring

/-! ### Tails -/

/-- **From exponential moments to tails:** let the mean of `exp (θ * X)` be at most
`exp (T * θ ^ 2)` for `|θ| ≤ 1`.  Then `|X|` is at least `s` with a probability of at most
`2 * exp (-(s ^ 2 / (4 * T)))`, for `0 ≤ s ≤ 2 * T`. -/
theorem measureReal_abs_ge_le_of_eexp [IsProbabilityMeasure μ] {X : S → ℝ} (hX : Measurable X)
    {T : ℝ} (hT : 0 < T) (h : ∀ θ : ℝ, |θ| ≤ 1 → ∫⁻ x, eexp (θ * X x) ∂μ ≤ eexp (T * θ ^ 2))
    {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ 2 * T) :
    μ.real {x | s ≤ |X x|} ≤ 2 * Real.exp (-(s ^ 2 / (4 * T))) := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = s / (2 * T) := ⟨_, rfl⟩
  have h2T : 0 < 2 * T := by linarith
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    exact div_nonneg hs h2T.le
  have hθ1 : |θ| ≤ 1 := by
    rw [abs_of_nonneg hθ0, hθ, div_le_one h2T]
    exact hsT
  have hsθ : s = θ * (2 * T) := (div_eq_iff h2T.ne').1 hθ.symm
  have hθs : -θ * s + T * θ ^ 2 = -(s ^ 2 / (4 * T)) := by
    have h4T : (0 : ℝ) < 4 * T := by linarith
    have h1 : s ^ 2 / (4 * T) = T * θ ^ 2 := by
      rw [div_eq_iff h4T.ne', hsθ]
      ring
    rw [h1, hsθ]
    ring
  have h1 : ∀ η : ℝ, |η| = θ → Integrable (fun x ↦ Real.exp (η * X x)) μ ∧
      ∫ x, Real.exp (η * X x) ∂μ ≤ Real.exp (T * θ ^ 2) := by
    intro η hη
    have h2 := h η (hη.trans_le ((le_abs_self θ).trans hθ1))
    have h3 : η ^ 2 = θ ^ 2 := by rw [← sq_abs, hη]
    rw [h3] at h2
    exact ⟨integrable_exp_of_eexp (hX.const_mul η) (ne_top_of_le_ne_top (eexp_ne_top _) h2),
      integral_exp_le (hX.const_mul η) h2⟩
  have h2 : μ.real {x | s ≤ X x} ≤ Real.exp (-(s ^ 2 / (4 * T))) := by
    obtain ⟨h3, h4⟩ := h1 θ (abs_of_nonneg hθ0)
    refine (ProbabilityTheory.measure_ge_le_exp_mul_mgf s hθ0 h3).trans ?_
    refine (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add, hθs]
  have h3 : μ.real {x | X x ≤ -s} ≤ Real.exp (-(s ^ 2 / (4 * T))) := by
    obtain ⟨h4, h5⟩ := h1 (-θ) (by rw [abs_neg, abs_of_nonneg hθ0])
    refine (ProbabilityTheory.measure_le_le_exp_mul_mgf (-s) (neg_nonpos.2 hθ0) h4).trans ?_
    refine (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add, ← hθs]
    congr 1
    ring
  have h4 : {x | s ≤ |X x|} ⊆ {x | s ≤ X x} ∪ {x | X x ≤ -s} := by
    intro x hx
    rcases le_abs.1 (show s ≤ |X x| from hx) with h5 | h5
    · exact Or.inl h5
    · have h6 : X x ≤ -s := by linarith
      exact Or.inr h6
  refine (measureReal_mono h4).trans ((measureReal_union_le _ _).trans ?_)
  linarith

end Space

end GroupApproximation.KExclusion.Price
