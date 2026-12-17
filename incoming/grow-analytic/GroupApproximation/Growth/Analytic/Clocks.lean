import GroupApproximation.Growth.Analytic.Chains
import GroupApproximation.Growth.Analytic.Energy
import GroupApproximation.Growth.Rings.Semigroup

/-!
# Rules driven by Poisson clocks as operators on square summable functions

Let a rule `R` with finitely many Poisson clocks leave the counting measure on its states invariant,
in the form that it has an adjoint `R'` for this measure.

* `exists_generator`: the generator is a bounded operator `Q` on `ℓ²`.  The real part of `⟨G, Q G⟩`
  is minus half the sum of `rate (x → y) * |G y - G x| ^ 2`.  The operator `exp (t Q)` is the
  semigroup `R.semi t` that is defined with the clocks.
* `energy_of_chains`: if every move of a family is a chain of moves of `R`, then this energy is
  at least a constant times the sum of the squared differences along the family.
* `exists_multiply`: multiplication by a bounded function, for correlations at several times.
* `restrict`, `isAdjoint_restrict`, `semi_restrict`: a measure that is constant on a set of states
  which the clocks do not leave, and zero outside, is the counting measure for the rule on that set.
-/

set_option autoImplicit false

open Finset
open scoped Nat

namespace GroupApproximation.Growth.Rings

open Analytic

variable {Ω I I' : Type*}

/-! ### The rule on a smaller set of states -/

/-- The rule on a set of states that no ring leaves. -/
def restrict (R : Rings Ω I) (S : Set Ω) (hS : ∀ i, ∀ x ∈ S, R.move i x ∈ S) : Rings S I where
  rate := R.rate
  move i x := ⟨R.move i x, hS i x x.2⟩

theorem coe_run_restrict (R : Rings Ω I) (S : Set Ω) (hS : ∀ i, ∀ x ∈ S, R.move i x ∈ S) (x : S)
    (l : List I) : ((R.restrict S hS).run x l : Ω) = R.run x l := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => exact ih ⟨R.move i x, hS i x x.2⟩

variable [Fintype I] [Fintype I']

/-- The semigroup of the rule on the smaller set. -/
theorem semi_restrict (R : Rings Ω I) (S : Set Ω) (hS : ∀ i, ∀ x ∈ S, R.move i x ∈ S) (t : ℝ)
    (f : Ω → ℝ) (x : S) : (R.restrict S hS).semi t (fun y ↦ f y) x = R.semi t f x :=
  tsum_congr fun l ↦ congrArg (fun y ↦ R.weight t l * f y) (R.coe_run_restrict S hS x l)

theorem jump_restrict (R : Rings Ω I) (S : Set Ω) (hS : ∀ i, ∀ x ∈ S, R.move i x ∈ S) (x y : S) :
    (R.restrict S hS).jump x y = R.jump x y := by
  unfold jump
  exact sum_congr rfl fun i _ ↦ if_congr Subtype.ext_iff rfl rfl

theorem leave_restrict (R : Rings Ω I) (S : Set Ω) (hS : ∀ i, ∀ x ∈ S, R.move i x ∈ S) (x : S) :
    (R.restrict S hS).leave x = R.leave x := by
  unfold leave
  exact sum_congr rfl fun i _ ↦ if_congr Subtype.ext_iff rfl rfl

/-- A measure that is constant on the smaller set becomes the counting measure. -/
theorem isAdjoint_restrict {R : Rings Ω I} {R' : Rings Ω I'} {μ : Ω → ℝ} {w : ℝ}
    (h : IsAdjoint μ R R' 0) (S : Set Ω) (hw : w ≠ 0) (hμ : ∀ x ∈ S, μ x = w)
    (hS : ∀ i, ∀ x ∈ S, R.move i x ∈ S) (hS' : ∀ i, ∀ x ∈ S, R'.move i x ∈ S) :
    IsAdjoint (fun _ ↦ 1) (R.restrict S hS) (R'.restrict S hS') 0 where
  jump_eq x y hxy := by
    have h1 := h.jump_eq x y fun e ↦ hxy (Subtype.ext e)
    rw [hμ x x.2, hμ y y.2] at h1
    have h2 : R.jump x y = R'.jump y x := mul_left_cancel₀ hw h1
    rw [jump_restrict, jump_restrict, h2]
  leave_eq x := by
    have h1 := h.leave_eq x
    rw [hμ x x.2] at h1
    have h2 : R'.leave x = R.leave x + 0 := mul_left_cancel₀ hw h1
    rw [leave_restrict, leave_restrict, h2]

/-! ### The kernel of the generator -/

open Classical in
/-- The kernel of the generator: the rate of the jumps from `x` to `y`, and on the diagonal minus
the rate at which the state is left. -/
noncomputable def kernel (R : Rings Ω I) (x y : Ω) : ℝ :=
  ∑ i, R.rate i * ((if R.move i x = y then 1 else 0) - if x = y then 1 else 0)

theorem kernel_of_ne (R : Rings Ω I) {x y : Ω} (h : x ≠ y) : R.kernel x y = R.jump x y := by
  unfold kernel jump
  refine sum_congr rfl fun i _ ↦ ?_
  rw [if_neg h, sub_zero, mul_ite, mul_one, mul_zero]

theorem kernel_self (R : Rings Ω I) (x : Ω) : R.kernel x x = -R.leave x := by
  unfold kernel leave
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [if_pos rfl]
  split_ifs
  · ring
  · ring

theorem kernel_adjoint {R : Rings Ω I} {R' : Rings Ω I'} (h : IsAdjoint (fun _ ↦ 1) R R' 0)
    (x y : Ω) : R.kernel x y = R'.kernel y x := by
  by_cases e : x = y
  · subst e
    have h1 : 1 * R'.leave x = 1 * (R.leave x + 0) := h.leave_eq x
    rw [one_mul, one_mul, add_zero] at h1
    rw [kernel_self, kernel_self, h1]
  · have h1 : 1 * R.jump x y = 1 * R'.jump y x := h.jump_eq x y e
    rw [one_mul, one_mul] at h1
    rw [kernel_of_ne R e, kernel_of_ne R' (Ne.symm e), h1]

open Classical in
theorem hasSum_indicator (a : Ω) : HasSum (fun y ↦ if a = y then (1 : ℝ) else 0) 1 := by
  have h : HasSum (fun y ↦ if a = y then (1 : ℝ) else 0) (if a = a then (1 : ℝ) else 0) :=
    hasSum_single a fun y hy ↦ if_neg (Ne.symm hy)
  rwa [if_pos rfl] at h

/-- The rows of the kernel sum to zero. -/
theorem hasSum_kernel (R : Rings Ω I) (x : Ω) : HasSum (fun y ↦ R.kernel x y) 0 := by
  have h : HasSum (fun y ↦ R.kernel x y) (∑ i, R.rate i * (1 - 1)) :=
    hasSum_sum fun i _ ↦
      ((hasSum_indicator (R.move i x)).sub (hasSum_indicator x)).mul_left (R.rate i)
  simpa only [sub_self, mul_zero, sum_const_zero] using h

open Classical in
/-- The rows of the kernel are absolutely summable. -/
theorem tsum_abs_kernel_le (R : Rings Ω I) (x : Ω) : ∑' y, |R.kernel x y| ≤ 2 * R.absTotal := by
  have h : HasSum (fun y ↦ ∑ i, |R.rate i| * ((if R.move i x = y then (1 : ℝ) else 0) +
      if x = y then (1 : ℝ) else 0)) (∑ i, |R.rate i| * (1 + 1)) :=
    hasSum_sum fun i _ ↦
      ((hasSum_indicator (R.move i x)).add (hasSum_indicator x)).mul_left |R.rate i|
  have hle : ∀ y, |R.kernel x y| ≤ ∑ i, |R.rate i| *
      ((if R.move i x = y then (1 : ℝ) else 0) + if x = y then (1 : ℝ) else 0) := by
    intro y
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    split_ifs <;> norm_num
  have h1 := hasSum_le hle (R.hasSum_kernel x).summable.abs.hasSum h
  rw [← sum_mul] at h1
  unfold absTotal
  linarith

/-- The kernel is balanced. -/
theorem balanced_kernel {R : Rings Ω I} {R' : Rings Ω I'} (h : IsAdjoint (fun _ ↦ 1) R R' 0) :
    Balanced R.kernel (2 * R.absTotal + 2 * R'.absTotal + 1) := by
  have h1 := R.absTotal_nonneg
  have h2 := R'.absTotal_nonneg
  have e : ∀ y, (fun x ↦ R.kernel x y) = fun x ↦ R'.kernel y x := fun y ↦
    funext fun x ↦ kernel_adjoint h x y
  refine ⟨by linarith, R.hasSum_kernel, fun y ↦ ?_, fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [e y]
    exact R'.hasSum_kernel y
  · linarith [R.tsum_abs_kernel_le x]
  · have h3 : ∑' x, |R.kernel x y| = ∑' x, |R'.kernel y x| :=
      tsum_congr fun x ↦ by rw [kernel_adjoint h x y]
    linarith [R'.tsum_abs_kernel_le y]

theorem ofReal_ite_sub_mul (r : ℝ) (P Q : Prop) [Decidable P] [Decidable Q] (z : ℂ) :
    ((r * ((if P then 1 else 0) - if Q then 1 else 0) : ℝ) : ℂ) * z =
      r * ((if P then z else 0) - if Q then z else 0) := by
  split_ifs <;> push_cast <;> ring

open Classical in
/-- The kernel applied to a function is the generator. -/
theorem hasSum_kernel_mul (R : Rings Ω I) (x : Ω) (G : Ω → ℂ) :
    HasSum (fun y ↦ (R.kernel x y : ℂ) * G y)
      (∑ i, (R.rate i : ℂ) * (G (R.move i x) - G x)) := by
  have h1 : ∀ a : Ω, HasSum (fun y ↦ if a = y then G y else 0) (G a) := by
    intro a
    have h : HasSum (fun y ↦ if a = y then G y else 0) (if a = a then G a else 0) :=
      hasSum_single a fun y hy ↦ if_neg (Ne.symm hy)
    rwa [if_pos rfl] at h
  have h2 : HasSum (fun y ↦ ∑ i, (R.rate i : ℂ) * ((if R.move i x = y then G y else 0) -
      if x = y then G y else 0)) (∑ i, (R.rate i : ℂ) * (G (R.move i x) - G x)) :=
    hasSum_sum fun i _ ↦ ((h1 (R.move i x)).sub (h1 x)).mul_left (R.rate i : ℂ)
  have e : (fun y ↦ (R.kernel x y : ℂ) * G y) = fun y ↦ ∑ i, (R.rate i : ℂ) *
      ((if R.move i x = y then G y else 0) - if x = y then G y else 0) := by
    funext y
    unfold kernel
    rw [Complex.ofReal_sum, sum_mul]
    exact sum_congr rfl fun i _ ↦ ofReal_ite_sub_mul _ _ _ _
  rw [e]
  exact h2

/-! ### The operator -/

/-- The value at a state, as a continuous linear functional. -/
noncomputable def coord (x : Ω) : lp (fun _ : Ω ↦ ℂ) 2 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun G ↦ G x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } 1 fun G ↦ by
    rw [one_mul]
    exact lp.norm_apply_le_norm (by norm_num) G x

/-- If a bounded operator acts as the generator, its exponential acts as the semigroup. -/
theorem exp_apply_eq_semi {R : Rings Ω I} {Q : lp (fun _ : Ω ↦ ℂ) 2 →L[ℂ] lp (fun _ : Ω ↦ ℂ) 2}
    (hQ : ∀ G x, Q G x = ∑ i, (R.rate i : ℂ) * (G (R.move i x) - G x)) (t : ℝ)
    {G : lp (fun _ : Ω ↦ ℂ) 2} {g : Ω → ℝ} (hg : ∀ x, G x = (g x : ℂ)) (x : Ω) :
    NormedSpace.exp ((t : ℂ) • Q) G x = (R.semi t g x : ℂ) := by
  have hb : R.Tame g := by
    refine tame_of_bounded (M := ‖G‖) fun y ↦ ?_
    have h1 : ‖G y‖ ≤ ‖G‖ := lp.norm_apply_le_norm (by norm_num) G y
    rwa [hg y, Complex.norm_real, Real.norm_eq_abs] at h1
  have hpow : ∀ (n : ℕ) (y : Ω), (Q ^ n) G y = (((R.gen ^ n) g y : ℝ) : ℂ) := by
    intro n
    induction n with
    | zero =>
      intro y
      rw [pow_zero, pow_zero]
      exact hg y
    | succ n ih =>
      intro y
      rw [pow_succ', pow_succ']
      change Q ((Q ^ n) G) y = ((R.gen ((R.gen ^ n) g) y : ℝ) : ℂ)
      rw [hQ, gen_apply, Complex.ofReal_sum]
      exact sum_congr rfl fun i _ ↦ by rw [ih, ih, Complex.ofReal_mul, Complex.ofReal_sub]
  have h1 := (coord x).hasSum ((ContinuousLinearMap.apply ℂ (lp (fun _ : Ω ↦ ℂ) 2) G).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • Q)))
  have h2 : HasSum (fun n : ℕ ↦ ((t ^ n / (n ! : ℝ) * (R.gen ^ n) g x : ℝ) : ℂ))
      (NormedSpace.exp ((t : ℂ) • Q) G x) := by
    have e : (fun n : ℕ ↦ ((t ^ n / (n ! : ℝ) * (R.gen ^ n) g x : ℝ) : ℂ)) = fun n : ℕ ↦
        coord x (ContinuousLinearMap.apply ℂ (lp (fun _ : Ω ↦ ℂ) 2) G
          (((n ! : ℂ)⁻¹) • ((t : ℂ) • Q) ^ n)) := by
      funext n
      rw [smul_pow]
      change _ = (n ! : ℂ)⁻¹ * ((t : ℂ) ^ n * (Q ^ n) G x)
      rw [hpow, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
      ring
    rw [e]
    exact h1
  have h3 : HasSum (fun n : ℕ ↦ ((t ^ n / (n ! : ℝ) * (R.gen ^ n) g x : ℝ) : ℂ))
      ((R.semi t g x : ℝ) : ℂ) := Complex.ofRealCLM.hasSum (hasSum_semi hb t x)
  exact h2.unique h3

/-- **The generator on `ℓ²`.** -/
theorem exists_generator {R : Rings Ω I} {R' : Rings Ω I'} (h : IsAdjoint (fun _ ↦ 1) R R' 0) :
    ∃ Q : lp (fun _ : Ω ↦ ℂ) 2 →L[ℂ] lp (fun _ : Ω ↦ ℂ) 2,
      (∀ G x, Q G x = ∑ i, (R.rate i : ℂ) * (G (R.move i x) - G x)) ∧
      (∀ G, Summable (fun p : Ω × Ω ↦ R.kernel p.1 p.2 * ‖G p.2 - G p.1‖ ^ 2) ∧
        (inner ℂ G (Q G)).re =
          -(1 / 2 * ∑' p : Ω × Ω, R.kernel p.1 p.2 * ‖G p.2 - G p.1‖ ^ 2)) ∧
      ∀ (t : ℝ) (G : lp (fun _ : Ω ↦ ℂ) 2) (g : Ω → ℝ), (∀ x, G x = (g x : ℂ)) →
        ∀ x, NormedSpace.exp ((t : ℂ) • Q) G x = (R.semi t g x : ℂ) := by
  obtain ⟨Q, -, hQ, hE⟩ := (balanced_kernel h).exists_operator
  have hQ' : ∀ G x, Q G x = ∑ i, (R.rate i : ℂ) * (G (R.move i x) - G x) := fun G x ↦
    (hQ G x).trans (R.hasSum_kernel_mul x G).tsum_eq
  exact ⟨Q, hQ', hE, fun t G g hg x ↦ exp_apply_eq_semi hQ' t hg x⟩

/-- **A lower bound for the energy.**  Let the rates be nonnegative, and let `γ e 0, …, γ e n` be
chains of states in which each step stays or has a symmetrised rate of at least `ε`, and in which
each pair of different states is step number `i` of at most `m` chains.  Then the energy is at least
`ε / (2 n ^ 2 m)` times the sum over `e` of `|G (γ e n) - G (γ e 0)| ^ 2`. -/
theorem energy_of_chains {R : Rings Ω I} (hR : R.Nonneg) {E : Type*} {ε : ℝ} {n m : ℕ}
    {γ : E → ℕ → Ω} (hε : 0 < ε) (hn : 0 < n) (hm0 : 0 < m)
    (hγ : ∀ e, ∀ i < n, γ e i = γ e (i + 1) ∨
      ε ≤ (R.jump (γ e i) (γ e (i + 1)) + R.jump (γ e (i + 1)) (γ e i)) / 2)
    (hm : ∀ i < n, ∀ x y, x ≠ y → ∀ s : Finset E,
      (∀ e ∈ s, γ e i = x ∧ γ e (i + 1) = y) → s.card ≤ m)
    {G : Ω → ℂ} (hG : Summable fun p : Ω × Ω ↦ R.kernel p.1 p.2 * ‖G p.2 - G p.1‖ ^ 2) :
    ε / (2 * (n : ℝ) ^ 2 * m) * ∑' e, ‖G (γ e n) - G (γ e 0)‖ ^ 2 ≤
      1 / 2 * ∑' p : Ω × Ω, R.kernel p.1 p.2 * ‖G p.2 - G p.1‖ ^ 2 := by
  have hr : ∀ x y, x ≠ y → 0 ≤ R.kernel x y := by
    intro x y hxy
    rw [kernel_of_ne R hxy]
    unfold jump
    refine sum_nonneg fun i _ ↦ ?_
    split_ifs
    · exact hR i
    · exact le_rfl
  have hγ' : ∀ e, ∀ i < n, γ e i = γ e (i + 1) ∨
      ε ≤ (R.kernel (γ e i) (γ e (i + 1)) + R.kernel (γ e (i + 1)) (γ e i)) / 2 := by
    intro e i hi
    by_cases h1 : γ e i = γ e (i + 1)
    · exact Or.inl h1
    · rw [kernel_of_ne R h1, kernel_of_ne R (Ne.symm h1)]
      exact hγ e i hi
  have h1 : ε * ∑' e, ‖G (γ e n) - G (γ e 0)‖ ^ 2 ≤
      (n : ℝ) ^ 2 * m * ∑' p : Ω × Ω, R.kernel p.1 p.2 * ‖G p.2 - G p.1‖ ^ 2 :=
    (chain_comparison hr hε hγ' hm hG).2
  have hc : 0 < 2 * (n : ℝ) ^ 2 * m := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hc]
  linarith

/-- Multiplication by a bounded function is a bounded operator on `ℓ²`. -/
theorem exists_multiply (F : Ω → ℝ) {C : ℝ} (hC : 0 ≤ C) (hF : ∀ x, |F x| ≤ C) :
    ∃ M : lp (fun _ : Ω ↦ ℂ) 2 →L[ℂ] lp (fun _ : Ω ↦ ℂ) 2, ‖M‖ ≤ C ∧
      ∀ G x, M G x = (F x : ℂ) * G x := by
  have h1 : ∀ (G : lp (fun _ : Ω ↦ ℂ) 2) (x : Ω),
      ‖(F x : ℂ) * G x‖ ^ 2 ≤ C ^ 2 * ‖G x‖ ^ 2 := by
    intro G x
    rw [norm_ofReal_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hF x) 2) (sq_nonneg _)
  have h2 : ∀ G : lp (fun _ : Ω ↦ ℂ) 2, Summable fun x ↦ ‖(F x : ℂ) * G x‖ ^ 2 := fun G ↦
    Summable.of_nonneg_of_le (fun x ↦ sq_nonneg _) (h1 G) ((summable_norm_sq G).mul_left (C ^ 2))
  have h3 : ∀ G : lp (fun _ : Ω ↦ ℂ) 2, Memℓp (fun x ↦ (F x : ℂ) * G x) 2 := by
    intro G
    refine memℓp_gen ?_
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using h2 G
  let L : lp (fun _ : Ω ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : Ω ↦ ℂ) 2 :=
    { toFun := fun G ↦ ⟨fun x ↦ (F x : ℂ) * G x, h3 G⟩
      map_add' := fun G G' ↦ lp.ext (funext fun x ↦ mul_add (F x : ℂ) (G x) (G' x))
      map_smul' := fun a G ↦ lp.ext (funext fun x ↦ mul_left_comm (F x : ℂ) a (G x)) }
  have h4 : ∀ G, ‖L G‖ ≤ C * ‖G‖ := by
    intro G
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).1 ?_
    calc ‖L G‖ ^ 2 = ∑' x, ‖(F x : ℂ) * G x‖ ^ 2 := norm_sq_eq_tsum (L G)
      _ ≤ ∑' x, C ^ 2 * ‖G x‖ ^ 2 :=
        Summable.tsum_le_tsum (h1 G) (h2 G) ((summable_norm_sq G).mul_left (C ^ 2))
      _ = C ^ 2 * ∑' x, ‖G x‖ ^ 2 := tsum_mul_left
      _ = (C * ‖G‖) ^ 2 := by rw [mul_pow, norm_sq_eq_tsum G]
  exact ⟨L.mkContinuous C h4, LinearMap.mkContinuous_norm_le _ hC _, fun G x ↦ rfl⟩

end GroupApproximation.Growth.Rings
