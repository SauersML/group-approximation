/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# States on commutative algebras, and averages over a countable group

This file prepares the proof that multiple ergodic averages of commuting actions converge for every
countable group (`BergelsonQuestion118.Averages.Step`).

* `State A`: a normalized positive functional on a commutative normed algebra `A`. The example to
  keep in mind is the integral on the bounded measurable functions of a probability space.
* `IsL2 s ι`: the map `ι : A → L` realizes the Hilbert space `L²(A, s)`.
* `ConvTo ν w F`: the averages of `w : Γ → L` over right translates of the measures `ν N` converge
  to `F`, uniformly over all translates.
* `Averaging ν`: the only two properties of the measures `ν N` that the proof uses. Random walks
  have them on every countable group (`BergelsonQuestion118.Averages.RandomWalk`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace GroupApproximation.MultipleAverages

universe u

lemma le_of_sq_le {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  le_of_not_gt fun hlt => by nlinarith

lemma clm_mul_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (S T : H →L[ℝ] H)
    (v : H) : (S * T) v = S (T v) :=
  rfl

/-! ### States and their Hilbert spaces -/

/-- A normalized positive functional on a commutative normed algebra, for which multiplication by
`a` has norm at most `‖a‖` on the Hilbert space of the functional. -/
structure State (A : Type u) [NormedCommRing A] [NormedAlgebra ℝ A] where
  /-- the functional -/
  τ : A →ₗ[ℝ] ℝ
  one : τ 1 = 1
  nonneg : ∀ a, 0 ≤ τ (a * a)
  bound : ∀ a b, τ (a * b * (a * b)) ≤ ‖a‖ ^ 2 * τ (b * b)

/-- `ι : A → L` realizes the Hilbert space `L²(A, s)`. -/
structure IsL2 {A : Type u} [NormedCommRing A] [NormedAlgebra ℝ A] (s : State A)
    {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℝ L] (ι : A →ₗ[ℝ] L) : Prop where
  dense : DenseRange ι
  inner_eq : ∀ a b, ⟪ι a, ι b⟫_ℝ = s.τ (a * b)

/-- A copy of `A` that forgets the norm. -/
def Bare (A : Type u) : Type u := A

instance (A : Type u) [NormedCommRing A] : AddCommGroup (Bare A) :=
  inferInstanceAs (AddCommGroup A)

instance (A : Type u) [NormedCommRing A] [NormedAlgebra ℝ A] : Module ℝ (Bare A) :=
  inferInstanceAs (Module ℝ A)

section L2

variable {A : Type u} [NormedCommRing A] [NormedAlgebra ℝ A] (s : State A)

/-- The bilinear form of a state. -/
def State.form (a b : A) : ℝ := s.τ (a * b)

lemma State.form_comm (a b : A) : s.form a b = s.form b a := by
  unfold State.form
  rw [mul_comm]

lemma State.form_add_left (a b c : A) : s.form (a + b) c = s.form a c + s.form b c := by
  unfold State.form
  rw [add_mul, map_add]

lemma State.form_smul_left (r : ℝ) (a b : A) : s.form (r • a) b = r * s.form a b := by
  unfold State.form
  rw [smul_mul_assoc, map_smul, smul_eq_mul]

/-- The form of a state as a (degenerate) inner product. -/
@[reducible]
def State.core : PreInnerProductSpace.Core ℝ (Bare A) where
  inner a b := s.form a b
  conj_inner_symm a b := (conj_trivial _).trans (s.form_comm b a)
  re_inner_nonneg a := by
    rw [RCLike.re_to_real]
    exact s.nonneg a
  add_left a b c := s.form_add_left a b c
  smul_left a b r := by
    rw [conj_trivial]
    exact s.form_smul_left r a b

/-- Every state has a Hilbert space. -/
theorem State.exists_isL2 :
    ∃ (L : Type u) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℝ L) (_ : CompleteSpace L)
      (ι : A →ₗ[ℝ] L), IsL2 s ι := by
  letI c := s.core
  letI : SeminormedAddCommGroup (Bare A) :=
    @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ (Bare A) _ _ _ c
  letI : InnerProductSpace ℝ (Bare A) := InnerProductSpace.ofCore c
  let ι : A →ₗ[ℝ] UniformSpace.Completion (Bare A) :=
    { toFun := fun a => ((show Bare A from a : Bare A) : UniformSpace.Completion (Bare A))
      map_add' := fun a b =>
        UniformSpace.Completion.coe_add (show Bare A from a) (show Bare A from b)
      map_smul' := fun r a => UniformSpace.Completion.coe_smul r (show Bare A from a) }
  refine ⟨UniformSpace.Completion (Bare A), inferInstance, inferInstance, inferInstance, ι, ?_, ?_⟩
  · exact UniformSpace.Completion.denseRange_coe (α := Bare A)
  · intro a b
    exact UniformSpace.Completion.inner_coe (𝕜 := ℝ) (show Bare A from a) (show Bare A from b)

variable {s}
variable {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℝ L] {ι : A →ₗ[ℝ] L}

lemma IsL2.norm_sq (hι : IsL2 s ι) (a : A) : ‖ι a‖ ^ 2 = s.τ (a * a) := by
  rw [← real_inner_self_eq_norm_sq, hι.inner_eq]

lemma IsL2.norm_mul_le (hι : IsL2 s ι) (a b : A) : ‖ι (a * b)‖ ≤ ‖a‖ * ‖ι b‖ := by
  refine le_of_sq_le (by positivity) ?_
  rw [hι.norm_sq, mul_pow, hι.norm_sq]
  exact s.bound a b

lemma IsL2.norm_one (hι : IsL2 s ι) : ‖ι 1‖ = 1 := by
  have h := hι.norm_sq 1
  rw [mul_one, s.one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

lemma IsL2.norm_le (hι : IsL2 s ι) (a : A) : ‖ι a‖ ≤ ‖a‖ := by
  have h := hι.norm_mul_le a 1
  rwa [mul_one, hι.norm_one, mul_one] at h

lemma IsL2.abs_le (hι : IsL2 s ι) (a : A) : |s.τ a| ≤ ‖a‖ := by
  have h := abs_real_inner_le_norm (ι 1) (ι a)
  rw [hι.inner_eq, one_mul, hι.norm_one, one_mul] at h
  exact h.trans (hι.norm_le a)

/-- Two continuous linear maps that agree on the image of `A` are equal. -/
lemma IsL2.clm_ext (hι : IsL2 s ι) {L' : Type*} [NormedAddCommGroup L'] [NormedSpace ℝ L']
    {S T : L →L[ℝ] L'} (h : ∀ a, S (ι a) = T (ι a)) : S = T :=
  DFunLike.coe_injective (hι.dense.equalizer S.continuous T.continuous (funext h))

/-- Two vectors with the same inner products with the image of `A` are equal. -/
lemma IsL2.vec_ext (hι : IsL2 s ι) {x y : L} (h : ∀ a, ⟪ι a, x⟫_ℝ = ⟪ι a, y⟫_ℝ) : x = y := by
  refine ext_inner_left ℝ fun v => ?_
  refine hι.dense.induction_on v (isClosed_eq ?_ ?_) h
  · exact continuous_id.inner continuous_const
  · exact continuous_id.inner continuous_const

/-- Multiplication by the elements of `A` on `L²`. -/
theorem IsL2.exists_mul [CompleteSpace L] (hι : IsL2 s ι) :
    ∃ m : A → (L →L[ℝ] L), (∀ a b, m a (ι b) = ι (a * b)) ∧ ∀ a v, ‖m a v‖ ≤ ‖a‖ * ‖v‖ := by
  refine ⟨fun a => (ι ∘ₗ LinearMap.mulLeft ℝ a).extendOfNorm ι, fun a b => ?_, fun a v => ?_⟩
  · exact LinearMap.extendOfNorm_eq hι.dense ⟨‖a‖, fun b => hι.norm_mul_le a b⟩ b
  · exact LinearMap.norm_extendOfNorm_apply_le hι.dense ‖a‖ (fun b => hι.norm_mul_le a b) v

/-- A group of automorphisms that preserve the state acts on `L²` by isometries. -/
theorem IsL2.exists_rep [CompleteSpace L] (hι : IsL2 s ι) {G : Type*} [Group G]
    (V : G →* (A →ₐ[ℝ] A)) (hV : ∀ g a, s.τ (V g a) = s.τ a) :
    ∃ π : G →* (L →L[ℝ] L), (∀ g a, π g (ι a) = ι (V g a)) ∧ ∀ g v, ‖π g v‖ = ‖v‖ := by
  have hn : ∀ g a, ‖ι (V g a)‖ = ‖ι a‖ := fun g a => by
    have h : ‖ι (V g a)‖ ^ 2 = ‖ι a‖ ^ 2 := by
      rw [hι.norm_sq, hι.norm_sq, ← map_mul, hV]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
  have hb : ∀ g, ∀ a, ‖(ι ∘ₗ (V g).toLinearMap) a‖ ≤ 1 * ‖ι a‖ := fun g a => by
    rw [one_mul]
    exact (hn g a).le
  have hT : ∀ g a, (ι ∘ₗ (V g).toLinearMap).extendOfNorm ι (ι a) = ι (V g a) := fun g a =>
    LinearMap.extendOfNorm_eq hι.dense ⟨1, hb g⟩ a
  refine ⟨{ toFun := fun g => (ι ∘ₗ (V g).toLinearMap).extendOfNorm ι
            map_one' := hι.clm_ext fun a => by rw [hT, map_one]; rfl
            map_mul' := fun g h => hι.clm_ext fun a => by
              rw [clm_mul_apply, hT, hT, hT, map_mul]; rfl }, hT, ?_⟩
  intro g v
  refine hι.dense.induction_on v (isClosed_eq ?_ continuous_norm) fun a => ?_
  · exact (ContinuousLinearMap.continuous _).norm
  · change ‖(ι ∘ₗ (V g).toLinearMap).extendOfNorm ι (ι a)‖ = ‖ι a‖
    rw [hT, hn]

end L2

/-! ### Integrals of bounded functions on a countable space -/

lemma integrable_of_bdd {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {E : Type*} [NormedAddCommGroup E] (ν : Measure α) [IsFiniteMeasure ν] {w : α → E} {C : ℝ}
    (hw : ∀ a, ‖w a‖ ≤ C) : Integrable w ν :=
  (integrable_const C).mono' AEStronglyMeasurable.of_discrete (ae_of_all _ hw)

lemma norm_integral_le_of_bdd {α : Type*} [MeasurableSpace α]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ν : Measure α) [IsProbabilityMeasure ν]
    {w : α → E} {C : ℝ} (hw : ∀ a, ‖w a‖ ≤ C) : ‖∫ a, w a ∂ν‖ ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ hw)
  simpa using h

/-- The square of the norm of a mean is at most the mean of the squares. -/
lemma sq_norm_integral_le {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ν : Measure α) [IsProbabilityMeasure ν]
    {w : α → E} {C : ℝ} (hw : ∀ a, ‖w a‖ ≤ C) : ‖∫ a, w a ∂ν‖ ^ 2 ≤ ∫ a, ‖w a‖ ^ 2 ∂ν := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ a, ‖w a‖ ∂ν := ⟨_, rfl⟩
  have i1 : Integrable (fun a => ‖w a‖) ν :=
    integrable_of_bdd ν (C := C) fun a => by rw [norm_norm]; exact hw a
  have i2 : Integrable (fun a => ‖w a‖ ^ 2) ν :=
    integrable_of_bdd ν (C := C ^ 2) fun a => by
      rw [norm_pow, norm_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (hw a) 2
  have i4 : Integrable (fun a => 2 * m * ‖w a‖) ν := i1.const_mul (2 * m)
  have i3 : Integrable (fun a => ‖w a‖ ^ 2 - 2 * m * ‖w a‖) ν := i2.sub i4
  have h0 : 0 ≤ ∫ a, (‖w a‖ - m) ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have h1 : ∫ a, (‖w a‖ - m) ^ 2 ∂ν = ∫ a, ‖w a‖ ^ 2 ∂ν - m ^ 2 := by
    have e : (fun a => (‖w a‖ - m) ^ 2) = fun a => (‖w a‖ ^ 2 - 2 * m * ‖w a‖) + m ^ 2 := by
      funext a
      ring
    rw [e, integral_add i3 (integrable_const _), integral_sub i2 i4, integral_const_mul, ← hm,
      integral_const]
    have hu : ν.real Set.univ = 1 := by simp
    rw [hu, one_smul]
    ring
  have h2 : ‖∫ a, w a ∂ν‖ ≤ m := hm ▸ norm_integral_le_integral_norm _
  have h3 : ‖∫ a, w a ∂ν‖ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  linarith

/-! ### Uniform convergence of averages -/

section Averages

variable {Γ : Type u} [Group Γ] [MeasurableSpace Γ]

/-- The averages of `w` over right translates, `∑ g, ν N g • w (h * g)`, converge to `F`, uniformly
in `h ∈ Γ`. -/
def ConvTo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ν : ℕ → Measure Γ) (w : Γ → E)
    (F : E) : Prop :=
  ∀ ε > 0, ∀ᶠ N in atTop, ∀ h, ‖(∫ g, w (h * g) ∂ν N) - F‖ ≤ ε

/-- The averages of `w` over right translates converge uniformly to a constant. -/
def Conv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ν : ℕ → Measure Γ) (w : Γ → E) :
    Prop :=
  ∃ F, ConvTo ν w F

variable {ν : ℕ → Measure Γ}

lemma convTo_const (hν : ∀ N, IsProbabilityMeasure (ν N)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (F : E) : ConvTo ν (fun _ => F) F := by
  intro ε hε
  refine Eventually.of_forall fun N h => ?_
  haveI := hν N
  simpa using hε.le

variable [Countable Γ] [MeasurableSingletonClass Γ]

lemma ConvTo.clm (hν : ∀ N, IsProbabilityMeasure (ν N)) {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [CompleteSpace E'] {w : Γ → E} {F : E} (hw : ∃ C, ∀ g, ‖w g‖ ≤ C) (h : ConvTo ν w F)
    (T : E →L[ℝ] E') : ConvTo ν (fun g => T (w g)) (T F) := by
  intro ε hε
  obtain ⟨C, hC⟩ := hw
  have hT : 0 < ‖T‖ + 1 := by positivity
  filter_upwards [h (ε / (‖T‖ + 1)) (by positivity)] with N hN x
  haveI := hν N
  rw [T.integral_comp_comm (integrable_of_bdd (ν N) fun g => hC (x * g)), ← map_sub]
  calc ‖T ((∫ g, w (x * g) ∂ν N) - F)‖ ≤ ‖T‖ * ‖(∫ g, w (x * g) ∂ν N) - F‖ := T.le_opNorm _
    _ ≤ ‖T‖ * (ε / (‖T‖ + 1)) := by gcongr; exact hN x
    _ ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ hT]
      nlinarith [norm_nonneg T]

lemma ConvTo.add (hν : ∀ N, IsProbabilityMeasure (ν N)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w w' : Γ → E} {F F' : E} (hw : ∃ C, ∀ g, ‖w g‖ ≤ C)
    (hw' : ∃ C, ∀ g, ‖w' g‖ ≤ C) (h : ConvTo ν w F) (h' : ConvTo ν w' F') :
    ConvTo ν (fun g => w g + w' g) (F + F') := by
  intro ε hε
  obtain ⟨C, hC⟩ := hw
  obtain ⟨C', hC'⟩ := hw'
  filter_upwards [h (ε / 2) (by positivity), h' (ε / 2) (by positivity)] with N h1 h2 x
  haveI := hν N
  rw [integral_add (integrable_of_bdd (ν N) fun g => hC (x * g))
    (integrable_of_bdd (ν N) fun g => hC' (x * g)), add_sub_add_comm]
  refine (norm_add_le _ _).trans ?_
  linarith [h1 x, h2 x]

lemma ConvTo.const_smul (hν : ∀ N, IsProbabilityMeasure (ν N)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {w : Γ → E} {F : E} (hw : ∃ C, ∀ g, ‖w g‖ ≤ C) (c : ℝ)
    (h : ConvTo ν w F) : ConvTo ν (fun g => c • w g) (c • F) :=
  h.clm hν hw (c • ContinuousLinearMap.id ℝ E)

lemma ConvTo.sum (hν : ∀ N, IsProbabilityMeasure (ν N)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {κ : Type*} (S : Finset κ) {w : κ → Γ → E} {F : κ → E}
    (hw : ∀ i, ∃ C, ∀ g, ‖w i g‖ ≤ C) (h : ∀ i, ConvTo ν (w i) (F i)) :
    ConvTo ν (fun g => ∑ i ∈ S, w i g) (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact convTo_const hν 0
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    refine ConvTo.add hν (hw a) ?_ (h a) ih
    choose C hC using hw
    exact ⟨∑ i ∈ S, C i, fun g => norm_sum_le_of_le _ fun i _ => hC i g⟩

/-- A function that can be approximated uniformly by functions whose averages converge has the same
property. -/
theorem conv_of_approx (hν : ∀ N, IsProbabilityMeasure (ν N)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {w : Γ → E} (hw : ∃ C, ∀ g, ‖w g‖ ≤ C)
    (H : ∀ δ > 0, ∃ w' : Γ → E, (∃ C, ∀ g, ‖w' g‖ ≤ C) ∧ Conv ν w' ∧ ∀ g, ‖w g - w' g‖ ≤ δ) :
    Conv ν w := by
  obtain ⟨C, hC⟩ := hw
  choose w' hb hc hd using fun n : ℕ => H (1 / ((n : ℝ) + 1)) (by positivity)
  choose F hF using hc
  choose C' hC' using hb
  -- the averages of `w` and of its approximations are close
  have hclose : ∀ n N x, ‖(∫ g, w (x * g) ∂ν N) - ∫ g, w' n (x * g) ∂ν N‖ ≤ 1 / ((n : ℝ) + 1) := by
    intro n N x
    haveI := hν N
    rw [← integral_sub (integrable_of_bdd (ν N) fun g => hC (x * g))
      (integrable_of_bdd (ν N) fun g => hC' n (x * g))]
    exact norm_integral_le_of_bdd (ν N) fun g => hd n (x * g)
  have key : ∀ n m, ‖F n - F m‖ ≤ 1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by
    intro n m
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, h1, h2⟩ := ((hF n (ε / 2) (by positivity)).and (hF m (ε / 2) (by positivity))).exists
    have e : F n - F m = -((∫ g, w' n (1 * g) ∂ν N) - F n)
        + (-((∫ g, w (1 * g) ∂ν N) - ∫ g, w' n (1 * g) ∂ν N)
        + (((∫ g, w (1 * g) ∂ν N) - ∫ g, w' m (1 * g) ∂ν N)
        + ((∫ g, w' m (1 * g) ∂ν N) - F m))) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have t1 := norm_add_le (-((∫ g, w (1 * g) ∂ν N) - ∫ g, w' n (1 * g) ∂ν N))
      (((∫ g, w (1 * g) ∂ν N) - ∫ g, w' m (1 * g) ∂ν N) + ((∫ g, w' m (1 * g) ∂ν N) - F m))
    have t2 := norm_add_le ((∫ g, w (1 * g) ∂ν N) - ∫ g, w' m (1 * g) ∂ν N)
      ((∫ g, w' m (1 * g) ∂ν N) - F m)
    rw [norm_neg] at t1 ⊢
    linarith [h1 1, h2 1, hclose n N 1, hclose m N 1]
  have hto : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcau : CauchySeq F := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1)) ?_
      (by simpa using hto.add hto)
    intro n m N hn hm
    rw [dist_eq_norm]
    refine (key n m).trans (add_le_add ?_ ?_)
    · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨G, fun ε hε => ?_⟩
  have h1 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ε / 3 := hto.eventually_lt_const (by positivity)
  have h2 : ∀ᶠ n in atTop, ‖F n - G‖ < ε / 3 := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hG).eventually_lt_const
      (show (0 : ℝ) < ε / 3 by positivity)
    exact this
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  filter_upwards [hF n (ε / 3) (by positivity)] with N hN x
  have e : (∫ g, w (x * g) ∂ν N) - G = ((∫ g, w (x * g) ∂ν N) - ∫ g, w' n (x * g) ∂ν N)
      + (((∫ g, w' n (x * g) ∂ν N) - F n) + (F n - G)) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have t := norm_add_le ((∫ g, w' n (x * g) ∂ν N) - F n) (F n - G)
  linarith [hN x, hclose n N x]

/-! ### The two properties of the averaging measures -/

/-- A sequence of probability measures on `Γ` along which averages of unitary representations tend
to 0 on the complement of the invariant vectors, by finite sums `∑ b ∈ S, β b • π b` which the
measures `ν N` absorb from the right for large `N`. -/
structure Averaging (ν : ℕ → Measure Γ) : Prop where
  prob : ∀ N, IsProbabilityMeasure (ν N)
  absorb : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (π : Γ →* (H →L[ℝ] H)), (∀ g v, ‖π g v‖ = ‖v‖) → ∀ ζ : H,
    (∀ η, (∀ g, π g η = η) → ⟪ζ, η⟫_ℝ = 0) → ∀ δ > 0, ∃ (S : Finset Γ) (β : Γ → ℝ),
      ‖∑ b ∈ S, β b • π b ζ‖ ≤ δ ∧ ∀ᶠ N in atTop, ∀ φ : Γ → ℝ, (∀ g, |φ g| ≤ 1) →
        |(∫ g, φ g ∂ν N) - ∫ g, ∑ b ∈ S, β b * φ (g * b) ∂ν N| ≤ δ

/-- The absorption property for functions with values in a Hilbert space. -/
lemma absorb_vec {m : Measure Γ} [IsProbabilityMeasure m] {S : Finset Γ} {β : Γ → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ)
    (H : ∀ φ : Γ → ℝ, (∀ g, |φ g| ≤ 1) →
      |(∫ g, φ g ∂m) - ∫ g, ∑ b ∈ S, β b * φ (g * b) ∂m| ≤ δ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {w : Γ → E} {C : ℝ} (hC : 0 < C) (hw : ∀ g, ‖w g‖ ≤ C) (h : Γ) :
    ‖(∫ g, w (h * g) ∂m) - ∫ g, ∑ b ∈ S, β b • w (h * (g * b)) ∂m‖ ≤ δ * C := by
  obtain ⟨d, hd⟩ : ∃ d, d = (∫ g, w (h * g) ∂m) - ∫ g, ∑ b ∈ S, β b • w (h * (g * b)) ∂m :=
    ⟨_, rfl⟩
  rw [← hd]
  rcases eq_or_ne d 0 with h0 | h0
  · rw [h0, norm_zero]
    positivity
  have hdpos : 0 < ‖d‖ := norm_pos_iff.2 h0
  have i1 : Integrable (fun g => w (h * g)) m := integrable_of_bdd m fun g => hw (h * g)
  have i2 : Integrable (fun g => ∑ b ∈ S, β b • w (h * (g * b))) m := by
    refine integrable_of_bdd m (C := ∑ b ∈ S, |β b| * C) fun g => norm_sum_le_of_le _ fun b _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
    exact hw _
  have key := H (fun g => (‖d‖ * C)⁻¹ * ⟪d, w (h * g)⟫_ℝ) fun g => by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (‖d‖ * C)⁻¹), inv_mul_le_iff₀ (by positivity),
      mul_one]
    refine (abs_real_inner_le_norm _ _).trans ?_
    gcongr
    exact hw _
  have e2 : ∀ g, ∑ b ∈ S, β b * ((‖d‖ * C)⁻¹ * ⟪d, w (h * (g * b))⟫_ℝ)
      = (‖d‖ * C)⁻¹ * ⟪d, ∑ b ∈ S, β b • w (h * (g * b))⟫_ℝ := fun g => by
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [inner_smul_right]
    ring
  simp only [e2] at key
  rw [integral_const_mul, integral_const_mul, integral_inner i1, integral_inner i2, ← mul_sub,
    ← inner_sub_right, ← hd, real_inner_self_eq_norm_sq, abs_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity)] at key
  have : ‖d‖ * ‖d‖ ≤ ‖d‖ * (δ * C) := by nlinarith
  exact le_of_mul_le_mul_left this hdpos

end Averages

end GroupApproximation.MultipleAverages
