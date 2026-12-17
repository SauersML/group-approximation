/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BergelsonQuestion118.Averages.RandomWalk
public import BergelsonQuestion118.Averages.Step
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Multiple ergodic averages converge for every countable group

Let `Γ` be a countable group and `T 0, ..., T (k - 1)` commuting measure-preserving actions of `Γ`
on a probability space `(X, μ)`. Write `(T^g f)(x) = f (g⁻¹ x)`, and for bounded measurable real
functions `f 0, ..., f (k - 1)` let

  `u g = T₀^g (f 0) · T₀^g T₁^g (f 1) · ⋯ · T₀^g ⋯ T_{k-1}^g (f (k - 1))`.

`multiple_averages_converge`: there is a function `F ∈ L²(X, μ)` such that, for every probability
measure `κ` on `Γ` whose support generates `Γ` as a group, the average over `m = 0, ..., N` of the
expected value of `u (h g₁ g₂ ⋯ g_m)`, where `g₁, g₂, ...` are independent with law `κ`, converges
to `F` in `L²(X, μ)` for `N → ∞`, uniformly in `h ∈ Γ`. There is always such a `κ`
(`exists_generating_measure`). Nothing is said here about averages along a single path of the walk.

There is no assumption on `Γ`, except that it is countable. `Γ` and `X` lie in the same universe;
this is no restriction, since `Γ` is countable. For amenable groups and averages over Følner
sequences the theorem is due to P. Zorin-Kranich (arXiv:1111.7292, Theorem 1.1(2)). T. Austin gave
a second proof, together with recurrence (arXiv:1309.4315). For two actions it is due to
V. Bergelson, R. McCutcheon and Q. Zhang (1997).

These authors write `f (g x)` where we write `f (g⁻¹ x)`. The averages of their products along a
random walk are the case `h = 1` of the theorem for the law of the inverses of the steps, and the
limit `F` is the same.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped InnerProductSpace BoundedContinuousFunction ENNReal

noncomputable section

namespace GroupApproximation.MultipleAverages

universe u

section Statement

variable {Γ : Type u} [Group Γ] {X : Type u}

/-- Actions `T 0, T 1, ...` of `Γ` on a measure space that preserve the measure and commute with
each other. (The maps of one and the same action need not commute.) -/
structure CommutingActions [MeasurableSpace X] (μ : Measure X) (T : ℕ → Γ → X → X) : Prop where
  one : ∀ i x, T i 1 x = x
  mul : ∀ i g h x, T i (g * h) x = T i g (T i h x)
  preserves : ∀ i g, MeasurePreserving (T i g) μ μ
  comm : ∀ i j, i ≠ j → ∀ g h x, T i g (T j h x) = T j h (T i g x)

/-- `partialProd T j g x = T 0 g (T 1 g (⋯ (T (j - 1) g x)))`. -/
def partialProd (T : ℕ → Γ → X → X) : ℕ → Γ → X → X
  | 0, _, x => x
  | j + 1, g, x => partialProd T j g (T j g x)

end Statement

/-! ### The algebra of bounded measurable functions -/

section Algebra

/-- `X` with the discrete topology. It serves only to speak of the algebra of bounded functions. -/
def Disc (X : Type u) : Type u := X

instance (X : Type u) : TopologicalSpace (Disc X) := ⊥

instance (X : Type u) : DiscreteTopology (Disc X) := ⟨rfl⟩

variable (X : Type u) [MeasurableSpace X]

/-- The bounded measurable real functions on `X`, as a subalgebra of all bounded functions. -/
def bmAlg : Subalgebra ℝ (Disc X →ᵇ ℝ) where
  carrier := {f | Measurable fun x : X => f x}
  mul_mem' := fun {f g} (hf : Measurable fun x : X => f x) (hg : Measurable fun x : X => g x) =>
    show Measurable fun x : X => f x * g x from hf.mul hg
  add_mem' := fun {f g} (hf : Measurable fun x : X => f x) (hg : Measurable fun x : X => g x) =>
    show Measurable fun x : X => f x + g x from hf.add hg
  algebraMap_mem' := fun r =>
    show Measurable fun x : X => (algebraMap ℝ (Disc X →ᵇ ℝ) r) x from
      measurable_const' fun _ _ => rfl

/-- The type of the bounded measurable real functions on `X`. -/
abbrev BM : Type u := bmAlg X

variable {X}

/-- The function itself. -/
def BM.ev (f : BM X) (x : X) : ℝ := (f : Disc X →ᵇ ℝ) x

/-- A bounded measurable function as an element of `BM X`. -/
def BM.mk (f : X → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) : BM X :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (α := Disc X) f
      continuous_of_discreteTopology C hC,
    show Measurable fun x : X => f x from hf⟩

@[simp]
lemma BM.ev_mk (f : X → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) (x : X) :
    (BM.mk f hf C hC).ev x = f x := rfl

lemma BM.measurable_ev (f : BM X) : Measurable f.ev := f.2

lemma BM.norm_ev_le (f : BM X) (x : X) : ‖f.ev x‖ ≤ ‖f‖ :=
  BoundedContinuousFunction.norm_coe_le_norm (f : Disc X →ᵇ ℝ) x

lemma BM.zero_le_norm (f : BM X) : 0 ≤ ‖f‖ := by
  have h := norm_nonneg (f : Disc X →ᵇ ℝ)
  exact h

lemma BM.ext {f g : BM X} (h : ∀ x, f.ev x = g.ev x) : f = g :=
  Subtype.ext (BoundedContinuousFunction.ext h)

lemma BM.ev_mul (f g : BM X) (x : X) : (f * g).ev x = f.ev x * g.ev x := rfl

lemma BM.ev_add (f g : BM X) (x : X) : (f + g).ev x = f.ev x + g.ev x := rfl

lemma BM.ev_smul (c : ℝ) (f : BM X) (x : X) : (c • f).ev x = c * f.ev x := rfl

lemma BM.ev_one (x : X) : (1 : BM X).ev x = 1 := rfl

variable (μ : Measure X) [IsProbabilityMeasure μ]

lemma BM.integrable (f : BM X) : Integrable f.ev μ :=
  (integrable_const ‖f‖).mono' f.measurable_ev.aestronglyMeasurable (ae_of_all _ f.norm_ev_le)

lemma BM.memLp (f : BM X) : MemLp f.ev 2 μ :=
  MemLp.of_bound f.measurable_ev.aestronglyMeasurable ‖f‖ (ae_of_all _ f.norm_ev_le)

/-- The integral as a state. -/
noncomputable def intState : State (BM X) where
  τ :=
    { toFun := fun f => ∫ x, f.ev x ∂μ
      map_add' := fun f g => integral_add (f.integrable μ) (g.integrable μ)
      map_smul' := fun c f => integral_const_mul c f.ev }
  one := by
    change ∫ x, (1 : BM X).ev x ∂μ = 1
    simp only [BM.ev_one]
    simp
  nonneg f := integral_nonneg fun x => mul_self_nonneg (f.ev x)
  bound f g := by
    change ∫ x, (f * g * (f * g)).ev x ∂μ ≤ ‖f‖ ^ 2 * ∫ x, (g * g).ev x ∂μ
    rw [← integral_const_mul]
    refine integral_mono (BM.integrable μ _) ((BM.integrable μ _).const_mul _) fun x => ?_
    change f.ev x * g.ev x * (f.ev x * g.ev x) ≤ ‖f‖ ^ 2 * (g.ev x * g.ev x)
    have h1 : f.ev x ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (f.norm_ev_le x) 2
    nlinarith [mul_le_mul_of_nonneg_right h1 (mul_self_nonneg (g.ev x))]

lemma intState_apply (f : BM X) : (intState μ).τ f = ∫ x, f.ev x ∂μ := rfl

/-- Bounded measurable functions as elements of `L²`. -/
noncomputable def toL2 : BM X →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := (f.memLp μ).toLp f.ev
  map_add' f g := MemLp.toLp_add (f.memLp μ) (g.memLp μ)
  map_smul' c f := MemLp.toLp_const_smul c (f.memLp μ)

lemma coeFn_toL2 (f : BM X) : (toL2 μ f : X → ℝ) =ᵐ[μ] f.ev := MemLp.coeFn_toLp (f.memLp μ)

lemma isL2_toL2 : IsL2 (intState μ) (toL2 μ) where
  dense := by
    refine (Lp.simpleFunc.denseRange (E := ℝ) (μ := μ) (p := 2) ENNReal.ofNat_ne_top).mono ?_
    rintro _ ⟨φ, rfl⟩
    obtain ⟨C, hC⟩ := (Lp.simpleFunc.toSimpleFunc φ).exists_forall_norm_le
    refine ⟨BM.mk _ (Lp.simpleFunc.toSimpleFunc φ).measurable C hC, ?_⟩
    refine Lp.ext ?_
    exact (coeFn_toL2 μ _).trans (Lp.simpleFunc.toSimpleFunc_eq_toFun φ)
  inner_eq f g := by
    rw [L2.inner_def, intState_apply]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_toL2 μ f, coeFn_toL2 μ g] with x hf hg
    rw [hf, hg, BM.ev_mul]
    exact Real.inner_apply _ _

end Algebra

/-! ### Commuting actions as one action of all sequences -/

section Actions

variable {Γ : Type u} [Group Γ] {X : Type u} [MeasurableSpace X] {μ : Measure X}
  {T : ℕ → Γ → X → X}

/-- The product of the maps `T i (x i)` over `i < k`. -/
def multi (T : ℕ → Γ → X → X) : ℕ → (ℕ → Γ) → X → X
  | 0, _, p => p
  | k + 1, x, p => multi T k x (T k (x k) p)

lemma multi_one (hT : CommutingActions μ T) (k : ℕ) (p : X) : multi T k 1 p = p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    change multi T k 1 (T k 1 p) = p
    rw [ih, hT.one]

lemma multi_comm (hT : CommutingActions μ T) (k j : ℕ) (hj : k ≤ j) (x : ℕ → Γ) (g : Γ) (p : X) :
    T j g (multi T k x p) = multi T k x (T j g p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    change T j g (multi T k x (T k (x k) p)) = multi T k x (T k (x k) (T j g p))
    rw [ih (by omega), hT.comm j k (by omega)]

lemma multi_mul (hT : CommutingActions μ T) (k : ℕ) (x y : ℕ → Γ) (p : X) :
    multi T k (x * y) p = multi T k x (multi T k y p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    change multi T k (x * y) (T k (x k * y k) p)
      = multi T k x (T k (x k) (multi T k y (T k (y k) p)))
    rw [ih, hT.mul, multi_comm hT k k le_rfl]

lemma multi_preserves (hT : CommutingActions μ T) (k : ℕ) (x : ℕ → Γ) :
    MeasurePreserving (multi T k x) μ μ := by
  induction k with
  | zero => exact MeasurePreserving.id μ
  | succ k ih => exact ih.comp (hT.preserves k (x k))

/-- On sequences that are `g` at the first `j` places and `1` afterwards, `multi` is
`partialProd`. -/
lemma multi_seg (hT : CommutingActions μ T) (j k : ℕ) (hjk : j ≤ k) (g : Γ) (p : X) :
    multi T k (seg 0 j g) p = partialProd T j g p := by
  have h1 : ∀ i ≤ j, ∀ p, multi T i (seg 0 j g) p = partialProd T i g p := by
    intro i
    induction i with
    | zero => exact fun _ _ => rfl
    | succ i ih =>
      intro hi p
      change multi T i (seg 0 j g) (T i (seg 0 j g i) p) = partialProd T i g (T i g p)
      have e : seg 0 j g i = g := by
        simp only [seg]
        split_ifs <;> first | rfl | omega
      rw [e, ih (by omega)]
  have h2 : ∀ m p, multi T (j + m) (seg 0 j g) p = multi T j (seg 0 j g) p := by
    intro m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro p
      change multi T (j + m) (seg 0 j g) (T (j + m) (seg 0 j g (j + m)) p) = _
      have e : seg 0 j g (j + m) = 1 := by
        simp only [seg]
        split_ifs <;> first | rfl | omega
      rw [e, hT.one, ih]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [h2, h1 j le_rfl]

/-- The action on bounded measurable functions. -/
noncomputable def actW (hT : CommutingActions μ T) (k : ℕ) :
    (ℕ → Γ) →* (BM X →ₐ[ℝ] BM X) where
  toFun x :=
    { toFun := fun f => BM.mk (fun p => f.ev (multi T k x⁻¹ p))
        (f.measurable_ev.comp (multi_preserves hT k x⁻¹).measurable) ‖f‖ fun p => f.norm_ev_le _
      map_one' := BM.ext fun _ => rfl
      map_mul' := fun _ _ => BM.ext fun _ => rfl
      map_zero' := BM.ext fun _ => rfl
      map_add' := fun _ _ => BM.ext fun _ => rfl
      commutes' := fun _ => BM.ext fun _ => rfl }
  map_one' := by
    refine AlgHom.ext fun f => BM.ext fun p => ?_
    change f.ev (multi T k 1⁻¹ p) = f.ev p
    rw [inv_one, multi_one hT]
  map_mul' x y := by
    refine AlgHom.ext fun f => BM.ext fun p => ?_
    change f.ev (multi T k (x * y)⁻¹ p) = f.ev (multi T k y⁻¹ (multi T k x⁻¹ p))
    rw [mul_inv_rev, multi_mul hT]

lemma actW_ev (hT : CommutingActions μ T) (k : ℕ) (x : ℕ → Γ) (f : BM X) (p : X) :
    (actW hT k x f).ev p = f.ev (multi T k x⁻¹ p) := rfl

lemma actW_isAction [IsProbabilityMeasure μ] (hT : CommutingActions μ T) (k : ℕ) :
    IsAction (intState μ) (actW hT k) where
  inv x f := by
    rw [intState_apply, intState_apply]
    simp only [actW_ev]
    have h := multi_preserves hT k x⁻¹
    have e := integral_map (μ := μ) h.measurable.aemeasurable
      (f := f.ev) f.measurable_ev.aestronglyMeasurable
    rw [h.map_eq] at e
    exact e.symm
  norm_le x f :=
    show ‖((actW hT k x f : BM X) : Disc X →ᵇ ℝ)‖ ≤ ‖f‖ from
      (BoundedContinuousFunction.norm_le (BM.zero_le_norm f)).2 fun p =>
        f.norm_ev_le (multi T k x⁻¹ p)

/-- The abstract products are the products of the statement. -/
lemma U_ev (hT : CommutingActions μ T) (k : ℕ) (f : ℕ → BM X) (g : Γ) (p : X) :
    (U (actW hT k) f k g).ev p
      = ∏ j ∈ Finset.range k, (f j).ev (partialProd T (j + 1) g⁻¹ p) := by
  have h : ∀ i ≤ k, (U (actW hT k) f i g).ev p
      = ∏ j ∈ Finset.range i, (f j).ev (partialProd T (j + 1) g⁻¹ p) := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      rw [U_succ, BM.ev_mul, ih (by omega), Finset.prod_range_succ, actW_ev, ← seg_inv,
        multi_seg hT (i + 1) k hi]
  exact h k le_rfl

end Actions

/-! ### The theorem -/

section Theorem

variable {Γ : Type u} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- The mean of a bounded family of functions, point by point, is its mean in `L²`. -/
lemma integral_toL2 (m : Measure Γ) [IsProbabilityMeasure m] (w : Γ → BM X) {C : ℝ}
    (hC : ∀ g, ‖w g‖ ≤ C) :
    ((∫ g, toL2 μ (w g) ∂m : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] fun x => ∫ g, (w g).ev x ∂m := by
  have hC' : ∀ g x, ‖(w g).ev x‖ ≤ C := fun g x => ((w g).norm_ev_le x).trans (hC g)
  have hm : Measurable fun z : X × Γ => (w z.2).ev z.1 :=
    measurable_from_prod_countable_left fun g => (w g).measurable_ev
  have hmV : Measurable fun x => ∫ g, (w g).ev x ∂m :=
    (StronglyMeasurable.integral_prod_right' (ν := m) hm.stronglyMeasurable).measurable
  obtain ⟨V, hV⟩ : ∃ V : BM X, ∀ x, V.ev x = ∫ g, (w g).ev x ∂m :=
    ⟨BM.mk _ hmV C fun x => norm_integral_le_of_bdd m fun g => hC' g x, fun _ => rfl⟩
  have hι := isL2_toL2 μ
  have hi : Integrable (fun g => toL2 μ (w g)) m :=
    integrable_of_bdd m fun g => (hι.norm_le _).trans (hC g)
  have e : ∫ g, toL2 μ (w g) ∂m = toL2 μ V := by
    refine hι.vec_ext fun a => ?_
    rw [← integral_inner hi, hι.inner_eq, intState_apply]
    simp only [hι.inner_eq, intState_apply, BM.ev_mul, hV]
    rw [integral_integral_swap]
    · simp only [integral_const_mul]
    · have hma : Measurable fun z : Γ × X => a.ev z.2 * (w z.1).ev z.2 :=
        (a.measurable_ev.comp measurable_snd).mul (hm.comp measurable_swap)
      refine (integrable_const (‖a‖ * C)).mono' hma.aestronglyMeasurable (ae_of_all _ fun z => ?_)
      change ‖a.ev z.2 * (w z.1).ev z.2‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (a.norm_ev_le _) (hC' _ _) (norm_nonneg _) (BM.zero_le_norm a)
  rw [e]
  filter_upwards [coeFn_toL2 μ V] with x hx
  rw [hx, hV]

/-- The square of the distance in `L²` as an integral. -/
lemma norm_sub_sq_L2 (v F : Lp ℝ 2 μ) {V : X → ℝ} (hV : (v : X → ℝ) =ᵐ[μ] V) :
    ‖v - F‖ ^ 2 = ∫ x, (V x - F x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub v F, hV] with x h1 h2
  rw [h1, Pi.sub_apply, h2]
  change (V x - F x) * (V x - F x) = _
  ring

/-- **Multiple ergodic averages converge for every countable group.** Let `T 0, T 1, ...` be
commuting measure-preserving actions of a countable group `Γ` on a probability space, `k` a natural
number, and `f 0, f 1, ...` bounded measurable real functions. There is an `F` in `L²` such that
for every probability measure `κ` on `Γ` whose support generates `Γ` as a group, the averages over
`m = 0, ..., N` of the expected value of `∏ j < k, T₀^(h g) ⋯ T_j^(h g) (f j)` for
`g = g₁ g₂ ⋯ g_m`, where `g₁, g₂, ...` are independent with law `κ`, converge to `F` in `L²` for
`N → ∞`, uniformly in `h ∈ Γ`. -/
theorem multiple_averages_converge {T : ℕ → Γ → X → X} (hT : CommutingActions μ T) (k : ℕ)
    (f : ℕ → X → ℝ) (hf : ∀ j, Measurable (f j)) (hb : ∀ j, ∃ C, ∀ x, |f j x| ≤ C) :
    ∃ F : X → ℝ, MemLp F 2 μ ∧
      ∀ κ : Measure Γ, IsProbabilityMeasure κ → Subgroup.closure {g | κ {g} ≠ 0} = ⊤ →
        ∀ ε > 0, ∀ᶠ N in atTop, ∀ h : Γ,
          ∫ x, ((∫ g, ∏ j ∈ Finset.range k, f j (partialProd T (j + 1) (h * g)⁻¹ x) ∂walk κ N)
            - F x) ^ 2 ∂μ ≤ ε := by
  letI : TopologicalSpace Γ := ⊥
  haveI : DiscreteTopology Γ := ⟨rfl⟩
  choose C hC using hb
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → BM X, ∀ j x, (φ j).ev x = f j x :=
    ⟨fun j => BM.mk (f j) (hf j) (C j) (hC j), fun _ _ => rfl⟩
  have hι := isL2_toL2 μ
  have hW := actW_isAction (μ := μ) hT k
  -- the translation between the abstract statement and the integrals
  have key : ∀ κ : Measure Γ, IsProbabilityMeasure κ → ∀ F : Lp ℝ 2 μ,
      ConvTo (walk κ) (fun g => toL2 μ (U (actW hT k) φ k g)) F → ∀ ε > 0, ∀ᶠ N in atTop, ∀ h : Γ,
        ∫ x, ((∫ g, ∏ j ∈ Finset.range k, f j (partialProd T (j + 1) (h * g)⁻¹ x) ∂walk κ N)
          - F x) ^ 2 ∂μ ≤ ε := by
    intro κ hκ F hF ε hε
    filter_upwards [hF (Real.sqrt ε) (Real.sqrt_pos.2 hε)] with N hN h
    have h1 := integral_toL2 μ (walk κ N) (fun g => U (actW hT k) φ k (h * g))
      fun g => norm_U_le hW φ k (h * g)
    simp only [U_ev, hφ] at h1
    rw [← norm_sub_sq_L2 μ _ F h1]
    calc ‖(∫ g, toL2 μ (U (actW hT k) φ k (h * g)) ∂walk κ N) - F‖ ^ 2 ≤ Real.sqrt ε ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hN h) 2
      _ = ε := Real.sq_sqrt hε.le
  -- the limit comes from one walk, and it is the same for all walks
  obtain ⟨κ₀, hκ₀, hg₀⟩ := exists_generating_measure (Γ := Γ)
  have hav₀ := averaging_walk κ₀ hg₀
  obtain ⟨F, hF⟩ := converges hav₀ k (BM X) (intState μ) (Lp ℝ 2 μ) (toL2 μ) hι _ hW φ
  refine ⟨F, Lp.memLp F, fun κ hκ hg => ?_⟩
  have hav := averaging_walk κ hg
  obtain ⟨F', hF'⟩ := converges hav k (BM X) (intState μ) (Lp ℝ 2 μ) (toL2 μ) hι _ hW φ
  have e : F' = F := limit_unique hav.prob hav₀ hι hW φ k hF' hF
  rw [e] at hF'
  exact key κ hκ F hF'

end Theorem

end GroupApproximation.MultipleAverages
