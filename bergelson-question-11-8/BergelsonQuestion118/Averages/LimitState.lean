/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BergelsonQuestion118.Averages.Products
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# The limit system

Let `s` be a state on `A` and `ν N` probability measures on `Γ`. The bounded functions `Φ : Γ → A`
form a commutative normed algebra, with the state `θ Φ = lim ∫ s (Φ b) dν N b` along an ultrafilter.

The functions `gen p : b ↦ U W p (n + 1) b⁻¹` span a subalgebra `corrAlg` of it. If averages of
products of `n` factors converge, then `θ` is invariant under left translation on this subalgebra
(`corr_theta`, `theta_transl`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped InnerProductSpace BoundedContinuousFunction

noncomputable section

namespace GroupApproximation.MultipleAverages

universe u

/-! ### Limits of bounded sequences along an ultrafilter -/

lemma exists_ulim {x : ℕ → ℝ} {C : ℝ} (hx : ∀ N, |x N| ≤ C) :
    ∃ l, Tendsto x (hyperfilter ℕ : Filter ℕ) (𝓝 l) := by
  obtain ⟨l, -, hl⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds
    ((hyperfilter ℕ).map x) (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact Filter.mem_map.2 (Filter.univ_mem' fun N => abs_le.1 (hx N)))
  rw [Ultrafilter.coe_map] at hl
  exact ⟨l, hl⟩

lemma tendsto_of_eventually_le {x : ℕ → ℝ} {c : ℝ}
    (h : ∀ ε > 0, ∀ᶠ N in atTop, |x N - c| ≤ ε) : Tendsto x atTop (𝓝 c) :=
  Metric.tendsto_nhds.2 fun ε hε => (h (ε / 2) (by positivity)).mono fun N hN => by
    rw [Real.dist_eq]
    linarith

lemma abs_integral_sub_le {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (m : Measure α) [IsProbabilityMeasure m] {K : α → ℝ} {c ε : ℝ}
    (h : ∀ a, |K a - c| ≤ ε) : |(∫ a, K a ∂m) - c| ≤ ε := by
  have i : Integrable K m := integrable_of_bdd m (C := |c| + ε) fun a => by
    rw [Real.norm_eq_abs]
    have h1 := h a
    have h2 := abs_sub_abs_le_abs_sub (K a) c
    linarith
  have e : (∫ a, K a ∂m) - c = ∫ a, (K a - c) ∂m := by
    rw [integral_sub i (integrable_const _)]
    simp
  rw [e]
  have h' : ∀ a, ‖K a - c‖ ≤ ε := h
  exact norm_integral_le_of_bdd m h'

section Limit

variable {Γ : Type u} [TopologicalSpace Γ] [DiscreteTopology Γ]
variable {A : Type u} [NormedCommRing A] [NormedAlgebra ℝ A]

/-- A bounded function as an element of the algebra of all bounded functions. -/
def mkB (f : Γ → A) (C : ℝ) (h : ∀ b, ‖f b‖ ≤ C) : Γ →ᵇ A :=
  BoundedContinuousFunction.ofNormedAddCommGroup f continuous_of_discreteTopology C h

@[simp]
lemma mkB_apply (f : Γ → A) (C : ℝ) (h : ∀ b, ‖f b‖ ≤ C) (b : Γ) : mkB f C h b = f b := rfl

omit [DiscreteTopology Γ] in
/-- The limit of the means of `s (Φ b)` along an ultrafilter is a state on the bounded functions. -/
theorem exists_limitState [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    {ν : ℕ → Measure Γ} (hν : ∀ N, IsProbabilityMeasure (ν N)) {s : State A} {L : Type u}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] {ι : A →ₗ[ℝ] L} (hι : IsL2 s ι) :
    ∃ θ : State (Γ →ᵇ A), ∀ Φ : Γ →ᵇ A,
      Tendsto (fun N => ∫ b, s.τ (Φ b) ∂ν N) (hyperfilter ℕ : Filter ℕ) (𝓝 (θ.τ Φ)) := by
  have hb : ∀ (Φ : Γ →ᵇ A) b, ‖s.τ (Φ b)‖ ≤ ‖Φ‖ := fun Φ b =>
    (hι.abs_le _).trans (Φ.norm_coe_le_norm b)
  have hi : ∀ (Φ : Γ →ᵇ A) N, Integrable (fun b => s.τ (Φ b)) (ν N) := fun Φ N => by
    haveI := hν N
    exact integrable_of_bdd _ (hb Φ)
  have hx : ∀ (Φ : Γ →ᵇ A) N, |∫ b, s.τ (Φ b) ∂ν N| ≤ ‖Φ‖ := fun Φ N => by
    haveI := hν N
    exact norm_integral_le_of_bdd _ (hb Φ)
  choose t ht using fun Φ => exists_ulim (hx Φ)
  refine ⟨{ τ := { toFun := t, map_add' := ?_, map_smul' := ?_ }
            one := ?_, nonneg := ?_, bound := ?_ }, ht⟩
  · intro Φ Ψ
    refine tendsto_nhds_unique (ht _) (((ht Φ).add (ht Ψ)).congr fun N => ?_)
    rw [← integral_add (hi Φ N) (hi Ψ N)]
    exact integral_congr_ae (ae_of_all _ fun b => (map_add s.τ (Φ b) (Ψ b)).symm)
  · intro r Φ
    change t (r • Φ) = r * t Φ
    refine tendsto_nhds_unique (ht _) (((ht Φ).const_mul r).congr fun N => ?_)
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun b => (map_smul s.τ r (Φ b)).symm)
  · change t 1 = 1
    refine tendsto_nhds_unique (ht 1) (tendsto_const_nhds.congr fun N => ?_)
    haveI := hν N
    have e : (fun b => s.τ ((1 : Γ →ᵇ A) b)) = fun _ => (1 : ℝ) := funext fun _ => s.one
    rw [e]
    simp
  · intro Φ
    exact ge_of_tendsto' (ht _) fun N => integral_nonneg fun b => s.nonneg (Φ b)
  · intro Φ Ψ
    refine le_of_tendsto_of_tendsto' (ht _) ((ht (Ψ * Ψ)).const_mul (‖Φ‖ ^ 2)) fun N => ?_
    rw [← integral_const_mul]
    refine integral_mono (hi _ N) ((hi _ N).const_mul _) fun b => ?_
    refine (s.bound (Φ b) (Ψ b)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (Φ.norm_coe_le_norm b) 2) (s.nonneg _)

omit [DiscreteTopology Γ] in
/-- The limit state depends only on the values `s (Φ b)`. -/
lemma limitState_congr [MeasurableSpace Γ] {ν : ℕ → Measure Γ} {s : State A} {θ : State (Γ →ᵇ A)}
    (hθ : ∀ Φ : Γ →ᵇ A,
      Tendsto (fun N => ∫ b, s.τ (Φ b) ∂ν N) (hyperfilter ℕ : Filter ℕ) (𝓝 (θ.τ Φ)))
    {Φ Ψ : Γ →ᵇ A} (h : ∀ b, s.τ (Φ b) = s.τ (Ψ b)) : θ.τ Φ = θ.τ Ψ := by
  refine tendsto_nhds_unique (hθ Φ) ((hθ Ψ).congr fun N => ?_)
  exact integral_congr_ae (ae_of_all _ fun b => (h b).symm)

/-- The restriction of a state to a subalgebra. -/
def State.restrict {B : Type u} [NormedCommRing B] [NormedAlgebra ℝ B] (θ : State B)
    (D : Subalgebra ℝ B) : State D where
  τ := θ.τ ∘ₗ D.val.toLinearMap
  one := θ.one
  nonneg a := θ.nonneg (a : B)
  bound a b := θ.bound (a : B) (b : B)

variable [Group Γ]

/-- Left translation of bounded functions. -/
def transl (g : Γ) : (Γ →ᵇ A) →ₐ[ℝ] (Γ →ᵇ A) where
  toFun Φ := mkB (fun b => Φ (g⁻¹ * b)) ‖Φ‖ fun b => Φ.norm_coe_le_norm _
  map_one' := by ext b; rfl
  map_mul' Φ Ψ := by ext b; rfl
  map_zero' := by ext b; rfl
  map_add' Φ Ψ := by ext b; rfl
  commutes' r := by ext b; rfl

lemma transl_apply (g : Γ) (Φ : Γ →ᵇ A) (b : Γ) : transl g Φ b = Φ (g⁻¹ * b) := rfl

variable {s : State A} {W : (ℕ → Γ) →* (A →ₐ[ℝ] A)}

/-- The product of `n + 1` factors at `b⁻¹`, as a bounded function of `b`. -/
def gen (hW : IsAction s W) (n : ℕ) (p : ℕ → A) : Γ →ᵇ A :=
  mkB (fun b => U W p (n + 1) b⁻¹) (bd p (n + 1)) fun b => norm_U_le hW p (n + 1) b⁻¹

lemma gen_apply (hW : IsAction s W) (n : ℕ) (p : ℕ → A) (b : Γ) :
    gen hW n p b = U W p (n + 1) b⁻¹ := rfl

lemma gen_mul (hW : IsAction s W) (n : ℕ) (p q : ℕ → A) :
    gen hW n p * gen hW n q = gen hW n fun j => p j * q j := by
  ext b
  exact U_mul W p q (n + 1) b⁻¹

lemma gen_one (hW : IsAction s W) (n : ℕ) : gen hW n (fun _ => 1) = 1 := by
  ext b
  exact U_one W (n + 1) b⁻¹

lemma transl_gen (hW : IsAction s W) (n : ℕ) (g : Γ) (p : ℕ → A) :
    transl g (gen hW n p) = gen hW n (tw W g p) := by
  ext b
  rw [transl_apply, gen_apply, gen_apply, mul_inv_rev, inv_inv, U_mul_right]

/-- The algebra spanned by the functions `gen p`. -/
def corrAlg (hW : IsAction s W) (n : ℕ) : Subalgebra ℝ (Γ →ᵇ A) :=
  (Submodule.span ℝ (Set.range (gen hW n))).toSubalgebra
    (Submodule.subset_span ⟨fun _ => 1, gen_one hW n⟩) (by
      intro x y hx hy
      have h := Submodule.mul_mem_mul hx hy
      rw [Submodule.span_mul_span] at h
      refine Submodule.span_mono ?_ h
      rintro _ ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩
      exact ⟨fun j => p j * q j, (gen_mul hW n p q).symm⟩)

/-- The function `gen p` as an element of `corrAlg`. -/
def genD (hW : IsAction s W) (n : ℕ) (p : ℕ → A) : corrAlg hW n :=
  ⟨gen hW n p, Submodule.subset_span ⟨p, rfl⟩⟩

lemma transl_mem (hW : IsAction s W) (n : ℕ) (g : Γ) {d : Γ →ᵇ A} (hd : d ∈ corrAlg hW n) :
    transl g d ∈ corrAlg hW n := by
  have h : Submodule.map (transl g).toLinearMap (Submodule.span ℝ (Set.range (gen hW n)))
      ≤ Submodule.span ℝ (Set.range (gen hW n)) := by
    rw [Submodule.map_span_le]
    rintro _ ⟨p, rfl⟩
    exact Submodule.subset_span ⟨tw W g p, (transl_gen hW n g p).symm⟩
  exact h ⟨d, hd, rfl⟩

/-- Left translation on `corrAlg`, as an action of `Γ`. -/
def translD (hW : IsAction s W) (n : ℕ) : Γ →* (corrAlg hW n →ₐ[ℝ] corrAlg hW n) where
  toFun g := ((transl g).comp (corrAlg hW n).val).codRestrict (corrAlg hW n)
    fun d => transl_mem hW n g d.2
  map_one' := by
    ext d b
    change (d : Γ →ᵇ A) (1⁻¹ * b) = (d : Γ →ᵇ A) b
    rw [inv_one, one_mul]
  map_mul' g h := by
    ext d b
    change (d : Γ →ᵇ A) ((g * h)⁻¹ * b) = (d : Γ →ᵇ A) (h⁻¹ * (g⁻¹ * b))
    rw [mul_inv_rev, mul_assoc]

lemma translD_genD (hW : IsAction s W) (n : ℕ) (g : Γ) (p : ℕ → A) :
    translD hW n g (genD hW n p) = genD hW n (tw W g p) :=
  Subtype.ext (transl_gen hW n g p)

end Limit

/-! ### Convergence for `n` factors and the correlations of `n + 1` factors -/

section Correlations

variable {Γ : Type u} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

/-- Averages of products of `n` factors converge, for all systems. -/
def Converges (ν : ℕ → Measure Γ) (n : ℕ) : Prop :=
  ∀ (A : Type u) [NormedCommRing A] [NormedAlgebra ℝ A] (s : State A) (L : Type u)
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L] (ι : A →ₗ[ℝ] L),
    IsL2 s ι → ∀ W : (ℕ → Γ) →* (A →ₐ[ℝ] A), IsAction s W → ∀ f : ℕ → A,
    Conv ν fun g => ι (U W f n g)

variable {ν : ℕ → Measure Γ} {n : ℕ}
variable {A : Type u} [NormedCommRing A] [NormedAlgebra ℝ A] {s : State A} {L : Type u}
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L] {ι : A →ₗ[ℝ] L}
  {W : (ℕ → Γ) →* (A →ₐ[ℝ] A)}

/-- If the averages of `φ` over right translates converge to `c`, and the averages of `g ↦ φ g⁻¹`
over right translates converge to `c'`, then `c = c'`: average over both variables, in the two
orders. The two sequences of measures may be different. -/
theorem mean_unique {ν ν' : ℕ → Measure Γ} (hν : ∀ N, IsProbabilityMeasure (ν N))
    (hν' : ∀ N, IsProbabilityMeasure (ν' N)) {φ : Γ → ℝ} {C : ℝ} (hφ : ∀ g, ‖φ g‖ ≤ C) {c c' : ℝ}
    (h1 : ConvTo ν φ c) (h2 : ConvTo ν' (fun g => φ g⁻¹) c') : c = c' := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨N, a1, a2⟩ := ((h1 (ε / 2) (by positivity)).and (h2 (ε / 2) (by positivity))).exists
  haveI := hν N
  haveI := hν' N
  have b1 : |(∫ x, ∫ y, φ (x⁻¹ * y) ∂ν N ∂ν' N) - c| ≤ ε / 2 :=
    abs_integral_sub_le (ν' N) fun x => a1 x⁻¹
  have b2 : |(∫ y, ∫ x, φ (x⁻¹ * y) ∂ν' N ∂ν N) - c'| ≤ ε / 2 := by
    refine abs_integral_sub_le (ν N) fun y => ?_
    have h := a2 y⁻¹
    simp only [mul_inv_rev, inv_inv] at h
    exact h
  have sw : (∫ x, ∫ y, φ (x⁻¹ * y) ∂ν N ∂ν' N) = ∫ y, ∫ x, φ (x⁻¹ * y) ∂ν' N ∂ν N :=
    integral_integral_swap (integrable_of_bdd _ (C := C) fun z => hφ _)
  rw [sw, abs_sub_comm] at b1
  rw [Real.dist_eq]
  have t := abs_sub_le c (∫ y, ∫ x, φ (x⁻¹ * y) ∂ν' N ∂ν N) c'
  linarith

/-- The correlation of `n + 1` functions has a mean, which can be computed from both sides. -/
theorem corr_conv (hν : ∀ N, IsProbabilityMeasure (ν N)) (IH : Converges ν n) (hι : IsL2 s ι)
    (hW : IsAction s W) (p : ℕ → A) :
    ∃ c, ConvTo ν (fun g => s.τ (U W p (n + 1) g)) c ∧
      ConvTo ν (fun g => s.τ (U W p (n + 1) g⁻¹)) c := by
  obtain ⟨F, hF⟩ := IH A s L ι hι _ (hW.comp shiftHom) fun j => p (j + 1)
  obtain ⟨F', hF'⟩ := IH A s L ι hι _ (hW.comp (revHom n)) fun j => p (n - 1 - j)
  have h1 : ConvTo ν (fun g => s.τ (U W p (n + 1) g)) ⟪ι (p 0), F⟫_ℝ := by
    have h := hF.clm hν ⟨_, fun g => (hι.norm_le _).trans (norm_U_le (hW.comp shiftHom) _ n g)⟩
      (innerSL ℝ (ι (p 0)))
    have e : (fun g => s.τ (U W p (n + 1) g)) = fun g =>
        innerSL ℝ (ι (p 0)) (ι (U (W.comp shiftHom) (fun j => p (j + 1)) n g)) := by
      funext g
      change _ = ⟪ι (p 0), ι (U (W.comp shiftHom) (fun j => p (j + 1)) n g)⟫_ℝ
      rw [hι.inner_eq, corr_left hW]
    rw [e]
    exact h
  have h2 : ConvTo ν (fun g => s.τ (U W p (n + 1) g⁻¹)) ⟪ι (p n), F'⟫_ℝ := by
    have h := hF'.clm hν ⟨_, fun g => (hι.norm_le _).trans (norm_U_le (hW.comp (revHom n)) _ n g)⟩
      (innerSL ℝ (ι (p n)))
    have e : (fun g => s.τ (U W p (n + 1) g⁻¹)) = fun g =>
        innerSL ℝ (ι (p n)) (ι (U (W.comp (revHom n)) (fun j => p (n - 1 - j)) n g)) := by
      funext g
      change _ = ⟪ι (p n), ι (U (W.comp (revHom n)) (fun j => p (n - 1 - j)) n g)⟫_ℝ
      rw [hι.inner_eq, corr_right hW]
    rw [e]
    exact h
  have hc := mean_unique hν hν
    (fun g => (hι.abs_le _).trans (norm_U_le hW p (n + 1) g)) h1 h2
  exact ⟨_, h1, hc ▸ h2⟩

variable [TopologicalSpace Γ] [DiscreteTopology Γ] {θ : State (Γ →ᵇ A)}

/-- The mean of a correlation is the value of the limit state, and the limit state does not change
under left translation. -/
theorem corr_theta (hν : ∀ N, IsProbabilityMeasure (ν N)) (IH : Converges ν n) (hι : IsL2 s ι)
    (hW : IsAction s W)
    (hθ : ∀ Φ : Γ →ᵇ A,
      Tendsto (fun N => ∫ b, s.τ (Φ b) ∂ν N) (hyperfilter ℕ : Filter ℕ) (𝓝 (θ.τ Φ)))
    (p : ℕ → A) :
    ConvTo ν (fun g => s.τ (U W p (n + 1) g)) (θ.τ (gen hW n p)) ∧
      ∀ g, θ.τ (transl g (gen hW n p)) = θ.τ (gen hW n p) := by
  obtain ⟨c, h1, h2⟩ := corr_conv hν IH hι hW p
  have hg : ∀ g, θ.τ (transl g (gen hW n p)) = c := by
    intro g
    have hl : Tendsto (fun N => ∫ b, s.τ (transl g (gen hW n p) b) ∂ν N) atTop (𝓝 c) :=
      tendsto_of_eventually_le fun ε hε => (h2 ε hε).mono fun N hN => hN g⁻¹
    exact tendsto_nhds_unique (hθ _) (hl.mono_left Nat.hyperfilter_le_atTop)
  have h0 : θ.τ (gen hW n p) = c := by
    rw [← hg 1]
    congr 1
    ext b
    rw [transl_apply, inv_one, one_mul]
  exact ⟨h0 ▸ h1, fun g => (hg g).trans h0.symm⟩

/-- The limit state is invariant under left translation on `corrAlg`. -/
theorem theta_translD (hν : ∀ N, IsProbabilityMeasure (ν N)) (IH : Converges ν n) (hι : IsL2 s ι)
    (hW : IsAction s W)
    (hθ : ∀ Φ : Γ →ᵇ A,
      Tendsto (fun N => ∫ b, s.τ (Φ b) ∂ν N) (hyperfilter ℕ : Filter ℕ) (𝓝 (θ.τ Φ)))
    (g : Γ) (d : corrAlg hW n) :
    (θ.restrict (corrAlg hW n)).τ (translD hW n g d) = (θ.restrict (corrAlg hW n)).τ d := by
  have h : Set.EqOn (θ.τ ∘ₗ (transl g).toLinearMap) θ.τ
      (Submodule.span ℝ (Set.range (gen hW n)) : Set (Γ →ᵇ A)) := by
    refine LinearMap.eqOn_span' ?_
    rintro _ ⟨p, rfl⟩
    exact (corr_theta hν IH hι hW hθ p).2 g
  exact h d.2

end Correlations

end GroupApproximation.MultipleAverages
