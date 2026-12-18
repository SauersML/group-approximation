import GroupApproximation.Taut.Lr.Commute
import GroupApproximation.Taut.Lr.Contract
import GroupApproximation.Taut.Lr.Energy
import GroupApproximation.Taut.Lr.Koopman
import GroupApproximation.Taut.Lr.Smooth
import GroupApproximation.Taut.Lr.Solve

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Fixed points of lattices in `Sp(n,1)` on `L ^ r`

Let `Γ` be a torsion-free cocompact lattice in `Sp(n,1)`, `2 ≤ n`, that preserves a measure on
a space `X` without an invariant set of finite positive measure. Let `Γ` act by affine isometries on
`L ^ r` of `X` with values in a Hilbert space, such that the linear part moves the norms of the
values by the action on `X`. If `2 < r` and

  `((n + 2) (r - 2))² < 4 (n + 1) ((4 n - 1) (r - 2) + 4 n)`,

there is a fixed point (`exists_fixed_point`). For `n = 2` this is `r < (37 + 5 √33) / 8`, about
`8.2`, for `n = 3` it is `r < 10`, and for large `n` the bound tends to `10 + 4 √5`, about `18.9`.

For `r = 2` this follows from property (T). The proof uses property (T) of the lattice once, to find
an equivariant function `u` on the group that is equal to its average over a function of the
distance (`exists_conv_eq`). Then `u` is harmonic. The inequality for the first derivatives of `u`
in the file `Energy` has the integral 0 over a fundamental domain on its right side, so `u` is
constant. For the exponent 2 this is the method of N. Mok (1995) and P. Pansu (1998). The weight
`‖B‖ ^ (r - 2)` is known from the work of K. Uhlenbeck on `p`-harmonic maps.
-/

open MeasureTheory Topology
open scoped Quaternion RealInnerProductSpace

noncomputable section

namespace GroupApproximation.Taut.Lr

open Kazhdan

/-! ### A profile that is positive on a compact set -/

section Profile

variable {n : ℕ} [MeasurableSpace (hypGroup ℍ[ℝ] n)] [BorelSpace (hypGroup ℍ[ℝ] n)]
  (μ : Measure (hypGroup ℍ[ℝ] n)) [μ.IsHaarMeasure]

/-- There is a profile with values at least 0 and with integral 1 over the group that is positive on
a given compact set. -/
theorem exists_profile_pos {K : Set (hypGroup ℍ[ℝ] n)} (hK : IsCompact K) :
    ∃ (b : ℝ → ℝ) (hb : IsProfile b), (∀ g, 0 ≤ fn (base (n := n) hb) g) ∧
      ∫ g, fn (base (n := n) hb) g ∂μ = 1 ∧ ∀ g ∈ K, 0 < fn (base (n := n) hb) g := by
  have hc : Continuous fun g : hypGroup ℍ[ℝ] n => ‖col g 0‖ ^ 2 :=
    ((continuous_apply 0).comp continuous_col).norm.pow 2
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have hR0 := abs_nonneg R
  have hR1 := le_abs_self R
  let b₀ : ℝ → ℝ := fun s => Real.smoothTransition (|R| + 2 - s)
  have hb₀ : IsProfile b₀ :=
    ⟨Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id), |R| + 2, fun s hs =>
      Real.smoothTransition.zero_of_nonpos (by linarith)⟩
  have h0 : ∀ g, 0 ≤ fn (base (n := n) hb₀) g := fun g => Real.smoothTransition.nonneg _
  have h1 : fn (base (n := n) hb₀) 1 ≠ 0 := by
    have h2 : col (1 : hypGroup ℍ[ℝ] n) 0 = 1 := Matrix.one_apply_eq 0
    change Real.smoothTransition (|R| + 2 - ‖col (1 : hypGroup ℍ[ℝ] n) 0‖ ^ 2) ≠ 0
    rw [h2, norm_one]
    exact (Real.smoothTransition.pos_of_pos (by linarith)).ne'
  have h2 : ∀ g ∈ K, 0 < fn (base (n := n) hb₀) g := fun g hg =>
    Real.smoothTransition.pos_of_pos (by
      have h := (le_abs_self _).trans (hR g hg)
      linarith)
  have h3 : 0 < ∫ g, fn (base (n := n) hb₀) g ∂μ :=
    (continuous_fn _).integral_pos_of_hasCompactSupport_nonneg_nonzero (hasCompactSupport_fn _)
      h0 h1
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ g, fn (base (n := n) hb₀) g ∂μ := ⟨_, rfl⟩
  rw [← hI] at h3
  have hb : IsProfile fun s => I⁻¹ * b₀ s :=
    ⟨contDiff_const.mul hb₀.smooth, |R| + 2, fun s hs => by
      change I⁻¹ * Real.smoothTransition (|R| + 2 - s) = 0
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]⟩
  refine ⟨_, hb, fun g => mul_nonneg (inv_nonneg.2 h3.le) (h0 g), ?_, fun g hg =>
    mul_pos (inv_pos.2 h3) (h2 g hg)⟩
  change ∫ g, I⁻¹ * fn (base (n := n) hb₀) g ∂μ = 1
  rw [integral_const_mul, ← hI, inv_mul_cancel₀ h3.ne']

theorem integral_fn_lap {b : ℝ → ℝ} (hb : IsProfile b) :
    ∫ g, fn (lap op (base (n := n) hb)) g ∂μ = 0 := by
  have h1 : ∀ g, fn (lap op (base (n := n) hb)) g =
      ∑ i, ∑ p, fn (op i (qu p) (op i (qu p) (base hb))) g := fun g => by
    simp only [lap, fn, Submodule.coe_sum, Finset.sum_apply]
  have h2 : ∀ (i : Fin n) (p : Fin 4),
      Integrable (fun g => fn (op i (qu p) (op i (qu p) (base (n := n) hb))) g) μ := fun i p =>
    (continuous_fn _).integrable_of_hasCompactSupport (hasCompactSupport_fn _)
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun p _ => h2 i p]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ fun p _ => h2 i p]
  exact Finset.sum_eq_zero fun p _ => integral_fn_op μ i (qu p) _

end Profile

/-! ### Equivariant functions on the group -/

section Equivariant

variable {n : ℕ} [MeasurableSpace (hypGroup ℍ[ℝ] n)] [BorelSpace (hypGroup ℍ[ℝ] n)]
  {μ : Measure (hypGroup ℍ[ℝ] n)} [μ.IsHaarMeasure] {Γ : Subgroup (hypGroup ℍ[ℝ] n)}
  {X : Type*} [MeasurableSpace X] {m : Measure X} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {s : ℝ} [Fact (1 ≤ ENNReal.ofReal (s + 2))]
  {u : hypGroup ℍ[ℝ] n → Lp H (ENNReal.ofReal (s + 2)) m}
  {π : Γ →* (Lp H (ENNReal.ofReal (s + 2)) m ≃ₗᵢ[ℝ] Lp H (ENNReal.ofReal (s + 2)) m)}
  {a : Γ → Lp H (ENNReal.ofReal (s + 2)) m} {b : ℝ → ℝ} (hb : IsProfile b)

/-- The derivative of the integral of `‖B‖ ^ s ⟪h, B⟫` along a boost. -/
theorem hasDerivAt_integral_weight (hs : 0 ≤ s) (hu : Continuous u) {v : V ℍ[ℝ] n} (hv : ‖v‖ = 1)
    {i : Fin n} {p : Fin 4} (hvp : ∀ φ : Test n, op i (qu p) φ = der (mvV v) φ) (q : ℍ[ℝ])
    (g : hypGroup ℍ[ℝ] n) :
    HasDerivAt (fun t => ∫ x, weight s (pack m _ (first hb (jet μ hu (g * rot v hv t)),
      second hb (jet μ hu (g * rot v hv t)) q i p) x) ∂m) (flux hb (jet μ hu g) q i p) 0 := by
  have h1 : ∀ φ, HasDerivAt (fun t => jet μ hu (g * rot v hv t) φ)
      (jet μ hu g (op i (qu p) φ)) 0 := fun φ => by
    rw [hvp]
    exact hasDerivAt_jet hu hv g φ
  have h2 : HasDerivAt (fun t => (first hb (jet μ hu (g * rot v hv t)),
      second hb (jet μ hu (g * rot v hv t)) q i p))
      (second hb (jet μ hu g) 1 i p, third hb (jet μ hu g) q i p) 0 := by
    refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun k => ?_) (hasDerivAt_pi.2 fun k => h1 _)
    have h3 := h1 (op k.1 (qu k.2) (base hb))
    change HasDerivAt _ (jet μ hu g (op i (qu p * 1) (op k.1 (qu k.2 * 1) (base hb)))) 0
    rw [mul_one, mul_one]
    exact h3
  have h3 := (pack m (ENNReal.ofReal (s + 2))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  have h4 := (isGrowth_weight (F := Vec n H) hs).hasDerivAt_integral (by linarith)
    (β := fun t => pack m _ (first hb (jet μ hu (g * rot v hv t)),
      second hb (jet μ hu (g * rot v hv t)) q i p)) h3
  have h5 : g * rot v hv 0 = g := by rw [rot_zero, mul_one]
  simp only [h5] at h4
  exact h4

theorem continuous_integral_weight (hs : 0 ≤ s) (hu : Continuous u) (q : ℍ[ℝ]) (i : Fin n)
    (p : Fin 4) : Continuous fun g => ∫ x, weight s (pack m _ (first hb (jet μ hu g),
      second hb (jet μ hu g) q i p) x) ∂m :=
  ((isGrowth_weight (F := Vec n H) hs).continuous_integral (by linarith)).comp
    ((pack m (ENNReal.ofReal (s + 2))).continuous.comp (Continuous.prodMk
      (continuous_pi fun _ => continuous_jet hu _) (continuous_pi fun _ => continuous_jet hu _)))

variable (hu : Continuous u)
  (hi : ∀ (γ : Γ) (g : hypGroup ℍ[ℝ] n), u (γ • g) = π γ (u g) + a γ)
include hi

theorem jet_smul {φ : Test n} (hφ : ∫ g, fn φ g ∂μ = 0) (γ : Γ) (g : hypGroup ℍ[ℝ] n) :
    jet μ hu (γ • g) φ = π γ (jet μ hu g φ) :=
  jet_affine hu (fun k => (congrArg u (mul_assoc (γ : hypGroup ℍ[ℝ] n) g k)).trans
    (hi γ (g * k))) hφ

variable (D : Domain μ Γ) (hD : IsCompact (closure D.carrier))
include D hD

/-- The families of averages are bounded on the group. -/
theorem exists_pack_bound {φ ψ : Fin n × Fin 4 → Test n} (hφ : ∀ k, ∫ g, fn (φ k) g ∂μ = 0)
    (hψ : ∀ k, ∫ g, fn (ψ k) g ∂μ = 0) : ∃ R : ℝ, ∀ g,
      ‖pack m (ENNReal.ofReal (s + 2)) (fun k => jet μ hu g (φ k), fun k => jet μ hu g (ψ k))‖ ≤
        R := by
  have h1 : ∀ φ : Fin n × Fin 4 → Test n, (∀ k, ∫ g, fn (φ k) g ∂μ = 0) →
      ∃ C : ℝ, ∀ g, ‖fun k => jet μ hu g (φ k)‖ ≤ C := fun φ hφ => by
    choose C hC using fun k => exists_bound D hD (continuous_jet (μ := μ) hu (φ k)) fun γ g => by
      rw [jet_smul hu hi (hφ k), LinearIsometryEquiv.norm_map]
    have h0 : ∀ k, 0 ≤ C k := fun k => (norm_nonneg _).trans (hC k 1)
    exact ⟨∑ k, C k, fun g => (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun k _ => h0 k)).2
      fun k => (hC k g).trans (Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ k))⟩
  obtain ⟨C, hC⟩ := h1 φ hφ
  obtain ⟨C', hC'⟩ := h1 ψ hψ
  refine ⟨‖pack m (ENNReal.ofReal (s + 2)) (H := H) (K := Fin n × Fin 4)‖ * max C C', fun g => ?_⟩
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [Prod.norm_def]
  exact max_le_max (hC g) (hC' g)

variable [Countable Γ] [μ.IsMulRightInvariant] [MulAction Γ X] [MeasurableConstSMul Γ X]
  [SMulInvariantMeasure Γ X m]

/-- The integral of `flux` over a fundamental domain is 0. -/
theorem setIntegral_flux (hs : 0 ≤ s) (hπ : ∀ γ f, ∀ᵐ x ∂m, ‖π γ f x‖ = ‖f (γ⁻¹ • x)‖) (q : ℍ[ℝ])
    (i : Fin n) (p : Fin 4) :
    IntegrableOn (fun g => flux hb (jet μ hu g) q i p) D.carrier μ ∧
      ∫ g in D.carrier, flux hb (jet μ hu g) q i p ∂μ = 0 := by
  obtain ⟨v, hv, hvp⟩ := exists_op_eq (n := n) i p
  obtain ⟨R, hR⟩ := exists_pack_bound (μ := μ) (s := s) (φ := fun k => op k.1 (qu k.2) (base hb))
    (ψ := fun k => op i (qu p * q) (op k.1 (qu k.2 * q) (base hb))) hu hi D hD
    (fun k => integral_fn_op μ _ _ _) fun k => integral_fn_op μ _ _ _
  obtain ⟨R', hR'⟩ := exists_pack_bound (μ := μ) (s := s)
    (φ := fun k => op i (qu p * 1) (op k.1 (qu k.2 * 1) (base hb)))
    (ψ := fun k => op i (qu p) (op i (qu p * q) (op k.1 (qu k.2 * q) (base hb)))) hu hi D hD
    (fun k => integral_fn_op μ _ _ _) fun k => integral_fn_op μ _ _ _
  refine setIntegral_deriv D hD (hv := hv) (continuous_integral_weight hb hs hu q i p)
    (fun γ g => ?_) (hasDerivAt_integral_weight hb hs hu hv hvp q) (C := (2 + s) *
      (2 ^ (s + 2) * (max R R' ^ (s + 2) + max R R' ^ (s + 2)))) fun g => ?_
  · exact integral_weight_smul s (L := (π γ).toLinearEquiv.toLinearMap) (hπ γ)
      (fun k => jet_smul hu hi (integral_fn_op μ _ _ _) γ g)
      fun k => jet_smul hu hi (integral_fn_op μ _ _ _) γ g
  · exact (isGrowth_weight (F := Vec n H) hs).norm_integral_deriv_le (by linarith)
      ((hR g).trans (le_max_left _ _)) ((hR' g).trans (le_max_right _ _))

/-- **A harmonic equivariant function has no derivatives.** -/
theorem first_eq_zero (hn : 2 ≤ n) (hs0 : 0 < s)
    (hs : ((n + 2) * s) ^ 2 < 4 * (n + 1) * ((4 * n - 1) * s + 4 * n))
    (hπ : ∀ γ f, ∀ᵐ x ∂m, ‖π γ f x‖ = ‖f (γ⁻¹ • x)‖)
    (hS : ∀ g, jet μ hu g (lap op (base hb)) = 0) (g : hypGroup ℍ[ℝ] n) (k : Fin n × Fin 4) :
    first hb (jet μ hu g) k = 0 := by
  have hJ : ∀ g j r, jet μ hu g (op j (qu r) (lap op (base hb))) = 0 := fun g j r => by
    obtain ⟨v, hv, hvp⟩ := exists_op_eq (n := n) j r
    have h1 := hasDerivAt_jet (μ := μ) hu hv g (lap op (base hb))
    simp only [hS] at h1
    rw [hvp]
    exact h1.unique (hasDerivAt_const (0 : ℝ) _)
  obtain ⟨κ, hκ⟩ := exists_flux_le (m := m) (H := H) hb hn hs0 hs
  have hf := setIntegral_flux hb hu hi D hD hs0.le hπ
  have h1 : ∀ q, IntegrableOn (fun g => ∑ i, ∑ p, flux hb (jet μ hu g) q i p) D.carrier μ :=
    fun q => integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun p _ => (hf q i p).1
  have h2 : ∀ q, ∫ g in D.carrier, ∑ i, ∑ p, flux hb (jet μ hu g) q i p ∂μ = 0 := fun q => by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun p _ => (hf q i p).1]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum _ fun p _ => (hf q i p).1]
    exact Finset.sum_eq_zero fun p _ => (hf q i p).2
  obtain ⟨i1, i2⟩ := integral_combination (h1 1) (h1 qi) (h1 qj) (h1 qk) κ (3 * n) (n + 2)
  rw [h2, h2, h2, h2] at i2
  simp only [mul_zero, add_zero, sub_zero] at i2
  have h0 : 0 < s + 2 := by linarith
  have hc : Continuous fun g => first hb (jet μ hu g) k := continuous_jet hu _
  have h3 := setIntegral_mono_on ((integrableOn_domain D hD
    (hc.norm.rpow_const fun _ => Or.inr h0.le)).const_mul _) i1 D.measurableSet
    fun g _ => hκ (jet μ hu g) (hS g) (hJ g) k
  rw [i2, integral_const_mul] at h3
  have h4 : (0 : ℝ) < 4 * n + 8 := by positivity
  have h5 : ∫ g in D.carrier, ‖first hb (jet μ hu g) k‖ ^ (s + 2) ∂μ ≤ 0 := by
    by_contra h6
    have h7 := mul_pos h4 (not_le.1 h6)
    linarith
  exact eq_zero_of_setIntegral_le D hD hc (fun γ g => by
    change ‖jet μ hu (γ • g) (op k.1 (qu k.2) (base hb))‖ = _
    rw [jet_smul hu hi (integral_fn_op μ _ _ _), LinearIsometryEquiv.norm_map]
    rfl) h0 h5 g

end Equivariant

/-! ### The theorem -/

/-- **Lattices in `Sp(n,1)` have fixed points on `L ^ r`.** Let `Γ` be a torsion-free cocompact
lattice in `Sp(n,1)`, `2 ≤ n`, that preserves a measure `m` on `X`, and suppose that no invariant
set has finite positive measure. Let `π` be a linear action of `Γ` by isometries of `L ^ r` of `X`
with values in a Hilbert space, with `‖π γ f x‖ = ‖f (γ⁻¹ x)‖` for almost every `x`. If `2 < r`
and `((n + 2) (r - 2))² < 4 (n + 1) ((4 n - 1) (r - 2) + 4 n)`, every affine action
`f ↦ π γ f + a γ` has a fixed point. -/
theorem exists_fixed_point {n : ℕ} (hn : 2 ≤ n) {Γ : Subgroup (hypGroup ℍ[ℝ] n)}
    (hΓ : IsUniformLattice Γ) {X : Type} [MeasurableSpace X] {m : Measure X} [MulAction Γ X]
    [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X m] (hX : NoFinitePart Γ m) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {r : ℝ} (hr : 2 < r)
    (hrn : ((n + 2) * (r - 2)) ^ 2 < 4 * (n + 1) * ((4 * n - 1) * (r - 2) + 4 * n))
    [Fact (1 ≤ ENNReal.ofReal r)]
    (π : Γ →* (Lp H (ENNReal.ofReal r) m ≃ₗᵢ[ℝ] Lp H (ENNReal.ofReal r) m))
    (hπ : ∀ γ f, ∀ᵐ x ∂m, ‖π γ f x‖ = ‖f (γ⁻¹ • x)‖) (a : Γ → Lp H (ENNReal.ofReal r) m)
    (ha : ∀ γ δ, a (γ * δ) = π γ (a δ) + a γ) :
    ∃ f : Lp H (ENNReal.ofReal r) m, ∀ γ, π γ f + a γ = f := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, (sub_add_cancel r 2).symm⟩
  letI : MeasurableSpace (hypGroup ℍ[ℝ] n) := borel _
  haveI : BorelSpace (hypGroup ℍ[ℝ] n) := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (hypGroup ℍ[ℝ] n), μ.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  haveI := isMulRightInvariant_of_isUniformLattice μ hΓ
  haveI := hΓ.discrete
  haveI : Countable Γ := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  obtain ⟨D₀, hD₀, hD, hDu⟩ :=
    fundamentalDomainOfUniform Γ (hypGroup ℍ[ℝ] n) (isUniformAction_group hΓ)
  obtain ⟨D, rfl⟩ : ∃ D : Domain μ Γ, D.carrier = D₀ :=
    ⟨⟨D₀, hD₀, ((measure_mono subset_closure).trans_lt hD.measure_lt_top).ne, hDu⟩, rfl⟩
  -- a density that contracts
  obtain ⟨Q, ε, hT⟩ := hasKazhdanPropertyT_of_isUniformLattice hn hΓ
  obtain ⟨K, hK, hcon⟩ := exists_contraction (μ := μ) hT D hD
  obtain ⟨b, hb, h0, h1, hpos⟩ := exists_profile_pos μ hK
  have hp := continuous_fn (base (n := n) hb)
  have hpc := hasCompactSupport_fn (base (n := n) hb)
  obtain ⟨c, -, hc1, hc⟩ := hcon _ hp hpc h0 h1 hpos
  have hr0 : 0 < s + 2 := two_pos.trans hr
  have hr1 : 1 ≤ s + 2 := one_le_two.trans hr.le
  have hcr : ∀ u : hypGroup ℍ[ℝ] n → Lp H (ENNReal.ofReal (s + 2)) m, Continuous u →
      (∀ (γ : Γ) (g : hypGroup ℍ[ℝ] n), u (γ • g) = π γ (u g)) →
        ∫ g in D.carrier, ‖conv μ (fn (base hb)) u g‖ ^ (s + 2) ∂μ ≤
          c * ∫ g in D.carrier, ‖u g‖ ^ (s + 2) ∂μ := fun u hu hi =>
    setIntegral_rpow_conv_le D hD hr0 hr.le hp hpc h0 h1 (π := fun γ F => koopman Γ m γ F)
      (fun Φ hΦ hΦi => hc (Lp ℝ 2 m) (koopman Γ m) (fun F hF => koopman_eq_zero hX hF) Φ hΦ hΦi)
      hu fun γ g => power_eq_koopman hr0 γ (by
        rw [hi]
        exact hπ γ (u g))
  -- the harmonic function
  obtain ⟨u, hu, hi, hP⟩ := exists_conv_eq (π := π) (b := a) hΓ.discrete D hD ha hp hpc h0 h1 hr1
    hc1 hcr
  have hq := continuous_fn (lap op (base (n := n) hb))
  have hqc := hasCompactSupport_fn (lap op (base (n := n) hb))
  have hS : ∀ g, jet μ hu g (lap op (base hb)) = 0 := by
    have hSc := continuous_jet (μ := μ) hu (lap op (base hb))
    have hSi := jet_smul (μ := μ) hu hi (integral_fn_lap μ hb)
    have hPS : ∀ g, conv μ (fn (base hb)) (fun g => jet μ hu g (lap op (base hb))) g =
        jet μ hu g (lap op (base hb)) := fun g => by
      have h2 := conv_comm (μ := μ) hp hpc (isRadial_base hb) hq hqc (isRadial_lap hb) hu g
      rw [show conv μ (fn (base hb)) u = u from funext hP] at h2
      exact h2.symm
    have h2 := hcr _ hSc hSi
    simp only [hPS] at h2
    refine eq_zero_of_setIntegral_le D hD hSc (fun γ g => by
      rw [hSi, LinearIsometryEquiv.norm_map]) hr0 ?_
    by_contra h3
    have h4 := mul_pos (sub_pos.2 hc1) (not_le.1 h3)
    linarith
  -- it is constant
  have hs0 : 0 < s := by linarith
  rw [add_sub_cancel_right] at hrn
  have hconst := eq_of_jet_eq_zero hb (one_le_two.trans hn) hu hP fun g j r =>
    first_eq_zero hb hu hi D hD hn hs0 hrn hπ hS g (j, r)
  refine ⟨u 1, fun γ => ?_⟩
  rw [← hi γ 1]
  exact hconst _

end GroupApproximation.Taut.Lr
