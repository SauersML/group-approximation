import GroupApproximation.Taut.Lr.DomainAction
import Mathlib.MeasureTheory.Group.Prod

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# From one lattice to another

Let `Γ` and `Γ₀` be lattices in a unimodular group `G`, and let `Γ` act by affine isometries
`f ↦ π γ f + a γ` on `L ^ p` of a space `X`, such that `Γ` preserves the measure of `X` and `π`
moves the norms of the values by the action on `X`. Suppose that `F₀ : G → L ^ p` is measurable with
`F₀ (γ g) = π γ (F₀ g) + a γ`, and that for every `k` in `Γ₀` the function `F₀ (g k) - F₀ g` is in
`L ^ p` of a fundamental domain of `Γ`. If all actions of `Γ₀` on `L ^ p` that come from an action
that preserves a measure have fixed points, then `a` is bounded (`exists_bound_of_induced`).

The functions `F₀ (g k) - F₀ g` form a cocycle of an action of `Γ₀` that is twisted by a cocycle
with values in `Γ`, and a fixed point turns `F₀` into a function `F` with the same behaviour under
`Γ` that is invariant under `Γ₀` from the right (`exists_invariant`). The norm of `F` is at most
some `C` on more than half of the cosets `g Γ₀`. So for every `γ` there is a `g` with `‖F g‖ ≤ C`
and `‖F (γ g)‖ ≤ C`, and `‖a γ‖ ≤ 2 C` (`exists_bound_of_invariant`).

The induction of affine actions from a lattice that is integrable of order `p` is due to Y. Shalom
(2000) for `p = 2` and to U. Bader, A. Furman, T. Gelander and N. Monod (2007). That two lattices in
one group have the same critical exponent, if they are integrable, is a theorem of A. Marrakchi and
M. de la Salle (arXiv:2001.02490).
-/

open Filter MeasureTheory Topology

noncomputable section

namespace GroupApproximation.Taut.Lr

open Kazhdan (Domain)

/-! ### A function that is invariant from the right gives a bound -/

section Bound

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {Γ Γ₀ : Subgroup G} [Countable Γ₀]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : G → E}

/-- In a fundamental domain of `Γ₀` a set of more than half of the measure meets its translates. -/
theorem exists_mem_translate (D₀ : Domain μ Γ₀) {Q : Set G} (hQ : MeasurableSet Q)
    (hi : ∀ (k : Γ₀) (g : G), k • g ∈ Q ↔ g ∈ Q)
    (h : (μ.restrict D₀.carrier).real Set.univ / 2 < (μ.restrict D₀.carrier).real Q) (x : G) :
    ∃ g, g ∈ Q ∧ g * x ∈ Q := by
  by_contra hcon
  push Not at hcon
  obtain ⟨f, hf⟩ : ∃ f : G → ℝ, f = Q.indicator fun _ => 1 := ⟨_, rfl⟩
  have f1 : ∀ g ∈ Q, f g = 1 := fun g hg => by rw [hf, Set.indicator_of_mem hg]
  have f0 : ∀ g ∉ Q, f g = 0 := fun g hg => by rw [hf, Set.indicator_of_notMem hg]
  have h1 := D₀.setIntegral_mul_right (f := f) (fun k g => by
    by_cases hg : g ∈ Q
    · rw [f1 g hg, f1 _ ((hi k g).2 hg)]
    · rw [f0 g hg, f0 _ (mt (hi k g).1 hg)]) x
  have h2 : ∫ g in D₀.carrier, f g ∂μ = (μ.restrict D₀.carrier).real Q := by
    rw [hf, integral_indicator_const (1 : ℝ) hQ, smul_eq_mul, mul_one]
  have hfm : Measurable f := by
    rw [hf]
    exact measurable_const.indicator hQ
  have hb : ∀ g, ‖f g‖ ≤ 1 := fun g => by
    by_cases hg : g ∈ Q
    · rw [f1 g hg, norm_one]
    · rw [f0 g hg, norm_zero]
      exact zero_le_one
  have i1 : Integrable f (μ.restrict D₀.carrier) :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ hb)
  have i2 : Integrable (fun g => f (g * x)) (μ.restrict D₀.carrier) :=
    Integrable.of_bound (hfm.comp (continuous_mul_const x).measurable).aestronglyMeasurable 1
      (ae_of_all _ fun g => hb _)
  have h3 : ∫ g in D₀.carrier, (f g + f (g * x)) ∂μ ≤ ∫ _ in D₀.carrier, (1 : ℝ) ∂μ := by
    refine integral_mono (i1.add i2) (integrable_const _) fun g => ?_
    change f g + f (g * x) ≤ 1
    by_cases hg : g ∈ Q
    · rw [f1 g hg, f0 _ (hcon g hg), add_zero]
    · rw [f0 g hg, zero_add]
      exact (le_abs_self _).trans (hb _)
  rw [integral_add i1 i2, h1, h2, integral_const, smul_eq_mul, mul_one] at h3
  linarith

/-- **An affine action is bounded if it has a function that is invariant under a lattice from the
right.** -/
theorem exists_bound_of_invariant (D₀ : Domain μ Γ₀) {π : Γ →* (E ≃ₗᵢ[ℝ] E)} {a : Γ → E}
    (hm : Measurable fun g => ‖F g‖) (hF : ∀ (γ : Γ) (g : G), F (γ • g) = π γ (F g) + a γ)
    (hr : ∀ k : Γ₀, ∀ᵐ g ∂μ, F (g * k) = F g) : ∃ C : ℝ, ∀ γ, ‖a γ‖ ≤ C := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → Set G, ∀ n g, g ∈ Q n ↔ ∀ k : Γ₀, ‖F (k • g)⁻¹‖ ≤ n :=
    ⟨fun n => {g | ∀ k : Γ₀, ‖F (k • g)⁻¹‖ ≤ n}, fun _ _ => Iff.rfl⟩
  have hQm : ∀ n, MeasurableSet (Q n) := fun n => by
    have h : Q n = ⋂ k : Γ₀, {g | ‖F (k • g)⁻¹‖ ≤ n} := Set.ext fun g => by
      rw [hQ, Set.mem_iInter]
      rfl
    rw [h]
    refine MeasurableSet.iInter fun k => measurableSet_le ?_ measurable_const
    have h1 : Continuous fun g : G => ((k : G) * g)⁻¹ := (continuous_const_mul (k : G)).inv
    exact hm.comp h1.measurable
  have hQi : ∀ n (k : Γ₀) (g : G), k • g ∈ Q n ↔ g ∈ Q n := fun n k g => by
    rw [hQ, hQ]
    refine ⟨fun h l => ?_, fun h l => ?_⟩
    · have h1 := h (l * k⁻¹)
      rwa [smul_smul, inv_mul_cancel_right] at h1
    · rw [smul_smul]
      exact h _
  have hQu : ∀ᵐ g ∂μ, g ∈ ⋃ n, Q n := by
    have h1 : ∀ᵐ g ∂μ, ∀ k : Γ₀, F (g⁻¹ * k) = F g⁻¹ :=
      ae_all_iff.2 fun k => (quasiMeasurePreserving_inv μ).ae (hr k)
    filter_upwards [h1] with g hg
    obtain ⟨n, hn⟩ := exists_nat_ge ‖F g⁻¹‖
    refine Set.mem_iUnion.2 ⟨n, (hQ n g).2 fun k => ?_⟩
    have h2 : (k • g)⁻¹ = g⁻¹ * ((k⁻¹ : Γ₀) : G) := mul_inv_rev (k : G) g
    rw [h2, hg]
    exact hn
  -- one of these sets is more than half of a fundamental domain
  obtain ⟨ν, hν⟩ : ∃ ν, ν = μ.restrict D₀.carrier := ⟨_, rfl⟩
  haveI : IsFiniteMeasure ν := by
    rw [hν]
    infer_instance
  have hV : 0 < ν.real Set.univ := by
    change 0 < (ν Set.univ).toReal
    rw [hν, Measure.restrict_apply_univ]
    exact D₀.measureReal_pos
  have h1 : Tendsto (fun n => ν.real (Q n)) atTop (𝓝 (ν.real Set.univ)) := by
    have h2 := tendsto_measure_iUnion_atTop (μ := ν) (s := Q) fun i j hij g hg =>
      (hQ j g).2 fun k => ((hQ i g).1 hg k).trans (Nat.cast_le.2 hij)
    have h3 : ν (⋃ n, Q n) = ν Set.univ := by
      refine measure_congr (eventuallyEq_univ.2 ?_)
      rw [hν]
      exact ae_restrict_of_ae hQu
    rw [h3] at h2
    exact (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp h2
  obtain ⟨n, hn⟩ := (h1.eventually_const_lt (half_lt_self hV)).exists
  rw [hν] at hn
  refine ⟨n + n, fun γ => ?_⟩
  obtain ⟨g, hg, hg'⟩ := exists_mem_translate D₀ (hQm n) (hQi n) hn (γ : G)⁻¹
  have k1 := (hQ n g).1 hg 1
  have k2 := (hQ n _).1 hg' 1
  have e : (g * (γ : G)⁻¹)⁻¹ = γ • g⁻¹ :=
    (mul_inv_rev g (γ : G)⁻¹).trans (congrArg (fun x => x * g⁻¹) (inv_inv (γ : G)))
  rw [one_smul] at k1 k2
  rw [e, hF] at k2
  have k3 : a γ = π γ (F g⁻¹) + a γ - π γ (F g⁻¹) := (add_sub_cancel_left _ _).symm
  rw [k3]
  refine (norm_sub_le _ _).trans (add_le_add k2 ?_)
  rw [LinearIsometryEquiv.norm_map]
  exact k1

end Bound

/-! ### The induced action -/

/-- The theorem on twisted actions, for an isometry onto `L ^ p` of the product measure. -/
theorem exists_fixed_prod {K Γ : Type*} {S X H : Type} [Group K] [MulAction K S]
    [MeasurableSpace S] [Group Γ] [MeasurableSpace Γ] (σ : Turn K S Γ) [Countable Γ]
    [DiscreteMeasurableSpace Γ] [MeasurableConstSMul K S] {ν : Measure S} [SigmaFinite ν]
    [SMulInvariantMeasure K S ν] [MeasurableSpace X] {m : Measure X} [SigmaFinite m]
    [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X m]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {p : ENNReal} [Fact (1 ≤ p)]
    {π : Γ →* (Lp H p m ≃ₗᵢ[ℝ] Lp H p m)} (hπ : ∀ γ f, ∀ᵐ x ∂m, ‖π γ f x‖ = ‖f (γ⁻¹ • x)‖)
    (Φ : Lp (Lp H p m) p ν ≃ₗᵢ[ℝ] Lp H p (ν.prod m))
    (hΦ : ∀ f, ∀ᵐ d ∂ν, ∀ᵐ x ∂m, Φ f (d, x) = f d x) (hfix : HasFixedLp K H p)
    {c : K → Lp (Lp H p m) p ν} (hc : ∀ k l, c (k * l) = σ.twist π ν p k (c l) + c k) :
    ∃ V, ∀ k, σ.twist π ν p k V + c k = V :=
  σ.exists_fixed_twist hπ Φ hΦ hfix hc

section Induced

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {Γ Γ₀ : Subgroup G} [Countable Γ]
  (D : Domain μ Γ)

instance : MeasurableConstSMul Γ₀ (Point D) := ⟨fun k => measurable_const_smul (k : G)⟩

instance : SMulInvariantMeasure Γ₀ (Point D) (pointMeasure D) :=
  ⟨fun k _ hs => (measurePreserving_smul (k : G) (pointMeasure D)).measure_preimage
    hs.nullMeasurableSet⟩

section Act

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {π : Γ →* (E ≃ₗᵢ[ℝ] E)} {a : Γ → E}

theorem act_domain (k : Γ₀) (f : Point D → E) (d : Point D) :
    (domainTurn D Γ₀).act π k f d =
      π (ret D (d.1 * (k : G)))⁻¹ (f (red D (d.1 * (k : G)))) := by
  change π (ret D (d.1 * ((k⁻¹ : Γ₀) : G)⁻¹))⁻¹ (f (red D (d.1 * ((k⁻¹ : Γ₀) : G)⁻¹))) = _
  rw [Subgroup.coe_inv, inv_inv]

/-- The twisted action on the differences of an equivariant function. -/
theorem act_sub {F : G → E} (hF : ∀ (γ : Γ) (g : G), F (γ • g) = π γ (F g) + a γ) (k l : Γ₀)
    (d : Point D) : (domainTurn D Γ₀).act π k (fun d => F (d.1 * (l : G)) - F d.1) d =
      F (d.1 * (k : G) * (l : G)) - F (d.1 * (k : G)) := by
  rw [act_domain]
  change π (ret D (d.1 * (k : G)))⁻¹ (F ((red D (d.1 * (k : G))).1 * (l : G)) -
    F (ret D (d.1 * (k : G)) • (d.1 * (k : G)))) = _
  rw [coe_red_mul, hF, hF, add_sub_add_right_eq_sub, ← map_sub, rep_inv_apply]

variable (π) in
/-- The function `F₀` on the group, plus the function `V` on the domain, which is carried over
the group by the linear action. -/
def glued (V : Point D → E) (F₀ : G → E) (g : G) : E := π (ret D g)⁻¹ (V (red D g)) + F₀ g

variable {F₀ : G → E}

theorem glued_smul (V : Point D → E) (hFa : ∀ (γ : Γ) (g : G), F₀ (γ • g) = π γ (F₀ g) + a γ)
    (γ : Γ) (g : G) : glued D π V F₀ (γ • g) = π γ (glued D π V F₀ g) + a γ := by
  rw [glued, glued, ret_smul, red_smul, mul_inv_rev, inv_inv, map_mul, hFa, map_add]
  exact (add_assoc _ _ _).symm

theorem glued_coe (V : Point D → E) (d : Point D) :
    glued D π V F₀ d.1 = V d + F₀ d.1 := by
  rw [glued, ret_of_mem D d.2, red_coe, inv_one, map_one]
  rfl

theorem glued_mul (V : Point D → E) {k : Γ₀} {d : Point D}
    (h : V d = (domainTurn D Γ₀).act π k V d + (F₀ (d.1 * (k : G)) - F₀ d.1)) :
    glued D π V F₀ (d.1 * (k : G)) = glued D π V F₀ d.1 := by
  rw [glued_coe D V d, h, act_domain, glued]
  abel

theorem measurable_norm_glued {V : Point D → E} (hV : StronglyMeasurable V)
    (hF : StronglyMeasurable F₀) : Measurable fun g => ‖glued D π V F₀ g‖ := by
  have h : Measurable fun q : Γ × G => ‖π q.1⁻¹ (V (red D q.2)) + F₀ q.2‖ :=
    measurable_from_prod_countable_right fun γ =>
      (((π γ⁻¹).continuous.comp_stronglyMeasurable
        (hV.comp_measurable (measurable_red D))).add hF).norm.measurable
  have h1 : Measurable fun g : G => (ret D g, g) := (measurable_ret D).prodMk measurable_id
  simp only [glued]
  exact h.comp h1

variable {p : ENNReal} [Fact (1 ≤ p)]

/-- The differences of an equivariant function are a cocycle for the twisted action. -/
theorem toLp_sub_mul (hFa : ∀ (γ : Γ) (g : G), F₀ (γ • g) = π γ (F₀ g) + a γ)
    (hc : ∀ k : Γ₀, MemLp (fun d : Point D => F₀ (d.1 * (k : G)) - F₀ d.1) p (pointMeasure D))
    (k l : Γ₀) : (hc (k * l)).toLp _ =
      (domainTurn D Γ₀).twist π (pointMeasure D) p k ((hc l).toLp _) + (hc k).toLp _ := by
  rw [Turn.twist_apply]
  refine Lp.ext ?_
  filter_upwards [(hc (k * l)).coeFn_toLp, (hc k).coeFn_toLp,
    (domainTurn D Γ₀).opLp_ae π k ((hc l).toLp _),
    (domainTurn D Γ₀).act_congr π (hc l).coeFn_toLp k,
    Lp.coeFn_add ((domainTurn D Γ₀).opLp π k ((hc l).toLp _)) ((hc k).toLp _)]
    with d h1 h2 h3 h4 h5
  refine h1.trans (Eq.trans ?_ h5.symm)
  rw [Pi.add_apply, h2, h3, h4, act_sub D hFa, sub_add_sub_cancel, Subgroup.coe_mul, mul_assoc]

theorem glued_mul_ae
    (hc : ∀ k : Γ₀, MemLp (fun d : Point D => F₀ (d.1 * (k : G)) - F₀ d.1) p (pointMeasure D))
    {V : Lp E p (pointMeasure D)} {k : Γ₀}
    (hV : (domainTurn D Γ₀).twist π (pointMeasure D) p k V + (hc k).toLp _ = V) :
    ∀ᵐ d ∂pointMeasure D, glued D π V F₀ (d.1 * (k : G)) = glued D π V F₀ d.1 := by
  rw [Turn.twist_apply] at hV
  filter_upwards [(domainTurn D Γ₀).opLp_ae π k V, (hc k).coeFn_toLp,
    Lp.coeFn_add ((domainTurn D Γ₀).opLp π k V) ((hc k).toLp _)] with d h1 h2 h3
  have h := congrArg (fun W : Lp E p (pointMeasure D) => W d) hV
  refine glued_mul D V (h.symm.trans (h3.trans ?_))
  rw [Pi.add_apply, h1, h2]

/-- A fixed point of the twisted action makes `F₀` invariant from the right. -/
theorem glued_mul_right (hFa : ∀ (γ : Γ) (g : G), F₀ (γ • g) = π γ (F₀ g) + a γ)
    (hc : ∀ k : Γ₀, MemLp (fun d : Point D => F₀ (d.1 * (k : G)) - F₀ d.1) p (pointMeasure D))
    {V : Lp E p (pointMeasure D)} {k : Γ₀}
    (hV : (domainTurn D Γ₀).twist π (pointMeasure D) p k V + (hc k).toLp _ = V) :
    ∀ᵐ g ∂μ, glued D π V F₀ (g * (k : G)) = glued D π V F₀ g := by
  refine ae_of_ae_point D (P := fun g => glued D π V F₀ (g * (k : G)) = glued D π V F₀ g)
    (fun γ g h => ?_) (glued_mul_ae D hc hV)
  have h1 : glued D π V F₀ (γ • (g * (k : G))) = glued D π V F₀ (γ • g) :=
    (congrArg (glued D π V F₀) (mul_assoc (γ : G) g (k : G)).symm).trans h
  rw [glued_smul D V hFa γ (g * (k : G)), glued_smul D V hFa γ g] at h1
  exact (π γ).injective (add_right_cancel h1)

end Act

variable {X H : Type} [MeasurableSpace X] {m : Measure X} [SigmaFinite m] [MulAction Γ X]
  [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X m] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {p : ENNReal} [Fact (1 ≤ p)] {π : Γ →* (Lp H p m ≃ₗᵢ[ℝ] Lp H p m)}
  {a : Γ → Lp H p m} {F₀ : G → Lp H p m}

/-- The twisted action on the domain has a fixed point. -/
theorem exists_fixed_domain (hπ : ∀ γ f, ∀ᵐ x ∂m, ‖π γ f x‖ = ‖f (γ⁻¹ • x)‖)
    (hfix : HasFixedLp Γ₀ H p)
    (Φ : Lp (Lp H p m) p (pointMeasure D) ≃ₗᵢ[ℝ] Lp H p ((pointMeasure D).prod m))
    (hΦ : ∀ f, ∀ᵐ d ∂pointMeasure D, ∀ᵐ x ∂m, Φ f (d, x) = f d x)
    (hFa : ∀ (γ : Γ) (g : G), F₀ (γ • g) = π γ (F₀ g) + a γ)
    (hc : ∀ k : Γ₀, MemLp (fun d : Point D => F₀ (d.1 * (k : G)) - F₀ d.1) p (pointMeasure D)) :
    ∃ V : Lp (Lp H p m) p (pointMeasure D), ∀ k : Γ₀,
      (domainTurn D Γ₀).twist π (pointMeasure D) p k V + (hc k).toLp _ = V :=
  exists_fixed_prod (domainTurn D Γ₀) hπ Φ hΦ hfix
    (c := fun k => (hc k).toLp _) fun k l => toLp_sub_mul D hFa hc k l

/-- **A fixed point makes an equivariant function invariant from the right.** -/
theorem exists_invariant (hπ : ∀ γ f, ∀ᵐ x ∂m, ‖π γ f x‖ = ‖f (γ⁻¹ • x)‖)
    (hfix : HasFixedLp Γ₀ H p)
    (Φ : Lp (Lp H p m) p (pointMeasure D) ≃ₗᵢ[ℝ] Lp H p ((pointMeasure D).prod m))
    (hΦ : ∀ f, ∀ᵐ d ∂pointMeasure D, ∀ᵐ x ∂m, Φ f (d, x) = f d x)
    (hF : StronglyMeasurable F₀) (hFa : ∀ (γ : Γ) (g : G), F₀ (γ • g) = π γ (F₀ g) + a γ)
    (hL : ∀ k : Γ₀, MemLp (fun g => F₀ (g * (k : G)) - F₀ g) p (μ.restrict D.carrier)) :
    ∃ F : G → Lp H p m, (Measurable fun g => ‖F g‖) ∧
      (∀ (γ : Γ) (g : G), F (γ • g) = π γ (F g) + a γ) ∧
        ∀ k : Γ₀, ∀ᵐ g ∂μ, F (g * (k : G)) = F g := by
  have hc : ∀ k : Γ₀, MemLp (fun d : Point D => F₀ (d.1 * (k : G)) - F₀ d.1) p (pointMeasure D) :=
    fun k => (hL k).comp_measurePreserving (measurePreserving_coe D)
  obtain ⟨V, hV⟩ := exists_fixed_domain D hπ hfix Φ hΦ hFa hc
  exact ⟨glued D π V F₀, measurable_norm_glued D (Lp.stronglyMeasurable V) hF,
    glued_smul D V hFa, fun k => glued_mul_right D hFa hc (hV k)⟩

/-- **The cocycle of an action of one lattice is bounded if the other lattice has fixed points.** -/
theorem exists_bound_of_induced [Countable Γ₀] (D₀ : Domain μ Γ₀)
    (hπ : ∀ γ f, ∀ᵐ x ∂m, ‖π γ f x‖ = ‖f (γ⁻¹ • x)‖) (hfix : HasFixedLp Γ₀ H p)
    (Φ : Lp (Lp H p m) p (pointMeasure D) ≃ₗᵢ[ℝ] Lp H p ((pointMeasure D).prod m))
    (hΦ : ∀ f, ∀ᵐ d ∂pointMeasure D, ∀ᵐ x ∂m, Φ f (d, x) = f d x)
    (hF : StronglyMeasurable F₀) (hFa : ∀ (γ : Γ) (g : G), F₀ (γ • g) = π γ (F₀ g) + a γ)
    (hL : ∀ k : Γ₀, MemLp (fun g => F₀ (g * (k : G)) - F₀ g) p (μ.restrict D.carrier)) :
    ∃ C : ℝ, ∀ γ, ‖a γ‖ ≤ C := by
  obtain ⟨F, h1, h2, h3⟩ := exists_invariant D hπ hfix Φ hΦ hF hFa hL
  exact exists_bound_of_invariant D₀ h1 h2 h3

end Induced

end GroupApproximation.Taut.Lr
