import GroupApproximation.Taut.Kazhdan.InduceSpace
import GroupApproximation.Taut.Lr.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The action on a fundamental domain

Let `D` be a fundamental domain of finite measure for a countable subgroup `Γ` of a unimodular group
`G`. Every `g` in `G` has the form `γ⁻¹ d` with exactly one `γ` in `Γ` and `d` in `D`; here `γ` is
`ret D g` and `d` is `red D g`. The group `G` acts on `D` by `k d = red D (d k⁻¹)`. This is the
action on the space of the cosets `Γ g`. It preserves the measure, and `ret D (d k⁻¹)` is a cocycle
with values in `Γ` (`ret_mul_inv`, `domainTurn`).
-/

open MeasureTheory

noncomputable section

namespace GroupApproximation.Taut.Lr

open Kazhdan (Domain)

section Algebra

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}
  {Γ : Subgroup G} (D : Domain μ Γ)

/-- The element of `Γ` that moves `g` into the domain. -/
def ret (g : G) : Γ := (D.existsUnique g).choose

theorem ret_smul_mem (g : G) : ret D g • g ∈ D.carrier := (D.existsUnique g).choose_spec.1

theorem eq_ret {g : G} {γ : Γ} (h : γ • g ∈ D.carrier) : γ = ret D g :=
  (D.existsUnique g).choose_spec.2 γ h

theorem ret_smul (γ : Γ) (g : G) : ret D (γ • g) = ret D g * γ⁻¹ := by
  refine (eq_ret D ?_).symm
  rw [mul_smul, inv_smul_smul]
  exact ret_smul_mem D g

theorem ret_of_mem {g : G} (h : g ∈ D.carrier) : ret D g = 1 :=
  (eq_ret D (by rwa [one_smul])).symm

/-- The points of the domain. -/
def Point : Type _ := D.carrier

/-- The point of the domain in the orbit of `g`. -/
def red (g : G) : Point D := ⟨ret D g • g, ret_smul_mem D g⟩

theorem red_smul (γ : Γ) (g : G) : red D (γ • g) = red D g := Subtype.ext (by
  change ret D (γ • g) • γ • g = ret D g • g
  rw [ret_smul, mul_smul, inv_smul_smul])

theorem red_coe (d : Point D) : red D d.1 = d := Subtype.ext (by
  change ret D d.1 • d.1 = d.1
  rw [ret_of_mem D d.2, one_smul])

theorem coe_red_mul (g h : G) : (red D g).1 * h = ret D g • (g * h) :=
  mul_assoc (ret D g : G) g h

instance : MulAction G (Point D) where
  smul k d := red D (d.1 * k⁻¹)
  one_smul d := by
    change red D (d.1 * 1⁻¹) = d
    rw [inv_one, mul_one, red_coe]
  mul_smul k l d := by
    change red D (d.1 * (k * l)⁻¹) = red D ((red D (d.1 * l⁻¹)).1 * k⁻¹)
    rw [coe_red_mul, red_smul, mul_inv_rev, mul_assoc]

theorem smul_point (k : G) (d : Point D) : k • d = red D (d.1 * k⁻¹) := rfl

/-- The elements that move the translates back into the domain form a cocycle. -/
theorem ret_mul_inv (k l : G) (d : Point D) :
    ret D (d.1 * (k * l)⁻¹) = ret D ((l • d).1 * k⁻¹) * ret D (d.1 * l⁻¹) := by
  rw [smul_point, coe_red_mul, ret_smul, inv_mul_cancel_right, mul_inv_rev, mul_assoc]

end Algebra

section Measure

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] {Γ : Subgroup G}
  {μ : Measure G} (D : Domain μ Γ)

instance : MeasurableSpace (Point D) := inferInstanceAs (MeasurableSpace D.carrier)

theorem measurable_coe : Measurable fun d : Point D => d.1 := measurable_subtype_coe

/-- The measure on the domain. -/
def pointMeasure : Measure (Point D) := μ.comap (Subtype.val : D.carrier → G)

theorem measurePreserving_coe :
    MeasurePreserving (fun d : Point D => d.1) (pointMeasure D) (μ.restrict D.carrier) :=
  measurePreserving_subtype_coe D.measurableSet

variable [Countable Γ]

theorem measurable_ret : Measurable (ret D) := measurable_to_countable' fun γ => by
  have h : ret D ⁻¹' {γ} = (fun g => (γ : G) * g) ⁻¹' D.carrier := Set.ext fun g =>
    ⟨fun h => by
      have h' : ret D g = γ := h
      change (γ : G) * g ∈ D.carrier
      rw [← h']
      exact ret_smul_mem D g, fun h => (eq_ret D h).symm⟩
  rw [h]
  exact (continuous_const_mul (γ : G)).measurable D.measurableSet

theorem measurable_red : Measurable (red D) := by
  have h : Measurable fun g => (ret D g : G) * g :=
    (measurable_subtype_coe.comp (measurable_ret D)).mul measurable_id
  exact Measurable.subtype_mk (p := fun x => x ∈ D.carrier) (h := fun g => ret_smul_mem D g) h

instance : MeasurableConstSMul G (Point D) := ⟨fun k =>
  (measurable_red D).comp ((continuous_mul_const k⁻¹).measurable.comp (measurable_coe D))⟩

variable [μ.IsHaarMeasure]

instance : IsFiniteMeasure (pointMeasure D) := by
  refine ⟨?_⟩
  have h := (measurePreserving_coe D).measure_preimage MeasurableSet.univ.nullMeasurableSet
  rw [Set.preimage_univ] at h
  rw [h]
  exact measure_lt_top _ _

/-- The measure of a set of points, in terms of the orbits of these points. -/
theorem pointMeasure_preimage (k : G) {s : Set (Point D)} (hs : MeasurableSet s) :
    pointMeasure D ((k • ·) ⁻¹' s) = μ.restrict D.carrier {g | red D (g * k⁻¹) ∈ s} :=
  (measurePreserving_coe D).measure_preimage (s := {g | red D (g * k⁻¹) ∈ s})
    (((measurable_red D).comp (continuous_mul_const k⁻¹).measurable) hs).nullMeasurableSet

/-- The action on the domain preserves the measure. -/
instance [μ.IsMulRightInvariant] : SMulInvariantMeasure G (Point D) (pointMeasure D) := by
  refine ⟨fun k s hs => ?_⟩
  have h0 : pointMeasure D s = pointMeasure D (((1 : G) • ·) ⁻¹' s) := by
    simp only [one_smul, Set.preimage_id']
  rw [h0, pointMeasure_preimage D k hs, pointMeasure_preimage D 1 hs]
  have hm : ∀ l : G, MeasurableSet {g | red D (g * l⁻¹) ∈ s} := fun l =>
    ((measurable_red D).comp (continuous_mul_const l⁻¹).measurable) hs
  have h1 : ∀ l : G, ∫ g in D.carrier, {g | red D (g * 1⁻¹) ∈ s}.indicator (fun _ => (1 : ℝ))
      (g * l⁻¹) ∂μ = (μ.restrict D.carrier).real {g | red D (g * l⁻¹) ∈ s} := fun l => by
    have h2 : ∀ g, {g | red D (g * 1⁻¹) ∈ s}.indicator (fun _ => (1 : ℝ)) (g * l⁻¹) =
        {g | red D (g * l⁻¹) ∈ s}.indicator (fun _ => (1 : ℝ)) g := fun g => by
      have h3 : g * l⁻¹ ∈ {g | red D (g * 1⁻¹) ∈ s} ↔ g ∈ {g | red D (g * l⁻¹) ∈ s} := by
        change red D (g * l⁻¹ * 1⁻¹) ∈ s ↔ red D (g * l⁻¹) ∈ s
        rw [inv_one, mul_one]
      by_cases hg : g ∈ {g | red D (g * l⁻¹) ∈ s}
      · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (h3.2 hg)]
      · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem (mt h3.1 hg)]
    simp only [h2]
    rw [integral_indicator_const (1 : ℝ) (hm l), smul_eq_mul, mul_one]
  have h4 : ∀ l : G, ∫ g in D.carrier, {g | red D (g * 1⁻¹) ∈ s}.indicator (fun _ => (1 : ℝ))
      (g * l⁻¹) ∂μ = ∫ g in D.carrier, {g | red D (g * 1⁻¹) ∈ s}.indicator (fun _ => (1 : ℝ))
        g ∂μ := fun l => D.setIntegral_mul_right (fun γ g => by
    have h3 : γ • g ∈ {g | red D (g * 1⁻¹) ∈ s} ↔ g ∈ {g | red D (g * 1⁻¹) ∈ s} := by
      change red D (γ • g * 1⁻¹) ∈ s ↔ red D (g * 1⁻¹) ∈ s
      rw [inv_one, mul_one, mul_one, red_smul]
    by_cases hg : g ∈ {g | red D (g * 1⁻¹) ∈ s}
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (h3.2 hg)]
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem (mt h3.1 hg)]) l⁻¹
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    ((h1 k).symm.trans ((h4 k).trans ((h4 1).symm.trans (h1 1))))

/-- A property of the points of `G` that is constant on the orbits of `Γ` holds almost everywhere if
it holds at almost every point of the domain. -/
theorem ae_of_ae_point {P : G → Prop} (hP : ∀ (γ : Γ) (g : G), P (γ • g) → P g)
    (h : ∀ᵐ d ∂pointMeasure D, P d.1) : ∀ᵐ g ∂μ, P g := by
  have h1 : ∀ᵐ g ∂μ, g ∈ D.carrier → P g :=
    (ae_restrict_iff' D.measurableSet).1 ((ae_restrict_iff_subtype D.measurableSet).2 h)
  have h2 : ∀ᵐ g ∂μ, ∀ γ : Γ, γ • g ∈ D.carrier → P (γ • g) := ae_all_iff.2 fun γ =>
    (measurePreserving_mul_left μ (γ : G)).quasiMeasurePreserving.ae h1
  filter_upwards [h2] with g hg
  exact hP _ g (hg (ret D g) (ret_smul_mem D g))

/-- The cocycle of the action of a subgroup on the domain. -/
def domainTurn (Γ₀ : Subgroup G) : Turn Γ₀ (Point D) Γ where
  fn k d := ret D (d.1 * (k : G)⁻¹)
  measurable k :=
    (measurable_ret D).comp ((continuous_mul_const (k : G)⁻¹).measurable.comp (measurable_coe D))
  fn_mul k l d := ret_mul_inv D k l d

end Measure

end GroupApproximation.Taut.Lr
