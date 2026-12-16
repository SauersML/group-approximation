/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/CoInduction/Dual.lean` in the repository
SauersML/group-approximation (commit 00b98d18d).
-/
module

public import BurtonKechris324.Walsh

/-!
# The dual group of a vector space over the field with two elements

Let `A` be a countable vector space over `ℤ/2`. The space `TwoDual A` of all additive maps
`A → ℤ/2` is a compact group with a Haar measure `haar A` of total mass `1`. The functions
`chi v x = (-1) ^ (x v)` form a Walsh system (`isWalsh_chi`). A group that acts on `A` by linear
maps acts on `TwoDual A` and preserves the measure. If `A` is infinite, then all points have
measure `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace BurtonKechris324

open MeasureTheory TopologicalSpace

/-! ### The sign -/

/-- The character of `ℤ/2` with the values `1` and `-1`. -/
noncomputable def sgn (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

theorem two_cases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

theorem sgn_zero : sgn 0 = 1 := ite_eq_left rfl

theorem sgn_one : sgn 1 = -1 := ite_eq_right (by decide)

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rcases two_cases a with ha | ha
  · rw [ha, zero_add, sgn_zero, one_mul]
  · rcases two_cases b with hb | hb
    · rw [hb, add_zero, sgn_zero, mul_one]
    · rw [ha, hb, h, sgn_zero, sgn_one]
      norm_num

theorem sgn_eq_one_iff (z : ZMod 2) : sgn z = 1 ↔ z = 0 := by
  rcases two_cases z with h | h
  · rw [h, sgn_zero]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · rw [h, sgn_one]
    exact ⟨fun h1 => absurd h1 (by norm_num), fun h1 => absurd h1 (by decide)⟩

/-! ### The dual group -/

/-- The additive maps from `A` to `ℤ/2`, as a subgroup of all functions. -/
def twoDual (A : Type) [AddCommGroup A] : AddSubgroup (A → ZMod 2) where
  carrier := {x | ∀ v w, x (v + w) = x v + x w}
  zero_mem' := fun _ _ => (add_zero (0 : ZMod 2)).symm
  add_mem' := fun {x y} hx hy v w => by
    have h1 : x (v + w) = x v + x w := hx v w
    have h2 : y (v + w) = y v + y w := hy v w
    change x (v + w) + y (v + w) = x v + y v + (x w + y w)
    rw [h1, h2]
    exact add_add_add_comm _ _ _ _
  neg_mem' := fun {x} hx v w => by
    have h1 : x (v + w) = x v + x w := hx v w
    change -x (v + w) = -x v + -x w
    rw [h1, neg_add]

theorem mem_twoDual {A : Type} [AddCommGroup A] {x : A → ZMod 2} :
    x ∈ twoDual A ↔ ∀ v w, x (v + w) = x v + x w := Iff.rfl

/-- The space of the additive maps from `A` to `ℤ/2`. -/
abbrev TwoDual (A : Type) [AddCommGroup A] : Type := twoDual A

section Dual

variable {A : Type} [AddCommGroup A]

theorem TwoDual.map_add (x : TwoDual A) (v w : A) : x.1 (v + w) = x.1 v + x.1 w :=
  mem_twoDual.mp x.2 v w

theorem TwoDual.map_zero (x : TwoDual A) : x.1 0 = 0 := by
  have h := x.map_add 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem isClosed_twoDual (A : Type) [AddCommGroup A] :
    IsClosed (twoDual A : Set (A → ZMod 2)) := by
  have h : (twoDual A : Set (A → ZMod 2)) = ⋂ v, ⋂ w, {x | x (v + w) = x v + x w} := by
    ext x
    have h1 : x ∈ (twoDual A : Set (A → ZMod 2)) ↔ ∀ v w, x (v + w) = x v + x w := Iff.rfl
    rw [h1, Set.mem_iInter]
    exact ⟨fun hx v => Set.mem_iInter.mpr fun w => hx v w,
      fun hx v w => Set.mem_iInter.mp (hx v) w⟩
  rw [h]
  have hadd : Continuous fun p : ZMod 2 × ZMod 2 => p.1 + p.2 := continuous_of_discreteTopology
  have happ : ∀ v : A, Continuous fun x : A → ZMod 2 => x v := fun v => continuous_apply v
  have hsum : ∀ v w : A, Continuous fun x : A → ZMod 2 => x v + x w := fun v w =>
    hadd.comp ((happ v).prodMk (happ w))
  exact isClosed_iInter fun v => isClosed_iInter fun w => isClosed_eq (happ (v + w)) (hsum v w)

instance : CompactSpace (TwoDual A) := isCompact_iff_compactSpace.mp (isClosed_twoDual A).isCompact

instance [Countable A] : StandardBorelSpace (TwoDual A) :=
  (isClosed_twoDual A).measurableSet.standardBorel

/-- The Haar measure of total mass `1`. -/
noncomputable def haar (A : Type) [AddCommGroup A] [Countable A] : Measure (TwoDual A) :=
  Measure.addHaarMeasure ⊤

instance [Countable A] : (haar A).IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure ⊤

instance [Countable A] : IsProbabilityMeasure (haar A) := by
  refine ⟨?_⟩
  have h := Measure.addHaarMeasure_self (K₀ := (⊤ : PositiveCompacts (TwoDual A)))
  rw [PositiveCompacts.coe_top] at h
  exact h

/-! ### Characters -/

/-- The character `x ↦ (-1) ^ (x v)`. -/
noncomputable def chi (v : A) (x : TwoDual A) : ℝ := sgn (x.1 v)

theorem chi_add_right (v : A) (x y : TwoDual A) : chi v (x + y) = chi v x * chi v y :=
  sgn_add (x.1 v) (y.1 v)

theorem chi_zero_right (v : A) : chi v (0 : TwoDual A) = 1 := sgn_zero

theorem chi_zero_left (x : TwoDual A) : chi 0 x = 1 := by
  unfold chi
  rw [x.map_zero, sgn_zero]

theorem chi_add_left (v w : A) (x : TwoDual A) : chi (v + w) x = chi v x * chi w x := by
  unfold chi
  rw [x.map_add, sgn_add]

theorem measurable_chi (v : A) : Measurable (chi v) :=
  (Measurable.of_discrete (f := sgn)).comp ((measurable_pi_apply v).comp measurable_subtypeVal)

variable [Module (ZMod 2) A]

theorem exists_dual {v : A} (hv : v ≠ 0) : ∃ x : TwoDual A, x.1 v = 1 := by
  by_contra hno
  refine hv ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) v).mp fun φ => ?_)
  refine (two_cases (φ v)).resolve_right fun h1 => hno ?_
  exact ⟨⟨fun w => φ w, mem_twoDual.mpr fun a b => _root_.map_add φ a b⟩, h1⟩

variable [Countable A]

theorem isWalsh_chi (A : Type) [AddCommGroup A] [Module (ZMod 2) A] [Countable A] :
    IsWalsh (haar A) (chi : A → TwoDual A → ℝ) where
  measurable := measurable_chi
  map_zero := chi_zero_left
  map_add := chi_add_left
  integral_eq v hv := by
    obtain ⟨x₀, hx₀⟩ := exists_dual hv
    have h1 := integral_add_left_eq_self (μ := haar A) (fun x => chi v x) x₀
    have h2 : ∀ x, chi v (x₀ + x) = -chi v x := by
      intro x
      rw [chi_add_right, show chi v x₀ = -1 from (congrArg sgn hx₀).trans sgn_one, neg_one_mul]
    rw [integral_congr_ae (ae_of_all _ h2), integral_neg] at h1
    linarith
  add_self v := ZModModule.add_self v

/-! ### Points -/

theorem infinite_twoDual (A : Type) [AddCommGroup A] [Module (ZMod 2) A] [Infinite A] :
    Infinite (TwoDual A) := by
  by_contra h
  have hfin := not_infinite_iff_finite.mp h
  have hinj : Function.Injective fun (v : A) (x : TwoDual A) => x.1 v := by
    intro v w hvw
    by_contra hne
    obtain ⟨x, hx⟩ := exists_dual (sub_ne_zero.mpr hne)
    have h1 := x.map_add (v - w) w
    rw [sub_add_cancel, hx, show x.1 v = x.1 w from congrFun hvw x] at h1
    exact absurd (right_eq_add.mp h1) (by decide)
  have h2 : Finite A := Finite.of_injective _ hinj
  exact not_finite A

theorem haar_singleton [Infinite A] (x : TwoDual A) : haar A {x} = 0 := by
  have hinf := infinite_twoDual A
  by_contra hne
  have h1 : ∀ y : TwoDual A, haar A {y} = haar A {x} := by
    intro y
    have h2 := measure_preimage_add (haar A) (y - x) {y}
    have h4 : (fun z => y - x + z) ⁻¹' {y} = ({x} : Set (TwoDual A)) := by
      ext z
      change y - x + z = y ↔ z = x
      rw [sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj]
    rw [h4] at h2
    exact h2.symm
  have h3 := Set.Infinite.meas_eq_top (μ := haar A) (Set.infinite_univ (α := TwoDual A))
    ⟨haar A {x}, hne, fun y _ => (h1 y).ge⟩
  rw [measure_univ] at h3
  exact ENNReal.one_ne_top h3

end Dual

/-! ### Actions -/

section Action

variable {Δ A : Type} [Group Δ] [AddCommGroup A] [DistribMulAction Δ A]

/-- The action on the dual group: `(δ • x) v = x (δ⁻¹ • v)`. -/
instance : MulAction Δ (TwoDual A) where
  smul δ x := ⟨fun v => x.1 (δ⁻¹ • v), mem_twoDual.mpr fun v w =>
    (congrArg x.1 (smul_add δ⁻¹ v w)).trans (x.map_add _ _)⟩
  one_smul x := by
    refine Subtype.ext (funext fun v => ?_)
    change x.1 ((1 : Δ)⁻¹ • v) = x.1 v
    rw [inv_one, one_smul]
  mul_smul g h x := by
    refine Subtype.ext (funext fun v => ?_)
    change x.1 ((g * h)⁻¹ • v) = x.1 (h⁻¹ • g⁻¹ • v)
    rw [mul_inv_rev, mul_smul]

theorem TwoDual.smul_apply (δ : Δ) (x : TwoDual A) (v : A) : (δ • x).1 v = x.1 (δ⁻¹ • v) := rfl

theorem TwoDual.smul_add (δ : Δ) (x y : TwoDual A) : δ • (x + y) = δ • x + δ • y := rfl

theorem TwoDual.smul_zero (δ : Δ) : δ • (0 : TwoDual A) = 0 := rfl

theorem chi_smul (δ : Δ) (v : A) (x : TwoDual A) : chi v (δ • x) = chi (δ⁻¹ • v) x := rfl

variable [Countable A]

/-- The action preserves the Haar measure. -/
theorem measurePreserving_act (δ : Δ) :
    MeasurePreserving (fun x : TwoDual A => δ • x) (haar A) (haar A) := by
  let f : TwoDual A →+ TwoDual A :=
    { toFun := fun x => δ • x
      map_zero' := TwoDual.smul_zero δ
      map_add' := TwoDual.smul_add δ }
  have h1 : Continuous fun (x : TwoDual A) (v : A) => x.1 (δ⁻¹ • v) :=
    continuous_pi fun v => (continuous_apply (δ⁻¹ • v)).comp continuous_subtypeVal
  have hf : Continuous f := h1.subtype_mk fun x => (δ • x).2
  have hs : Function.Surjective f := fun y => ⟨δ⁻¹ • y, smul_inv_smul δ y⟩
  exact AddMonoidHom.measurePreserving hf hs rfl

instance : MeasurableConstSMul Δ (TwoDual A) := ⟨fun δ => (measurePreserving_act δ).measurable⟩

instance : SMulInvariantMeasure Δ (TwoDual A) (haar A) :=
  ⟨fun δ _ hs => (measurePreserving_act δ).measure_preimage hs.nullMeasurableSet⟩

/-! ### The kernel of a character -/

/-- The set of all `x` with `x v = 0`. -/
def kernel (v : A) : Set (TwoDual A) := {x | chi v x = 1}

omit [Countable A] in
theorem smul_kernel (δ : Δ) (v : A) :
    (fun x : TwoDual A => δ • x) '' kernel v = kernel (δ • v) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change chi (δ • v) (δ • y) = 1
    rw [chi_smul, inv_smul_smul]
    exact hy
  · intro hx
    refine ⟨δ⁻¹ • x, ?_, smul_inv_smul δ x⟩
    change chi v (δ⁻¹ • x) = 1
    rw [chi_smul, inv_inv]
    exact hx

omit [Countable A] in
theorem measurableSet_kernel (v : A) : MeasurableSet (kernel v) :=
  measurable_chi v (MeasurableSet.singleton 1)

omit [Countable A] in
theorem kernel_inter_subset (v w : A) : kernel v ∩ kernel w ⊆ kernel (v + w) := by
  rintro x ⟨hv, hw⟩
  change chi (v + w) x = 1
  rw [chi_add_left, show chi v x = 1 from hv, show chi w x = 1 from hw, one_mul]

end Action

end BurtonKechris324
