/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Kazhdan.PlaneField
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The flows of the vector fields preserve the Cayley hyperbolic plane

A point `y` of the plane, in its chart, has the coordinates

  `pos S y = (1 + ‖y‖², √(1 + ‖y‖²) y, ‖y‖², (⟪S i y, y⟫)_i)`,

and these are exactly the points of `Cone` that satisfy `OnCone`. The flow of the linear vector
field `field S u` keeps this set (`onCone_planeFlow`): the equations, together with two that follow
from them, change along the flow by a linear equation (`hasDerivAt_rel`), so they stay 0. The flow
also keeps the bilinear form `pair` (`pair_planeFlow`), which on two points of the plane is `cosh²`
of the distance. For a unit vector `u` it moves the centre along `t ↦ sinh t • u`
(`planeFlow_pos_zero`).
-/

@[expose] public section

open scoped RealInnerProductSpace

noncomputable section

namespace QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan

/-! ### Linear differential equations -/

/-- Two solutions of a linear differential equation that agree at 0 are equal. -/
theorem eq_of_linear_ode {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : F →L[ℝ] F)
    {f g : ℝ → F} (hf : ∀ t, HasDerivAt f (L (f t)) t) (hg : ∀ t, HasDerivAt g (L (g t)) t)
    (h0 : f 0 = g 0) : f = g :=
  ODE_solution_unique_univ (v := fun _ => L) (s := fun _ => Set.univ) (K := ‖L‖₊) (t₀ := 0)
    (fun _ => L.lipschitz.lipschitzOnWith) (fun t => ⟨hf t, Set.mem_univ _⟩)
    (fun t => ⟨hg t, Set.mem_univ _⟩) h0

section LinearFlow

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : F →L[ℝ] F)

/-- The flow of a linear vector field. -/
def linFlow (t : ℝ) : F →L[ℝ] F := NormedSpace.exp (t • L)

theorem linFlow_zero (x : F) : linFlow L 0 x = x := by
  rw [linFlow, zero_smul, NormedSpace.exp_zero]
  rfl

variable [CompleteSpace F]

theorem hasDerivAt_linFlow (x : F) (t : ℝ) :
    HasDerivAt (fun s => linFlow L s x) (L (linFlow L t x)) t := by
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) L t).clm_apply (hasDerivAt_const t x)
  rw [map_zero, add_zero] at h
  exact h

theorem linFlow_add (s t : ℝ) (x : F) : linFlow L (s + t) x = linFlow L s (linFlow L t x) := by
  have h1 : (fun r => linFlow L (r + t) x) = fun r => linFlow L r (linFlow L t x) :=
    eq_of_linear_ode L (fun r => (hasDerivAt_linFlow L x (r + t)).comp_add_const r t)
      (fun r => hasDerivAt_linFlow L (linFlow L t x) r) (by
        rw [zero_add, linFlow_zero])
  exact congrFun h1 s

end LinearFlow

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (S : ι → E →ₗ[ℝ] E)

/-- The flow of the linear vector field of `u`. -/
def planeFlow (u : E) (t : ℝ) : Cone ι E →L[ℝ] Cone ι E := linFlow (field S u) t

theorem planeFlow_zero (u : E) (c : Cone ι E) : planeFlow S u 0 c = c := linFlow_zero _ c

theorem hasDerivAt_planeFlow (u : E) (c : Cone ι E) (t : ℝ) :
    HasDerivAt (fun s => planeFlow S u s c) (field S u (planeFlow S u t c)) t := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact hasDerivAt_linFlow (field S u) c t

theorem planeFlow_add (u : E) (s t : ℝ) (c : Cone ι E) :
    planeFlow S u (s + t) c = planeFlow S u s (planeFlow S u t c) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact linFlow_add (field S u) s t c

/-! ### Derivatives of the coordinates -/

section Coordinates

variable {S} {d : ℝ → Cone ι E} {d' : Cone ι E} {t : ℝ}

theorem hasDerivAt_fst (h : HasDerivAt d d' t) : HasDerivAt (fun s => (d s).1) d'.1 t :=
  ((ContinuousLinearMap.fst ℝ ℝ (E × ℝ × (ι → ℝ))).hasFDerivAt (x := d t)).comp_hasDerivAt t h

theorem hasDerivAt_snd (h : HasDerivAt d d' t) : HasDerivAt (fun s => (d s).2.1) d'.2.1 t :=
  (((ContinuousLinearMap.fst ℝ E (ℝ × (ι → ℝ))).comp
    (ContinuousLinearMap.snd ℝ ℝ (E × ℝ × (ι → ℝ)))).hasFDerivAt (x := d t)).comp_hasDerivAt t h

theorem hasDerivAt_third (h : HasDerivAt d d' t) : HasDerivAt (fun s => (d s).2.2.1) d'.2.2.1 t :=
  (((ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).comp ((ContinuousLinearMap.snd ℝ E (ℝ × (ι → ℝ))).comp
    (ContinuousLinearMap.snd ℝ ℝ (E × ℝ × (ι → ℝ))))).hasFDerivAt (x := d t)).comp_hasDerivAt t h

theorem hasDerivAt_fourth (h : HasDerivAt d d' t) :
    HasDerivAt (fun s => (d s).2.2.2) d'.2.2.2 t :=
  (((ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).comp ((ContinuousLinearMap.snd ℝ E (ℝ × (ι → ℝ))).comp
    (ContinuousLinearMap.snd ℝ ℝ (E × ℝ × (ι → ℝ))))).hasFDerivAt (x := d t)).comp_hasDerivAt t h

theorem hasDerivAt_cl {w : ℝ → ι → ℝ} {w' : ι → ℝ} {v : ℝ → E} {v' : E} (hw : HasDerivAt w w' t)
    (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => cl S (w s) (v s)) (cl S w' (v t) + cl S (w t) v') t :=
  (((LinearMap.toContinuousBilinearMap (cl S)).hasFDerivAt (x := w t)).comp_hasDerivAt t
    hw).clm_apply hv

theorem hasDerivAt_mom (hS : IsNine S) {v : ℝ → E} {v' : E} (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => mom S (v s) (v s)) ((2 : ℝ) • mom S (v t) v') t := by
  refine hasDerivAt_pi.2 fun i => ?_
  have h1 : HasDerivAt (fun s => S i (v s)) (S i v') t :=
    ((LinearMap.toContinuousLinearMap (S i)).hasFDerivAt (x := v t)).comp_hasDerivAt t hv
  refine (h1.inner ℝ hv).congr_deriv ?_
  change ⟪S i (v t), v'⟫ + ⟪S i v', v t⟫ = 2 * ⟪S i (v t), v'⟫
  rw [hS.inner_swap i (v t) v']
  ring

theorem hasDerivAt_dot {w z : ℝ → ι → ℝ} {w' z' : ι → ℝ} (hw : HasDerivAt w w' t)
    (hz : HasDerivAt z z' t) : HasDerivAt (fun s => ∑ i, w s i * z s i)
      (∑ i, (w' i * z t i + w t i * z' i)) t :=
  HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 hw i).mul (hasDerivAt_pi.1 hz i)

end Coordinates

/-! ### The equations -/

/-- The equations of the plane, with two that follow from them. -/
def rel (c : Cone ι E) : Cone ι E :=
  (‖c.2.1‖ ^ 2 - c.1 * c.2.2.1, cl S c.2.2.2 c.2.1 - c.2.2.1 • c.2.1,
    ∑ i, c.2.2.2 i * c.2.2.2 i - c.2.2.1 * c.2.2.1, c.1 • c.2.2.2 - mom S c.2.1 c.2.1)

/-- The linear map by which the equations change along the flow. -/
def relField (u : E) : Cone ι E →L[ℝ] Cone ι E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => ((⟪q.2.1, u⟫, (q.1 + q.2.2.1 / 2) • u + cl S q.2.2.2 u, 4 * ⟪q.2.1, u⟫,
        mom S u q.2.1) : Cone ι E)
      map_add' := fun p q => by
        refine cone_ext (inner_add_left _ _ _) ?_ ?_ (mom_add_right S u _ _)
        · change ((p.1 + q.1) + (p.2.2.1 + q.2.2.1) / 2) • u + cl S (p.2.2.2 + q.2.2.2) u =
            ((p.1 + p.2.2.1 / 2) • u + cl S p.2.2.2 u) + ((q.1 + q.2.2.1 / 2) • u + cl S q.2.2.2 u)
          rw [map_add, LinearMap.add_apply]
          module
        · change 4 * ⟪p.2.1 + q.2.1, u⟫ = 4 * ⟪p.2.1, u⟫ + 4 * ⟪q.2.1, u⟫
          rw [inner_add_left, mul_add]
      map_smul' := fun a q => by
        refine cone_ext (real_inner_smul_left _ _ _) ?_ ?_ (mom_smul_right S a u _)
        · change (a * q.1 + a * q.2.2.1 / 2) • u + cl S (a • q.2.2.2) u =
            a • ((q.1 + q.2.2.1 / 2) • u + cl S q.2.2.2 u)
          rw [map_smul, LinearMap.smul_apply]
          module
        · change 4 * ⟪a • q.2.1, u⟫ = a * (4 * ⟪q.2.1, u⟫)
          rw [real_inner_smul_left]
          ring }

theorem relField_apply (u : E) (q : Cone ι E) : relField S u q =
    ((⟪q.2.1, u⟫, (q.1 + q.2.2.1 / 2) • u + cl S q.2.2.2 u, 4 * ⟪q.2.1, u⟫,
      mom S u q.2.1) : Cone ι E) := rfl

variable {S} (hS : IsNine S)

include hS

theorem IsNine.cl_self (w : ι → ℝ) (v : E) : cl S w (cl S w v) = (∑ i, w i * w i) • v := by
  have h1 := hS.cl_cl w w v
  calc cl S w (cl S w v) = (1 / 2 : ℝ) • (cl S w (cl S w v) + cl S w (cl S w v)) := by module
    _ = (1 / 2 : ℝ) • (cl S w (cl S w v) +
        (-cl S w (cl S w v) + (2 * ∑ i, w i * w i) • v)) :=
      congrArg (fun x => (1 / 2 : ℝ) • (cl S w (cl S w v) + x)) h1
    _ = (∑ i, w i * w i) • v := by module

theorem IsNine.cl_mom_self (v : E) : cl S (mom S v v) v = ‖v‖ ^ 2 • v := by
  rw [cl_apply]
  exact hS.moment v

/-- Along the flow the equations change by a linear equation. -/
theorem hasDerivAt_rel (u : E) {d : ℝ → Cone ι E} {t : ℝ}
    (hd : HasDerivAt d (field S u (d t)) t) :
    HasDerivAt (fun s => rel S (d s)) (relField S u (rel S (d t))) t := by
  have h1 := hasDerivAt_fst hd
  have h2 := hasDerivAt_snd hd
  have h3 := hasDerivAt_third hd
  have h4 := hasDerivAt_fourth hd
  have k := (h2.norm_sq.sub (h1.mul h3)).prodMk (((hasDerivAt_cl (S := S) h4 h2).sub
    (h3.smul h2)).prodMk (((hasDerivAt_dot h4 h4).sub (h3.mul h3)).prodMk
      ((h1.smul h4).sub (hasDerivAt_mom hS h2))))
  refine HasDerivAt.congr_deriv k ?_
  generalize d t = c
  obtain ⟨s, v, r, w⟩ := c
  rw [relField_apply, field_apply]
  have e1 : ⟪v, u⟫ = ⟪u, v⟫ := real_inner_comm _ _
  have e2 : ⟪v, cl S w u⟫ = ⟪cl S w v, u⟫ := (hS.inner_cl w v u).symm
  have e3 : ∑ i, mom S u v i * w i = ⟪cl S w v, u⟫ := by
    rw [sum_mom_mul, hS.inner_cl, real_inner_comm]
  refine cone_ext ?_ ?_ ?_ ?_
  · change 2 * ⟪v, vec S (s, v, r, w) u⟫ - (2 * ⟪u, v⟫ * r + s * (2 * ⟪u, v⟫)) =
      ⟪cl S w v - r • v, u⟫
    change 2 * ⟪v, (s + r / 2) • u + (1 / 2 : ℝ) • cl S w u⟫ - _ = _
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_sub_left,
      real_inner_smul_left, e2, e1]
    ring
  · change (cl S ((2 : ℝ) • mom S u v) v + cl S w ((s + r / 2) • u + (1 / 2 : ℝ) • cl S w u)) -
      (r • ((s + r / 2) • u + (1 / 2 : ℝ) • cl S w u) + (2 * ⟪u, v⟫) • v) =
      ((‖v‖ ^ 2 - s * r) + (∑ i, w i * w i - r * r) / 2) • u + cl S (s • w - mom S v v) u
    have e4 : (2 : ℝ) • cl S (mom S u v) v =
        (2 * ⟪u, v⟫) • v + ‖v‖ ^ 2 • u - cl S (mom S v v) u := by
      have h := hS.fierz_mom u v v
      rw [real_inner_self_eq_norm_sq, ← sub_eq_zero] at h
      rw [← sub_eq_zero, ← h]
      module
    rw [map_smul, LinearMap.smul_apply, e4, map_add, map_smul, map_smul, hS.cl_self, map_sub,
      map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
    module
  · change ∑ i, (((2 : ℝ) • mom S u v) i * w i + w i * ((2 : ℝ) • mom S u v) i) -
      (2 * ⟪u, v⟫ * r + r * (2 * ⟪u, v⟫)) = 4 * ⟪cl S w v - r • v, u⟫
    have e5 : ∑ i, (((2 : ℝ) • mom S u v) i * w i + w i * ((2 : ℝ) • mom S u v) i) =
        4 * ∑ i, mom S u v i * w i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    rw [e5, e3, inner_sub_left, real_inner_smul_left, e1]
    ring
  · change (s • (2 : ℝ) • mom S u v + (2 * ⟪u, v⟫) • w) -
      (2 : ℝ) • mom S v ((s + r / 2) • u + (1 / 2 : ℝ) • cl S w u) =
      mom S u (cl S w v - r • v)
    have e6 : mom S u (cl S w v - r • v) = mom S u (cl S w v) - r • mom S u v :=
      funext fun i => by
        change ⟪S i u, cl S w v - r • v⟫ = ⟪S i u, cl S w v⟫ - r * ⟪S i u, v⟫
        rw [inner_sub_right, real_inner_smul_right]
    have e7 : mom S u (cl S w v) = (2 * ⟪u, v⟫) • w - mom S v (cl S w u) := by
      rw [hS.mom_comm v (cl S w u), hS.mom_cl w u v]
      module
    rw [e6, e7, mom_add_right, mom_smul_right, mom_smul_right, hS.mom_comm v u]
    module

/-! ### The plane -/

omit hS in
variable (S) in
/-- The coordinates of the points of the plane. -/
structure OnCone (c : Cone ι E) : Prop where
  one_le : 1 ≤ c.1
  sub_eq : c.1 - c.2.2.1 = 1
  vec_sq : ‖c.2.1‖ ^ 2 = c.1 * c.2.2.1
  mom_eq : c.1 • c.2.2.2 = mom S c.2.1 c.2.1

theorem OnCone.rel_eq_zero {c : Cone ι E} (hc : OnCone S c) : rel S c = 0 := by
  obtain ⟨s, v, r, w⟩ := c
  obtain ⟨h1, -, h2, h3⟩ := hc
  change 1 ≤ s at h1
  change ‖v‖ ^ 2 = s * r at h2
  change s • w = mom S v v at h3
  have hs : s ≠ 0 := by linarith
  have h4 : cl S w v - r • v = 0 := by
    have h : s • (cl S w v - r • v) = 0 := by
      have h5 : s • cl S w v = (s * r) • v := by
        rw [← LinearMap.smul_apply, ← map_smul, h3, hS.cl_mom_self, h2]
      rw [smul_sub, h5, smul_smul, sub_self]
    exact (smul_eq_zero.1 h).resolve_left hs
  refine cone_ext (sub_eq_zero.2 h2) h4 ?_ (sub_eq_zero.2 h3)
  change ∑ i, w i * w i - r * r = 0
  have h7 : s * s * (∑ i, w i * w i - r * r) = 0 := by
    have h8 : s * s * ∑ i, w i * w i = ∑ i, mom S v v i * (s • w) i := by
      rw [← h3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    have h9 : ⟪cl S (mom S v v) v, v⟫ = ‖v‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [hS.cl_mom_self, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [mul_sub, h8, h3, sum_mom_mul, h9, h2]
    ring
  exact (mul_eq_zero.1 h7).resolve_left (mul_ne_zero hs hs)

/-- The flows keep the plane. -/
theorem onCone_planeFlow {c : Cone ι E} (hc : OnCone S c) (u : E) (t : ℝ) :
    OnCone S (planeFlow S u t c) := by
  have hd := hasDerivAt_planeFlow S u c
  have h1 : (fun s => rel S (planeFlow S u s c)) = fun _ => (0 : Cone ι E) :=
    eq_of_linear_ode (relField S u) (fun s => hasDerivAt_rel hS u (hd s))
      (fun s => (hasDerivAt_const s (0 : Cone ι E)).congr_deriv (map_zero (relField S u)).symm) (by
        change rel S (planeFlow S u 0 c) = 0
        rw [planeFlow_zero, hc.rel_eq_zero hS])
  have h2 : ∀ s, ‖(planeFlow S u s c).2.1‖ ^ 2 =
      (planeFlow S u s c).1 * (planeFlow S u s c).2.2.1 := fun s =>
    sub_eq_zero.1 (congrArg (fun q : Cone ι E => q.1) (congrFun h1 s))
  have h3 : ∀ s, (planeFlow S u s c).1 - (planeFlow S u s c).2.2.1 = 1 := fun s => by
    have h4 : ∀ r, HasDerivAt
        (fun r => (planeFlow S u r c).1 - (planeFlow S u r c).2.2.1) 0 r := fun r =>
      ((hasDerivAt_fst (hd r)).sub (hasDerivAt_third (hd r))).congr_deriv
        (show 2 * ⟪u, (planeFlow S u r c).2.1⟫ - 2 * ⟪u, (planeFlow S u r c).2.1⟫ = 0 from
          sub_self _)
    have h5 := is_const_of_deriv_eq_zero (fun r => (h4 r).differentiableAt)
      (fun r => (h4 r).deriv) s 0
    refine h5.trans ?_
    rw [planeFlow_zero, hc.sub_eq]
  have h6 : ∀ s, 0 ≤ (planeFlow S u s c).1 * ((planeFlow S u s c).1 - 1) := fun s => by
    have h7 : (planeFlow S u s c).2.2.1 = (planeFlow S u s c).1 - 1 := by linarith [h3 s]
    rw [← h7, ← h2 s]
    exact sq_nonneg _
  refine ⟨?_, h3 t, h2 t, sub_eq_zero.1 (congrArg (fun q : Cone ι E => q.2.2.2) (congrFun h1 t))⟩
  by_contra h
  have h8 : (planeFlow S u t c).1 ≤ 1 / 2 := by
    by_contra h9
    nlinarith [h6 t, not_le.1 h, not_le.1 h9]
  have hcont : Continuous fun s => (planeFlow S u s c).1 :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_fst (hd s)).continuousAt
  have h0 : (1 / 2 : ℝ) ≤ (planeFlow S u 0 c).1 := by
    rw [planeFlow_zero]
    linarith [hc.one_le]
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨t, h8⟩ ⟨0, h0⟩
  have hs' : (planeFlow S u s c).1 = 1 / 2 := hs
  have h9 := h6 s
  rw [hs'] at h9
  norm_num at h9

/-! ### The form -/

omit hS in
/-- The bilinear form that is `cosh²` of the distance on points of the plane. -/
def pair (c c' : Cone ι E) : ℝ :=
  c.1 * c'.1 - 2 * ⟪c.2.1, c'.2.1⟫ +
    1 / 2 * (c.2.2.1 * c'.2.2.1 + ∑ i, c.2.2.2 i * c'.2.2.2 i)

omit hS in
/-- The flows keep the form. -/
theorem pair_planeFlow (u : E) (t : ℝ) (c c' : Cone ι E) :
    pair (planeFlow S u t c) (planeFlow S u t c') = pair c c' := by
  have h1 : ∀ s, HasDerivAt
      (fun s => pair (planeFlow S u s c) (planeFlow S u s c')) 0 s := fun s => by
    have hd := hasDerivAt_planeFlow S u c s
    have hd' := hasDerivAt_planeFlow S u c' s
    refine HasDerivAt.congr_deriv ((((hasDerivAt_fst hd).mul (hasDerivAt_fst hd')).sub
      (((hasDerivAt_snd hd).inner ℝ (hasDerivAt_snd hd')).const_mul 2)).add
        ((((hasDerivAt_third hd).mul (hasDerivAt_third hd')).add
          (hasDerivAt_dot (hasDerivAt_fourth hd) (hasDerivAt_fourth hd'))).const_mul (1 / 2))) ?_
    generalize planeFlow S u s c = a
    generalize planeFlow S u s c' = a'
    obtain ⟨s₁, v, r, w⟩ := a
    obtain ⟨s₂, v', r', w'⟩ := a'
    rw [field_apply, field_apply]
    change (2 * ⟪u, v⟫ * s₂ + s₁ * (2 * ⟪u, v'⟫)) -
      2 * (⟪v, (s₂ + r' / 2) • u + (1 / 2 : ℝ) • cl S w' u⟫ +
        ⟪(s₁ + r / 2) • u + (1 / 2 : ℝ) • cl S w u, v'⟫) +
      1 / 2 * ((2 * ⟪u, v⟫ * r' + r * (2 * ⟪u, v'⟫)) +
        ∑ i, (((2 : ℝ) • mom S u v) i * w' i + w i * ((2 : ℝ) • mom S u v') i)) = 0
    have e1 : ∑ i, (((2 : ℝ) • mom S u v) i * w' i + w i * ((2 : ℝ) • mom S u v') i) =
        2 * ⟪cl S w' u, v⟫ + 2 * ⟪cl S w u, v'⟫ := by
      rw [← sum_mom_mul, ← sum_mom_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [e1, inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_comm u v,
      real_inner_comm (cl S w' u) v]
    ring
  have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
    (fun s => (h1 s).deriv) t 0
  refine h2.trans ?_
  rw [planeFlow_zero, planeFlow_zero]

/-! ### The chart -/

omit hS in
variable (S) in
/-- The coordinates of a point of the chart. -/
def pos (y : E) : Cone ι E := (1 + ‖y‖ ^ 2, √(1 + ‖y‖ ^ 2) • y, ‖y‖ ^ 2, mom S y y)

omit hS in
/-- The point of the chart with given coordinates. -/
def ofCone (c : Cone ι E) : E := (√c.1)⁻¹ • c.2.1

omit hS

theorem mom_smul_smul (a : ℝ) (y : E) : mom S (a • y) (a • y) = a ^ 2 • mom S y y := by
  rw [mom_smul_left, mom_smul_right, smul_smul, sq]

theorem one_add_pos (y : E) : 0 < 1 + ‖y‖ ^ 2 := by positivity

theorem onCone_pos (y : E) : OnCone S (pos S y) := by
  have h := one_add_pos y
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 1 ≤ 1 + ‖y‖ ^ 2
    linarith [sq_nonneg ‖y‖]
  · change 1 + ‖y‖ ^ 2 - ‖y‖ ^ 2 = 1
    ring
  · change ‖√(1 + ‖y‖ ^ 2) • y‖ ^ 2 = (1 + ‖y‖ ^ 2) * ‖y‖ ^ 2
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h.le]
  · change (1 + ‖y‖ ^ 2) • mom S y y = mom S (√(1 + ‖y‖ ^ 2) • y) (√(1 + ‖y‖ ^ 2) • y)
    rw [mom_smul_smul, Real.sq_sqrt h.le]

variable (S) in
theorem ofCone_pos (y : E) : ofCone (pos S y) = y := by
  change (√(1 + ‖y‖ ^ 2))⁻¹ • √(1 + ‖y‖ ^ 2) • y = y
  rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 (one_add_pos y)).ne', one_smul]

theorem pos_ofCone {c : Cone ι E} (hc : OnCone S c) : pos S (ofCone c) = c := by
  obtain ⟨s, v, r, w⟩ := c
  obtain ⟨h1, h2, h3, h4⟩ := hc
  change 1 ≤ s at h1
  change s - r = 1 at h2
  change ‖v‖ ^ 2 = s * r at h3
  change s • w = mom S v v at h4
  have hs : 0 < s := by linarith
  have hq : (√s)⁻¹ ^ 2 = s⁻¹ := by rw [inv_pow, Real.sq_sqrt hs.le]
  have h5 : ‖(√s)⁻¹ • v‖ ^ 2 = r := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hq, h3, inv_mul_cancel_left₀ hs.ne']
  have h6 : 1 + ‖(√s)⁻¹ • v‖ ^ 2 = s := by linarith
  refine cone_ext h6 ?_ h5 ?_
  · change √(1 + ‖(√s)⁻¹ • v‖ ^ 2) • (√s)⁻¹ • v = v
    rw [h6, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hs).ne', one_smul]
  · change mom S ((√s)⁻¹ • v) ((√s)⁻¹ • v) = w
    rw [mom_smul_smul, hq, ← h4, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

theorem continuous_pos : Continuous (pos S) := by
  have h1 : Continuous fun y : E => 1 + ‖y‖ ^ 2 := continuous_const.add (continuous_norm.pow 2)
  have h2 : Continuous fun y : E => mom S y y := continuous_pi fun i =>
    (LinearMap.toContinuousLinearMap (S i)).continuous.inner (𝕜 := ℝ) continuous_id
  exact h1.prodMk ((h1.sqrt.smul continuous_id).prodMk ((continuous_norm.pow 2).prodMk h2))

include hS

/-- The flow of a unit vector moves the centre along a geodesic. -/
theorem planeFlow_pos_zero {u : E} (hu : ‖u‖ = 1) (t : ℝ) :
    planeFlow S u t (pos S 0) = pos S (Real.sinh t • u) := by
  have h1 : ∀ s : ℝ, pos S (Real.sinh s • u) = ((Real.cosh s * Real.cosh s,
      (Real.cosh s * Real.sinh s) • u, Real.sinh s * Real.sinh s,
      (Real.sinh s * Real.sinh s) • mom S u u) : Cone ι E) := fun s => by
    have h2 : ‖Real.sinh s • u‖ ^ 2 = Real.sinh s * Real.sinh s := by
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, sq]
    have h3 : 1 + ‖Real.sinh s • u‖ ^ 2 = Real.cosh s * Real.cosh s := by
      rw [h2]
      linarith [Real.cosh_sq s, sq (Real.cosh s), sq (Real.sinh s)]
    refine cone_ext h3 ?_ h2 ?_
    · change √(1 + ‖Real.sinh s • u‖ ^ 2) • Real.sinh s • u = (Real.cosh s * Real.sinh s) • u
      rw [h3, Real.sqrt_mul_self (Real.cosh_pos s).le, smul_smul]
    · change mom S (Real.sinh s • u) (Real.sinh s • u) =
        (Real.sinh s * Real.sinh s) • mom S u u
      rw [mom_smul_smul, sq]
  have h4 : ∀ s, HasDerivAt (fun s : ℝ => ((Real.cosh s * Real.cosh s,
      (Real.cosh s * Real.sinh s) • u, Real.sinh s * Real.sinh s,
      (Real.sinh s * Real.sinh s) • mom S u u) : Cone ι E))
      (field S u ((Real.cosh s * Real.cosh s, (Real.cosh s * Real.sinh s) • u,
        Real.sinh s * Real.sinh s, (Real.sinh s * Real.sinh s) • mom S u u) : Cone ι E)) s :=
    fun s => by
      have hc := Real.hasDerivAt_cosh s
      have hs := Real.hasDerivAt_sinh s
      refine HasDerivAt.congr_deriv ((hc.mul hc).prodMk (((hc.mul hs).smul_const u).prodMk
        ((hs.mul hs).prodMk ((hs.mul hs).smul_const (mom S u u))))) ?_
      have h5 : ⟪u, (Real.cosh s * Real.sinh s) • u⟫ = Real.cosh s * Real.sinh s := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
      rw [field_apply]
      refine cone_ext ?_ ?_ ?_ ?_
      · change Real.sinh s * Real.cosh s + Real.cosh s * Real.sinh s =
          2 * ⟪u, (Real.cosh s * Real.sinh s) • u⟫
        rw [h5]
        ring
      · change (Real.sinh s * Real.sinh s + Real.cosh s * Real.cosh s) • u =
          (Real.cosh s * Real.cosh s + Real.sinh s * Real.sinh s / 2) • u +
            (1 / 2 : ℝ) • cl S ((Real.sinh s * Real.sinh s) • mom S u u) u
        rw [map_smul, LinearMap.smul_apply, hS.cl_mom_self, hu]
        module
      · change Real.cosh s * Real.sinh s + Real.sinh s * Real.cosh s =
          2 * ⟪u, (Real.cosh s * Real.sinh s) • u⟫
        rw [h5]
        ring
      · change (Real.cosh s * Real.sinh s + Real.sinh s * Real.cosh s) • mom S u u =
          (2 : ℝ) • mom S u ((Real.cosh s * Real.sinh s) • u)
        rw [mom_smul_right]
        module
  have h6 : (fun s => planeFlow S u s (pos S 0)) = fun s => pos S (Real.sinh s • u) :=
    eq_of_linear_ode (field S u) (hasDerivAt_planeFlow S u (pos S 0))
      (fun s => by
        simp only [h1]
        exact h4 s)
      (by
        change planeFlow S u 0 (pos S 0) = pos S (Real.sinh 0 • u)
        rw [planeFlow_zero, Real.sinh_zero, zero_smul])
  exact congrFun h6 t

end QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan
