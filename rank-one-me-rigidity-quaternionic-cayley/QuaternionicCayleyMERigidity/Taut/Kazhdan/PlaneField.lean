/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Kazhdan.OrbitField
public import QuaternionicCayleyMERigidity.Taut.Kazhdan.PlaneGap
public import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The linear vector fields of the Cayley hyperbolic plane

The plane is an orbit in the space `Cone` of the points `c = (s, x, r, w)`, where `s` and `r` are
real numbers, `x` is in `𝕆²` and `w` has nine coordinates. For `u` in `𝕆²` let `Y u` be the linear
map

  `c ↦ (2 ⟪u, x⟫, s u + r u / 2 + ∑ w i S i u / 2, 2 ⟪u, x⟫, (2 ⟪S i u, x⟫)_i)`.

The double brackets of these maps are given by the curvature of the plane (`br_br_field`), and the
bracket of two of them has first coordinate 0 (`br_field_fst`). So on functions of `s` they satisfy
the assumptions of the gap (`isPlaneGapData`). The Laplacian of a function of `s` is calculated in
`lap_field`.

The calculations are done with the operators `cl S w = ∑ w i S i` and the vectors
`mom S u v = (⟪S i u, v⟫)_i`.
-/

@[expose] public section

open scoped RealInnerProductSpace

noncomputable section

namespace QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The operator `∑ w i S i`. -/
def cl (S : ι → E →ₗ[ℝ] E) : (ι → ℝ) →ₗ[ℝ] E →ₗ[ℝ] E where
  toFun w := ∑ i, w i • S i
  map_add' w w' := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a w := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- The numbers `⟪S i u, v⟫`. -/
def mom (S : ι → E →ₗ[ℝ] E) (u v : E) : ι → ℝ := fun i => ⟪S i u, v⟫

variable (S : ι → E →ₗ[ℝ] E)

theorem cl_apply (w : ι → ℝ) (v : E) : cl S w v = ∑ i, w i • S i v := by
  change (∑ i, w i • S i) v = _
  rw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

theorem cl_single [DecidableEq ι] (i : ι) : cl S (Pi.single i 1) = S i := by
  refine LinearMap.ext fun v => ?_
  rw [cl_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, one_smul]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem mom_add_left (u u' v : E) : mom S (u + u') v = mom S u v + mom S u' v :=
  funext fun i => by
    change ⟪S i (u + u'), v⟫ = ⟪S i u, v⟫ + ⟪S i u', v⟫
    rw [map_add, inner_add_left]

theorem mom_smul_left (a : ℝ) (u v : E) : mom S (a • u) v = a • mom S u v :=
  funext fun i => by
    change ⟪S i (a • u), v⟫ = a * ⟪S i u, v⟫
    rw [map_smul, real_inner_smul_left]

theorem mom_add_right (u v v' : E) : mom S u (v + v') = mom S u v + mom S u v' :=
  funext fun _ => inner_add_right _ _ _

theorem mom_smul_right (a : ℝ) (u v : E) : mom S u (a • v) = a • mom S u v :=
  funext fun _ => real_inner_smul_right _ _ _

theorem sum_mom_mul (u v : E) (w : ι → ℝ) : ∑ i, mom S u v i * w i = ⟪cl S w u, v⟫ := by
  rw [cl_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, mul_comm]
  rfl

theorem inner_cl_mom (u v x y : E) : ⟪cl S (mom S u v) x, y⟫ = ⟪cl S (mom S x y) u, v⟫ := by
  rw [← sum_mom_mul, ← sum_mom_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem curv_eq (u v w : E) : curv S u v w = (3 * ⟪v, w⟫) • u - (3 * ⟪u, w⟫) • v +
    (cl S (mom S v w) u - cl S (mom S u w) v) := by
  rw [curv, Finset.sum_sub_distrib, cl_apply, cl_apply]
  rfl

theorem curv_add (u v w w' : E) : curv S u v (w + w') = curv S u v w + curv S u v w' := by
  rw [curv_eq, curv_eq, curv_eq, mom_add_right, mom_add_right, map_add, map_add,
    LinearMap.add_apply, LinearMap.add_apply, inner_add_right, inner_add_right]
  module

theorem curv_smul (a : ℝ) (u v w : E) : curv S u v (a • w) = a • curv S u v w := by
  rw [curv_eq, curv_eq, mom_smul_right, mom_smul_right, map_smul, map_smul, LinearMap.smul_apply,
    LinearMap.smul_apply, real_inner_smul_right, real_inner_smul_right]
  module

/-- The curvature tensor is skew in the last variable. -/
theorem inner_curv (u v w x : E) : ⟪curv S u v w, x⟫ = -⟪w, curv S u v x⟫ := by
  rw [real_inner_comm (curv S u v x) w, curv_eq, curv_eq]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
  rw [inner_cl_mom S v w u x, inner_cl_mom S u w v x]
  ring

/-! ### Rules for the nine operators -/

namespace IsNine

variable {S} (hS : IsNine S)

include hS

theorem mom_comm (u v : E) : mom S u v = mom S v u := funext fun i => hS.inner_swap i v u

theorem inner_cl (w : ι → ℝ) (u v : E) : ⟪cl S w u, v⟫ = ⟪u, cl S w v⟫ := by
  rw [← sum_mom_mul, hS.mom_comm, sum_mom_mul, real_inner_comm]

theorem cl_apply_apply (w : ι → ℝ) (i : ι) (v : E) :
    cl S w (S i v) = -S i (cl S w v) + (2 * w i) • v := by
  classical
  have h : ∀ j, w j • S j (S i v) = -S i (w j • S j v) + if j = i then (2 * w i) • v else 0 :=
    fun j => by
      rw [map_smul]
      split_ifs with h
      · rw [h, hS.sq]
        module
      · rw [eq_neg_of_add_eq_zero_left (hS.anti j i h v)]
        module
  rw [cl_apply, cl_apply, map_sum, Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]

theorem cl_cl (w c : ι → ℝ) (v : E) :
    cl S w (cl S c v) = -cl S c (cl S w v) + (2 * ∑ i, w i * c i) • v := by
  have h : ∀ i, cl S w (c i • S i v) = -(c i • S i (cl S w v)) + (2 * (w i * c i)) • v :=
    fun i => by
      rw [map_smul, hS.cl_apply_apply]
      module
  rw [cl_apply S c v, map_sum, Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, ← cl_apply S c, ← Finset.sum_smul, ← Finset.mul_sum]

theorem mom_cl (c : ι → ℝ) (u v : E) :
    mom S (cl S c u) v = -mom S u (cl S c v) + (2 * ⟪u, v⟫) • c := funext fun i => by
  have h : S i (cl S c u) = -cl S c (S i u) + (2 * c i) • u := by
    rw [hS.cl_apply_apply]
    module
  change ⟪S i (cl S c u), v⟫ = -⟪S i u, cl S c v⟫ + 2 * ⟪u, v⟫ * c i
  rw [h, inner_add_left, inner_neg_left, hS.inner_cl, real_inner_smul_left]
  ring

/-- The rule for three vectors, once more. -/
theorem fierz_mom (u v w : E) :
    cl S (mom S u w) v + cl S (mom S v w) u + cl S (mom S u v) w =
      ⟪u, w⟫ • v + ⟪v, w⟫ • u + ⟪u, v⟫ • w := by
  rw [cl_apply, cl_apply, cl_apply]
  exact hS.fierz₃ u v w

theorem cl_mom_cl (c : ι → ℝ) (u v w : E) : cl S (mom S v (cl S c u)) w =
    ⟪v, w⟫ • cl S c u + ⟪cl S c u, w⟫ • v + ⟪v, cl S c u⟫ • w + cl S c (cl S (mom S v w) u) -
      (2 * ⟪cl S c v, w⟫) • u + cl S (mom S u (cl S c w)) v - (2 * ⟪u, w⟫) • cl S c v := by
  have h1 := hS.fierz_mom v (cl S c u) w
  rw [hS.cl_cl (mom S v w) c u, sum_mom_mul, hS.mom_cl c u w, map_add, map_neg, map_smul,
    LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply] at h1
  rw [← sub_eq_zero] at h1 ⊢
  rw [← h1]
  module

/-- The operators `cl S c` are carried along by the curvature. -/
theorem cl_curv (c : ι → ℝ) (u v w : E) : cl S c (curv S u v w) =
    curv S u v (cl S c w) + (cl S (mom S v (cl S c u)) w - cl S (mom S u (cl S c v)) w) := by
  have h1 : ⟪u, cl S c v⟫ = ⟪v, cl S c u⟫ := by rw [← hS.inner_cl, real_inner_comm]
  rw [hS.cl_mom_cl c u v w, hS.cl_mom_cl c v u w, h1, curv_eq, curv_eq, ← hS.inner_cl c v w,
    ← hS.inner_cl c u w]
  simp only [map_add, map_sub, map_smul]
  module

theorem apply_curv (i : ι) (u v w : E) : S i (curv S u v w) =
    curv S u v (S i w) + (cl S (mom S v (S i u)) w - cl S (mom S u (S i v)) w) := by
  classical
  have h := hS.cl_curv (Pi.single i 1) u v w
  rwa [cl_single] at h

end IsNine

/-! ### The vector fields -/

/-- The space of the points `(s, x, r, w)`. -/
abbrev Cone (ι E : Type*) : Type _ := ℝ × E × ℝ × (ι → ℝ)

theorem cone_ext {c d : Cone ι E} (h1 : c.1 = d.1) (h2 : c.2.1 = d.2.1) (h3 : c.2.2.1 = d.2.2.1)
    (h4 : c.2.2.2 = d.2.2.2) : c = d := Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

variable (ι E) in
/-- The first coordinate. -/
def size : Cone ι E →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (E × ℝ × (ι → ℝ))

theorem size_apply (c : Cone ι E) : size ι E c = c.1 := rfl

/-- The operator `s + r / 2 + ∑ w i S i / 2`. -/
def vec (c : Cone ι E) (u : E) : E :=
  (c.1 + c.2.2.1 / 2) • u + (1 / 2 : ℝ) • cl S c.2.2.2 u

theorem inner_vec {S : ι → E →ₗ[ℝ] E} (hS : IsNine S) (c : Cone ι E) (u v : E) :
    ⟪vec S c u, v⟫ = ⟪u, vec S c v⟫ := by
  rw [vec, vec, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, hS.inner_cl]

variable [FiniteDimensional ℝ E]

/-- The linear vector field of `u`. -/
def field : E →ₗ[ℝ] Cone ι E →L[ℝ] Cone ι E :=
  (LinearMap.toContinuousLinearMap :
    (Cone ι E →ₗ[ℝ] Cone ι E) ≃ₗ[ℝ] Cone ι E →L[ℝ] Cone ι E).toLinearMap ∘ₗ
  LinearMap.mk₂ ℝ
    (fun (u : E) (c : Cone ι E) =>
      ((2 * ⟪u, c.2.1⟫, vec S c u, 2 * ⟪u, c.2.1⟫, (2 : ℝ) • mom S u c.2.1) : Cone ι E))
    (fun u u' c => by
      have h1 : 2 * ⟪u + u', c.2.1⟫ = 2 * ⟪u, c.2.1⟫ + 2 * ⟪u', c.2.1⟫ := by
        rw [inner_add_left, mul_add]
      refine cone_ext h1 ?_ h1 ?_
      · change vec S c (u + u') = vec S c u + vec S c u'
        rw [vec, vec, vec, map_add]
        module
      · change (2 : ℝ) • mom S (u + u') c.2.1 =
          (2 : ℝ) • mom S u c.2.1 + (2 : ℝ) • mom S u' c.2.1
        rw [mom_add_left, smul_add])
    (fun a u c => by
      have h1 : 2 * ⟪a • u, c.2.1⟫ = a * (2 * ⟪u, c.2.1⟫) := by
        rw [real_inner_smul_left]
        ring
      refine cone_ext h1 ?_ h1 ?_
      · change vec S c (a • u) = a • vec S c u
        rw [vec, vec, map_smul]
        module
      · change (2 : ℝ) • mom S (a • u) c.2.1 = a • (2 : ℝ) • mom S u c.2.1
        rw [mom_smul_left, smul_comm])
    (fun u c d => by
      have h1 : 2 * ⟪u, c.2.1 + d.2.1⟫ = 2 * ⟪u, c.2.1⟫ + 2 * ⟪u, d.2.1⟫ := by
        rw [inner_add_right, mul_add]
      refine cone_ext h1 ?_ h1 ?_
      · change ((c.1 + d.1) + (c.2.2.1 + d.2.2.1) / 2) • u +
          (1 / 2 : ℝ) • cl S (c.2.2.2 + d.2.2.2) u = vec S c u + vec S d u
        rw [vec, vec, map_add, LinearMap.add_apply]
        module
      · change (2 : ℝ) • mom S u (c.2.1 + d.2.1) =
          (2 : ℝ) • mom S u c.2.1 + (2 : ℝ) • mom S u d.2.1
        rw [mom_add_right, smul_add])
    (fun a u c => by
      have h1 : 2 * ⟪u, a • c.2.1⟫ = a * (2 * ⟪u, c.2.1⟫) := by
        rw [real_inner_smul_right]
        ring
      refine cone_ext h1 ?_ h1 ?_
      · change (a * c.1 + a * c.2.2.1 / 2) • u + (1 / 2 : ℝ) • cl S (a • c.2.2.2) u =
          a • vec S c u
        rw [vec, map_smul, LinearMap.smul_apply]
        module
      · change (2 : ℝ) • mom S u (a • c.2.1) = a • (2 : ℝ) • mom S u c.2.1
        rw [mom_smul_right, smul_comm])

theorem field_apply (u : E) (c : Cone ι E) : field S u c =
    ((2 * ⟪u, c.2.1⟫, vec S c u, 2 * ⟪u, c.2.1⟫, (2 : ℝ) • mom S u c.2.1) : Cone ι E) := rfl

/-! ### Brackets -/

section Brackets

variable {S} (hS : IsNine S)

open Orbit

include hS

theorem inner_vec_swap (c : Cone ι E) (u v : E) : ⟪u, vec S c v⟫ = ⟪v, vec S c u⟫ := by
  rw [← inner_vec hS, real_inner_comm]

theorem br_field_fst (u v : E) (c : Cone ι E) : (br (field S u) (field S v) c).1 = 0 := by
  change 2 * ⟪u, vec S c v⟫ - 2 * ⟪v, vec S c u⟫ = 0
  rw [inner_vec_swap hS, sub_self]

theorem br_field_third (u v : E) (c : Cone ι E) : (br (field S u) (field S v) c).2.2.1 = 0 := by
  change 2 * ⟪u, vec S c v⟫ - 2 * ⟪v, vec S c u⟫ = 0
  rw [inner_vec_swap hS, sub_self]

omit hS in
theorem br_field_vec (u v : E) (c : Cone ι E) :
    (br (field S u) (field S v) c).2.1 = curv S u v c.2.1 := by
  change ((2 * ⟪v, c.2.1⟫ + 2 * ⟪v, c.2.1⟫ / 2) • u +
      (1 / 2 : ℝ) • cl S ((2 : ℝ) • mom S v c.2.1) u) -
    ((2 * ⟪u, c.2.1⟫ + 2 * ⟪u, c.2.1⟫ / 2) • v +
      (1 / 2 : ℝ) • cl S ((2 : ℝ) • mom S u c.2.1) v) = _
  rw [curv_eq, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
  module

theorem br_field_mom (u v : E) (c : Cone ι E) : (br (field S u) (field S v) c).2.2.2 =
    mom S u (cl S c.2.2.2 v) - mom S v (cl S c.2.2.2 u) := by
  change (2 : ℝ) • mom S u (vec S c v) - (2 : ℝ) • mom S v (vec S c u) = _
  rw [vec, vec, mom_add_right, mom_add_right, mom_smul_right, mom_smul_right, mom_smul_right,
    mom_smul_right, hS.mom_comm v u]
  module

/-- The double brackets are given by the curvature. -/
theorem br_br_field (u v w : E) :
    br (br (field S u) (field S v)) (field S w) = field S (curv S u v w) := by
  refine ContinuousLinearMap.ext fun c => ?_
  have h1 : 2 * ⟪w, curv S u v c.2.1⟫ = -(2 * ⟪curv S u v w, c.2.1⟫) := by
    rw [inner_curv]
    ring
  refine cone_ext ?_ ?_ ?_ ?_
  · change (br (field S u) (field S v) (field S w c)).1 -
      2 * ⟪w, (br (field S u) (field S v) c).2.1⟫ = 2 * ⟪curv S u v w, c.2.1⟫
    rw [br_field_fst hS, br_field_vec, h1, zero_sub, neg_neg]
  · change (br (field S u) (field S v) (field S w c)).2.1 -
      (((br (field S u) (field S v) c).1 + (br (field S u) (field S v) c).2.2.1 / 2) • w +
        (1 / 2 : ℝ) • cl S (br (field S u) (field S v) c).2.2.2 w) = vec S c (curv S u v w)
    rw [br_field_vec, br_field_fst hS, br_field_third hS, br_field_mom hS]
    change curv S u v (vec S c w) - _ = _
    rw [vec, vec, curv_add, curv_smul, curv_smul, hS.cl_curv, map_sub, LinearMap.sub_apply]
    module
  · change (br (field S u) (field S v) (field S w c)).2.2.1 -
      2 * ⟪w, (br (field S u) (field S v) c).2.1⟫ = 2 * ⟪curv S u v w, c.2.1⟫
    rw [br_field_third hS, br_field_vec, h1, zero_sub, neg_neg]
  · change (br (field S u) (field S v) (field S w c)).2.2.2 -
      (2 : ℝ) • mom S w (br (field S u) (field S v) c).2.1 =
        (2 : ℝ) • mom S (curv S u v w) c.2.1
    rw [br_field_mom hS, br_field_vec]
    change mom S u (cl S ((2 : ℝ) • mom S w c.2.1) v) -
      mom S v (cl S ((2 : ℝ) • mom S w c.2.1) u) - _ = _
    refine funext fun i => ?_
    change ⟪S i u, cl S ((2 : ℝ) • mom S w c.2.1) v⟫ - ⟪S i v, cl S ((2 : ℝ) • mom S w c.2.1) u⟫ -
      2 * ⟪S i w, curv S u v c.2.1⟫ = 2 * ⟪S i (curv S u v w), c.2.1⟫
    rw [hS.apply_curv, inner_add_left, inner_sub_left, inner_curv, inner_cl_mom S v (S i u),
      inner_cl_mom S u (S i v), map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm (S i u),
      real_inner_comm (S i v)]
    ring

/-- The vector fields satisfy the assumptions of the gap on the functions of `s`. -/
theorem isPlaneGapData {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {b : ℝ → ℝ}
    (hb : IsProfile b) {T : Test (size ι E) →ₗ[ℝ] F}
    (hT : ∀ u φ ψ, ⟪T (der (size ι E) (field S u) φ), T ψ⟫ =
      -⟪T φ, T (der (size ι E) (field S u) ψ)⟫) :
    IsPlaneGapData S (der (size ι E) ∘ₗ field S) T (base (size ι E) hb) where
  skew := hT
  symm u v := by
    change der (size ι E) (field S u) (der (size ι E) (field S v) (base (size ι E) hb)) =
      der (size ι E) (field S v) (der (size ι E) (field S u) (base (size ι E) hb))
    rw [← sub_eq_zero, der_comm]
    exact der_base_eq_zero hb fun c => br_field_fst hS u v c
  third u v w := by
    change der (size ι E) (field S u) (der (size ι E) (field S v)
        (der (size ι E) (field S w) (base (size ι E) hb))) -
      der (size ι E) (field S v) (der (size ι E) (field S u)
        (der (size ι E) (field S w) (base (size ι E) hb))) =
      der (size ι E) (field S (curv S u v w)) (base (size ι E) hb)
    have h0 : der (size ι E) (br (field S u) (field S v)) (base (size ι E) hb) = 0 :=
      der_base_eq_zero hb fun c => br_field_fst hS u v c
    have h1 := der_comm (br (field S u) (field S v)) (field S w) (base (size ι E) hb)
    rw [h0, map_zero, sub_zero, br_br_field hS] at h1
    rw [der_comm, h1]

variable {α : Type*} [Fintype α] (e : OrthonormalBasis α ℝ E)

/-- The gap, in the form in which it is used. -/
theorem sum_der_le (hι : Fintype.card ι = 9) (hα : Fintype.card α = 16) {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {b : ℝ → ℝ} (hb : IsProfile b)
    (T : Test (size ι E) →ₗ[ℝ] F)
    (hT : ∀ u φ ψ, ⟪T (der (size ι E) (field S u) φ), T ψ⟫ =
      -⟪T φ, T (der (size ι E) (field S u) ψ)⟫) :
    ∑ a, ‖T (der (size ι E) (field S (e a)) (base (size ι E) hb))‖ ^ 2 ≤
      ‖T (lap (size ι E) (field S) e (base (size ι E) hb))‖ ^ 2 := by
  have h1 : 96 * ∑ a, ‖T (der (size ι E) (field S (e a)) (base (size ι E) hb))‖ ^ 2 ≤
      ‖T (lap (size ι E) (field S) e (base (size ι E) hb))‖ ^ 2 :=
    (isPlaneGapData hS hb hT).gap e hS hι hα
  have h2 : 0 ≤ ∑ a, ‖T (der (size ι E) (field S (e a)) (base (size ι E) hb))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- The Laplacian of a function of `s`. -/
theorem lap_field [Nontrivial ι] {b : ℝ → ℝ} (hb : IsProfile b) (c : Cone ι E) :
    (lap (size ι E) (field S) e (base (size ι E) hb)).1 c =
      4 * deriv (deriv b) c.1 * ‖c.2.1‖ ^ 2 +
        2 * Fintype.card α * deriv b c.1 * (c.1 + c.2.2.1 / 2) := by
  have h1 : ∀ a, (der (size ι E) (field S (e a)) (der (size ι E) (field S (e a))
      (base (size ι E) hb))).1 c =
      4 * deriv (deriv b) c.1 * (⟪c.2.1, e a⟫ * ⟪e a, c.2.1⟫) +
        (2 * deriv b c.1 * (c.1 + c.2.2.1 / 2) +
          deriv b c.1 * ⟪e a, cl S c.2.2.2 (e a)⟫) := fun a => by
    have h2 : ⟪e a, e a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, e.orthonormal.1, one_pow]
    rw [der_der_base_apply]
    change deriv (deriv b) c.1 * (2 * ⟪e a, c.2.1⟫ * (2 * ⟪e a, c.2.1⟫)) +
      deriv b c.1 * (2 * ⟪e a, vec S c (e a)⟫) = _
    rw [vec, inner_add_right, real_inner_smul_right, real_inner_smul_right, h2,
      real_inner_comm (e a) c.2.1]
    ring
  have h3 : ∑ a, ⟪e a, cl S c.2.2.2 (e a)⟫ = 0 := by
    have h4 : ∀ a, ⟪e a, cl S c.2.2.2 (e a)⟫ = ∑ i, c.2.2.2 i * ⟪S i (e a), e a⟫ := fun a => by
      rw [cl_apply, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_right, hS.symm]
    rw [Finset.sum_congr rfl fun a _ => h4 a, Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.mul_sum, hS.sum_inner_self e i, mul_zero]
  have h5 : ∑ a, 4 * deriv (deriv b) c.1 * (⟪c.2.1, e a⟫ * ⟪e a, c.2.1⟫) =
      4 * deriv (deriv b) c.1 * ‖c.2.1‖ ^ 2 := by
    rw [← Finset.mul_sum, e.sum_inner_mul_inner, real_inner_self_eq_norm_sq]
  have h6 : ∑ a, deriv b c.1 * ⟪e a, cl S c.2.2.2 (e a)⟫ = 0 := by
    rw [← Finset.mul_sum, h3, mul_zero]
  rw [lap_apply, Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib,
    Finset.sum_add_distrib, h5, h6, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end Brackets

end QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan
