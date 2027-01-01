/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Lattice.Tensor
public import QuaternionicCayleyMERigidity.Taut.Plane.Cayley
public import QuaternionicCayleyMERigidity.Taut.Plane.Hermitian
public import QuaternionicCayleyMERigidity.Taut.Plane.Isometry
public import QuaternionicCayleyMERigidity.Taut.Quotient.PlanePotential
public import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false

/-!
# A torsion-free cocompact lattice of the Cayley hyperbolic plane

`exists_uniformAction`: there is a group that acts on the Cayley hyperbolic plane by isometries,
freely, properly and with compact quotient. Nothing is assumed.

A point `y` of the plane gives a Hermitian matrix `emb y` of rank one over the octonions, and
`cosh² (dist y z) = bil (emb y) (emb z)` (`cosh_sq_dst_eq_bil`). The linear maps that keep the forms
`tr`, `bil` and `cub` permute these matrices. In the coordinates `coord`, in which the diagonal is
scaled by `√2` or 1 and the other entries by `2 ^ (1/4)` or `√2`, the forms have coefficients in
`ℤ[√2]`:

* `-bil` is diagonal with the coefficients `-1, -2, -2`, eight times `2√2`, eight times `2√2` and
  eight times `-4`,
* `tr` is `x₀ - √2 (s + t)`, where `x₀`, `s` and `t` are the three diagonal coordinates,
* `cub` is twice the determinant of a Hermitian matrix over the octonions with integer coordinates.

If `√2` is replaced by `-√2`, the first form becomes negative definite, and the cubic form does not
change. So `Datum.lattice` applies: the lattice consists of the matrices over `ℤ[√2]` that keep the
three forms and their conjugates and are congruent to 1 modulo 3.

That every symmetric space of noncompact type has such a lattice is a theorem of A. Borel (Compact
Clifford-Klein forms of symmetric spaces, Topology 2, 1963). It rests on the compactness criterion
of A. Borel and Harish-Chandra (Ann. of Math. 75, 1962) and of G. D. Mostow and T. Tamagawa (Ann. of
Math. 76, 1962). That the group of all these linear maps is the exceptional group `F₄(-20)` is not
used and not proved.

Related work in Lean, not used here: the compactness of arithmetic quotients of anisotropic groups
(`standard_arithmetic_compact_of_anisotropic`, repository openai/math), arithmetic lattices
(google-deepmind/formal-papers) and Selberg's lemma (facebookresearch/atlas-lean).
-/

open Topology Set
open scoped Matrix RealInnerProductSpace Quaternion

@[expose] public section

namespace QuaternionicCayleyMERigidity.Lib.Taut.Plane.Herm

open Cayley.Octo Tensor

/-! ### The distance of the plane -/

section Distance

variable {E W V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem cosh_sq_dst_eq_bil (M : Model E W V) (y z : E) : Real.cosh (M.dst y z) ^ 2 =
    bil (lift M.toComp (M.φ y)) (lift M.toComp (M.φ z)) := by
  obtain ⟨a, ha⟩ : ∃ a, a = √(1 + ‖y‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = √(1 + ‖z‖ ^ 2) := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    exact Real.sqrt_pos.2 (by positivity)
  have hb0 : 0 < b := by
    rw [hb]
    exact Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = 1 + ‖y‖ ^ 2 := by
    rw [ha]
    exact Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = 1 + ‖z‖ ^ 2 := by
    rw [hb]
    exact Real.sq_sqrt (by positivity)
  have e1 := mul_inv_cancel₀ ha0.ne'
  have e2 := mul_inv_cancel₀ hb0.ne'
  have h1 := Model.cosh_sq_dst (M := M) y z
  rw [M.q_eq, one_sub_norm_pt_sq, one_sub_norm_pt_sq, pt, pt, M.form_smul_smul,
    real_inner_smul_left, real_inner_smul_right, ← ha, ← hb, ← ha2, ← hb2, ← inv_pow,
    ← inv_pow] at h1
  generalize a⁻¹ = a' at e1 h1
  generalize b⁻¹ = b' at e2 h1
  have h2 : Real.cosh (M.dst y z) ^ 2 =
      a ^ 2 * b ^ 2 - 2 * a * b * ⟪y, z⟫ + M.form (M.φ y) (M.φ z) := by
    linear_combination (a * b) ^ 2 * h1 -
      ((Real.cosh (M.dst y z) ^ 2 - M.form (M.φ y) (M.φ z)) * (1 + a * a' * (b * b')) +
        2 * a * b * ⟪y, z⟫) * e1 -
      ((Real.cosh (M.dst y z) ^ 2 - M.form (M.φ y) (M.φ z)) * (1 + a * a' * (b * b')) +
        2 * a * b * ⟪y, z⟫) * (a * a') * e2
  have ey : 1 + ‖(M.φ y).1‖ ^ 2 + ‖(M.φ y).2‖ ^ 2 = a ^ 2 := by
    rw [ha2, M.norm_sq_eq]
    ring
  have ez : 1 + ‖(M.φ z).1‖ ^ 2 + ‖(M.φ z).2‖ ^ 2 = b ^ 2 := by
    rw [hb2, M.norm_sq_eq]
    ring
  have hF : M.form (M.φ y) (M.φ z) = ‖(M.φ y).1‖ ^ 2 * ‖(M.φ z).1‖ ^ 2 +
      ‖(M.φ y).2‖ ^ 2 * ‖(M.φ z).2‖ ^ 2 +
        2 * ⟪M.mul (M.φ y).1 (M.φ y).2, M.mul (M.φ z).1 (M.φ z).2⟫ := rfl
  rw [h2, hF, M.inner_φ y z, lift, lift, bil_mk, ey, ez, Real.sqrt_sq ha0.le, Real.sqrt_sq hb0.le]
  simp only [real_inner_smul_left, real_inner_smul_right]
  ring

theorem dst_eq_of_bil (M : Model E W V) {y z y' z' : E}
    (h : bil (lift M.toComp (M.φ y)) (lift M.toComp (M.φ z)) =
      bil (lift M.toComp (M.φ y')) (lift M.toComp (M.φ z'))) : M.dst y z = M.dst y' z' := by
  rw [← cosh_sq_dst_eq_bil, ← cosh_sq_dst_eq_bil] at h
  exact Real.cosh_strictMonoOn.injOn (mem_Ici.2 (Model.dst_nonneg _ _))
    (mem_Ici.2 (Model.dst_nonneg _ _))
    ((pow_left_inj₀ (Real.cosh_pos _).le (Real.cosh_pos _).le two_ne_zero).1 h)

end Distance

/-! ### Scaling -/

section Scale

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {a r : ℝ}

/-- The scaling by `a` in the places `s, t, z` and by `r` in the places `x₁, x₂`. -/
noncomputable def scale (ha : a ≠ 0) (hr : r ≠ 0) : Herm W V ≃ₗ[ℝ] Herm W V where
  toFun X := (X.1, a * X.2.1, a * X.2.2.1, r • X.2.2.2.1, r • X.2.2.2.2.1, a • X.2.2.2.2.2)
  map_add' X Y := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
    · exact mul_add a X.2.1 Y.2.1
    · exact mul_add a X.2.2.1 Y.2.2.1
    · exact smul_add r X.2.2.2.1 Y.2.2.2.1
    · exact smul_add r X.2.2.2.2.1 Y.2.2.2.2.1
    · exact smul_add a X.2.2.2.2.2 Y.2.2.2.2.2
  map_smul' c X := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
    · exact mul_left_comm a c X.2.1
    · exact mul_left_comm a c X.2.2.1
    · exact smul_comm r c X.2.2.2.1
    · exact smul_comm r c X.2.2.2.2.1
    · exact smul_comm a c X.2.2.2.2.2
  invFun X := (X.1, a⁻¹ * X.2.1, a⁻¹ * X.2.2.1, r⁻¹ • X.2.2.2.1, r⁻¹ • X.2.2.2.2.1,
    a⁻¹ • X.2.2.2.2.2)
  left_inv X := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
    · exact inv_mul_cancel_left₀ ha X.2.1
    · exact inv_mul_cancel_left₀ ha X.2.2.1
    · exact inv_smul_smul₀ hr X.2.2.2.1
    · exact inv_smul_smul₀ hr X.2.2.2.2.1
    · exact inv_smul_smul₀ ha X.2.2.2.2.2
  right_inv X := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
    · exact mul_inv_cancel_left₀ ha X.2.1
    · exact mul_inv_cancel_left₀ ha X.2.2.1
    · exact smul_inv_smul₀ hr X.2.2.2.1
    · exact smul_inv_smul₀ hr X.2.2.2.2.1
    · exact smul_inv_smul₀ ha X.2.2.2.2.2

variable (ha : a ≠ 0) (hr : r ≠ 0)

theorem tr_scale (X : Herm W V) : tr (scale ha hr X) = X.1 - a * (X.2.1 + X.2.2.1) := by
  change X.1 - a * X.2.1 - a * X.2.2.1 = _
  ring

theorem bil_scale (h : r ^ 2 = a) (h2 : a ^ 2 = 2) (X Y : Herm W V) :
    bil (scale ha hr X) (scale ha hr Y) = X.1 * Y.1 + 2 * (X.2.1 * Y.2.1) +
      2 * (X.2.2.1 * Y.2.2.1) - 2 * a * ⟪X.2.2.2.1, Y.2.2.2.1⟫ -
        2 * a * ⟪X.2.2.2.2.1, Y.2.2.2.2.1⟫ + 4 * ⟪X.2.2.2.2.2, Y.2.2.2.2.2⟫ := by
  change X.1 * Y.1 + a * X.2.1 * (a * Y.2.1) + a * X.2.2.1 * (a * Y.2.2.1) -
    2 * ⟪r • X.2.2.2.1, r • Y.2.2.2.1⟫ - 2 * ⟪r • X.2.2.2.2.1, r • Y.2.2.2.2.1⟫ +
      2 * ⟪a • X.2.2.2.2.2, a • Y.2.2.2.2.2⟫ = _
  simp only [real_inner_smul_left, real_inner_smul_right]
  linear_combination
    (-2 * ⟪X.2.2.2.1, Y.2.2.2.1⟫ - 2 * ⟪X.2.2.2.2.1, Y.2.2.2.2.1⟫) * h +
      (X.2.1 * Y.2.1 + X.2.2.1 * Y.2.2.1 + 2 * ⟪X.2.2.2.2.2, Y.2.2.2.2.2⟫) * h2

theorem cub_scale (A : Comp W V) (h : r ^ 2 = a) (h2 : a ^ 2 = 2) (X : Herm W V) :
    cub A (scale ha hr X) = 2 * cub A X := by
  obtain ⟨x₀, s, t, x₁, x₂, z⟩ := X
  have h3 : scale ha hr (x₀, s, t, x₁, x₂, z) = (x₀, a * s, a * t, r • x₁, r • x₂, a • z) := rfl
  rw [h3, cub_mk, cub_mk, A.mul_smul_fst, A.mul_smul_snd, norm_smul, norm_smul, norm_smul]
  simp only [real_inner_smul_left, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
  linear_combination (a * (2 * ⟪A.mul x₁ x₂, z⟫ - s * ‖x₂‖ ^ 2 - t * ‖x₁‖ ^ 2)) * h +
    (x₀ * s * t - x₀ * ‖z‖ ^ 2 - s * ‖x₂‖ ^ 2 - t * ‖x₁‖ ^ 2 + 2 * ⟪A.mul x₁ x₂, z⟫) * h2

end Scale

/-! ### Integer coordinates -/

/-- The octonion with the given eight coordinates. -/
noncomputable def octVec : (Fin 8 → ℝ) ≃ₗ[ℝ] Octonion where
  toFun f := WithLp.toLp 2 (⟨f 0, f 1, f 2, f 3⟩, ⟨f 4, f 5, f 6, f 7⟩)
  map_add' _ _ := oext (Quaternion.ext _ _ rfl rfl rfl rfl) (Quaternion.ext _ _ rfl rfl rfl rfl)
  map_smul' _ _ := oext (Quaternion.ext _ _ rfl rfl rfl rfl) (Quaternion.ext _ _ rfl rfl rfl rfl)
  invFun x := ![x.fst.re, x.fst.imI, x.fst.imJ, x.fst.imK, x.snd.re, x.snd.imI, x.snd.imJ,
    x.snd.imK]
  left_inv f := by
    funext i
    fin_cases i <;> rfl
  right_inv _ := oext (Quaternion.ext _ _ rfl rfl rfl rfl) (Quaternion.ext _ _ rfl rfl rfl rfl)

theorem inner_octVec (f g : Fin 8 → ℝ) : ⟪octVec f, octVec g⟫ = ∑ i, f i * g i := by
  rw [inner_eq, Fin.sum_univ_eight]
  change f 0 * g 0 + f 1 * g 1 + f 2 * g 2 + f 3 * g 3 +
    (f 4 * g 4 + f 5 * g 5 + f 6 * g 6 + f 7 * g 7) = _
  ring

/-- The 27 coordinates of a Hermitian matrix. -/
abbrev Idx : Type := Unit ⊕ Fin 2 ⊕ Fin 8 ⊕ Fin 8 ⊕ Fin 8

namespace Idx

/-- the place of `x₀` -/
abbrev o : Idx := Sum.inl ()

/-- the places of `s` and `t` -/
abbrev d (i : Fin 2) : Idx := Sum.inr (Sum.inl i)

/-- the places of `x₁` -/
abbrev a (i : Fin 8) : Idx := Sum.inr (Sum.inr (Sum.inl i))

/-- the places of `x₂` -/
abbrev b (i : Fin 8) : Idx := Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))

/-- the places of `z` -/
abbrev e (i : Fin 8) : Idx := Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))

end Idx

theorem sum_idx (f : Idx → ℝ) : ∑ i, f i = f Idx.o + (f (Idx.d 0) + f (Idx.d 1) +
    (∑ i, f (Idx.a i) + (∑ i, f (Idx.b i) + ∑ i, f (Idx.e i)))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fin.sum_univ_two]
  exact congrArg₂ (· + ·) (Fintype.sum_unique fun i : Unit => f (Sum.inl i)) rfl

/-- The Hermitian matrix with the given coordinates. -/
noncomputable def base : (Idx → ℝ) ≃ₗ[ℝ] Herm Octonion Octonion where
  toFun x := (x Idx.o, x (Idx.d 0), x (Idx.d 1), octVec fun i => x (Idx.a i),
    octVec fun i => x (Idx.b i), octVec fun i => x (Idx.e i))
  map_add' x y := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))))
    · exact map_add octVec (fun i => x (Idx.a i)) fun i => y (Idx.a i)
    · exact map_add octVec (fun i => x (Idx.b i)) fun i => y (Idx.b i)
    · exact map_add octVec (fun i => x (Idx.e i)) fun i => y (Idx.e i)
  map_smul' c x := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))))
    · exact map_smul octVec c fun i => x (Idx.a i)
    · exact map_smul octVec c fun i => x (Idx.b i)
    · exact map_smul octVec c fun i => x (Idx.e i)
  invFun X := Sum.elim (fun _ => X.1) (Sum.elim ![X.2.1, X.2.2.1] (Sum.elim
    (octVec.symm X.2.2.2.1) (Sum.elim (octVec.symm X.2.2.2.2.1) (octVec.symm X.2.2.2.2.2))))
  left_inv x := by
    funext i
    rcases i with i | i | i | i | i
    · rfl
    · fin_cases i <;> rfl
    · exact congrFun (octVec.symm_apply_apply fun i => x (Idx.a i)) i
    · exact congrFun (octVec.symm_apply_apply fun i => x (Idx.b i)) i
    · exact congrFun (octVec.symm_apply_apply fun i => x (Idx.e i)) i
  right_inv X := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))))
    · exact octVec.apply_symm_apply X.2.2.2.1
    · exact octVec.apply_symm_apply X.2.2.2.2.1
    · exact octVec.apply_symm_apply X.2.2.2.2.2

theorem sqrt_two_ne_zero : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'

/-- The coordinates in which the forms have coefficients in `ℤ[√2]`. -/
noncomputable def coord : (Idx → ℝ) ≃ₗ[ℝ] Herm Octonion Octonion :=
  base.trans (scale sqrt_two_ne_zero sqrt_sqrt_two_ne_zero)

theorem coord_apply (x : Idx → ℝ) :
    coord x = scale sqrt_two_ne_zero sqrt_sqrt_two_ne_zero (base x) := rfl

theorem coord_fst (x : Idx → ℝ) : (coord x).1 = x Idx.o := rfl

/-- The coefficients of `-bil`. -/
noncomputable def sig (a : ℝ) : Idx → ℝ :=
  Sum.elim (fun _ => -1) (Sum.elim (fun _ => -2) (Sum.elim (fun _ => 2 * a)
    (Sum.elim (fun _ => 2 * a) fun _ => -4)))

/-- The linear form in coordinates. -/
noncomputable def lin (a : ℝ) : (Idx → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x Idx.o - a * (x (Idx.d 0) + x (Idx.d 1))
  map_add' x y := by
    change x Idx.o + y Idx.o - a * (x (Idx.d 0) + y (Idx.d 0) + (x (Idx.d 1) + y (Idx.d 1))) =
      x Idx.o - a * (x (Idx.d 0) + x (Idx.d 1)) + (y Idx.o - a * (y (Idx.d 0) + y (Idx.d 1)))
    ring
  map_smul' c x := by
    change c * x Idx.o - a * (c * x (Idx.d 0) + c * x (Idx.d 1)) =
      c * (x Idx.o - a * (x (Idx.d 0) + x (Idx.d 1)))
    ring

theorem lin_apply (a : ℝ) (x : Idx → ℝ) : lin a x = x Idx.o - a * (x (Idx.d 0) + x (Idx.d 1)) := rfl

/-- The trilinear form in coordinates. -/
noncomputable def tri : Tri Idx := polar octComp base.toLinearMap

theorem tri_eq (x y z : Idx → ℝ) : tri x y z = pol octComp (base x) (base y) (base z) := rfl

theorem tr_coord (x : Idx → ℝ) : tr (coord x) = lin (√2) x := by
  rw [coord_apply, tr_scale]
  rfl

theorem bil_coord (x y : Idx → ℝ) :
    bil (coord x) (coord y) = -∑ i, sig (√2) i * (x i * y i) := by
  rw [coord_apply, coord_apply, bil_scale _ _ (Real.sq_sqrt (Real.sqrt_nonneg 2))
    (Real.sq_sqrt zero_le_two), sum_idx]
  change x Idx.o * y Idx.o + 2 * (x (Idx.d 0) * y (Idx.d 0)) + 2 * (x (Idx.d 1) * y (Idx.d 1)) -
    2 * √2 * ⟪octVec fun i => x (Idx.a i), octVec fun i => y (Idx.a i)⟫ -
      2 * √2 * ⟪octVec fun i => x (Idx.b i), octVec fun i => y (Idx.b i)⟫ +
        4 * ⟪octVec fun i => x (Idx.e i), octVec fun i => y (Idx.e i)⟫ =
    -(-1 * (x Idx.o * y Idx.o) + (-2 * (x (Idx.d 0) * y (Idx.d 0)) +
      -2 * (x (Idx.d 1) * y (Idx.d 1)) + (∑ i, 2 * √2 * (x (Idx.a i) * y (Idx.a i)) +
        (∑ i, 2 * √2 * (x (Idx.b i) * y (Idx.b i)) + ∑ i, -4 * (x (Idx.e i) * y (Idx.e i))))))
  simp only [inner_octVec, ← Finset.mul_sum]
  ring

theorem cub_coord (x : Idx → ℝ) : cub octComp (coord x) = 2 * cub octComp (base x) := by
  rw [coord_apply, cub_scale _ _ _ (Real.sq_sqrt (Real.sqrt_nonneg 2)) (Real.sq_sqrt zero_le_two)]

theorem pol_coord (x y z : Idx → ℝ) :
    pol octComp (coord x) (coord y) (coord z) = 2 * tri x y z := by
  rw [tri_eq, pol, pol, ← map_add coord x y, ← map_add coord (x + y) z, ← map_add coord x z,
    ← map_add coord y z, ← map_add base x y, ← map_add base (x + y) z, ← map_add base x z,
    ← map_add base y z]
  simp only [cub_coord]
  ring

/-! ### Integrality -/

/-- The octonions with integer coordinates. -/
def OctInt (x : Octonion) : Prop := x.fst ∈ quatInt ∧ x.snd ∈ quatInt

theorem exists_int {c : ℝ} (h : c ∈ intSub) : ∃ n : ℤ, c = n := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, hn.symm⟩

theorem OctInt.add {x y : Octonion} (hx : OctInt x) (hy : OctInt y) : OctInt (x + y) :=
  ⟨quatInt.add_mem hx.1 hy.1, quatInt.add_mem hx.2 hy.2⟩

theorem OctInt.conj {x : Octonion} (hx : OctInt x) : OctInt (conj x) :=
  ⟨isScalarOrder_quatInt.star_mem _ hx.1, quatInt.neg_mem hx.2⟩

theorem OctInt.mul {x y : Octonion} (hx : OctInt x) (hy : OctInt y) : OctInt (mul x y) :=
  ⟨quatInt.sub_mem (quatInt.mul_mem hx.1 hy.1)
      (quatInt.mul_mem hy.2 (isScalarOrder_quatInt.star_mem _ hx.2)),
    quatInt.add_mem (quatInt.mul_mem (isScalarOrder_quatInt.star_mem _ hx.1) hy.2)
      (quatInt.mul_mem hy.1 hx.2)⟩

theorem quat_inner_mem {p q : ℍ[ℝ]} (hp : p ∈ quatInt) (hq : q ∈ quatInt) :
    p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK ∈ intSub := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := hp
  obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩, ⟨d', hd'⟩⟩ := hq
  rw [ha, hb, hc, hd, ha', hb', hc', hd']
  exact intSub.add_mem (intSub.add_mem (intSub.add_mem
    (intSub.mul_mem (intCast_mem a) (intCast_mem a'))
    (intSub.mul_mem (intCast_mem b) (intCast_mem b')))
    (intSub.mul_mem (intCast_mem c) (intCast_mem c')))
    (intSub.mul_mem (intCast_mem d) (intCast_mem d'))

theorem OctInt.inner_mem {x y : Octonion} (hx : OctInt x) (hy : OctInt y) : ⟪x, y⟫ ∈ intSub := by
  rw [inner_eq]
  exact intSub.add_mem (quat_inner_mem hx.1 hy.1) (quat_inner_mem hx.2 hy.2)

theorem octInt_octVec {f : Fin 8 → ℝ} (h : ∀ i, f i ∈ intSub) : OctInt (octVec f) :=
  ⟨⟨exists_int (h 0), exists_int (h 1), exists_int (h 2), exists_int (h 3)⟩,
    ⟨exists_int (h 4), exists_int (h 5), exists_int (h 6), exists_int (h 7)⟩⟩

/-- The Hermitian matrices with integer coordinates. -/
structure HermInt (X : Herm Octonion Octonion) : Prop where
  h₀ : X.1 ∈ intSub
  hs : X.2.1 ∈ intSub
  ht : X.2.2.1 ∈ intSub
  h₁ : OctInt X.2.2.2.1
  h₂ : OctInt X.2.2.2.2.1
  hz : OctInt X.2.2.2.2.2

theorem HermInt.add {X Y : Herm Octonion Octonion} (hX : HermInt X) (hY : HermInt Y) :
    HermInt (X + Y) :=
  ⟨intSub.add_mem hX.h₀ hY.h₀, intSub.add_mem hX.hs hY.hs, intSub.add_mem hX.ht hY.ht,
    hX.h₁.add hY.h₁, hX.h₂.add hY.h₂, hX.hz.add hY.hz⟩

theorem HermInt.cub_mem {X : Herm Octonion Octonion} (hX : HermInt X) : cub octComp X ∈ intSub := by
  have h2 : (2 : ℝ) ∈ intSub := by
    have h := Tensor.intCast_mem 2
    rwa [Int.cast_ofNat] at h
  have h3 : OctInt (octComp.mul X.2.2.2.1 X.2.2.2.2.1) := hX.h₁.conj.mul hX.h₂
  rw [cub, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  exact intSub.add_mem (intSub.sub_mem (intSub.sub_mem (intSub.sub_mem
    (intSub.mul_mem (intSub.mul_mem hX.h₀ hX.hs) hX.ht)
    (intSub.mul_mem hX.h₀ (hX.hz.inner_mem hX.hz)))
    (intSub.mul_mem hX.hs (hX.h₂.inner_mem hX.h₂)))
    (intSub.mul_mem hX.ht (hX.h₁.inner_mem hX.h₁)))
    (intSub.mul_mem h2 (h3.inner_mem hX.hz))

theorem HermInt.pol_mem {X Y Z : Herm Octonion Octonion} (hX : HermInt X) (hY : HermInt Y)
    (hZ : HermInt Z) : pol octComp X Y Z ∈ intSub := by
  rw [pol]
  exact intSub.add_mem (intSub.add_mem (intSub.add_mem (intSub.sub_mem (intSub.sub_mem
    (intSub.sub_mem ((hX.add hY).add hZ).cub_mem (hX.add hY).cub_mem) (hX.add hZ).cub_mem)
    (hY.add hZ).cub_mem) hX.cub_mem) hY.cub_mem) hZ.cub_mem

theorem single_mem (i j : Idx) : (Pi.single i 1 : Idx → ℝ) j ∈ intSub := by
  rw [Pi.single_apply]
  split_ifs
  · exact intSub.one_mem
  · exact intSub.zero_mem

theorem hermInt_single (i : Idx) : HermInt (base (Pi.single i 1)) :=
  ⟨single_mem i _, single_mem i _, single_mem i _, octInt_octVec fun _ => single_mem i _,
    octInt_octVec fun _ => single_mem i _, octInt_octVec fun _ => single_mem i _⟩

theorem mem_ord_of {p : ℝ × ℝ} (m n : ℤ) (h1 : p.1 = m + √2 * n) (h2 : p.2 = m + -√2 * n) :
    p ∈ ord := by
  have h : p = ((m : ℝ) + √2 * n, (m : ℝ) - √2 * n) := Prod.ext h1 (h2.trans (by ring))
  rw [h]
  exact pair_mem_ord m n

theorem exists_sig (i : Idx) : ∃ m n : ℤ, ∀ a : ℝ, sig a i = m + a * n := by
  rcases i with i | i | i | i | i
  · refine ⟨-1, 0, fun a => ?_⟩
    change (-1 : ℝ) = _
    push_cast
    ring
  · refine ⟨-2, 0, fun a => ?_⟩
    change (-2 : ℝ) = _
    push_cast
    ring
  · refine ⟨0, 2, fun a => ?_⟩
    change 2 * a = _
    push_cast
    ring
  · refine ⟨0, 2, fun a => ?_⟩
    change 2 * a = _
    push_cast
    ring
  · refine ⟨-4, 0, fun a => ?_⟩
    change (-4 : ℝ) = _
    push_cast
    ring

theorem exists_lin (i : Idx) : ∃ m n : ℤ, ∀ a : ℝ, lin a (Pi.single i 1) = m + a * n := by
  obtain ⟨m, hm⟩ := exists_int (single_mem i Idx.o)
  obtain ⟨n, hn⟩ := exists_int (single_mem i (Idx.d 0))
  obtain ⟨n', hn'⟩ := exists_int (single_mem i (Idx.d 1))
  refine ⟨m, -(n + n'), fun a => ?_⟩
  rw [lin_apply, hm, hn, hn']
  push_cast
  ring

/-- The three forms and their conjugates. -/
noncomputable def planeDatum : Datum Idx where
  s := sig (√2)
  t := sig (-√2)
  τ := lin (√2)
  τ' := lin (-√2)
  P := tri
  s_ne_zero i := by
    have h := sqrt_two_ne_zero
    rcases i with i | i | i | i | i
    · change (-1 : ℝ) ≠ 0
      norm_num
    · change (-2 : ℝ) ≠ 0
      norm_num
    · exact mul_ne_zero two_ne_zero h
    · exact mul_ne_zero two_ne_zero h
    · change (-4 : ℝ) ≠ 0
      norm_num
  t_le i := by
    have h := one_le_sqrt_two
    rcases i with i | i | i | i | i
    · exact le_refl (-1 : ℝ)
    · change (-2 : ℝ) ≤ -1
      norm_num
    · change 2 * -√2 ≤ -1
      linarith
    · change 2 * -√2 ≤ -1
      linarith
    · change (-4 : ℝ) ≤ -1
      norm_num
  st_mem i := by
    obtain ⟨m, n, h⟩ := exists_sig i
    exact mem_ord_of m n (h (√2)) (h (-√2))
  lin_mem i := by
    obtain ⟨m, n, h⟩ := exists_lin i
    exact mem_ord_of m n (h (√2)) (h (-√2))
  tri_mem i j k := exists_int ((hermInt_single i).pol_mem (hermInt_single j) (hermInt_single k))

/-! ### Matrices and linear maps -/

section Operators

variable {M N : Matrix Idx Idx ℝ}

/-- The linear map with the matrix `M` in the coordinates `coord`. -/
noncomputable def op (h1 : M * N = 1) (h2 : N * M = 1) :
    Herm Octonion Octonion ≃ₗ[ℝ] Herm Octonion Octonion where
  toFun X := coord (M *ᵥ coord.symm X)
  map_add' X Y := by rw [map_add coord.symm X Y, Matrix.mulVec_add, map_add coord]
  map_smul' c X := by
    rw [map_smul coord.symm c X, Matrix.mulVec_smul, map_smul coord c, RingHom.id_apply]
  invFun X := coord (N *ᵥ coord.symm X)
  left_inv X := by
    change coord (N *ᵥ coord.symm (coord (M *ᵥ coord.symm X))) = X
    rw [coord.symm_apply_apply, mulVec_of_mul_eq_one h2, coord.apply_symm_apply]
  right_inv X := by
    change coord (M *ᵥ coord.symm (coord (N *ᵥ coord.symm X))) = X
    rw [coord.symm_apply_apply, mulVec_of_mul_eq_one h1, coord.apply_symm_apply]

theorem isAut_op (h1 : M * N = 1) (h2 : N * M = 1) (hM : Keeps (sig (√2)) (lin (√2)) tri M) :
    IsAut octComp (op h1 h2) where
  keep_tr X := by
    change tr (coord (M *ᵥ coord.symm X)) = tr X
    rw [tr_coord, hM.lin, ← tr_coord, coord.apply_symm_apply]
  keep_bil X Y := by
    change bil (coord (M *ᵥ coord.symm X)) (coord (M *ᵥ coord.symm Y)) = bil X Y
    have h3 := (bil_coord _ _).trans ((congrArg Neg.neg
      (hM.form (coord.symm X) (coord.symm Y))).trans (bil_coord _ _).symm)
    rwa [coord.apply_symm_apply, coord.apply_symm_apply] at h3
  keep_cub X := by
    change cub octComp (coord (M *ᵥ coord.symm X)) = cub octComp X
    have h3 := hM.tri (coord.symm X) (coord.symm X) (coord.symm X)
    rw [tri_eq, tri_eq, pol_self, pol_self] at h3
    have h4 := cub_coord (coord.symm X)
    rw [coord.apply_symm_apply] at h4
    rw [cub_coord, h4]
    linarith

/-- Every linear map that keeps the forms has a matrix that keeps them. -/
theorem exists_keeps {h : Herm Octonion Octonion ≃ₗ[ℝ] Herm Octonion Octonion}
    (hh : IsAut octComp h) : ∃ g : Matrix Idx Idx ℝ, Keeps (sig (√2)) (lin (√2)) tri g ∧
      ∀ x, coord (g *ᵥ x) = h (coord x) := by
  obtain ⟨g, hg⟩ : ∃ g, g = LinearMap.toMatrix'
      (coord.symm.toLinearMap ∘ₗ h.toLinearMap ∘ₗ coord.toLinearMap) := ⟨_, rfl⟩
  have h1 : ∀ x, g *ᵥ x =
      (coord.symm.toLinearMap ∘ₗ h.toLinearMap ∘ₗ coord.toLinearMap) x := fun x => by
    rw [hg, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  have h2 : ∀ x, coord (g *ᵥ x) = h (coord x) := fun x =>
    (congrArg coord (h1 x)).trans (coord.apply_symm_apply (h (coord x)))
  refine ⟨g, ⟨fun x y => ?_, fun x => ?_, fun x y z => ?_⟩, h2⟩
  · have h3 := hh.keep_bil (coord x) (coord y)
    rw [← h2, ← h2, bil_coord, bil_coord] at h3
    exact neg_injective h3
  · have h3 := hh.keep_tr (coord x)
    rwa [← h2, tr_coord, tr_coord] at h3
  · have h3 := hh.keep_pol (coord x) (coord y) (coord z)
    rw [← h2, ← h2, ← h2, pol_coord, pol_coord] at h3
    linarith

end Operators

/-! ### The action on the plane -/

instance : Nontrivial Octonion :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_octonion]; norm_num)

/-- The linear map of an element of the lattice. -/
noncomputable def mv (u : planeDatum.lattice) :
    Herm Octonion Octonion ≃ₗ[ℝ] Herm Octonion Octonion :=
  op (M := fstM u.1.1) (N := fstM (u.1⁻¹).1) (by rw [← fstM_mul, Units.mul_inv, fstM_one])
    (by rw [← fstM_mul, Units.inv_mul, fstM_one])

theorem mv_apply (u : planeDatum.lattice) (X : Herm Octonion Octonion) :
    mv u X = coord (fstM u.1.1 *ᵥ coord.symm X) := rfl

theorem isAut_mv (u : planeDatum.lattice) : IsAut octComp (mv u) :=
  isAut_op _ _ (Datum.mem_lattice.1 u.2).2.2.1

theorem mv_one (X : Herm Octonion Octonion) : mv 1 X = X := by
  have h : fstM (1 : planeDatum.lattice).1.1 = 1 := fstM_one
  rw [mv_apply, h, Matrix.one_mulVec, coord.apply_symm_apply]

theorem mv_mul (u v : planeDatum.lattice) (X : Herm Octonion Octonion) :
    mv (u * v) X = mv u (mv v X) := by
  have h : fstM (u * v).1.1 = fstM u.1.1 * fstM v.1.1 := fstM_mul u.1.1 v.1.1
  rw [mv_apply, mv_apply, mv_apply, h, coord.symm_apply_apply, Matrix.mulVec_mulVec]

/-- The matrix of rank one that belongs to a point of the Cayley hyperbolic plane. -/
noncomputable def emb (y : Tangent) : Herm Octonion Octonion := lift octComp (cayleyModel.φ y)

theorem emb_injective : Function.Injective emb :=
  (lift_injective octComp).comp cayleyModel.φ.injective

theorem emb_fst (y : Tangent) : (emb y).1 = 1 + ‖y‖ ^ 2 := by
  rw [cayleyModel.norm_sq_eq, ← add_assoc]
  rfl

theorem continuous_emb : Continuous emb :=
  (continuous_lift octComp).comp cayleyModel.φ.continuous

/-- The action of the lattice on the plane. -/
noncomputable def move (u : planeDatum.lattice) (y : Tangent) : Tangent :=
  cayleyModel.φ.symm (drop (mv u (emb y)))

theorem emb_move (u : planeDatum.lattice) (y : Tangent) : emb (move u y) = mv u (emb y) := by
  have h : emb (move u y) = lift octComp (drop (mv u (emb y))) :=
    congrArg (lift octComp) (cayleyModel.φ.apply_symm_apply (drop (mv u (emb y))))
  exact h.trans (lift_drop_map (isAut_mv u) (cayleyModel.φ y))

noncomputable instance : MulAction planeDatum.lattice Tangent where
  smul u y := move u y
  one_smul y := emb_injective ((emb_move 1 y).trans (mv_one (emb y)))
  mul_smul u v y := emb_injective (by
    change emb (move (u * v) y) = emb (move u (move v y))
    rw [emb_move, emb_move, emb_move, mv_mul])

theorem emb_smul (u : planeDatum.lattice) (y : Tangent) : emb (u • y) = mv u (emb y) := emb_move u y

/-- The lattice acts by isometries. -/
theorem dst_smul (u : planeDatum.lattice) (y z : Tangent) :
    cayleyModel.dst (u • y) (u • z) = cayleyModel.dst y z := by
  refine dst_eq_of_bil cayleyModel ?_
  change bil (emb (u • y)) (emb (u • z)) = bil (emb y) (emb z)
  rw [emb_smul, emb_smul, (isAut_mv u).keep_bil]

theorem continuous_move (u : planeDatum.lattice) : Continuous (move u) := by
  have h1 : Continuous fun y => mv u (emb y) :=
    (mv u).toLinearMap.continuous_of_finiteDimensional.comp continuous_emb
  have h2 : ∀ y, √(mv u (emb y)).1 ≠ 0 := fun y => (Real.sqrt_pos.2
    (zero_lt_one.trans_le (one_le_fst (isAut_mv u) (cayleyModel.φ y)))).ne'
  have h3 : Continuous fun y => (√(mv u (emb y)).1)⁻¹ := h1.fst.sqrt.inv₀ h2
  exact cayleyModel.φ.symm.continuous.comp
    ((h3.smul h1.snd.snd.snd.fst).prodMk (h3.smul h1.snd.snd.snd.snd.fst))

/-- **The action is proper.** -/
theorem finite_setOf_smul_mem {K L : Set Tangent} (hK : IsCompact K) (hL : IsCompact L) :
    {u : planeDatum.lattice | ∃ y ∈ K, u • y ∈ L}.Finite := by
  choose c hc using fun j : Idx => exists_norm_le octComp (hK.image cayleyModel.φ.continuous)
    (hL.image cayleyModel.φ.continuous) (coord (Pi.single j 1))
  obtain ⟨f, hf⟩ : ∃ f : Idx → Herm Octonion Octonion →L[ℝ] ℝ, ∀ i X, f i X = coord.symm X i :=
    ⟨fun i => LinearMap.toContinuousLinearMap
      (LinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) i ∘ₗ coord.symm.toLinearMap),
      fun _ _ => rfl⟩
  obtain ⟨ρ, hρ⟩ := (Set.finite_range fun p : Idx × Idx => ‖f p.1‖ * c p.2).bddAbove
  refine (planeDatum.finite_setOf_norm_le ρ).subset fun u hu => ?_
  obtain ⟨y, hy, huy⟩ := hu
  change ∀ i j, ‖(u.1.1 i j).1‖ ≤ ρ
  intro i j
  have h1 : (u.1.1 i j).1 = f i (mv u (coord (Pi.single j 1))) := by
    rw [hf, mv_apply, coord.symm_apply_apply, coord.symm_apply_apply, Datum.fstM_mulVec_single]
  have h2 : ‖mv u (coord (Pi.single j 1))‖ ≤ c j :=
    hc j (mv u) (isAut_mv u) (cayleyModel.φ y) ⟨y, hy, rfl⟩ (cayleyModel.φ (u • y))
      ⟨u • y, huy, rfl⟩ (emb_smul u y).symm
  rw [h1]
  exact ((f i).le_opNorm _).trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans
    (hρ ⟨(i, j), rfl⟩))

theorem coord_single : coord (Pi.single Idx.o 1) = lift octComp 0 := by
  have h0 : ∀ i, (Pi.single Idx.o 1 : Idx → ℝ) (Sum.inr i) = 0 := fun i =>
    Pi.single_eq_of_ne Sum.inr_ne_inl 1
  have h1 : ∀ k : Fin 8 → Fin 2 ⊕ Fin 8 ⊕ Fin 8 ⊕ Fin 8,
      octVec (fun i => (Pi.single Idx.o 1 : Idx → ℝ) (Sum.inr (k i))) = 0 := fun k => by
    have h2 : (fun i => (Pi.single Idx.o 1 : Idx → ℝ) (Sum.inr (k i))) = 0 :=
      funext fun i => h0 (k i)
    rw [h2, map_zero]
  rw [lift_zero]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · exact Pi.single_eq_same (M := fun _ : Idx => ℝ) Idx.o 1
  · exact (congrArg (√2 * ·) (h0 (Sum.inl 0))).trans (mul_zero _)
  · exact (congrArg (√2 * ·) (h0 (Sum.inl 1))).trans (mul_zero _)
  · exact (congrArg (√(√2) • ·) (h1 fun i => Sum.inr (Sum.inl i))).trans (smul_zero _)
  · exact (congrArg (√(√2) • ·) (h1 fun i => Sum.inr (Sum.inr (Sum.inl i)))).trans (smul_zero _)
  · exact (congrArg (√2 • ·) (h1 fun i => Sum.inr (Sum.inr (Sum.inr i)))).trans (smul_zero _)

/-- **The quotient is compact.** -/
theorem exists_isCompact_smul_mem :
    ∃ K : Set Tangent, IsCompact K ∧ ∀ y, ∃ u : planeDatum.lattice, u • y ∈ K := by
  haveI : ProperSpace Tangent := FiniteDimensional.proper ℝ Tangent
  obtain ⟨ρ, hρ⟩ := planeDatum.exists_bound
  refine ⟨Metric.closedBall 0 ρ, isCompact_closedBall 0 ρ, fun y => ?_⟩
  obtain ⟨h, hh, hy⟩ := exists_aut_lift octComp (cayleyModel.φ y)
  have hy' : h (emb y) = lift octComp 0 := hy
  obtain ⟨g, hg, hgh⟩ := exists_keeps hh
  obtain ⟨u, hu, hb⟩ := hρ g hg
  obtain ⟨γ, hγ⟩ : ∃ γ : planeDatum.lattice, γ = ⟨u, hu⟩ := ⟨_, rfl⟩
  have hb' : ‖(g * fstM γ.1.1) Idx.o Idx.o‖ ≤ ρ := by
    rw [hγ]
    exact hb _ _
  refine ⟨γ⁻¹, ?_⟩
  have h1 : mv γ (emb (γ⁻¹ • y)) = emb y := by rw [← emb_smul, smul_inv_smul]
  have h2 : (emb (γ⁻¹ • y)).1 = (g * fstM γ.1.1) Idx.o Idx.o := by
    calc (emb (γ⁻¹ • y)).1 = bil (lift octComp 0) (emb (γ⁻¹ • y)) := (bil_lift_zero octComp _).symm
      _ = bil (h (mv γ (lift octComp 0))) (h (mv γ (emb (γ⁻¹ • y)))) := by
        rw [hh.keep_bil, (isAut_mv γ).keep_bil]
      _ = bil (lift octComp 0) (h (mv γ (lift octComp 0))) := by rw [h1, hy', bil_comm]
      _ = (h (mv γ (lift octComp 0))).1 := bil_lift_zero octComp _
      _ = ((g * fstM γ.1.1) *ᵥ Pi.single Idx.o 1) Idx.o := by
        rw [← coord_single, mv_apply, coord.symm_apply_apply, ← hgh, Matrix.mulVec_mulVec,
          coord_fst]
      _ = (g * fstM γ.1.1) Idx.o Idx.o := by rw [Matrix.mulVec_single_one, Matrix.col_apply]
  rw [emb_fst] at h2
  rw [← h2, Real.norm_eq_abs] at hb'
  have h3 := (le_abs_self _).trans hb'
  rw [mem_closedBall_zero_iff]
  nlinarith [sq_nonneg (‖γ⁻¹ • y‖ - 1), sq_nonneg ‖γ⁻¹ • y‖]

/-- The lattice acts freely, properly and with compact quotient. -/
theorem isUniformAction : IsUniformAction planeDatum.lattice Tangent where
  continuous_smul := continuous_move
  free u y huy := by
    have hp : ((Submonoid.powers u : Submonoid planeDatum.lattice) :
        Set planeDatum.lattice).Finite := by
      refine (finite_setOf_smul_mem (isCompact_singleton (x := y))
        (isCompact_singleton (x := y))).subset ?_
      rintro _ ⟨k, rfl⟩
      refine ⟨y, rfl, ?_⟩
      have hk : ∀ k : ℕ, u ^ k • y = y := by
        intro k
        induction k with
        | zero => rw [pow_zero, one_smul]
        | succ k ih => rw [pow_succ, mul_smul, huy, ih]
      exact hk k
    obtain ⟨m, hm, hum⟩ := isOfFinOrder_iff_pow_eq_one.1 (finite_powers.1 hp)
    exact Datum.eq_one_of_pow_eq_one hm hum
  finite_inter _ _ hK hL := finite_setOf_smul_mem hK hL
  cocompact := exists_isCompact_smul_mem

/-- **There is a torsion-free cocompact lattice of the Cayley hyperbolic plane**: a group that acts
on the plane by isometries, freely, properly and with compact quotient. -/
theorem exists_uniformAction : ∃ (Γ : Type) (_ : Group Γ) (_ : MulAction Γ Tangent),
    (∀ (g : Γ) (y z : Tangent), cayleyModel.dst (g • y) (g • z) = cayleyModel.dst y z) ∧
      IsUniformAction Γ Tangent :=
  ⟨planeDatum.lattice, inferInstance, inferInstance, dst_smul, isUniformAction⟩

end QuaternionicCayleyMERigidity.Lib.Taut.Plane.Herm
