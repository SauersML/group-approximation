/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Frame.IsomHaar
public import QuaternionicCayleyMERigidity.Taut.Model.Metric

/-!
# Hyperbolic space is two-point homogeneous

Two pairs of points of `Hyp K n` with the same distance are carried to each other by an isometry
(`twoPointHomogeneous_hyp`). So the isometry group of `Hyp K n` is unimodular
(`isMulRightInvariant_hyp`).

The group of the form moves any point to the centre, so it is enough to carry `a` to `b` if both have
the same norm. Let `v = a - b` and `c = v* a`. The map `z ↦ z - v c⁻¹ (v* z)` takes `a` to `b`. It
keeps the product `z* w` because `c + c* = v* v`; over the real numbers it is the reflection in the
hyperplane orthogonal to `v`. Its inverse is the same map with `c*` in place of `c`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace QuaternionicCayleyMERigidity.Lib.Taut

section QuasiReflection

variable {K : Type*} [NormedDivisionRing K] {n : ℕ}

theorem rmul_zero_right (x : V K n) : rmul x (0 : K) = 0 := by
  ext i
  simp

theorem rmul_neg_right (x : V K n) (c : K) : rmul x (-c) = -rmul x c := by
  ext i
  simp

variable [StarRing K]

theorem hdot_sub_right (x y z : V K n) : hdot x (y - z) = hdot x y - hdot x z := by
  rw [sub_eq_add_neg, hdot_add_right, hdot_neg_right, ← sub_eq_add_neg]

theorem hdot_sub_left (x y z : V K n) : hdot (x - y) z = hdot x z - hdot y z := by
  rw [sub_eq_add_neg, hdot_add_left, hdot_neg_left, ← sub_eq_add_neg]

/-- The map `z ↦ z - v c⁻¹ (v* z)`. -/
def quasiRefl (v : V K n) (c : K) (z : V K n) : V K n := z - rmul v (c⁻¹ * hdot v z)

theorem quasiRefl_zero (v : V K n) (c : K) : quasiRefl v c 0 = 0 := by
  rw [quasiRefl, hdot_zero_right, mul_zero, rmul_zero_right, sub_zero]

theorem quasiRefl_apply_left {a b : V K n} (hc : hdot (a - b) a ≠ 0) :
    quasiRefl (a - b) (hdot (a - b) a) a = b := by
  rw [quasiRefl, inv_mul_cancel₀ hc, rmul_one, sub_sub_cancel]

variable {v : V K n} {c : K}

/-- The map keeps the product of two columns. -/
theorem hdot_quasiRefl (hc : c ≠ 0) (hv : c + star c = hdot v v) (z w : V K n) :
    hdot (quasiRefl v c z) (quasiRefl v c w) = hdot z w := by
  have hd : star c ≠ 0 := star_ne_zero.2 hc
  have key : (star c)⁻¹ * (hdot v v * (c⁻¹ * hdot v w)) =
      (star c)⁻¹ * hdot v w + c⁻¹ * hdot v w := by
    rw [← hv, add_mul, mul_add, mul_inv_cancel_left₀ hc, inv_mul_cancel_left₀ hd]
  have e : hdot (quasiRefl v c z) (quasiRefl v c w) =
      hdot z w - hdot z v * (c⁻¹ * hdot v w) - (hdot z v * ((star c)⁻¹ * hdot v w) -
        hdot z v * ((star c)⁻¹ * (hdot v v * (c⁻¹ * hdot v w)))) := by
    unfold quasiRefl
    rw [hdot_sub_left, hdot_sub_right, hdot_sub_right]
    simp only [hdot_rmul_right, hdot_rmul_left, star_mul, star_inv₀, star_hdot, mul_assoc]
  rw [e, key, mul_add]
  abel

/-- The inverse map belongs to the conjugate of `c`. -/
theorem quasiRefl_star (hc : c ≠ 0) (hv : c + star c = hdot v v) (z : V K n) :
    quasiRefl v c (quasiRefl v (star c) z) = z := by
  have hd : star c ≠ 0 := star_ne_zero.2 hc
  have h1 : c⁻¹ * hdot v (quasiRefl v (star c) z) = -((star c)⁻¹ * hdot v z) := by
    rw [quasiRefl, hdot_sub_right, hdot_rmul_right, ← hv, add_mul, mul_inv_cancel_left₀ hd,
      mul_sub, mul_add, inv_mul_cancel_left₀ hc]
    abel
  change quasiRefl v (star c) z - rmul v (c⁻¹ * hdot v (quasiRefl v (star c) z)) = z
  rw [h1, rmul_neg_right, sub_neg_eq_add]
  exact sub_add_cancel _ _

theorem quasiRefl_neg (z : V K n) : quasiRefl v c (-z) = -quasiRefl v c z := by
  rw [quasiRefl, quasiRefl, hdot_neg_right, mul_neg, rmul_neg_right, neg_sub, sub_neg_eq_add,
    neg_add_eq_sub]

variable [InnerProductSpace ℝ K] [IsHypScalar K]

theorem norm_quasiRefl (hc : c ≠ 0) (hv : c + star c = hdot v v) (z : V K n) :
    ‖quasiRefl v c z‖ = ‖z‖ := by
  have h : (‖quasiRefl v c z‖ ^ 2) • (1 : K) = (‖z‖ ^ 2) • (1 : K) := by
    rw [← hdot_self, ← hdot_self, hdot_quasiRefl hc hv]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (smul_one_injective h)

/-- For two different columns of the same norm the numbers are as required. -/
theorem quasiRefl_data {a b : V K n} (h : ‖a‖ = ‖b‖) (hab : a ≠ b) :
    hdot (a - b) a ≠ 0 ∧ hdot (a - b) a + star (hdot (a - b) a) = hdot (a - b) (a - b) := by
  have hbb : hdot b b = hdot a a := by rw [hdot_self, hdot_self, h]
  have hv : hdot (a - b) a + star (hdot (a - b) a) = hdot (a - b) (a - b) := by
    rw [star_hdot]
    simp only [hdot_sub_left, hdot_sub_right, hbb]
    abel
  refine ⟨fun hc => ?_, hv⟩
  rw [hc, star_zero, add_zero, hdot_self] at hv
  have h1 : ‖a - b‖ ^ 2 = 0 := (smul_eq_zero.1 hv.symm).resolve_right one_ne_zero
  exact hab (sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1)))

/-- The map gives an isometry of hyperbolic space. -/
theorem exists_isometryEquiv_quasiRefl (hc : c ≠ 0) (hv : c + star c = hdot v v) :
    ∃ g : Hyp K n ≃ᵢ Hyp K n, ∀ z : Hyp K n, (g z : V K n) = quasiRefl v c z := by
  have hc' : star c ≠ 0 := star_ne_zero.2 hc
  have hv' : star c + star (star c) = hdot v v := by rw [star_star, add_comm, hv]
  have hl : ∀ z : Hyp K n, ‖quasiRefl v c z‖ < 1 := fun z => by
    rw [norm_quasiRefl hc hv]
    exact z.norm_lt
  have hl' : ∀ z : Hyp K n, ‖quasiRefl v (star c) z‖ < 1 := fun z => by
    rw [norm_quasiRefl hc' hv']
    exact z.norm_lt
  refine ⟨IsometryEquiv.mk' (fun z => Hyp.mk _ (hl z)) (fun z => Hyp.mk _ (hl' z))
    (fun z => Hyp.ext (quasiRefl_star hc hv z)) (isometry_iff_dist_eq.2 fun z w => ?_),
    fun z => rfl⟩
  have h : Real.cosh (dist (Hyp.mk _ (hl z)) (Hyp.mk _ (hl w))) = Real.cosh (dist z w) := by
    rw [Hyp.cosh_dist, Hyp.cosh_dist, Hyp.val_mk, Hyp.val_mk, hdot_quasiRefl hc hv,
      norm_quasiRefl hc hv, norm_quasiRefl hc hv]
  exact Real.cosh_strictMonoOn.injOn (Set.mem_Ici.2 dist_nonneg) (Set.mem_Ici.2 dist_nonneg) h

/-- The isometries that fix the centre are transitive on each sphere around it. -/
theorem exists_isometryEquiv_of_norm_eq {a b : Hyp K n} (h : ‖(a : V K n)‖ = ‖(b : V K n)‖) :
    ∃ g : Hyp K n ≃ᵢ Hyp K n, g 0 = 0 ∧ g a = b := by
  rcases eq_or_ne (a : V K n) b with hab | hab
  · exact ⟨1, rfl, Hyp.ext hab⟩
  obtain ⟨hc, hv⟩ := quasiRefl_data h hab
  obtain ⟨g, hg⟩ := exists_isometryEquiv_quasiRefl hc hv
  exact ⟨g, Hyp.ext ((hg 0).trans (quasiRefl_zero _ _)),
    Hyp.ext ((hg a).trans (quasiRefl_apply_left hc))⟩

end QuasiReflection

variable (K : Type*) [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  (n : ℕ)

/-- **Hyperbolic space is two-point homogeneous.** -/
theorem twoPointHomogeneous_hyp : IsomGroup.TwoPointHomogeneous (Hyp K n) := by
  intro x y x' y' h
  have h0 : ∀ p q : Hyp K n, dist 0 ((boost p)⁻¹ • q) = dist p q := fun p q =>
    calc dist 0 ((boost p)⁻¹ • q) = dist ((boost p)⁻¹ • p) ((boost p)⁻¹ • q) := by
          rw [boost_inv_smul]
      _ = dist p q := dist_smul _ _ _
  have hn : ‖(((boost x)⁻¹ • y : Hyp K n) : V K n)‖ =
      ‖(((boost x')⁻¹ • y' : Hyp K n) : V K n)‖ := by
    rw [← Hyp.tanh_dist_zero, ← Hyp.tanh_dist_zero, h0, h0, h]
  obtain ⟨g, hg0, hg⟩ := exists_isometryEquiv_of_norm_eq hn
  refine ⟨IsometryEquiv.constSMul (boost x') * g * IsometryEquiv.constSMul (boost x)⁻¹, ?_, ?_⟩
  · change boost x' • g ((boost x)⁻¹ • x) = x'
    rw [boost_inv_smul, hg0, boost_smul_zero]
  · change boost x' • g ((boost x)⁻¹ • y) = y'
    rw [hg, smul_inv_smul]

/-- **The isometry group of hyperbolic space is unimodular.** -/
theorem isMulRightInvariant_hyp (μ : Measure (Hyp K n ≃ᵢ Hyp K n)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant :=
  IsomGroup.isMulRightInvariant (twoPointHomogeneous_hyp K n) μ

end QuaternionicCayleyMERigidity.Lib.Taut
