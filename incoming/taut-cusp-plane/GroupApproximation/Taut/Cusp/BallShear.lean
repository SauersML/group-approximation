import GroupApproximation.Taut.Cusp.BallTurn
import GroupApproximation.Taut.Cusp.Chain

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The unipotent elements in the group of the hyperbolic form

Let `p = (1, ξ)` and `q = (1, -ξ)`. For a vector `v` orthogonal to `p` and a scalar `σ` with
`star σ + σ = ⟨v, v⟩` let `shr ξ v σ` be the unipotent element of `Boundary.shear`. Then

* `shr ξ v σ * shr ξ v' σ' = shr ξ (v + v') (σ + σ' + ⟨v, v'⟩)` (`shr_mul`);
* if `v` is orthogonal to `q` as well, the square of the gauge of `shr ξ v σ` is `4 ‖σ‖`
  (`sq_gau_shr`).

So these elements form a Heisenberg group over the scalars. The elements `hor ξ v`, for which `σ` is
real, form one-parameter groups, and the elements `shr ξ 0 τ` are commutators of them
(`commutator_hor`). It follows that an element `u` that keeps the horospheres of `ξ` is a product of
at most `6 (1 + gau ξ u)` such elements of gauge at most 1 (`exists_chain`), if there is a unit
vector orthogonal to `p` and `q`.
-/

open Filter Topology
open scoped Matrix

namespace GroupApproximation.Taut.Cusp.Ball

open Boundary

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

/-- `v` is orthogonal to `(1, ξ)` and `(1, -ξ)`. -/
def Perp (ξ : Bdry K n) (v : Fin (n + 1) → K) : Prop :=
  form (lift (ξ : V K n)) v = 0 ∧ form (lift (anti ξ : V K n)) v = 0

theorem Perp.smul {ξ : Bdry K n} {v : Fin (n + 1) → K} (h : Perp ξ v) (t : ℝ) : Perp ξ (t • v) :=
  ⟨by rw [form_smul_right, h.1, smul_zero], by rw [form_smul_right, h.2, smul_zero]⟩

theorem Perp.colMul {ξ : Bdry K n} {v : Fin (n + 1) → K} (h : Perp ξ v) (c : K) :
    Perp ξ (colMul v c) :=
  ⟨by rw [form_colMul_right, h.1, zero_mul], by rw [form_colMul_right, h.2, zero_mul]⟩

theorem Perp.add {ξ : Bdry K n} {v w : Fin (n + 1) → K} (h : Perp ξ v) (h' : Perp ξ w) :
    Perp ξ (v + w) :=
  ⟨by rw [form_add_right, h.1, h'.1, add_zero], by rw [form_add_right, h.2, h'.2, add_zero]⟩

theorem Perp.neg {ξ : Bdry K n} {v : Fin (n + 1) → K} (h : Perp ξ v) : Perp ξ (-v) :=
  ⟨by rw [form_neg_right, h.1, neg_zero], by rw [form_neg_right, h.2, neg_zero]⟩

theorem perp_zero (ξ : Bdry K n) : Perp ξ 0 := by
  have h : ∀ X : Fin (n + 1) → K, form X 0 = 0 := fun X => by
    rw [← zero_smul ℝ (0 : Fin (n + 1) → K), form_smul_right, zero_smul]
  exact ⟨h _, h _⟩

theorem form_zero_left (X : Fin (n + 1) → K) : form 0 X = 0 := by
  rw [← zero_smul ℝ (0 : Fin (n + 1) → K), form_smul_left, zero_smul]

theorem form_zero_right (X : Fin (n + 1) → K) : form X 0 = 0 := by
  rw [← zero_smul ℝ (0 : Fin (n + 1) → K), form_smul_right, zero_smul]

theorem Perp.form_self {ξ : Bdry K n} {v : Fin (n + 1) → K} (h : Perp ξ v) :
    form v v = (-‖tl v‖ ^ 2) • (1 : K) := by
  rw [form_perp h.1 h.2, hdot_self, neg_smul]

theorem Perp.norm_form_self {ξ : Bdry K n} {v : Fin (n + 1) → K} (h : Perp ξ v) :
    ‖form v v‖ = ‖tl v‖ ^ 2 := by
  rw [h.form_self, norm_smul, norm_one, mul_one, norm_neg, norm_pow, norm_norm]

/-! ### The elements and their products -/

open scoped Classical in
/-- The unipotent element with the data `v` and `σ`. -/
noncomputable def shr (ξ : Bdry K n) (v : Fin (n + 1) → K) (σ : K) : hypGroup K n :=
  if h : form (lift (ξ : V K n)) v = 0 ∧ star σ + σ = form v v then
    shearUnit (form_lift_self ξ) h.1 h.2 else 1

variable {ξ : Bdry K n} {v w : Fin (n + 1) → K} {σ ρ : K}

theorem shr_mulVec (hv : form (lift (ξ : V K n)) v = 0) (hσ : star σ + σ = form v v)
    (X : Fin (n + 1) → K) : (shr ξ v σ).1.1 *ᵥ X = shear (lift (ξ : V K n)) v σ X := by
  rw [shr, dif_pos ⟨hv, hσ⟩]
  exact shearMat_mulVec _ _ _ _

theorem shr_smul (hv : form (lift (ξ : V K n)) v = 0) (hσ : star σ + σ = form v v) :
    shr ξ v σ • ξ = ξ :=
  Rep.smul_eq (rep_lift ξ) (by
    rw [shr_mulVec hv hσ, shear_self (form_lift_self ξ) hv]
    exact rep_lift ξ)

theorem lev_shr (hv : form (lift (ξ : V K n)) v = 0) (hσ : star σ + σ = form v v) :
    lev ξ (shr ξ v σ) = 0 := by
  rw [lev, den, shr_mulVec hv hσ, shear_self (form_lift_self ξ) hv, lift_zero, norm_one,
    Real.log_one, neg_zero]

theorem sq_gau_shr (hv : Perp ξ v) (hσ : star σ + σ = form v v) :
    gau ξ (shr ξ v σ) ^ 2 = 4 * ‖σ‖ := by
  have h1 : form v (lift (anti ξ : V K n)) = 0 := by rw [← star_form, hv.2, star_zero]
  have h2 : form (lift (anti ξ : V K n)) (shear (lift (ξ : V K n)) v σ (lift (anti ξ : V K n))) =
      (-4 : ℝ) • σ := by
    rw [shear, form_sub_right, form_add_right, form_colMul_right, form_colMul_right,
      form_lift_self, hv.2, h1, form_lift_anti, form_anti_lift]
    simp only [zero_add, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul]
    rw [neg_smul]
    norm_num
  rw [sq_gau, shr_mulVec hv.1 hσ, h2, norm_smul, norm_neg, Real.norm_of_nonneg zero_le_four]

/-- **The product of two unipotent elements.** -/
theorem shr_mul (hv : form (lift (ξ : V K n)) v = 0) (hσ : star σ + σ = form v v)
    (hw : form (lift (ξ : V K n)) w = 0) (hρ : star ρ + ρ = form w w) :
    shr ξ v σ * shr ξ w ρ = shr ξ (v + w) (σ + ρ + form v w) := by
  have h1 : form (lift (ξ : V K n)) (v + w) = 0 := by rw [form_add_right, hv, hw, add_zero]
  have h2 : star (σ + ρ + form v w) + (σ + ρ + form v w) = form (v + w) (v + w) := by
    rw [form_add_right, form_add_left, form_add_left, star_add, star_add, star_form, ← hσ, ← hρ]
    abel
  have hv' : form v (lift (ξ : V K n)) = 0 := by rw [← star_form, hv, star_zero]
  refine ext_mulVec fun X => ?_
  rw [mul_mulVec, shr_mulVec hw hρ, shr_mulVec hv hσ, shr_mulVec h1 h2]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = shear (lift (ξ : V K n)) w ρ X := ⟨_, rfl⟩
  have h3 : form (lift (ξ : V K n)) Y = form (lift (ξ : V K n)) X := by
    rw [hY, shear, form_sub_right, form_add_right, form_colMul_right, form_colMul_right, hw,
      form_lift_self, zero_mul, zero_mul, add_zero, sub_zero]
  have h4 : form v Y = form v X + form v w * form (lift (ξ : V K n)) X := by
    rw [hY, shear, form_sub_right, form_add_right, form_colMul_right, form_colMul_right, hv',
      zero_mul, sub_zero]
  rw [← hY, shear, h3, h4, hY, shear, shear]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, colMul_apply, form_add_left, mul_add, add_mul]
  abel

theorem shr_zero_zero : shr ξ 0 0 = 1 := by
  refine ext_mulVec fun X => ?_
  rw [shr_mulVec (perp_zero ξ).1 (by rw [star_zero, add_zero, form_zero_left]), one_mulVec, shear,
    form_zero_left]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, colMul_apply, Pi.zero_apply, zero_mul, add_zero, mul_zero,
    sub_zero]

/-! ### The horizontal elements -/

/-- The unipotent element with real `σ`. -/
noncomputable def hor (ξ : Bdry K n) (v : Fin (n + 1) → K) : hypGroup K n :=
  shr ξ v ((2⁻¹ : ℝ) • form v v)

theorem star_half_form (v : Fin (n + 1) → K) :
    star ((2⁻¹ : ℝ) • form v v) + (2⁻¹ : ℝ) • form v v = form v v := by
  rw [star_smul, star_trivial, star_form, ← add_smul]
  norm_num

theorem hor_smul (hv : Perp ξ v) : hor ξ v • ξ = ξ := shr_smul hv.1 (star_half_form v)

theorem lev_hor (hv : Perp ξ v) : lev ξ (hor ξ v) = 0 := lev_shr hv.1 (star_half_form v)

theorem sq_gau_hor (hv : Perp ξ v) : gau ξ (hor ξ v) ^ 2 = 2 * ‖tl v‖ ^ 2 := by
  rw [hor, sq_gau_shr hv (star_half_form v), norm_smul, hv.norm_form_self,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  ring

theorem hor_zero : hor ξ 0 = 1 := by rw [hor, form_zero_left, smul_zero, shr_zero_zero]

theorem hor_add_smul (hv : Perp ξ v) (s t : ℝ) :
    hor ξ ((s + t) • v) = hor ξ (s • v) * hor ξ (t • v) := by
  rw [hor, hor, hor, shr_mul (hv.smul s).1 (star_half_form _) (hv.smul t).1 (star_half_form _),
    add_smul]
  congr 1
  simp only [form_add_left, form_add_right, form_smul_left, form_smul_right]
  module

/-- The elements that keep the horospheres and have gauge at most 1. -/
def unitBall (ξ : Bdry K n) : Set (hypGroup K n) := {u | (u • ξ = ξ ∧ lev ξ u = 0) ∧ gau ξ u ≤ 1}

theorem tl_smul (t : ℝ) (v : Fin (n + 1) → K) : tl (t • v) = t • tl v := rfl

theorem eq_zero_of_tl (hv : Perp ξ v) (h : ‖tl v‖ = 0) : v = 0 := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (perp_of_form hv.1 hv.2).1
  · exact congrArg (fun x : V K n => x i) (norm_eq_zero.1 h)

/-- A horizontal element is a product of few elements of gauge at most 1. -/
theorem chain_hor (hv : Perp ξ v) : IsChain (unitBall ξ) ⌈2 * ‖tl v‖⌉₊ (hor ξ v) := by
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * ‖tl v‖ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by
    rw [hr]
    positivity
  have h1 : v = r • r⁻¹ • v := by
    rcases eq_or_ne r 0 with h | h
    · rw [h, zero_smul]
      refine eq_zero_of_tl hv ?_
      linarith
    · rw [smul_smul, mul_inv_cancel₀ h, one_smul]
  have h2 : ‖tl (r⁻¹ • v)‖ ≤ 1 / 2 := by
    rw [tl_smul, norm_smul, norm_inv, Real.norm_of_nonneg hr0]
    rcases eq_or_ne r 0 with h | h
    · rw [h, inv_zero, zero_mul]
      norm_num
    · have h3 : ‖tl v‖ = r * (1 / 2) := by linarith
      rw [h3, inv_mul_cancel_left₀ h]
  have hw := hv.smul r⁻¹
  have h4 := IsChain.path (B := unitBall ξ) (h := fun s => hor ξ (s • r⁻¹ • v))
    (by rw [zero_smul, hor_zero]) (fun s t => hor_add_smul hw s t) (fun s hs => by
      refine ⟨⟨hor_smul (hw.smul s), lev_hor (hw.smul s)⟩, ?_⟩
      refine le_of_sq_le zero_le_one ?_
      have h5 : ‖tl (s • r⁻¹ • v)‖ ≤ 1 / 2 := by
        rw [tl_smul, norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans h2
      rw [sq_gau_hor (hw.smul s)]
      have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
      linarith) r
  simp only [← h1] at h4
  rwa [abs_of_nonneg hr0, hr] at h4

/-! ### The vertical elements -/

theorem hor_mul_hor (hv : Perp ξ v) (hw : Perp ξ w) :
    hor ξ v * hor ξ w = shr ξ (v + w) ((2⁻¹ : ℝ) • form v v + (2⁻¹ : ℝ) • form w w + form v w) :=
  shr_mul hv.1 (star_half_form v) hw.1 (star_half_form w)

/-- **A commutator of horizontal elements is vertical.** -/
theorem commutator_hor (hv : Perp ξ v) (hw : Perp ξ w) :
    hor ξ v * hor ξ w * (hor ξ (-v) * hor ξ (-w)) = shr ξ 0 (form v w - form w v) := by
  have h : ∀ {v w : Fin (n + 1) → K}, star ((2⁻¹ : ℝ) • form v v + (2⁻¹ : ℝ) • form w w +
      form v w) + ((2⁻¹ : ℝ) • form v v + (2⁻¹ : ℝ) • form w w + form v w) =
        form (v + w) (v + w) := by
    intro v w
    simp only [star_add, star_smul, star_trivial, star_form, form_add_left, form_add_right]
    module
  rw [hor_mul_hor hv hw, hor_mul_hor hv.neg hw.neg,
    shr_mul (hv.add hw).1 h (hv.neg.add hw.neg).1 h]
  congr 1
  · abel
  · simp only [form_add_left, form_add_right, form_neg_left, form_neg_right]
    module

/-- A vertical element is a product of few elements of gauge at most 1. -/
theorem chain_vert {e : Fin (n + 1) → K} (he : Perp ξ e) (he1 : ‖tl e‖ = 1) {τ : K}
    (hτ : star τ = -τ) : IsChain (unitBall ξ) (4 * ⌈√(2 * ‖τ‖)⌉₊) (shr ξ 0 τ) := by
  rcases eq_or_ne τ 0 with h0 | h0
  · rw [h0, shr_zero_zero, norm_zero, mul_zero, Real.sqrt_zero, Nat.ceil_zero, mul_zero]
    exact ⟨[], le_rfl, fun v hv => by simp at hv, List.prod_nil⟩
  have hpos : 0 < ‖τ‖ := norm_pos_iff.2 h0
  obtain ⟨r, hr⟩ : ∃ r, r = √(2 * ‖τ‖) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 2 * ‖τ‖ := by rw [hr, Real.sq_sqrt (by positivity)]
  obtain ⟨c, hc⟩ : ∃ c, c = (-‖τ‖⁻¹) • τ := ⟨_, rfl⟩
  have hc1 : ‖c‖ = 1 := by
    rw [hc, norm_smul, norm_neg, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  have hcs : star c = -c := by rw [hc, star_smul, star_trivial, hτ, smul_neg]
  have hv := he.smul (r / 2)
  have hw := hv.colMul c
  have n1 : 2 * ‖tl ((r / 2) • e)‖ = r := by
    rw [tl_smul, norm_smul, he1, mul_one, Real.norm_of_nonneg (by positivity)]
    ring
  have n2 : 2 * ‖tl (colMul ((r / 2) • e) c)‖ = r := by
    have h1 : tl (colMul ((r / 2) • e) c) = rmul (tl ((r / 2) • e)) c := rfl
    rw [h1, norm_rmul, hc1, mul_one, n1]
  have nneg : ∀ v : Fin (n + 1) → K, ‖tl (-v)‖ = ‖tl v‖ := fun v => by
    have h1 : tl (-v) = -tl v := rfl
    rw [h1, norm_neg]
  have h1 := chain_hor hv
  have h2 := chain_hor hw
  have h3 := chain_hor hv.neg
  have h4 := chain_hor hw.neg
  rw [n1] at h1
  rw [n2] at h2
  rw [nneg, n1] at h3
  rw [nneg, n2] at h4
  have h5 := (h1.mul h2).mul (h3.mul h4)
  have h6 : form ((r / 2) • e) (colMul ((r / 2) • e) c) -
      form (colMul ((r / 2) • e) c) ((r / 2) • e) = τ := by
    have h7 : ‖tl ((r / 2) • e)‖ ^ 2 = ‖τ‖ / 2 := by
      have h8 : ‖tl ((r / 2) • e)‖ = r / 2 := by linarith
      rw [h8, div_pow, hr2]
      ring
    rw [form_colMul_right, form_colMul_left, hv.form_self, h7, hcs, neg_mul, smul_mul_assoc,
      one_mul, mul_smul_comm, mul_one, sub_neg_eq_add, ← add_smul, hc, smul_smul]
    have h9 : (-(‖τ‖ / 2) + -(‖τ‖ / 2)) * -‖τ‖⁻¹ = 1 := by
      field_simp
      norm_num
    rw [h9, one_smul]
  rw [commutator_hor hv hw, h6] at h5
  rw [← hr]
  have h10 : ⌈r⌉₊ + ⌈r⌉₊ + (⌈r⌉₊ + ⌈r⌉₊) = 4 * ⌈r⌉₊ := by ring
  rwa [h10] at h5

/-! ### All elements that keep the horospheres -/

/-- An element that fixes `ξ` and `-ξ` has gauge 0. -/
theorem gau_eq_zero {g : hypGroup K n} (h : g • anti ξ = anti ξ) : gau ξ g = 0 := by
  rw [gau, mulVec_of_fix h, form_colMul_right, form_lift_self, zero_mul, norm_zero, Real.sqrt_zero]

/-- An element that keeps the horospheres is a unipotent element times an element that fixes `ξ`
and `-ξ`. -/
theorem exists_shr_mul {u : hypGroup K n} (hu : u • ξ = ξ) (hu0 : lev ξ u = 0) :
    ∃ v σ, Perp ξ v ∧ star σ + σ = form v v ∧ ∃ m : hypGroup K n,
      (m • ξ = ξ ∧ lev ξ m = 0) ∧ m • anti ξ = anti ξ ∧ u = shr ξ v σ * m := by
  have hb : u • anti ξ ≠ ξ := fun h => ne_anti ξ (smul_left_cancel u (hu.trans h.symm))
  have h2 : (2⁻¹ : ℝ) ≠ 0 := inv_ne_zero two_ne_zero
  have hP := form_lift_self ξ
  have hQ : form ((2⁻¹ : ℝ) • lift (anti ξ : V K n)) ((2⁻¹ : ℝ) • lift (anti ξ : V K n)) = 0 := by
    rw [form_smul_left, form_smul_right, form_lift_self, smul_zero, smul_zero]
  have hPQ : form (lift (ξ : V K n)) ((2⁻¹ : ℝ) • lift (anti ξ : V K n)) = 1 := by
    rw [form_smul_right, form_lift_anti, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hPB := form_lift_ne_zero hb.symm
  obtain ⟨v, σ, hv, hQv, hσ, hvu⟩ := exists_shear hP hQ hPQ (form_lift_self (u • anti ξ)) hPB
  rw [form_smul_left] at hQv
  have hv' : Perp ξ v := ⟨hv, (smul_eq_zero.1 hQv).resolve_left h2⟩
  have h3 : shr ξ v σ • anti ξ = u • anti ξ := by
    refine Rep.smul_eq (rep_smul h2 (anti ξ)) ?_
    rw [shr_mulVec hv hσ, hvu]
    exact ⟨_, inv_ne_zero hPB, rfl⟩
  have h4 := shr_smul hv hσ
  have h5 : (shr ξ v σ)⁻¹ • ξ = ξ := inv_smul_eq_iff.2 h4.symm
  refine ⟨v, σ, hv', hσ, (shr ξ v σ)⁻¹ * u, ⟨?_, ?_⟩, ?_, (mul_inv_cancel_left _ _).symm⟩
  · rw [mul_smul, hu, h5]
  · rw [lev_mul _ hu, lev_inv h4 (lev_shr hv hσ), hu0, add_zero]
  · rw [mul_smul, inv_smul_eq_iff, h3]

/-- **An element that keeps the horospheres is a product of few elements of gauge at most 1.** -/
theorem exists_chain {e : Fin (n + 1) → K} (he : Perp ξ e) (he1 : ‖tl e‖ = 1)
    {u : hypGroup K n} (hu : u • ξ = ξ) (hu0 : lev ξ u = 0) :
    ∃ N : ℕ, (N : ℝ) ≤ 6 * (1 + gau ξ u) ∧ IsChain (unitBall ξ) N u := by
  obtain ⟨v, σ, hv, hσ, m, ⟨hm, hm0⟩, hm', e1⟩ := exists_shr_mul hu hu0
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (2⁻¹ : ℝ) • (σ - star σ) := ⟨_, rfl⟩
  have hτs : star τ = -τ := by
    rw [hτ, star_smul, star_trivial, star_sub, star_star, ← smul_neg, neg_sub]
  have e2 : shr ξ v σ = hor ξ v * shr ξ 0 τ := by
    rw [hor, shr_mul hv.1 (star_half_form v) (perp_zero ξ).1
      (by rw [hτs, neg_add_cancel, form_zero_left]), add_zero, form_zero_right, add_zero, ← hσ, hτ]
    congr 1
    module
  have hgm := gau_eq_zero hm'
  have hg : gau ξ (shr ξ v σ) ≤ gau ξ u := by
    have h1 := gau_mul_le hu hu0 (inv_smul_eq_iff.2 hm.symm) (lev_inv hm hm0)
    rwa [gau_inv, hgm, add_zero, e1, mul_inv_cancel_right, ← e1] at h1
  have hσg : 4 * ‖σ‖ ≤ gau ξ u ^ 2 := by
    rw [← sq_gau_shr hv hσ]
    exact pow_le_pow_left₀ (gau_nonneg _ _) hg 2
  have hT := gau_nonneg ξ u
  have hτn : ‖τ‖ ≤ ‖σ‖ := by
    have h1 := norm_sub_le σ (star σ)
    rw [norm_star_eq] at h1
    rw [hτ, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    linarith
  have hvn : ‖tl v‖ ≤ gau ξ u := by
    refine le_of_sq_le hT ?_
    have h1 := norm_add_le (star σ) σ
    rw [norm_star_eq, hσ, hv.norm_form_self] at h1
    linarith [norm_nonneg σ]
  have hrn : √(2 * ‖τ‖) ≤ gau ξ u := Real.sqrt_le_iff.2 ⟨hT, by linarith [norm_nonneg σ]⟩
  have c1 := Nat.ceil_lt_add_one (a := 2 * ‖tl v‖) (by positivity)
  have c2 := Nat.ceil_lt_add_one (Real.sqrt_nonneg (2 * ‖τ‖))
  have c3 : m ∈ unitBall ξ := ⟨⟨hm, hm0⟩, by
    rw [hgm]
    exact zero_le_one⟩
  refine ⟨_, ?_, by
    rw [e1, e2]
    exact ((chain_hor hv).mul (chain_vert he he1 hτs)).mul (IsChain.of_mem c3)⟩
  push_cast
  linarith

/-! ### A curve in the horosphere -/

theorem continuous_hor (hv : Perp ξ v) : Continuous fun s : ℝ => hor ξ (s • v) := by
  have h : (fun s : ℝ => hor ξ (s • v)) = uni (form_lift_self ξ) hv.1 (star_half_form v) := by
    funext s
    refine ext_mulVec fun X => ?_
    rw [hor, shr_mulVec (hv.smul s).1 (star_half_form _), uni_mulVec]
    funext i
    simp only [shear, Pi.sub_apply, Pi.add_apply, colMul_apply, Pi.smul_apply, form_smul_left,
      form_smul_right, smul_mul_assoc, mul_smul_comm, mul_add]
    rw [smul_comm (2⁻¹ : ℝ) s]
  rw [h]
  exact continuous_uni _ _ _

theorem eq_of_gau_hor (hv : Perp ξ v) (h1 : ‖tl v‖ = 1) {s t : ℝ}
    (h : gau ξ ((hor ξ (s • v))⁻¹ * hor ξ (t • v)) = 0) : s = t := by
  have h2 : (hor ξ (s • v))⁻¹ * hor ξ (t • v) = hor ξ ((t - s) • v) := by
    rw [inv_mul_eq_iff_eq_mul, ← hor_add_smul hv, add_sub_cancel]
  have h3 := sq_gau_hor (hv.smul (t - s))
  rw [← h2, h, tl_smul, norm_smul, h1, mul_one, Real.norm_eq_abs, sq_abs] at h3
  have h4 : (t - s) ^ 2 = 0 := by linarith
  exact (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)).symm

end GroupApproximation.Taut.Cusp.Ball
