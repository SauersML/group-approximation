/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Groups.Steinberg
public import BorsukMutualDomination.Groups.FinitelyPresented
public import BorsukMutualDomination.Groups.SquareRing

/-!
# A finitely presented group that is its own square

A finitely presented ring `A` with `A ≃ A × A`, and the finitely presented group `G ≃* G × G` that
comes from it.
-/

@[expose] public section

set_option autoImplicit false

section

namespace BorsukMutualDomination.DirectSquare

noncomputable section

namespace Model

/-- The function `exp (2 π i p)`. -/
def e (p : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * p)

theorem e_add (p q : ℝ) : e (p + q) = e p * e q := by
  rw [e, e, e, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem e_zero : e 0 = 1 := by
  rw [e, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

theorem e_half : e (1 / 2) = -1 := by
  have h : (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) : ℂ) = Real.pi * Complex.I := by
    push_cast
    ring
  rw [e, h, Complex.exp_pi_mul_I]

/-- The space of functions. -/
abbrev V : Type := ℝ → ℝ → ℂ

/-- The ring of linear maps. -/
abbrev T : Type := Module.End ℂ V

/-- Substitute, then multiply by a function. -/
def op (θ : ℝ → ℝ → ℂ) (g h : ℝ → ℝ → ℝ) : T where
  toFun f := fun p q ↦ θ p q * f (g p q) (h p q)
  map_add' f f' := by
    funext p q
    change θ p q * (f (g p q) (h p q) + f' (g p q) (h p q)) =
      θ p q * f (g p q) (h p q) + θ p q * f' (g p q) (h p q)
    rw [mul_add]
  map_smul' s f := by
    funext p q
    change θ p q * (s * f (g p q) (h p q)) = s * (θ p q * f (g p q) (h p q))
    rw [mul_left_comm]

theorem op_mul (θ θ' : ℝ → ℝ → ℂ) (g h g' h' : ℝ → ℝ → ℝ) :
    op θ g h * op θ' g' h' = op (fun p q ↦ θ p q * θ' (g p q) (h p q))
      (fun p q ↦ g' (g p q) (h p q)) (fun p q ↦ h' (g p q) (h p q)) := by
  apply LinearMap.ext
  intro f
  funext p q
  change θ p q * (θ' (g p q) (h p q) * f (g' (g p q) (h p q)) (h' (g p q) (h p q))) =
    θ p q * θ' (g p q) (h p q) * f (g' (g p q) (h p q)) (h' (g p q) (h p q))
  rw [mul_assoc]

theorem op_ext {θ θ' : ℝ → ℝ → ℂ} {g h g' h' : ℝ → ℝ → ℝ} (e1 : ∀ p q, θ p q = θ' p q)
    (e2 : ∀ p q, g p q = g' p q) (e3 : ∀ p q, h p q = h' p q) : op θ g h = op θ' g' h' := by
  rw [show θ = θ' from funext fun p ↦ funext (e1 p), show g = g' from funext fun p ↦ funext (e2 p),
    show h = h' from funext fun p ↦ funext (e3 p)]

theorem op_eq_one {θ : ℝ → ℝ → ℂ} {g h : ℝ → ℝ → ℝ} (e1 : ∀ p q, θ p q = 1)
    (e2 : ∀ p q, g p q = p) (e3 : ∀ p q, h p q = q) : op θ g h = 1 := by
  apply LinearMap.ext
  intro f
  funext p q
  change θ p q * f (g p q) (h p q) = f p q
  rw [e1, e2, e3, one_mul]

theorem neg_one_op (θ : ℝ → ℝ → ℂ) (g h : ℝ → ℝ → ℝ) :
    (-1 : T) * op θ g h = op (fun p q ↦ -θ p q) g h := by
  apply LinearMap.ext
  intro f
  funext p q
  change -(θ p q * f (g p q) (h p q)) = -θ p q * f (g p q) (h p q)
  rw [neg_mul]

/-- The values of the letters. -/
def val : Gen → T
  | .a => op (fun p _ ↦ e p) (fun p _ ↦ p) (fun _ q ↦ q)
  | .b => op (fun _ _ ↦ 1) (fun p q ↦ p - q) (fun _ q ↦ q)
  | .u => op (fun _ q ↦ e q) (fun p _ ↦ p) (fun _ q ↦ q)
  | .r => op (fun _ _ ↦ 1) (fun p _ ↦ p) (fun _ q ↦ q / 2)
  | .t => op (fun _ _ ↦ 1) (fun p _ ↦ p / 2) (fun _ q ↦ q / 2)
  | .c => op (fun _ _ ↦ 1) (fun p _ ↦ p) (fun _ q ↦ q - 1)
  | .v => op (fun _ _ ↦ 1) (fun p _ ↦ p - 1) (fun _ q ↦ q)
  | .d => op (fun _ _ ↦ 1) (fun p _ ↦ p) (fun _ q ↦ q)
  | .w => op (fun _ _ ↦ 1) (fun p _ ↦ p) (fun _ q ↦ q)

/-- The values of their inverses. -/
def inv : Gen → T
  | .a => op (fun p _ ↦ e (-p)) (fun p _ ↦ p) (fun _ q ↦ q)
  | .b => op (fun _ _ ↦ 1) (fun p q ↦ p + q) (fun _ q ↦ q)
  | .u => op (fun _ q ↦ e (-q)) (fun p _ ↦ p) (fun _ q ↦ q)
  | .r => op (fun _ _ ↦ 1) (fun p _ ↦ p) (fun _ q ↦ 2 * q)
  | .t => op (fun _ _ ↦ 1) (fun p _ ↦ 2 * p) (fun _ q ↦ 2 * q)
  | .c => op (fun _ _ ↦ 1) (fun p _ ↦ p) (fun _ q ↦ q + 1)
  | .v => op (fun _ _ ↦ 1) (fun p _ ↦ p + 1) (fun _ q ↦ q)
  | .d => op (fun _ _ ↦ 1) (fun p _ ↦ p) (fun _ q ↦ q)
  | .w => op (fun _ _ ↦ 1) (fun p _ ↦ p) (fun _ q ↦ q)

theorem e_mul_neg (p : ℝ) : e p * e (-p) = 1 := by rw [← e_add, add_neg_cancel, e_zero]

theorem e_neg_mul (p : ℝ) : e (-p) * e p = 1 := by rw [← e_add, neg_add_cancel, e_zero]

theorem val_mul_inv (i : Gen) : val i * inv i = 1 := by
  cases i <;> simp only [val, inv, op_mul]
  case a => exact op_eq_one (fun p _ ↦ e_mul_neg p) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  case u => exact op_eq_one (fun _ q ↦ e_mul_neg q) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  all_goals exact op_eq_one (fun _ _ ↦ mul_one 1) (fun _ _ ↦ by ring) (fun _ _ ↦ by ring)

theorem inv_mul_val (i : Gen) : inv i * val i = 1 := by
  cases i <;> simp only [val, inv, op_mul]
  case a => exact op_eq_one (fun p _ ↦ e_neg_mul p) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  case u => exact op_eq_one (fun _ q ↦ e_neg_mul q) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  all_goals exact op_eq_one (fun _ _ ↦ mul_one 1) (fun _ _ ↦ by ring) (fun _ _ ↦ by ring)

/-- The letters as units. -/
def unit (i : Gen) : Tˣ := ⟨val i, inv i, val_mul_inv i, inv_mul_val i⟩

theorem e_two_halves (p : ℝ) : e (p / 2) * e (p / 2) = e p := by
  rw [← e_add, add_halves]

theorem e_sub_mul (p q : ℝ) : e q * e (p - q) = e p := by
  rw [← e_add, add_sub_cancel]

theorem e_sub_half (q : ℝ) : e q = -e (q - 1 / 2) := by
  have h : e q = e (q - 1 / 2) * e (1 / 2) := by rw [← e_add, sub_add_cancel]
  rw [h, e_half, mul_neg_one]

/-- Compute both sides and compare the three functions. -/
local macro "chk" : tactic => `(tactic|
  (simp only [val, op_mul] <;>
    exact op_ext (fun _ _ ↦ by ring1) (fun _ _ ↦ by ring1) (fun _ _ ↦ by ring1)))

/-- The 27 relations hold for these linear maps. -/
theorem sys_unit : Sys (-1) unit := by
  apply sys_of_val
  change ∀ p ∈ eqs (-1 : T) val (inv .t), p.1 = p.2
  simp only [eqs, List.forall_mem_cons]
  refine ⟨by chk, by chk, ?_, by chk, by chk, ?_, by chk, by chk,
    by chk, by chk, by chk, by chk, by chk, by chk, by chk,
    by chk, by chk, by chk, by chk, by chk, by chk, by chk,
    by chk, by chk, by chk, by chk, ?_, fun p hp ↦ absurd hp List.not_mem_nil⟩
  · -- `t (a a) = a t`
    simp only [val, op_mul]
    exact op_ext (fun p _ ↦ by rw [one_mul, mul_one, e_two_halves]) (fun _ _ ↦ by ring1)
      (fun _ _ ↦ by ring1)
  · -- `a b = u (b a)`
    simp only [val, op_mul]
    exact op_ext (fun p q ↦ by rw [mul_one, one_mul, e_sub_mul]) (fun _ _ ↦ by ring1)
      (fun _ _ ↦ by ring1)
  · -- `u` and half of `c`
    simp only [val, inv, op_mul]
    refine Eq.trans ?_ (neg_one_op _ _ _).symm
    refine op_ext (fun p q ↦ ?_) (fun _ _ ↦ by ring1) (fun _ _ ↦ by ring1)
    change e q * (1 * 1 * 1) = -(1 * 1 * 1 * e ((2 * q - 1) / 2))
    have h : (2 * q - 1) / 2 = q - 1 / 2 := by ring1
    rw [h, e_sub_half q]
    ring1

end Model

/-- The ring `R` is not zero. -/
theorem nontrivial_R : Nontrivial R := by
  have h : (1 / 2 : ℂ) • (1 : Model.T) + (1 / 2 : ℂ) • (1 : Model.T) = 1 := by
    rw [← add_smul, add_halves, one_smul]
  exact (lift _ h Model.unit Model.sys_unit).domain_nontrivial

end

end BorsukMutualDomination.DirectSquare

end

section

namespace BorsukMutualDomination.DirectSquare

open scoped commutatorElement

noncomputable section

/-! ## The central element of order two -/

/-- The element `y` of `R`. -/
def yR : Rˣ := Sys.y gen

theorem yR_mul_yR : yR * yR = 1 := sys_gen.y_mul_y

theorem yR_comm (i : Gen) : Commute (gen i) yR :=
  sys_gen.comm_y neg_one_comm neg_one_sq_units i

/-! ## The two homomorphisms from `R` to `R` -/

/-- The sign that belongs to `m`: `1` for `false` and `-1` for `true`. -/
def sgn (A : Type*) [Ring A] (m : Bool) : Aˣ := D m (-1)

theorem sgn_comm {A : Type*} [Ring A] (m : Bool) (g : Aˣ) : Commute (sgn A m) g :=
  D_comm neg_one_comm m g

theorem sgn_mul_sgn {A : Type*} [Ring A] (m : Bool) : sgn A m * sgn A m = 1 :=
  D_mul_D neg_one_sq_units m

theorem um_sgn {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (m : Bool) :
    um f (sgn A m) = sgn B m := by
  rw [sgn, sgn, map_D, um_neg_one]

/-- The new values of the letters. -/
def alphaVal (m : Bool) : Gen → Rˣ :=
  put gen (gen .d * gen .d * E m gen) (gen .w * gen .w * F m gen)

theorem alphaSys (m : Bool) : Sys (-1) (alphaVal m) :=
  sys_gen.double (sys_gen.twist neg_one_comm neg_one_sq_units m)

/-- The two homomorphisms from `R` to itself. -/
def alpha (m : Bool) : R →+* R := lift half half_add_half (alphaVal m) (alphaSys m)

theorem um_alpha (m : Bool) (i : Gen) : um (alpha m) (gen i) = alphaVal m i := lift_gen _ _ _ _ i

theorem um_alpha_E (m : Bool) : um (alpha m) (E m gen) = E m gen := by
  rw [map_E]
  cases m
  · exact (rfl : (1 : Rˣ) = 1)
  · exact um_alpha true .c

/-- `alpha m` sends `y` to the sign of `m`. -/
theorem um_alpha_y (m : Bool) : um (alpha m) yR = sgn R m := by
  have e : um (alpha m) yR = ⁅gen .u, cj (gen .t)⁻¹ (gen .d * gen .d * E m gen)⁆ := by
    rw [yR, Sys.y, map_commutatorElement, map_cj, map_inv, um_alpha, um_alpha, um_alpha]
    rfl
  rw [e, map_mul, map_mul, sys_gen.colD.root_mul_root, comm_mul_cj sys_gen.ud,
    sys_gen.comm_u_E m]
  exact cj_self (sgn_comm m (gen .d)).symm

/-- Both homomorphisms are surjective. -/
theorem alpha_surjective (m : Bool) : Function.Surjective (alpha m) := by
  have hd : um (alpha m) (cj (gen .t)⁻¹ (gen .d) * (cj (gen .t)⁻¹ (E m gen))⁻¹) = gen .d := by
    rw [map_mul, map_inv, map_cj, map_cj, map_inv, um_alpha_E, um_alpha, um_alpha]
    exact halve_double sys_gen.colD (E m gen)
  have key : ∀ i, ∃ s : Rˣ, um (alpha m) s = gen i := by
    intro i
    cases i with
    | a => exact ⟨gen .a, um_alpha m .a⟩
    | b => exact ⟨gen .b, um_alpha m .b⟩
    | u => exact ⟨gen .u, um_alpha m .u⟩
    | r => exact ⟨gen .r, um_alpha m .r⟩
    | t => exact ⟨gen .t, um_alpha m .t⟩
    | c => exact ⟨gen .c, um_alpha m .c⟩
    | v => exact ⟨gen .v, um_alpha m .v⟩
    | d => exact ⟨_, hd⟩
    | w =>
      refine ⟨⁅gen .b, cj (gen .t)⁻¹ (gen .d) * (cj (gen .t)⁻¹ (E m gen))⁻¹⁆, ?_⟩
      rw [map_commutatorElement, hd, um_alpha]
      exact sys_gen.colD.comm_bc
  change ∀ x, ∃ s, alpha m s = x
  apply R_induction
  · intro n
    exact ⟨n, map_intCast (alpha m) n⟩
  · exact ⟨half, lift_half _ _ _ _⟩
  · intro i
    obtain ⟨s, hs⟩ := key i
    exact ⟨s, congrArg Units.val hs⟩
  · intro i
    obtain ⟨s, hs⟩ := key i
    exact ⟨(s⁻¹ : Rˣ), congrArg (fun q : Rˣ ↦ ((q⁻¹ : Rˣ) : R)) hs⟩
  · rintro x x' ⟨s, rfl⟩ ⟨s', rfl⟩
    exact ⟨s * s', map_mul _ _ _⟩
  · rintro x x' ⟨s, rfl⟩ ⟨s', rfl⟩
    exact ⟨s + s', map_add _ _ _⟩

/-! ## The quotients -/

/-- For a central element `p`, the relation `p x = p x'`. -/
def annCon {A : Type*} [Ring A] (p : A) (hp : ∀ x, p * x = x * p) : RingCon A where
  r x x' := p * x = p * x'
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ Eq.symm h, fun h k ↦ Eq.trans h k⟩
  mul' := by
    intro x x' z z' h k
    have h' : p * x = p * x' := h
    have k' : p * z = p * z' := k
    rw [← mul_assoc, h', hp x', mul_assoc, k', ← mul_assoc, ← hp x', mul_assoc]
  add' := by
    intro x x' z z' h k
    have h' : p * x = p * x' := h
    have k' : p * z = p * z' := k
    rw [mul_add, mul_add, h', k']

/-- The central element `1 + y` or `1 - y`. -/
def cen (m : Bool) : R := 1 + ((sgn R m * yR : Rˣ) : R)

theorem cen_comm (m : Bool) (x : R) : cen m * x = x * cen m := by
  have h := central_of_comm (fun i ↦ ((sgn_comm m (gen i)).symm.mul_right (yR_comm i))) x
  rw [cen, add_mul, mul_add, one_mul, mul_one, h]

/-- The quotient of `R` in which `y` is the sign of `m`. -/
abbrev Q (m : Bool) : Type := (annCon (cen m) (cen_comm m)).Quotient

/-- The map from `R` to this quotient. -/
def toQ (m : Bool) : R →+* Q m := (annCon (cen m) (cen_comm m)).mk'

theorem toQ_eq_iff (m : Bool) (x x' : R) : toQ m x = toQ m x' ↔ cen m * x = cen m * x' :=
  RingCon.eq _

theorem um_toQ_y (m : Bool) : um (toQ m) yR = sgn (Q m) m := by
  rw [← um_sgn (toQ m) m]
  apply Units.ext
  change toQ m (yR : R) = toQ m (sgn R m : R)
  rw [toQ_eq_iff]
  have h1 : sgn R m * yR * yR = sgn R m := by rw [mul_assoc, yR_mul_yR, mul_one]
  have h2 : sgn R m * yR * sgn R m = yR := by
    rw [mul_assoc, ← (sgn_comm m yR).eq, ← mul_assoc, sgn_mul_sgn, one_mul]
  rw [cen, add_mul, add_mul, one_mul, one_mul, ← Units.val_mul, ← Units.val_mul, h1, h2, add_comm]

/-- The letters in the quotient. -/
def qVal (m : Bool) (i : Gen) : (Q m)ˣ := um (toQ m) (gen i)

theorem qSys (m : Bool) : Sys (-1) (qVal m) := by
  have h := sys_gen.map (um (toQ m))
  rw [um_neg_one] at h
  exact h

theorem qVal_y (m : Bool) :
    ⁅qVal m .u, cj (qVal m .t)⁻¹ (qVal m .d)⁆ = ⁅qVal m .u, cj (qVal m .t)⁻¹ (E m (qVal m))⁆ := by
  rw [(qSys m).comm_u_E m]
  have h := um_toQ_y m
  rw [yR, Sys.y, map_commutatorElement, map_cj, map_inv] at h
  exact h

/-- The values of the letters for the map back. -/
def betaVal (m : Bool) : Gen → (Q m)ˣ :=
  put (qVal m) (cj (qVal m .t)⁻¹ (qVal m .d) * (cj (qVal m .t)⁻¹ (E m (qVal m)))⁻¹)
    (cj (qVal m .t)⁻¹ (qVal m .w) * (cj (qVal m .t)⁻¹ (F m (qVal m)))⁻¹)

theorem betaSys (m : Bool) : Sys (-1) (betaVal m) :=
  (qSys m).halve ((qSys m).twist neg_one_comm neg_one_sq_units m) (qVal_y m)

theorem toQ_half (m : Bool) : toQ m half + toQ m half = 1 := by
  rw [← map_add, half_add_half, map_one]

/-- The map back, from `R` to the quotient. -/
def beta (m : Bool) : R →+* Q m := lift (toQ m half) (toQ_half m) (betaVal m) (betaSys m)

theorem um_beta (m : Bool) (i : Gen) : um (beta m) (gen i) = betaVal m i := lift_gen _ _ _ _ i

theorem um_beta_E (m : Bool) : um (beta m) (E m gen) = E m (qVal m) := by
  rw [map_E]
  cases m
  · exact (rfl : (1 : (Q false)ˣ) = 1)
  · exact um_beta true .c

/-- First `alpha m`, then the map back: this is the map to the quotient. -/
theorem beta_comp_alpha (m : Bool) : (beta m).comp (alpha m) = toQ m := by
  apply hom_ext
  · rw [um_comp, um_alpha]; exact um_beta m .a
  · rw [um_comp, um_alpha]; exact um_beta m .b
  · rw [um_comp, um_alpha]; exact um_beta m .r
  · rw [um_comp, um_alpha]; exact um_beta m .t
  · rw [um_comp, um_alpha]; exact um_beta m .c
  · rw [um_comp, um_alpha]
    change um (beta m) (gen .d * gen .d * E m gen) = qVal m .d
    rw [map_mul, map_mul, um_beta, um_beta_E]
    have T := (qSys m).twist neg_one_comm neg_one_sq_units m
    exact double_halve (qSys m).colD T.col T.crossD.cd

theorem cen_mul_eq_zero {m : Bool} {x : R} (h : alpha m x = 0) : cen m * x = 0 := by
  have k : toQ m x = toQ m 0 := by
    rw [← beta_comp_alpha, RingHom.comp_apply, h, map_zero, map_zero]
  rw [(toQ_eq_iff m x 0).mp k, mul_zero]

/-! ## The isomorphism -/

theorem cen_false : cen false = 1 + (yR : R) := by
  have h : sgn R false * yR = yR := one_mul yR
  rw [cen, h]

theorem cen_true : cen true = 1 - (yR : R) := by
  have h : sgn R true * yR = -yR := neg_one_mul yR
  rw [cen, h, Units.val_neg, ← sub_eq_add_neg]

theorem alpha_half (m : Bool) : alpha m half = half := lift_half _ _ _ _

theorem alpha_false_y : alpha false (yR : R) = 1 := congrArg Units.val (um_alpha_y false)

theorem alpha_true_y : alpha true (yR : R) = -1 := congrArg Units.val (um_alpha_y true)

theorem half_two (x : R) : half * (1 + 1) * x = x := by
  rw [mul_add, mul_one, half_add_half, one_mul]

/-- The homomorphism from `R` to `R × R`. -/
def toSquare : R →+* R × R := (alpha false).prod (alpha true)

theorem toSquare_injective : Function.Injective toSquare := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h0 : alpha false x = 0 := congrArg Prod.fst hx
  have h1 : alpha true x = 0 := congrArg Prod.snd hx
  have k0 := cen_mul_eq_zero h0
  have k1 := cen_mul_eq_zero h1
  rw [cen_false] at k0
  rw [cen_true] at k1
  have e : (1 : R) + 1 = (1 + (yR : R)) + (1 - (yR : R)) := by abel
  rw [← half_two x, e, mul_assoc, add_mul, k0, k1, add_zero, mul_zero]

theorem toSquare_surjective : Function.Surjective toSquare := by
  rintro ⟨p, q⟩
  obtain ⟨p', rfl⟩ := alpha_surjective false p
  obtain ⟨q', rfl⟩ := alpha_surjective true q
  refine ⟨half * (1 + (yR : R)) * p' + half * (1 - (yR : R)) * q', Prod.ext ?_ ?_⟩
  · change alpha false (half * (1 + (yR : R)) * p' + half * (1 - (yR : R)) * q') = alpha false p'
    rw [map_add, map_mul, map_mul, map_mul, map_mul, map_add, map_sub, map_one, alpha_half,
      alpha_false_y, sub_self, mul_zero, zero_mul, add_zero, half_two]
  · change alpha true (half * (1 + (yR : R)) * p' + half * (1 - (yR : R)) * q') = alpha true q'
    rw [map_add, map_mul, map_mul, map_mul, map_mul, map_add, map_sub, map_one, alpha_half,
      alpha_true_y, add_neg_cancel, mul_zero, zero_mul, zero_add, sub_neg_eq_add, half_two]

/-- `R` is isomorphic to `R × R`. -/
def squareEquiv : R ≃+* R × R :=
  RingEquiv.ofBijective toSquare ⟨toSquare_injective, toSquare_surjective⟩

end

end BorsukMutualDomination.DirectSquare

end

section

namespace BorsukMutualDomination.DirectSquare

/-- A ring is finitely presented: finitely many generators, finitely many relations. -/
def IsFinitelyPresentedRing (R : Type) [Ring R] : Prop :=
  ∃ (X : Type) (_ : Finite X) (S : Set (FreeAlgebra ℤ X)) (f : FreeAlgebra ℤ X →+* R),
    S.Finite ∧ Function.Surjective f ∧ TwoSidedIdeal.ker f = TwoSidedIdeal.span S

/-- There is a finitely presented ring, not zero, that is isomorphic to its own square. -/
def RingIsoSquare : Prop :=
  ∃ (R : Type) (_ : Ring R), IsFinitelyPresentedRing R ∧ Nontrivial R ∧ Nonempty (R ≃+* R × R)

end BorsukMutualDomination.DirectSquare

end

section

namespace BorsukMutualDomination.DirectSquare

open scoped commutatorElement
open SteinbergGroup (x)

variable {I S S' T : Type*} [Fintype I] [DecidableEq I] [Ring S] [Ring S'] [Ring T]

/-! ## Maps that need not respect the one -/

theorem coeffMap_kills (f : S → T) (ha : ∀ a b, f (a + b) = f a + f b)
    (hm : ∀ a b, f (a * b) = f a * f b) (w : FreeGroup (SteinbergGenerator I S))
    (hw : w ∈ SteinbergGroup.relations (I := I) (R := S)) :
    FreeGroup.lift (fun g : SteinbergGenerator I S ↦
      (x g.row g.column g.row_ne_column (f g.coefficient) : SteinbergGroup I T)) w = 1 := by
  change SteinbergGroup.IsRelation w at hw
  cases hw with
  | add i j hij a b =>
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    change x i j hij (f a) * x i j hij (f b) * (x i j hij (f (a + b)))⁻¹ = 1
    rw [SteinbergGroup.x_mul, ha, mul_inv_cancel]
  | commute i j k l hij hkl hjk hli a b =>
    simp only [map_commutatorElement, FreeGroup.lift_apply_of]
    change ⁅x i j hij (f a), x k l hkl (f b)⁆ = 1
    exact (SteinbergGroup.x_commute_of_ne i j k l hij hkl hjk hli (f a) (f b)).commutator_eq
  | adjacent i j k hij hjk hik a b =>
    simp only [map_mul, map_inv, map_commutatorElement, FreeGroup.lift_apply_of]
    change ⁅x i j hij (f a), x j k hjk (f b)⁆ * (x i k hik (f (a * b)))⁻¹ = 1
    rw [SteinbergGroup.x_commutator i j k hij hjk hik, hm, mul_inv_cancel]

/-- The homomorphism of Steinberg groups for a map that respects sums and products. -/
def coeffMap (f : S → T) (ha : ∀ a b, f (a + b) = f a + f b) (hm : ∀ a b, f (a * b) = f a * f b) :
    SteinbergGroup I S →* SteinbergGroup I T :=
  PresentedGroup.toGroup (coeffMap_kills f ha hm)

theorem coeffMap_x (f : S → T) (ha : ∀ a b, f (a + b) = f a + f b)
    (hm : ∀ a b, f (a * b) = f a * f b) (i j : I) (hij : i ≠ j) (a : S) :
    coeffMap f ha hm (x i j hij a) = x i j hij (f a) :=
  PresentedGroup.toGroup.of _

/-- The first factor. -/
def inLeft (I S S' : Type*) [Fintype I] [DecidableEq I] [Ring S] [Ring S'] :
    SteinbergGroup I S →* SteinbergGroup I (S × S') :=
  coeffMap (fun a ↦ (a, 0)) (fun _ _ ↦ Prod.ext rfl (add_zero (0 : S')).symm)
    (fun _ _ ↦ Prod.ext rfl (mul_zero (0 : S')).symm)

/-- The second factor. -/
def inRight (I S S' : Type*) [Fintype I] [DecidableEq I] [Ring S] [Ring S'] :
    SteinbergGroup I S' →* SteinbergGroup I (S × S') :=
  coeffMap (fun b ↦ (0, b)) (fun _ _ ↦ Prod.ext (add_zero (0 : S)).symm rfl)
    (fun _ _ ↦ Prod.ext (mul_zero (0 : S)).symm rfl)

theorem inLeft_x (i j : I) (hij : i ≠ j) (a : S) :
    inLeft I S S' (x i j hij a) = x i j hij (a, 0) := coeffMap_x _ _ _ i j hij a

theorem inRight_x (i j : I) (hij : i ≠ j) (b : S') :
    inRight I S S' (x i j hij b) = x i j hij (0, b) := coeffMap_x _ _ _ i j hij b

/-! ## The two factors commute -/

/-- All cases but opposite entries. -/
theorem commute_aux (i j k l : I) (hij : i ≠ j) (hkl : k ≠ l) (h : ¬(j = k ∧ l = i)) (a : S)
    (b : S') : Commute (x i j hij (a, (0 : S'))) (x k l hkl ((0 : S), b)) := by
  by_cases hjk : j = k
  · have hli : l ≠ i := fun hli ↦ h ⟨hjk, hli⟩
    subst hjk
    apply commutatorElement_eq_one_iff_commute.mp
    rw [SteinbergGroup.x_commutator _ _ _ hij hkl hli.symm, Prod.mk_mul_mk, mul_zero, zero_mul,
      Prod.mk_zero_zero, SteinbergGroup.x_zero]
  · by_cases hli : l = i
    · subst hli
      apply Commute.symm
      apply commutatorElement_eq_one_iff_commute.mp
      rw [SteinbergGroup.x_commutator _ _ _ hkl hij (Ne.symm hjk), Prod.mk_mul_mk, mul_zero,
        zero_mul, Prod.mk_zero_zero, SteinbergGroup.x_zero]
    · exact SteinbergGroup.x_commute_of_ne i j k l hij hkl hjk hli _ _

theorem commute_opposite (hI : ∀ i j : I, ∃ q, q ≠ i ∧ q ≠ j) (i j : I) (hij : i ≠ j)
    (hji : j ≠ i) (a : S) (b : S') :
    Commute (x i j hij (a, (0 : S'))) (x j i hji ((0 : S), b)) := by
  obtain ⟨q, hqi, hqj⟩ := hI i j
  have e : x j i hji ((0 : S), b) =
      ⁅x j q hqj.symm ((0 : S), b), x q i hqi ((0 : S), (1 : S'))⁆ := by
    rw [SteinbergGroup.x_commutator j q i hqj.symm hqi hji, Prod.mk_mul_mk, mul_zero, mul_one]
  rw [e]
  exact comm_right_comm
    (commute_aux i j j q hij hqj.symm (fun hq ↦ hqi hq.2) a b)
    (commute_aux i j q i hij hqi (fun hq ↦ hqj hq.1.symm) a 1)

theorem commute_x (hI : ∀ i j : I, ∃ q, q ≠ i ∧ q ≠ j) (i j k l : I) (hij : i ≠ j) (hkl : k ≠ l)
    (a : S) (b : S') : Commute (x i j hij (a, (0 : S'))) (x k l hkl ((0 : S), b)) := by
  by_cases h : j = k ∧ l = i
  · obtain ⟨h1, h2⟩ := h
    subst h1
    subst h2
    exact commute_opposite hI _ _ hij hkl a b
  · exact commute_aux i j k l hij hkl h a b

/-- An element that commutes with the images of the generators commutes with the whole image. -/
theorem commute_of_generators {H : Type*} [Group H] (f : SteinbergGroup I S →* H) (s : H)
    (h : ∀ i j hij a, Commute (f (x i j hij a)) s) (m : SteinbergGroup I S) : Commute (f m) s := by
  have k : m ∈ (Subgroup.centralizer {s}).comap f := by
    apply PresentedGroup.generated_by
    rintro ⟨i, j, hij, a⟩
    rw [Subgroup.mem_comap]
    exact Subgroup.mem_centralizer_singleton_iff.mpr (h i j hij a)
  exact Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.mem_comap.mp k)

theorem inLeft_commute_inRight (hI : ∀ i j : I, ∃ q, q ≠ i ∧ q ≠ j) (m : SteinbergGroup I S)
    (n : SteinbergGroup I S') : Commute (inLeft I S S' m) (inRight I S S' n) := by
  apply commute_of_generators
  intro i j hij a
  apply Commute.symm
  apply commute_of_generators
  intro k l hkl b
  rw [inLeft_x, inRight_x]
  exact (commute_x hI i j k l hij hkl a b).symm

/-! ## The isomorphism -/

/-- The two projections. -/
def toFactors (I S S' : Type*) [Fintype I] [DecidableEq I] [Ring S] [Ring S'] :
    SteinbergGroup I (S × S') →* SteinbergGroup I S × SteinbergGroup I S' :=
  (SteinbergGroup.ringMap (RingHom.fst S S')).prod (SteinbergGroup.ringMap (RingHom.snd S S'))

theorem toFactors_x (i j : I) (hij : i ≠ j) (p : S × S') :
    toFactors I S S' (x i j hij p) = (x i j hij p.1, x i j hij p.2) :=
  Prod.ext (SteinbergGroup.ringMap_x (RingHom.fst S S') i j hij p)
    (SteinbergGroup.ringMap_x (RingHom.snd S S') i j hij p)

theorem toFactors_inLeft (m : SteinbergGroup I S) :
    toFactors I S S' (inLeft I S S' m) = (m, 1) := by
  have h : (toFactors I S S').comp (inLeft I S S') = MonoidHom.inl _ _ := by
    apply PresentedGroup.ext
    rintro ⟨i, j, hij, a⟩
    change toFactors I S S' (inLeft I S S' (x i j hij a)) = (x i j hij a, 1)
    rw [inLeft_x, toFactors_x]
    exact Prod.ext rfl (SteinbergGroup.x_zero i j hij)
  exact DFunLike.congr_fun h m

theorem toFactors_inRight (n : SteinbergGroup I S') :
    toFactors I S S' (inRight I S S' n) = (1, n) := by
  have h : (toFactors I S S').comp (inRight I S S') = MonoidHom.inr _ _ := by
    apply PresentedGroup.ext
    rintro ⟨i, j, hij, b⟩
    change toFactors I S S' (inRight I S S' (x i j hij b)) = (1, x i j hij b)
    rw [inRight_x, toFactors_x]
    exact Prod.ext (SteinbergGroup.x_zero i j hij) rfl
  exact DFunLike.congr_fun h n

/-- The Steinberg group of a product is the product of the Steinberg groups, if for every two
indices there is a third one. -/
def productEquiv (S S' : Type*) [Ring S] [Ring S'] (hI : ∀ i j : I, ∃ q, q ≠ i ∧ q ≠ j) :
    SteinbergGroup I (S × S') ≃* SteinbergGroup I S × SteinbergGroup I S' :=
  MonoidHom.toMulEquiv (toFactors I S S')
    ((inLeft I S S').noncommCoprod (inRight I S S') (inLeft_commute_inRight hI))
    (by
      apply PresentedGroup.ext
      rintro ⟨i, j, hij, ⟨a, b⟩⟩
      change inLeft I S S' ((toFactors I S S' (x i j hij (a, b))).1) *
        inRight I S S' ((toFactors I S S' (x i j hij (a, b))).2) = x i j hij (a, b)
      rw [toFactors_x]
      change inLeft I S S' (x i j hij a) * inRight I S S' (x i j hij b) = x i j hij (a, b)
      rw [inLeft_x, inRight_x, SteinbergGroup.x_mul, Prod.mk_add_mk, add_zero, zero_add])
    (by
      apply MonoidHom.ext
      rintro ⟨m, n⟩
      change toFactors I S S' (inLeft I S S' m * inRight I S S' n) = (m, n)
      rw [map_mul, toFactors_inLeft, toFactors_inRight, Prod.mk_mul_mk, mul_one, one_mul])

end BorsukMutualDomination.DirectSquare

end

section

namespace BorsukMutualDomination.DirectSquare

/-- There is a finitely presented ring, not zero, that is isomorphic to its own square. -/
theorem exists_ring_iso_square : RingIsoSquare :=
  ⟨R, (inferInstance : Ring R),
    ⟨Letter, inferInstance, relators, mk, relators_finite, mk_surjective, ker_mk⟩,
    nontrivial_R, ⟨squareEquiv⟩⟩

/-- `St_5` of a finitely presented ring is finitely presented. -/
theorem steinberg_isFinitelyPresented {A : Type} [Ring A] (h : IsFinitelyPresentedRing A) :
    Group.IsFinitelyPresented (SteinbergGroup (Fin 5) A) := by
  obtain ⟨X, _, K, f, hK, hf, hker⟩ := h
  have : Group.IsFinitelyPresented (SteinbergGroup (Fin 5) (FreeAlgebra ℤ X)) :=
    FreeSteinberg.steinbergFreeAlgebra_isFinitelyPresented X 0
  exact Group.IsFinitelyPresented.of_surjective (SteinbergGroup.ringMap (I := Fin 5) f)
    (SteinbergGroup.ringMap_surjective_of_surjective f hf)
    (SteinbergGroup.ringMap_ker_isFinitelyNormallyGenerated_of_ker_eq_span f hf
      (by rw [Fintype.card_fin]; decide) K hK hker)

/-- If a finitely presented ring `A`, not zero, is isomorphic to `A × A`, then the Steinberg group
`St_5(A)` is finitely presented, not trivial and isomorphic to its own direct square. -/
theorem steinberg_iso_square {A : Type} [Ring A] [Nontrivial A] (h : IsFinitelyPresentedRing A)
    (e : A ≃+* A × A) :
    Group.IsFinitelyPresented (SteinbergGroup (Fin 5) A) ∧ Nontrivial (SteinbergGroup (Fin 5) A) ∧
      Nonempty
        (SteinbergGroup (Fin 5) A ≃* SteinbergGroup (Fin 5) A × SteinbergGroup (Fin 5) A) := by
  have h01 : (0 : Fin 5) ≠ 1 := by decide
  refine ⟨steinberg_isFinitelyPresented h, ?_,
    ⟨(SteinbergGroup.coefficientEquiv (I := Fin 5) e).trans (productEquiv A A (by decide))⟩⟩
  exact ⟨SteinbergGroup.x 0 1 h01 (1 : A), SteinbergGroup.x 0 1 h01 (0 : A),
    fun k ↦ one_ne_zero (SteinbergGroup.x_injective 0 1 h01 k)⟩

/-- **A nontrivial finitely presented group that is isomorphic to its own direct square.** -/
theorem exists_group_iso_square :
    ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧ Nontrivial G ∧
      Nonempty (G ≃* G × G) := by
  obtain ⟨A, _, hA, _, ⟨e⟩⟩ := exists_ring_iso_square
  exact ⟨SteinbergGroup (Fin 5) A, inferInstance, steinberg_iso_square hA e⟩

end BorsukMutualDomination.DirectSquare

end
