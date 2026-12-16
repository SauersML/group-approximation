/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DirectSquare.PresentedRing
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.Tactic.Abel

/-!
# `R` is isomorphic to `R × R`

The element `y` of `R` is central and `y * y = 1`.  There are two homomorphisms `R → R`:

* `alpha false` sends `d` to `d d` and `w` to `w w`; it sends `y` to `1`;
* `alpha true` sends `d` to `d d c` and `w` to `w w v`; it sends `y` to `-1`.

Both are surjective.  If `alpha false x = 0`, then `(1 + y) x = 0`; if `alpha true x = 0`, then
`(1 - y) x = 0`.  This is seen from a homomorphism in the other direction, from `R` to the quotient
of `R` in which `1 + y` (or `1 - y`) becomes invertible: it sends `d` to its half, or to its half
divided by the half of `c`.  Since `2` is invertible in `R`, the two maps together give an
isomorphism `R → R × R`.
-/

@[expose] public section

set_option autoImplicit false

namespace DirectSquare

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

end DirectSquare
