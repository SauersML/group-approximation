/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DirectSquare.Letters
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# The ring `R`

`R` is the ring with generators `half`, the nine letters and their inverses, and with the relations

* `half + half = 1`;
* each letter times its inverse is `1`, on both sides;
* the 27 relations of the list `eqs`, with `z = -1`.

So a homomorphism from `R` to a ring `T` is the same as a half in `T` together with nine units of
`T` that satisfy the relations with `z = -1` (`lift` and `hom_ext`).
-/

@[expose] public section

set_option autoImplicit false

namespace DirectSquare

open scoped commutatorElement

noncomputable section

/-! ## Units and halves in a ring -/

section Units

variable {A B C : Type*} [Ring A] [Ring B] [Ring C]

/-- The map on units that comes with a ring homomorphism. -/
def um (f : A →+* B) : Aˣ →* Bˣ := Units.map (f : A →* B)

theorem um_comp (g : B →+* C) (f : A →+* B) (x : Aˣ) : um (g.comp f) x = um g (um f x) :=
  Units.ext rfl

theorem um_neg_one (f : A →+* B) : um f (-1) = -1 := by
  apply Units.ext
  change f (-1) = -1
  rw [map_neg, map_one]

theorem neg_one_comm (g : Aˣ) : Commute (-1) g := Commute.neg_one_left g

theorem neg_one_sq_units : (-1 : Aˣ) * -1 = 1 := by rw [neg_mul_neg, one_mul]

/-- There is only one half. -/
theorem half_unique {p q : A} (hp : p + p = 1) (hq : q + q = 1) : p = q := by
  calc p = p * (q + q) := by rw [hq, mul_one]
    _ = (p + p) * q := by rw [mul_add, add_mul]
    _ = q := by rw [hp, one_mul]

theorem half_comm {p : A} (hp : p + p = 1) (g : A) : Commute g p := by
  change g * p = p * g
  calc g * p = (p + p) * (g * p) := by rw [hp, one_mul]
    _ = p * (g * (p + p)) := by rw [add_mul, mul_add, mul_add]
    _ = p * g := by rw [hp, mul_one]

/-- To check the relations for units, it is enough to look at their values in the ring. -/
theorem sys_of_val {x : Gen → Aˣ}
    (h : ∀ p ∈ eqs (-1 : A) (fun i ↦ (x i : A)) (((x .t)⁻¹ : Aˣ) : A), p.1 = p.2) :
    Sys (-1) x := by
  rw [sys_iff]
  intro p hp
  have e := eqs_map (Units.coeHom A) (-1) x (x .t)⁻¹
  have hz : Units.coeHom A (-1) = -1 := rfl
  rw [hz] at e
  have hp' : Prod.map (Units.coeHom A) (Units.coeHom A) p ∈
      eqs (-1 : A) (fun i ↦ Units.coeHom A (x i)) (Units.coeHom A (x .t)⁻¹) := by
    rw [e]; exact List.mem_map_of_mem hp
  exact Units.ext (h _ hp')

theorem val_of_sys {x : Gen → Aˣ} (S : Sys (-1) x) :
    ∀ p ∈ eqs (-1 : A) (fun i ↦ (x i : A)) (((x .t)⁻¹ : Aˣ) : A), p.1 = p.2 := by
  intro p hp
  have e := eqs_map (Units.coeHom A) (-1) x (x .t)⁻¹
  have hz : Units.coeHom A (-1) = -1 := rfl
  rw [hz] at e
  have hp' : p ∈ (eqs (-1) x (x .t)⁻¹).map (Prod.map (Units.coeHom A) (Units.coeHom A)) := by
    rw [← e]; exact hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'
  exact congrArg (Units.coeHom A) (sys_iff.mp S q hq)

end Units

/-! ## Generators and relations -/

/-- The letters of the free ring: `half`, the nine letters, their inverses. -/
abbrev Letter : Type := Option (Gen ⊕ Gen)

/-- The free ring on these letters. -/
abbrev Free : Type := FreeAlgebra ℤ Letter

/-- The letter `half`. -/
def hlf : Free := FreeAlgebra.ι ℤ none

/-- One of the nine letters. -/
def pos (i : Gen) : Free := FreeAlgebra.ι ℤ (some (.inl i))

/-- The letter for the inverse of one of the nine letters. -/
def neg (i : Gen) : Free := FreeAlgebra.ι ℤ (some (.inr i))

/-- The relations: these elements of the free ring become zero. -/
def relators : Set Free :=
  {hlf + hlf - 1} ∪ (Set.range fun i ↦ pos i * neg i - 1) ∪ (Set.range fun i ↦ neg i * pos i - 1) ∪
    {q | q ∈ (eqs (-1) pos (neg .t)).map fun p ↦ p.1 - p.2}

theorem relators_finite : relators.Finite :=
  (((Set.finite_singleton _).union (Set.finite_range _)).union (Set.finite_range _)).union
    (List.finite_toSet _)

/-- The ring `R`. -/
abbrev R : Type := (TwoSidedIdeal.span relators).ringCon.Quotient

/-- The map from the free ring to `R`. -/
def mk : Free →+* R := (TwoSidedIdeal.span relators).ringCon.mk'

theorem ker_mk : TwoSidedIdeal.ker mk = TwoSidedIdeal.span relators :=
  TwoSidedIdeal.ker_ringCon_mk' _

theorem mk_surjective : Function.Surjective mk := RingCon.mk'_surjective _

theorem mk_eq {p q : Free} (h : p - q ∈ relators) : mk p = mk q := by
  have k : p - q ∈ TwoSidedIdeal.ker mk := by
    rw [ker_mk]
    exact TwoSidedIdeal.subset_span h
  rwa [TwoSidedIdeal.mem_ker, map_sub, sub_eq_zero] at k

/-- The nine letters are units of `R`. -/
def gen (i : Gen) : Rˣ where
  val := mk (pos i)
  inv := mk (neg i)
  val_inv := by
    have h : pos i * neg i - 1 ∈ relators := Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
    rw [← map_mul, mk_eq h, map_one]
  inv_val := by
    have h : neg i * pos i - 1 ∈ relators := Or.inl (Or.inr ⟨i, rfl⟩)
    rw [← map_mul, mk_eq h, map_one]

/-- The element `1/2` of `R`. -/
def half : R := mk hlf

theorem half_add_half : half + half = 1 := by
  have h : hlf + hlf - 1 ∈ relators := Or.inl (Or.inl (Or.inl rfl))
  rw [half, ← map_add, mk_eq h, map_one]

/-- The nine letters satisfy the relations in `R`, with `z = -1`. -/
theorem sys_gen : Sys (-1) gen := by
  apply sys_of_val
  intro p hp
  have e := eqs_map (mk : Free →* R) (-1) pos (neg .t)
  have hz : (mk : Free →* R) (-1) = -1 := by
    change mk (-1) = -1
    rw [map_neg, map_one]
  rw [hz] at e
  have hp' : p ∈ (eqs (-1) pos (neg .t)).map
      (Prod.map (mk : Free →* R) (mk : Free →* R)) := by
    rw [← e]; exact hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'
  have m : q.1 - q.2 ∈ (eqs (-1) pos (neg .t)).map (fun p ↦ p.1 - p.2) :=
    List.mem_map.mpr ⟨q, hq, rfl⟩
  have k : mk q.1 = mk q.2 := mk_eq (Or.inr m)
  exact k

/-! ## Homomorphisms from `R` -/

/-- A statement about all elements of `R` may be checked on generators, sums and products. -/
theorem R_induction {p : R → Prop} (hn : ∀ n : ℤ, p n) (hh : p half) (hg : ∀ i, p (gen i))
    (hi : ∀ i, p ((gen i)⁻¹ : Rˣ)) (hm : ∀ x y, p x → p y → p (x * y))
    (ha : ∀ x y, p x → p y → p (x + y)) (x : R) : p x := by
  obtain ⟨y, rfl⟩ := mk_surjective x
  induction y using FreeAlgebra.induction with
  | grade0 n =>
    rw [eq_intCast (algebraMap ℤ Free) n, map_intCast]
    exact hn n
  | grade1 l =>
    rcases l with _ | i | i
    · exact hh
    · exact hg i
    · exact hi i
  | mul a b h k =>
    rw [map_mul]
    exact hm _ _ h k
  | add a b h k =>
    rw [map_add]
    exact ha _ _ h k

section Lift

variable {T : Type*} [Ring T]

/-- The values of the letters. -/
def values (h : T) (x : Gen → Tˣ) : Letter → T
  | none => h
  | some (.inl i) => x i
  | some (.inr i) => ((x i)⁻¹ : Tˣ)

/-- The homomorphism from the free ring. -/
def freeLift (h : T) (x : Gen → Tˣ) : Free →+* T :=
  (FreeAlgebra.lift ℤ (values h x)).toRingHom

theorem freeLift_hlf (h : T) (x : Gen → Tˣ) : freeLift h x hlf = h :=
  FreeAlgebra.lift_ι_apply (values h x) none

theorem freeLift_pos (h : T) (x : Gen → Tˣ) (i : Gen) : freeLift h x (pos i) = x i :=
  FreeAlgebra.lift_ι_apply (values h x) (some (.inl i))

theorem freeLift_neg (h : T) (x : Gen → Tˣ) (i : Gen) :
    freeLift h x (neg i) = ((x i)⁻¹ : Tˣ) :=
  FreeAlgebra.lift_ι_apply (values h x) (some (.inr i))

theorem freeLift_relator {h : T} (hh : h + h = 1) {x : Gen → Tˣ} (S : Sys (-1) x) {q : Free}
    (hq : q ∈ relators) : freeLift h x q = 0 := by
  rcases hq with ((hq | ⟨i, rfl⟩) | ⟨i, rfl⟩) | hq
  · rw [Set.mem_singleton_iff.mp hq, map_sub, map_add, map_one, freeLift_hlf, hh, sub_self]
  · change freeLift h x (pos i * neg i - 1) = 0
    rw [map_sub, map_mul, map_one, freeLift_pos, freeLift_neg, Units.mul_inv, sub_self]
  · change freeLift h x (neg i * pos i - 1) = 0
    rw [map_sub, map_mul, map_one, freeLift_pos, freeLift_neg, Units.inv_mul, sub_self]
  · have hq' : q ∈ (eqs (-1) pos (neg .t)).map (fun p ↦ p.1 - p.2) := hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq'
    have e := eqs_map (freeLift h x : Free →* T) (-1) pos (neg .t)
    have hz : (freeLift h x : Free →* T) (-1) = -1 := by
      change freeLift h x (-1) = -1
      rw [map_neg, map_one]
    have hx : (fun i ↦ (freeLift h x : Free →* T) (pos i)) = fun i ↦ (x i : T) :=
      funext (freeLift_pos h x)
    have ht : (freeLift h x : Free →* T) (neg .t) = ((x .t)⁻¹ : Tˣ) := freeLift_neg h x .t
    rw [hz, hx, ht] at e
    have k := val_of_sys S
      (Prod.map (freeLift h x : Free →* T) (freeLift h x : Free →* T) p) (by
        rw [e]; exact List.mem_map_of_mem hp)
    change freeLift h x (p.1 - p.2) = 0
    rw [map_sub, sub_eq_zero]
    exact k

/-- The homomorphism from `R` with given values of the letters. -/
def lift (h : T) (hh : h + h = 1) (x : Gen → Tˣ) (S : Sys (-1) x) : R →+* T :=
  RingCon.lift _ (freeLift h x) (by
    have k : TwoSidedIdeal.span relators ≤ TwoSidedIdeal.ker (freeLift h x) := by
      rw [TwoSidedIdeal.span_le]
      intro q hq
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
      exact freeLift_relator hh S hq
    intro p q hpq
    change freeLift h x p = freeLift h x q
    rw [← sub_eq_zero, ← map_sub, ← TwoSidedIdeal.mem_ker]
    exact k (((TwoSidedIdeal.span relators).rel_iff p q).mp hpq))

theorem lift_half (h : T) (hh : h + h = 1) (x : Gen → Tˣ) (S : Sys (-1) x) :
    lift h hh x S half = h :=
  freeLift_hlf h x

theorem lift_gen (h : T) (hh : h + h = 1) (x : Gen → Tˣ) (S : Sys (-1) x) (i : Gen) :
    um (lift h hh x S) (gen i) = x i :=
  Units.ext (freeLift_pos h x i)

/-- Two homomorphisms from `R` are equal if they agree on `a, b, r, t, c, d`. -/
theorem hom_ext {f g : R →+* T} (ha : um f (gen .a) = um g (gen .a))
    (hb : um f (gen .b) = um g (gen .b)) (hr : um f (gen .r) = um g (gen .r))
    (ht : um f (gen .t) = um g (gen .t)) (hc : um f (gen .c) = um g (gen .c))
    (hd : um f (gen .d) = um g (gen .d)) : f = g := by
  have key : ∀ i, um f (gen i) = um g (gen i) := by
    intro i
    cases i with
    | a => exact ha
    | b => exact hb
    | u => rw [← sys_gen.base.comm_ab, map_commutatorElement, map_commutatorElement, ha, hb]
    | r => exact hr
    | t => exact ht
    | c => exact hc
    | v => rw [← sys_gen.colC.comm_bc, map_commutatorElement, map_commutatorElement, hb, hc]
    | d => exact hd
    | w => rw [← sys_gen.colD.comm_bc, map_commutatorElement, map_commutatorElement, hb, hd]
  apply RingHom.ext
  apply R_induction
  · intro n
    rw [map_intCast, map_intCast]
  · apply half_unique
    · rw [← map_add, half_add_half, map_one]
    · rw [← map_add, half_add_half, map_one]
  · intro i
    exact congrArg Units.val (key i)
  · intro i
    exact congrArg (fun s : Tˣ ↦ ((s⁻¹ : Tˣ) : T)) (key i)
  · intro x y hx hy
    rw [map_mul, map_mul, hx, hy]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]

end Lift

/-- A unit that commutes with the nine letters commutes with every element of `R`. -/
theorem central_of_comm {s : Rˣ} (h : ∀ i, Commute (gen i) s) (x : R) : (s : R) * x = x * s := by
  revert x
  apply R_induction
  · intro n
    exact (Int.cast_commute n (s : R)).eq.symm
  · exact (half_comm half_add_half (s : R)).eq
  · intro i
    exact congrArg Units.val (h i).eq.symm
  · intro i
    exact congrArg Units.val (h i).inv_left.eq.symm
  · intro x y hx hy
    rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]
  · intro x y hx hy
    rw [mul_add, hx, hy, add_mul]

end

end DirectSquare
