/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import KambitesQuestion54.Solution
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests of the definitions

Each definition of the shared block is tried on objects where the answer is known, at least one where it holds and
one where it fails, so that a definition that is accidentally always true or always false is caught. Nothing here is
part of the compared statement.

The monoid of all maps `ℕ → ℕ` serves as an example twice. It contains the predecessor map `a` and the successor
map `b` with `a * b = 1` and `b * a ≠ 1`. So it is not sofic, and the J-class of its identity is not a group. The
proof does not use the main theorem.
-/

set_option autoImplicit false

namespace KambitesQuestion54.ModelTests

/-! ## `proportion` -/

theorem proportion_univ (X : Type*) [Finite X] [Nonempty X] : proportion (Set.univ : Set X) = 1 := by
  unfold proportion
  rw [Set.ncard_univ]
  exact div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

theorem proportion_empty (X : Type*) : proportion (∅ : Set X) = 0 := by
  unfold proportion
  rw [Set.ncard_empty, Nat.cast_zero, zero_div]

/-- One of two points is one half. -/
example : proportion ({0} : Set (Fin 2)) = 1 / 2 := by
  unfold proportion
  rw [Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num

/-! ## `IsApproxAction` and `IsSoficMonoid` -/

/-- A finite group acts on itself without exceptions. -/
theorem isApproxAction_mul (G : Type) [Group G] [Finite G] (K : Finset G) {ε : ℝ} (hε : 0 < ε) :
    IsApproxAction K ε fun g x : G => g * x := by
  have hne : Nonempty G := ⟨1⟩
  refine ⟨one_mul, fun g _ h _ => ?_, fun g _ h _ hgh => ?_⟩
  · have hs : {x : G | g * (h * x) = g * h * x} = Set.univ :=
      Set.eq_univ_of_forall fun x => (mul_assoc g h x).symm
    show 1 - ε ≤ proportion {x : G | g * (h * x) = g * h * x}
    rw [hs, proportion_univ]
    linarith
  · have hs : {x : G | g * x = h * x} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx => by
        have hx' : g * x = h * x := hx
        exact hgh (mul_right_cancel hx')
    show proportion {x : G | g * x = h * x} ≤ ε
    rw [hs, proportion_empty]
    exact hε.le

/-- Finite groups are sofic. -/
example (G : Type) [Group G] [Finite G] : IsSoficMonoid G := fun K _ hε =>
  ⟨G, inferInstance, ⟨1⟩, fun g x => g * x, isApproxAction_mul G K hε⟩

/-- The trivial action on one point does not separate two elements. -/
example {M : Type} [Monoid M] [DecidableEq M] {g : M} (hg : g ≠ 1) :
    ¬ IsApproxAction {1, g} (1 / 2) fun (_ : M) (x : Unit) => x := by
  intro h
  have h1 : proportion {x : Unit | x = x} ≤ 1 / 2 :=
    h.separated g (by simp) 1 (by simp) hg
  have hs : {x : Unit | x = x} = Set.univ := Set.eq_univ_of_forall fun x => (rfl : x = x)
  rw [hs, proportion_univ] at h1
  norm_num at h1

/-- In a finite set an approximate right inverse is an approximate left inverse. -/
theorem mostly_left_of_right {Y : Type*} [Finite Y] {δ : ℝ} (f f' : Y → Y)
    (h : Mostly δ fun y => f (f' y) = y) : Mostly δ fun y => f' (f y) = y := by
  have hsub : f' '' {y | f (f' y) = y} ⊆ {y | f' (f y) = y} := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' : f (f' y) = y := hy
    show f' (f (f' y)) = f' y
    exact congrArg f' hy'
  have hinj : Set.InjOn f' {y | f (f' y) = y} := by
    intro y hy z hz hyz
    have hy' : f (f' y) = y := hy
    have hz' : f (f' z) = z := hz
    exact hy'.symm.trans ((congrArg f hyz).trans hz')
  have hcard : {y | f (f' y) = y}.ncard ≤ {y | f' (f y) = y}.ncard :=
    hinj.ncard_image.symm.le.trans (Set.ncard_le_ncard hsub (Set.toFinite _))
  have hcast : ({y | f (f' y) = y}.ncard : ℝ) ≤ {y | f' (f y) = y}.ncard := Nat.cast_le.mpr hcard
  have h1 : ({y | f (f' y) = y}.ncard : ℝ) + {y | ¬ f (f' y) = y}.ncard = Nat.card Y :=
    Mostly.ncard_add_ncard_not _
  have h2 : ({y | f' (f y) = y}.ncard : ℝ) + {y | ¬ f' (f y) = y}.ncard = Nat.card Y :=
    Mostly.ncard_add_ncard_not _
  have h3 : ({y | ¬ f (f' y) = y}.ncard : ℝ) ≤ δ * Nat.card Y := h
  show ({y | ¬ f' (f y) = y}.ncard : ℝ) ≤ δ * Nat.card Y
  linarith

/-- A monoid with an element that is invertible from one side only is not sofic. -/
theorem not_isSoficMonoid_of_one_sided {M : Type*} [Monoid M] {a b : M} (hab : a * b = 1)
    (hba : b * a ≠ 1) : ¬ IsSoficMonoid M := by
  classical
  intro hM
  obtain ⟨X, _, _, act, h1, h2, h3⟩ := hM {a, b, b * a, 1} (1 / 4) (by norm_num)
  have e1 : Mostly (1 / 4) fun x => act a (act b x) = x := by
    refine (Mostly.of_le_proportion (h2 a (by simp) b (by simp))).mono fun x hx => ?_
    have hx' : act a (act b x) = act (a * b) x := hx
    rw [hx', hab]
    exact h1 x
  have e2 : Mostly (1 / 4) fun x => act b (act a x) = act (b * a) x :=
    Mostly.of_le_proportion (h2 b (by simp) a (by simp))
  have e3 : Mostly (1 / 4) fun x => ¬ act (b * a) x = act 1 x :=
    Mostly.not_of_proportion_le (h3 (b * a) (by simp) 1 (by simp) hba)
  have e4 : Mostly (1 / 4) fun x => act b (act a x) = x := mostly_left_of_right _ _ e1
  have e5 : Mostly (3 / 4) fun _ : X => False := by
    refine (((e2.and e3).and e4).weaken (by norm_num)).mono fun x hx => hx.1.2 ?_
    exact hx.1.1.symm.trans (hx.2.trans (h1 x).symm)
  have h4 : (1 : ℝ) - 3 / 4 ≤ proportion {_x : X | False} := Mostly.le_proportion e5
  have hs : {_x : X | False} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h => h
  rw [hs, proportion_empty] at h4
  norm_num at h4

/-- The predecessor map. -/
def predMap : Function.End ℕ :=
  Nat.pred

/-- The successor map. -/
def succMap : Function.End ℕ :=
  Nat.succ

theorem predMap_mul_succMap : predMap * succMap = 1 :=
  funext fun n => Nat.pred_succ n

theorem succMap_mul_predMap : succMap * predMap ≠ 1 := by
  intro h
  have h1 : Nat.succ (Nat.pred 0) = 0 := congrFun h 0
  exact Nat.succ_ne_zero _ h1

/-- The monoid of all maps `ℕ → ℕ` is not sofic. -/
example : ¬ IsSoficMonoid (Function.End ℕ) :=
  not_isSoficMonoid_of_one_sided predMap_mul_succMap succMap_mul_predMap

/-! ## `twoSidedIdeal` and `JRel` -/

example : (6 : ℕ) ∈ twoSidedIdeal (3 : ℕ) :=
  ⟨2, 1, by norm_num⟩

example : (4 : ℕ) ∉ twoSidedIdeal (3 : ℕ) := by
  rintro ⟨a, b, h⟩
  have h1 : 3 ∣ 4 := ⟨a * b, by rw [← h]; ring⟩
  exact absurd h1 (by decide)

/-- The two units of the ring of integers are related. -/
example : JRel (-1 : ℤ) 1 :=
  JRel.of_isUnit isUnit_one.neg

example : ¬ JRel (2 : ℕ) 1 := by
  intro h
  obtain ⟨a, b, hab⟩ := h.exists_mul_mul_eq_one
  have h1 : 2 ∣ 1 := ⟨a * b, by rw [← hab]; ring⟩
  exact absurd h1 (by decide)

/-- In the monoid of all maps `ℕ → ℕ` the successor map is related to the identity, but it is not a unit. So the
hypothesis of the question about the J-class of the identity is a real restriction. -/
example : JRel succMap 1 ∧ ¬ IsUnit succMap := by
  constructor
  · refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨a, b, rfl⟩
      exact ⟨a * succMap, b, by rw [mul_one]⟩
    · rintro ⟨a, b, rfl⟩
      exact ⟨a * predMap, b, by rw [mul_assoc a, predMap_mul_succMap]⟩
  · intro h
    refine succMap_mul_predMap (h.mul_right_cancel ?_)
    rw [mul_assoc, predMap_mul_succMap, mul_one, one_mul]

/-! ## The main theorem -/

/-- Being sofic is not a property of the set of a monoid with the right action of its units: two monoids as in the
question need not be isomorphic. -/
example : ∃ (M N : Type) (_ : Monoid M) (_ : Monoid N) (ρ : M ≃ N),
    (∀ s t : M, IsUnit t → ρ (s * t) = ρ s * ρ t) ∧ IsSoficMonoid M ∧ ¬ IsSoficMonoid N := by
  obtain ⟨M, N, iM, iN, ρ, _, _, _, ⟨_, h⟩, hM, hN⟩ := exists_sofic_nonsofic_same_unit_action
  exact ⟨M, N, iM, iN, ρ, h, hM, hN⟩

end KambitesQuestion54.ModelTests
