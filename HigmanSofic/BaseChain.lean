/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HigmanSofic.Odometer

/-!
# The chain model of length one

The chain group of length one is the group `⟨b_0, b_1 | b_0⁻¹ b_1 b_0 = b_1 ^ m⟩`.
Every element of it has the form `b_0 ^ p * (b_0 ^ q * b_1 ^ r * b_0 ^ (-q))` with `q ≥ 0`.
On a pair `(i, d)`, a place on the circle and a list of digits, `b_0` moves the
place by one and `b_1` applies the odometer that starts at this place.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open FreeGroup (of)

namespace HigmanSofic

section Normal

variable {G : Type} [Group G] {a b : G} {m : ℕ}

theorem bs_root (h : a⁻¹ * b * a = b ^ m) (s : ℤ) : a * b ^ (s * m) * a⁻¹ = b ^ s := by
  have h1 : (a⁻¹ * b * a) ^ s = a⁻¹ * b ^ s * a := by
    simpa using conj_zpow (i := s) (a := a⁻¹) (b := b)
  rw [mul_comm s (m : ℤ), zpow_mul, zpow_natCast, ← h, h1]
  group

theorem bs_raise (h : a⁻¹ * b * a = b ^ m) (q : ℤ) (k : ℕ) (r : ℤ) :
    a ^ q * b ^ r * (a ^ q)⁻¹ =
      a ^ (q + k) * b ^ (r * (m : ℤ) ^ k) * (a ^ (q + k))⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : a ^ (q + (k + 1 : ℕ)) = a ^ (q + k) * a := by
      rw [← zpow_add_one]
      congr 1
      push_cast
      ring
    have h2 : r * (m : ℤ) ^ (k + 1) = r * (m : ℤ) ^ k * m := by ring
    rw [ih, h1, h2, ← bs_root h (r * (m : ℤ) ^ k)]
    group

/-- The elements in normal form. -/
def IsNormal (a b x : G) : Prop :=
  ∃ p q r : ℤ, x = a ^ p * (a ^ q * b ^ r * (a ^ q)⁻¹)

theorem IsNormal.mul (h : a⁻¹ * b * a = b ^ m) {x y : G} (hx : IsNormal a b x)
    (hy : IsNormal a b y) : IsNormal a b (x * y) := by
  obtain ⟨p, q, r, rfl⟩ := hx
  obtain ⟨p', q', r', rfl⟩ := hy
  obtain ⟨k, hk⟩ : ∃ k : ℕ, max (q - p') q' = q - p' + k :=
    ⟨(max (q - p') q' - (q - p')).toNat, by omega⟩
  obtain ⟨k', hk'⟩ : ∃ k : ℕ, max (q - p') q' = q' + k :=
    ⟨(max (q - p') q' - q').toNat, by omega⟩
  refine ⟨p + p', max (q - p') q', r * (m : ℤ) ^ k + r' * (m : ℤ) ^ k', ?_⟩
  have h1 := bs_raise h (q - p') k r
  have h2 := bs_raise h q' k' r'
  rw [← hk] at h1
  rw [← hk'] at h2
  have h3 : a ^ max (q - p') q' * b ^ (r * (m : ℤ) ^ k + r' * (m : ℤ) ^ k') *
      (a ^ max (q - p') q')⁻¹ =
      (a ^ (q - p') * b ^ r * (a ^ (q - p'))⁻¹) * (a ^ q' * b ^ r' * (a ^ q')⁻¹) := by
    rw [h1, h2, zpow_add]
    group
  rw [h3, zpow_sub, zpow_add]
  group

theorem IsNormal.nonneg (h : a⁻¹ * b * a = b ^ m) {x : G} (hx : IsNormal a b x) :
    ∃ (p : ℤ) (q : ℕ) (r : ℤ), x = a ^ p * (a ^ (q : ℤ) * b ^ r * (a ^ (q : ℤ))⁻¹) := by
  obtain ⟨p, q, r, rfl⟩ := hx
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ((q.toNat : ℕ) : ℤ) = q + k :=
    ⟨((q.toNat : ℕ) - q).toNat, by omega⟩
  refine ⟨p, q.toNat, r * (m : ℤ) ^ k, ?_⟩
  rw [hk, ← bs_raise h q k r]

end Normal

section Group

variable {m : ℕ}

theorem chainMk_bsRel {l i : ℕ} (h : i < l) :
    (chainMk m l (of i))⁻¹ * chainMk m l (of (i + 1)) * chainMk m l (of i) =
      chainMk m l (of (i + 1)) ^ m := by
  have h1 : chainMk m l (bsRel m i) = 1 :=
    PresentedGroup.one_of_mem (Or.inl ⟨i, h, rfl⟩)
  rw [bsRel, map_mul, map_mul, map_mul, map_inv, map_inv, map_pow] at h1
  exact mul_inv_eq_one.1 h1

theorem chainMk_junk {l i : ℕ} (h : l < i) : chainMk m l (of i) = 1 :=
  PresentedGroup.one_of_mem (Or.inr ⟨i, h, rfl⟩)

theorem exists_normal_form (w : FreeGroup ℕ) : ∃ (p : ℤ) (q : ℕ) (r : ℤ),
    chainMk m 1 w = chainMk m 1 (of 0 ^ p * (of 0 ^ (q : ℤ) * of 1 ^ r * of 0 ^ (-(q : ℤ)))) := by
  have h := chainMk_bsRel (m := m) (l := 1) (i := 0) Nat.zero_lt_one
  have h1 : IsNormal (chainMk m 1 (of 0)) (chainMk m 1 (of 1)) (chainMk m 1 w) := by
    have gen : ∀ (i : ℕ) (e : ℤ),
        IsNormal (chainMk m 1 (of 0)) (chainMk m 1 (of 1)) (chainMk m 1 (of i) ^ e) := by
      intro i e
      match i with
      | 0 => exact ⟨e, 0, 0, by simp⟩
      | 1 => exact ⟨0, 0, e, by simp⟩
      | i + 2 =>
        refine ⟨0, 0, 0, ?_⟩
        rw [chainMk_junk (by omega : 1 < i + 2)]
        simp
    induction w using FreeGroup.induction_on with
    | one => exact ⟨0, 0, 0, by simp⟩
    | of i => simpa using gen i 1
    | inv_of i _ => simpa using gen i (-1)
    | mul x y hx hy =>
      rw [map_mul]
      exact hx.mul h hy
  obtain ⟨p, q, r, hw⟩ := h1.nonneg h
  refine ⟨p, q, r, ?_⟩
  rw [hw]
  simp only [map_mul, map_zpow, zpow_neg, map_inv, zero_add]

/-- If the root in the normal form is a true power, the element lies in
`⟨b_0⟩⟨b_1⟩`. -/
theorem normal_form_of_dvd (p : ℤ) (q : ℕ) (r : ℤ) :
    chainMk m 1 (of 0 ^ p * (of 0 ^ (q : ℤ) * of 1 ^ (r * (m : ℤ) ^ q) * of 0 ^ (-(q : ℤ)))) =
      chainMk m 1 (of 0 ^ p * of 1 ^ r) := by
  have h := chainMk_bsRel (m := m) (l := 1) (i := 0) Nat.zero_lt_one
  have h1 := bs_raise h 0 q r
  simp only [zero_add, zpow_zero, one_mul, inv_one, mul_one] at h1
  simp only [map_mul, map_zpow, zpow_neg, map_inv]
  rw [h1]

end Group

section Model

variable (m : ℕ) [NeZero m]

/-- The pairs of a place and a list of digits. -/
abbrev Odo (n : ℕ) : Type := ZMod (m ^ n) × (ZMod (m ^ n) → ZMod m)

omit [NeZero m] in
theorem le_pow_self (hm : 2 ≤ m) (n : ℕ) : n ≤ m ^ n :=
  (Nat.lt_pow_self (by omega)).le

/-- Move the place by one. -/
def odoShift (n : ℕ) : Equiv.Perm (Odo m n) where
  toFun x := (x.1 + 1, x.2)
  invFun x := (x.1 - 1, x.2)
  left_inv x := by simp
  right_inv x := by simp

/-- Apply the odometer that starts at the current place. -/
def odoTurn (hm : 2 ≤ m) (n : ℕ) : Equiv.Perm (Odo m n) where
  toFun x := (x.1, tauPerm m (le_pow_self m hm n) x.1 x.2)
  invFun x := (x.1, (tauPerm m (le_pow_self m hm n) x.1).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

/-- The generators of the chain model of length one. -/
def odoGen (hm : 2 ≤ m) (n : ℕ) : ℕ → Equiv.Perm (Odo m n)
  | 0 => odoShift m n
  | 1 => odoTurn m hm n
  | _ + 2 => 1

/-- The action of the free group. -/
def odoAct (hm : 2 ≤ m) (n : ℕ) : FreeGroup ℕ →* Equiv.Perm (Odo m n) :=
  FreeGroup.lift (odoGen m hm n)

theorem odoAct_zero (hm : 2 ≤ m) (n : ℕ) : odoAct m hm n (of 0) = odoShift m n :=
  FreeGroup.lift_apply_of

theorem odoAct_one (hm : 2 ≤ m) (n : ℕ) : odoAct m hm n (of 1) = odoTurn m hm n :=
  FreeGroup.lift_apply_of

omit [NeZero m] in
theorem odoShift_zpow (n : ℕ) (p : ℤ) (x : Odo m n) :
    (odoShift m n ^ p) x = (x.1 + p, x.2) :=
  Prod.ext (clock_zpow (σ := odoShift m n) (θ := fun x : Odo m n => x.1) (fun _ => rfl) p x)
    (invariant_zpow (σ := odoShift m n) (θ := fun x : Odo m n => x.2) (fun _ => rfl) p x)

theorem odoTurn_pow (hm : 2 ≤ m) (n : ℕ) (k : ℕ) (x : Odo m n) :
    (odoTurn m hm n ^ k) x = (x.1, (tauPerm m (le_pow_self m hm n) x.1 ^ k) x.2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
    rfl

theorem odoTurn_zpow (hm : 2 ≤ m) (n : ℕ) (k : ℤ) (x : Odo m n) :
    (odoTurn m hm n ^ k) x = (x.1, (tauPerm m (le_pow_self m hm n) x.1 ^ k) x.2) := by
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, zpow_natCast, odoTurn_pow]
  · rw [zpow_neg, zpow_natCast, Equiv.Perm.inv_eq_iff_eq, odoTurn_pow, zpow_neg, zpow_natCast,
      ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

/-- The points at which the relation between `b_0` and `b_1` can fail are those
with `n - 1` full digits after the current place. They are rare: changing one of
these digits to `0` gives `n - 1` disjoint copies of them. -/
theorem ae_digit (hm : 2 ≤ m) :
    AE (X := Odo m) fun n x => ∃ t : ℕ, t < n - 1 ∧ x.2 (x.1 + 1 + t) ≠ -1 := by
  intro N
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  have : NeZero (m ^ n) := ⟨pow_ne_zero n (NeZero.ne m)⟩
  have h01 : (0 : ZMod m) ≠ -1 := by
    intro h
    have h1 : ((1 : ℕ) : ZMod m) = 0 := by
      rw [Nat.cast_one, ← neg_eq_zero]
      exact h.symm
    exact absurd (Nat.le_of_dvd Nat.one_pos ((ZMod.natCast_eq_zero_iff 1 m).1 h1)) (by omega)
  have hlt : n < m ^ n := Nat.lt_pow_self (by omega)
  have full : ∀ x : {x : Odo m n // ¬ ∃ t : ℕ, t < n - 1 ∧ x.2 (x.1 + 1 + t) ≠ -1},
      ∀ k : Fin N, x.1.2 (x.1.1 + 1 + (k.1 : ℕ)) = -1 := by
    intro x k
    by_contra hx
    exact x.2 ⟨k.1, by have := k.2; omega, hx⟩
  have hcard : Nat.card (Fin N × {x : Odo m n // ¬ ∃ t : ℕ, t < n - 1 ∧ x.2 (x.1 + 1 + t) ≠ -1})
      ≤ Nat.card (Odo m n) := by
    refine Nat.card_le_card_of_injective
      (fun p => (p.2.1.1, Function.update p.2.1.2 (p.2.1.1 + 1 + (p.1.1 : ℕ)) 0)) ?_
    rintro ⟨k, x⟩ ⟨k', x'⟩ h
    have h0 := congrArg Prod.fst h
    have hfst : x.1.1 = x'.1.1 := h0
    have hsnd : Function.update x.1.2 (x.1.1 + 1 + (k.1 : ℕ)) 0 =
        Function.update x'.1.2 (x'.1.1 + 1 + (k'.1 : ℕ)) 0 := congrArg Prod.snd h
    have hk : k = k' := by
      by_contra hne
      have hplace : x.1.1 + 1 + ((k.1 : ℕ) : ZMod (m ^ n)) ≠
          x'.1.1 + 1 + ((k'.1 : ℕ) : ZMod (m ^ n)) := by
        rw [hfst]
        intro h1
        have h2 := add_left_cancel h1
        have h3 := congrArg ZMod.val h2
        rw [ZMod.val_natCast_of_lt (by have := k.2; omega),
          ZMod.val_natCast_of_lt (by have := k'.2; omega)] at h3
        exact hne (Fin.ext h3)
      have h1 := congrFun hsnd (x.1.1 + 1 + (k.1 : ℕ))
      rw [Function.update_self, Function.update_of_ne hplace, hfst, full x' k] at h1
      exact h01 h1
    subst hk
    have hx : x.1.2 = x'.1.2 := by
      funext j
      by_cases hj : j = x.1.1 + 1 + (k.1 : ℕ)
      · rw [hj, full x k, hfst, full x' k]
      · have h1 := congrFun hsnd j
        rwa [Function.update_of_ne hj, Function.update_of_ne (by rwa [← hfst])] at h1
    exact Prod.ext rfl (Subtype.ext (Prod.ext hfst hx))
  have hN : Nat.card (Fin N) = N := by simp
  rwa [Nat.card_prod, hN] at hcard

theorem odo_resp (hm : 2 ≤ m) : Respects (X := Odo m) (odoAct m hm) (chainRel m 1) := by
  have : ∀ n, NeZero (m ^ n) := fun n => ⟨pow_ne_zero n (NeZero.ne m)⟩
  rintro r (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
  · obtain rfl : i = 0 := by omega
    refine ae_bsRel ((ae_digit m hm).mono ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn x hx
    obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
    change odoAct m hm (s + 1) (of 1) (odoAct m hm (s + 1) (of 0) x) =
      odoAct m hm (s + 1) (of 0) ((odoAct m hm (s + 1) (of 1) ^ m) x)
    rw [odoAct_zero, odoAct_one, odoTurn_pow, tauPerm_pow_base m (le_pow_self m hm (s + 1))]
    exact Prod.ext rfl (tau_succ_eq m (x.1 + 1) x.2 hx)
  · refine AE.of_eventually (Eventually.of_forall fun n x => ?_)
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    rw [odoAct, FreeGroup.lift_apply_of]
    rfl

theorem odo_sep (hm : 2 ≤ m) (w : FreeGroup ℕ)
    (hw : ∀ i j : ℤ, chainMk m 1 w ≠ chainMk m 1 (of 0 ^ i * of 1 ^ j)) :
    AE (X := Odo m) fun n x =>
      ∀ i j : ℤ, odoAct m hm n w x ≠ odoAct m hm n (of 0 ^ i * of 1 ^ j) x := by
  have : ∀ n, NeZero (m ^ n) := fun n => ⟨pow_ne_zero n (NeZero.ne m)⟩
  obtain ⟨p, q, r, hpqr⟩ := exists_normal_form (m := m) w
  have hr : ¬ ((m ^ q : ℕ) : ℤ) ∣ r := by
    rintro ⟨r', rfl⟩
    apply hw p r'
    rw [hpqr, ← normal_form_of_dvd p q r', Nat.cast_pow, mul_comm r' ((m : ℤ) ^ q)]
  refine ((odo_resp m hm).of_mk_eq hpqr).mono ?_
  have hlarge : ∀ᶠ n : ℕ in atTop, n + q < m ^ n := by
    filter_upwards [eventually_ge_atTop (q + 2)] with n hn
    obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
    have h1 : s < m ^ s := Nat.lt_pow_self (by omega)
    have h2 : 2 * m ^ s ≤ m ^ (s + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hm
    omega
  filter_upwards [hlarge, eventually_ge_atTop q] with n hn hqn x hx i j hij
  apply hr
  rw [hx] at hij
  simp only [map_mul, map_zpow, Equiv.Perm.mul_apply, odoAct_zero, odoAct_one, odoShift_zpow,
    odoTurn_zpow] at hij
  have h2 := congrArg Prod.snd hij
  dsimp only at h2
  refine dvd_of_tauPerm_zpow m (le_pow_self m hm n) hqn (x.1 + ((-(q : ℤ) : ℤ) : ZMod (m ^ n)))
    r x.2 fun t ht => ?_
  rw [h2]
  refine tauPerm_zpow_outside m (le_pow_self m hm n) x.1 _ (fun u hu h3 => ?_) j x.2
  refine natCast_ne_zero_of_lt (K := m ^ n) (t := u + (q - t)) (by omega) (by omega) ?_
  rw [Nat.cast_add, Nat.cast_sub ht.le]
  push_cast at h3
  linear_combination (-1 : ZMod (m ^ n)) * h3

/-- The chain model of length one. -/
noncomputable def baseChain (hm : 2 ≤ m) : ChainModel m 1 where
  X := Odo m
  fin n := by
    have : NeZero (m ^ n) := ⟨pow_ne_zero n (NeZero.ne m)⟩
    infer_instance
  ne n := inferInstance
  φ := odoAct m hm
  junk n i hi := by
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    exact FreeGroup.lift_apply_of
  pow_first n := by
    refine Equiv.ext fun x => ?_
    rw [odoAct_zero, ← zpow_natCast (odoShift m n), odoShift_zpow, Int.cast_natCast, ZMod.natCast_self,
      add_zero, Equiv.Perm.one_apply]
  pow_last n := by
    refine Equiv.ext fun x => ?_
    rw [odoAct_one, odoTurn_pow, tauPerm_pow_order, Equiv.Perm.one_apply, Equiv.Perm.one_apply]
  clock_first n := ⟨fun x => x.1, fun x => by rw [odoAct_zero]; rfl⟩
  clock_last n := by
    refine exists_clock fun x k hk => ?_
    rw [odoAct_one, odoTurn_zpow] at hk
    have h1 := congrArg Prod.snd hk
    dsimp only at h1
    exact dvd_of_tauPerm_zpow m (le_pow_self m hm n) le_rfl x.1 k x.2 fun t _ => by rw [h1]
  indep n x i j h := by
    rw [map_zpow, map_zpow, odoAct_zero, odoAct_one, odoShift_zpow, odoTurn_zpow] at h
    have h1 : x.1 + (i : ZMod (m ^ n)) = x.1 := congrArg Prod.fst h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd i (m ^ n)).1 (by simpa using h1)
  resp := odo_resp m hm
  sep := odo_sep m hm

end Model

end HigmanSofic
