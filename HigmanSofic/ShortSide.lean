/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HigmanSofic.ChainStep
public import HigmanSofic.Separate

/-!
# The short side

The stack of two chain models of length one, with the generators `b_0, b_1, b_2`. Under
`b_0` and `b_2` a point behaves like a state of the lamplighter: the clock of `b_0` tells
the place, and the lamp at the place `j` is the clock of `b_2` read after moving with `b_0`
to this place.
-/

@[expose] public section

set_option autoImplicit false

open Filter Function
open FreeGroup (of)
open Equiv.Perm (SameCycle)

namespace HigmanSofic

section General

variable {X : Type} {K : ℕ}

/-- A relation that contains all steps of the generators contains all steps of words. -/
theorem rel_of_gen {ι : Type} {φ : FreeGroup ι →* Equiv.Perm X} {r : X → X → Prop}
    (hr : Equivalence r) (h : ∀ i x, r x (φ (of i) x)) (e : FreeGroup ι) (x : X) :
    r x (φ e x) := by
  induction e using FreeGroup.induction_on generalizing x with
  | one => simpa using hr.refl x
  | of i => exact h i x
  | inv_of i _ =>
    have h1 := h i ((φ (of i))⁻¹ x)
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h1
    rw [map_inv]
    exact hr.symm h1
  | mul a b ha hb =>
    rw [map_mul, Equiv.Perm.mul_apply]
    exact hr.trans (hb x) (ha _)

theorem pow_val_eq_zpow [NeZero K] {G : Type} [Group G] {g : G} (hg : g ^ K = 1) (p : ℤ) :
    g ^ ((p : ZMod K)).val = g ^ p := by
  have h1 : (K : ℤ) ∣ (((p : ZMod K).val : ℕ) : ℤ) - p := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_zmod_val, sub_self]
  have h2 := zpow_eq_one_of_dvd hg h1
  rw [zpow_sub, zpow_natCast, mul_inv_eq_one] at h2
  exact h2

/-- Going along a cycle from `x` by the difference of the clocks leads to the point with
the given clock value. -/
theorem pow_clock_diff [NeZero K] {σ : Equiv.Perm X} (hσ : σ ^ K = 1) {θ : X → ZMod K}
    (hθ : ∀ x, θ (σ x) = θ x + 1) {x z : X} (h : SameCycle σ x z) :
    (σ ^ (θ z - θ x).val) x = z := by
  obtain ⟨p, rfl⟩ := h
  rw [clock_zpow hθ, add_sub_cancel_left, pow_val_eq_zpow hσ]

/-- Two points of a cycle with the same clock value are equal. -/
theorem eq_of_clock_eq {σ : Equiv.Perm X} (hσ : σ ^ K = 1) {θ : X → ZMod K}
    (hθ : ∀ x, θ (σ x) = θ x + 1) {x z : X} (h : SameCycle σ x z) (hxz : θ z = θ x) :
    z = x := by
  obtain ⟨p, rfl⟩ := h
  rw [clock_zpow hθ] at hxz
  have h1 : (K : ℤ) ∣ p :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd p K).1 (add_eq_left.1 hxz)
  rw [zpow_eq_one_of_dvd hσ h1, Equiv.Perm.one_apply]

theorem pow_step [NeZero K] {G : Type} [Group G] {g : G} (hg : g ^ K = 1) (a : ZMod K) :
    g ^ (a - 1).val * g = g ^ a.val := by
  rw [← pow_succ]
  refine pow_congr_of_cast hg ?_
  rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_add_cancel]

end General

namespace ChainModel

variable {m l : ℕ} (M : ChainModel m l)

/-- The chosen clock of `b_0`. -/
noncomputable def firstClock (n : ℕ) : M.X n → ZMod (m ^ n) := Classical.choose (M.clock_first n)

theorem firstClock_step (n : ℕ) (y : M.X n) :
    M.firstClock n (M.φ n (of 0) y) = M.firstClock n y + 1 :=
  Classical.choose_spec (M.clock_first n) y

/-- The chosen clock of `b_l`. -/
noncomputable def lastClock (n : ℕ) : M.X n → ZMod (m ^ n) := Classical.choose (M.clock_last n)

theorem lastClock_step (n : ℕ) (y : M.X n) :
    M.lastClock n (M.φ n (of l) y) = M.lastClock n y + 1 :=
  Classical.choose_spec (M.clock_last n) y

/-- A power of `b_l` that keeps a point in its `b_0`-cycle fixes the point. -/
theorem last_eq_self {n : ℕ} {x : M.X n} {j : ℤ}
    (h : SameCycle (M.φ n (of 0)) x (M.φ n (of l ^ j) x)) :
    ((m ^ n : ℕ) : ℤ) ∣ j := by
  obtain ⟨i, hi⟩ := h
  exact M.indep_last (x := x) (i := i) (by rw [map_zpow]; exact hi)

end ChainModel

section Short

variable {m : ℕ} [NeZero m] (A B : ChainModel m 1)

/-- The two generators `b_0` and `b_2`. -/
def shortPair : FreeGroup Bool →* FreeGroup ℕ :=
  FreeGroup.lift fun b => match b with
    | false => of 0
    | true => of 2

theorem shortPair_false : shortPair (of false) = of 0 := FreeGroup.lift_apply_of

theorem shortPair_true : shortPair (of true) = of 2 := FreeGroup.lift_apply_of

omit [NeZero m] in
theorem stepAct_zero (n : ℕ) (x : StepX A B n) :
    stepAct A B n (of 0) x = (A.φ n (of 0) x.1, x.2) :=
  stepAct_of_low A B (of_mem_low (Nat.zero_le 1)) x

omit [NeZero m] in
theorem stepAct_two (n : ℕ) (x : StepX A B n) : stepAct A B n (of 2) x =
    lamp (B.φ n (of 0)) (midClock A n) (orb (A.φ n) mid) (B.φ n (of 1)) x := by
  have h : stepAct A B n (of (1 + 1)) =
      lamp (B.φ n (of 0)) (midClock A n) (orb (A.φ n) mid) (B.φ n (of 1)) :=
    stackAct_high 1 _ _ _ _ Nat.one_pos
  exact DFunLike.congr_fun h x

omit [NeZero m] in
/-- Points of one `b_0`-cycle lie in different `b_1`-orbits. -/
theorem eq_of_orb_eq {n : ℕ} {y z : A.X n} (h : SameCycle (A.φ n (of 0)) y z)
    (hz : orb (A.φ n) mid z = orb (A.φ n) mid y) : z = y := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨c, hc, hcz⟩ := (orb_eq_iff _).1 hz
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hc
  have h1 : A.φ n (of 0 ^ p) y = A.φ n (of 1 ^ (-i)) y := by
    rw [zpow_neg, map_inv, eq_comm, Equiv.Perm.inv_eq_iff_eq, map_zpow (A.φ n) (of 0)]
    exact hcz.symm
  rw [zpow_eq_one_of_dvd (A.pow_first n) (A.indep n y p (-i) h1), Equiv.Perm.one_apply]

/-- The state of the lamplighter. -/
noncomputable def shortLamps (n : ℕ) (x : StepX A B n) : Lamps (m ^ n) :=
  (fun j => B.lastClock n
      (stepView A B n ((A.φ n (of 0) ^ (j - A.firstClock n x.1).val) x.1, x.2)),
    A.firstClock n x.1)

theorem shortLamps_act (n : ℕ) (b : Bool) (x : StepX A B n) :
    shortLamps A B n (stepAct A B n (shortPair (of b)) x) =
      lampAct (m ^ n) (of b) (shortLamps A B n x) := by
  have : NeZero (m ^ n) := ⟨pow_ne_zero n (NeZero.ne m)⟩
  cases b with
  | false =>
    rw [shortPair_false, lampAct_walk, stepAct_zero]
    refine Prod.ext (funext fun j => ?_) (A.firstClock_step n x.1)
    change B.lastClock n (stepView A B n ((A.φ n (of 0) ^
      (j - A.firstClock n (A.φ n (of 0) x.1)).val) (A.φ n (of 0) x.1), x.2)) =
      B.lastClock n (stepView A B n ((A.φ n (of 0) ^ (j - A.firstClock n x.1).val) x.1, x.2))
    rw [A.firstClock_step, ← Equiv.Perm.mul_apply, ← sub_sub, pow_step (A.pow_first n)]
  | true =>
    rw [shortPair_true, lampAct_turn, stepAct_two]
    refine Prod.ext (funext fun j => ?_) rfl
    change B.lastClock n (stepView A B n ((A.φ n (of 0) ^ (j - A.firstClock n x.1).val) x.1,
        (lamp (B.φ n (of 0)) (midClock A n) (orb (A.φ n) mid) (B.φ n (of 1)) x).2)) =
      update (shortLamps A B n x).1 (A.firstClock n x.1)
        ((shortLamps A B n x).1 (A.firstClock n x.1) + 1) j
    by_cases hj : j = A.firstClock n x.1
    · subst hj
      rw [update_self]
      change _ = B.lastClock n (stepView A B n ((A.φ n (of 0) ^
        (A.firstClock n x.1 - A.firstClock n x.1).val) x.1, x.2)) + 1
      rw [sub_self, ZMod.val_zero, pow_zero, Equiv.Perm.one_apply]
      have h1 := view_lamp (B.φ n (of 0)) (midClock A n) (orb (A.φ n) mid) (B.φ n (of 1)) x
      exact (congrArg (B.lastClock n) h1).trans (B.lastClock_step n _)
    · rw [update_of_ne hj]
      have hne : orb (A.φ n) mid ((A.φ n (of 0) ^ (j - A.firstClock n x.1).val) x.1) ≠
          orb (A.φ n) mid x.1 := by
        intro h
        have h1 : (A.φ n (of 0) ^ (j - A.firstClock n x.1).val) x.1 = x.1 :=
          eq_of_orb_eq A ⟨((j - A.firstClock n x.1).val : ℕ), by rw [zpow_natCast]⟩ h
        have h2 := congrArg (A.firstClock n) h1
        rw [clock_pow (A.firstClock_step n), ZMod.natCast_zmod_val, add_sub_cancel] at h2
        exact hj h2
      have h3 : (lamp (B.φ n (of 0)) (midClock A n) (orb (A.φ n) mid) (B.φ n (of 1)) x).2
          (orb (A.φ n) mid ((A.φ n (of 0) ^ (j - A.firstClock n x.1).val) x.1)) =
          x.2 (orb (A.φ n) mid ((A.φ n (of 0) ^ (j - A.firstClock n x.1).val) x.1)) :=
        update_of_ne hne _ _
      exact congrArg (fun w => B.lastClock n (turn (B.φ n (of 0)) (midClock A n)
        ((A.φ n (of 0) ^ (j - A.firstClock n x.1).val) x.1) w)) h3

/-- What the generators `b_0` and `b_2` can change. -/
def ShortRel (n : ℕ) (x x' : StepX A B n) : Prop :=
  SameCycle (A.φ n (of 0)) x.1 x'.1 ∧
    (∀ s, (∀ z, SameCycle (A.φ n (of 0)) x.1 z → orb (A.φ n) mid z ≠ s) → x'.2 s = x.2 s) ∧
    ∀ z, SameCycle (A.φ n (of 0)) x.1 z →
      SameCycle (B.φ n (of 1)) (stepView A B n (z, x.2)) (stepView A B n (z, x'.2))

omit [NeZero m] in
theorem shortRel_equivalence (n : ℕ) : Equivalence (ShortRel A B n) where
  refl x := ⟨SameCycle.refl _ _, fun _ _ => rfl, fun _ _ => SameCycle.refl _ _⟩
  symm := by
    rintro x x' ⟨h1, h2, h3⟩
    exact ⟨h1.symm, fun s hs => (h2 s fun z hz => hs z (h1.symm.trans hz)).symm,
      fun z hz => (h3 z (h1.trans hz)).symm⟩
  trans := by
    rintro x x' x'' ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    exact ⟨h1.trans k1,
      fun s hs => (k2 s fun z hz => hs z (h1.trans hz)).trans (h2 s hs),
      fun z hz => (h3 z hz).trans (k3 z (h1.symm.trans hz))⟩

omit [NeZero m] in
theorem shortRel_act (n : ℕ) (e : FreeGroup Bool) (x : StepX A B n) :
    ShortRel A B n x (stepAct A B n (shortPair e) x) := by
  refine rel_of_gen (φ := (stepAct A B n).comp shortPair) (shortRel_equivalence A B n)
    (fun b x => ?_) e x
  rw [MonoidHom.comp_apply]
  cases b with
  | false =>
    rw [shortPair_false, stepAct_zero]
    exact ⟨⟨1, by rw [zpow_one]⟩, fun _ _ => rfl, fun _ _ => SameCycle.refl _ _⟩
  | true =>
    rw [shortPair_true, stepAct_two]
    refine ⟨SameCycle.refl _ _, fun s hs => ?_, fun z hz => ?_⟩
    · exact update_of_ne (hs x.1 (SameCycle.refl _ _)).symm _ _
    · by_cases hzx : orb (A.φ n) mid z = orb (A.φ n) mid x.1
      · obtain rfl := eq_of_orb_eq A hz hzx
        refine ⟨1, ?_⟩
        rw [zpow_one]
        exact (view_lamp (B.φ n (of 0)) (midClock A n) (orb (A.φ n) mid)
          (B.φ n (of 1)) x).symm
      · have h3 : (lamp (B.φ n (of 0)) (midClock A n) (orb (A.φ n) mid) (B.φ n (of 1)) x).2
            (orb (A.φ n) mid z) = x.2 (orb (A.φ n) mid z) := update_of_ne hzx _ _
        have h4 : stepView A B n (z, (lamp (B.φ n (of 0)) (midClock A n) (orb (A.φ n) mid)
            (B.φ n (of 1)) x).2) = stepView A B n (z, x.2) :=
          congrArg (turn (B.φ n (of 0)) (midClock A n) z) h3
        rw [h4]

theorem shortLamps_inj (n : ℕ) (e : FreeGroup Bool) (x : StepX A B n)
    (h : shortLamps A B n (stepAct A B n (shortPair e) x) = shortLamps A B n x) :
    stepAct A B n (shortPair e) x = x := by
  have : NeZero (m ^ n) := ⟨pow_ne_zero n (NeZero.ne m)⟩
  obtain ⟨h1, h2, h3⟩ := shortRel_act A B n e x
  generalize stepAct A B n (shortPair e) x = x' at h h1 h2 h3
  have hfst : x'.1 = x.1 :=
    eq_of_clock_eq (A.pow_first n) (A.firstClock_step n) h1 (congrArg Prod.snd h)
  refine Prod.ext hfst (funext fun s => ?_)
  by_cases hs : ∀ z, SameCycle (A.φ n (of 0)) x.1 z → orb (A.φ n) mid z ≠ s
  · exact h2 s hs
  · push Not at hs
    obtain ⟨z, hz, rfl⟩ := hs
    have h4 : B.lastClock n (stepView A B n (z, x'.2)) =
        B.lastClock n (stepView A B n (z, x.2)) := by
      have h5 := congrFun (congrArg Prod.fst h) (A.firstClock n z)
      change B.lastClock n (stepView A B n ((A.φ n (of 0) ^
          (A.firstClock n z - A.firstClock n x'.1).val) x'.1, x'.2)) =
        B.lastClock n (stepView A B n ((A.φ n (of 0) ^
          (A.firstClock n z - A.firstClock n x.1).val) x.1, x.2)) at h5
      rwa [hfst, pow_clock_diff (A.pow_first n) (A.firstClock_step n) hz] at h5
    have h6 := eq_of_clock_eq (B.pow_last n) (B.lastClock_step n) (h3 z hz) h4
    exact (turn (B.φ n (of 0)) (midClock A n) z).injective h6

omit [NeZero m] in
theorem mem_mid_iff {c : FreeGroup ℕ} : c ∈ mid ↔ ∃ i : ℤ, of 1 ^ i = c :=
  Subgroup.mem_zpowers_iff

omit [NeZero m] in
theorem stepAct_mid (n : ℕ) (i : ℤ) (x : StepX A B n) :
    stepAct A B n (of 1 ^ i) x = (A.φ n (of 1 ^ i) x.1, x.2) :=
  stepAct_of_low A B (Subgroup.zpow_mem _ (of_mem_low le_rfl) i) x

omit [NeZero m] in
/-- On `A` the words of the second side act as powers of `b_1`. -/
theorem upper_acts_as_mid (n : ℕ) {g : FreeGroup ℕ} (hg : g ∈ upper (above 1) mid) :
    ∃ r : ℤ, A.φ n g = A.φ n (of 1 ^ r) := by
  have h : upper (above 1) mid ≤ (Subgroup.zpowers (A.φ n (of 1))).comap (A.φ n) := by
    refine sup_le ((Subgroup.closure_le _).2 ?_)
      (Subgroup.zpowers_le.2 (Subgroup.mem_zpowers (A.φ n (of 1))))
    rintro _ ⟨i, hi, rfl⟩
    have hi' : 1 < i := by simpa [above] using hi
    change A.φ n (of i) ∈ Subgroup.zpowers (A.φ n (of 1))
    rw [A.junk n i hi']
    exact Subgroup.one_mem _
  obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.1 (h hg)
  exact ⟨r, by rw [map_zpow, hr]⟩

/-- The cover of the short side. -/
noncomputable def shortModel (hm : 2 ≤ m) :
    PairModel m (chainRel m (1 + 1)) shortPair := by
  refine pairCover (X := StepX A B) hm (stepAct A B) (above 1) mid shortPair mid_le
    (fun r hr => chainRel_mem_sides hr) (step_resp A B) ?_ (shortLamps A B)
    (shortLamps_act A B) (shortLamps_inj A B) ?_ ?_ ?_ ?_
  · intro b
    cases b with
    | false => rw [shortPair_false]; exact of_mem_side _ (by simp [above])
    | true => rw [shortPair_true]; exact of_mem_side _ (by simp [above])
  · intro n c hc e x hx
    obtain ⟨i, rfl⟩ := mem_mid_iff.1 hc
    obtain ⟨h1, -, -⟩ := shortRel_act A B n e x
    rw [← hx, stepAct_mid] at h1
    have h2 := A.last_eq_self h1
    rw [stepAct_mid, map_zpow, zpow_eq_one_of_dvd (A.pow_last n) h2, Equiv.Perm.one_apply]
  · intro c hc hc1
    obtain ⟨i, rfl⟩ := mem_mid_iff.1 hc
    have hi : i ≠ 0 := by
      rintro rfl
      exact hc1 (by rw [zpow_zero, map_one])
    filter_upwards [eventually_not_dvd hm hi] with n hn x hx
    rw [stepAct_mid] at hx
    exact hn (A.dvd_last (congrArg Prod.fst hx))
  · intro g hg h
    rw [side_above_false] at hg
    have h1 : ∀ i j : ℤ, chainMk m 1 g ≠ chainMk m 1 (of 1 ^ i * of 0 ^ j) := by
      intro i j hij
      refine h (of 1 ^ i) (Subgroup.zpow_mem_zpowers _ i) j ?_
      rw [map_zpow, shortPair_false]
      exact chainMk_low hg (Subgroup.mul_mem _ (Subgroup.zpow_mem _ (of_mem_low le_rfl) i)
        (Subgroup.zpow_mem _ (of_mem_low (Nat.zero_le 1)) j)) hij
    refine ((A.sep_reverse h1).comp
      fun n => lifts_fst (A.X n) (Orbits (A.φ n) mid → B.X n)).mono' fun n x hx e he => ?_
    obtain ⟨c, hc, hcx⟩ := (orb_eq_iff _).1 he
    obtain ⟨i, rfl⟩ := mem_mid_iff.1 hc
    obtain ⟨⟨p, hp⟩, -, -⟩ := shortRel_act A B n e x
    rw [← hcx, stepAct_mid, stepAct_fst] at hp
    apply hx (-i) p
    rw [map_mul, Equiv.Perm.mul_apply, zpow_neg, map_inv, eq_comm, Equiv.Perm.inv_eq_iff_eq,
      map_zpow (A.φ n) (of 0)]
    exact hp
  · intro g hg h
    obtain ⟨v, rfl⟩ := upper_above_le 1 hg
    have e1 : ∀ i : ℤ, (of 1 : FreeGroup ℕ) ^ i = shift 1 (of 0 ^ i) := fun i => by
      rw [map_zpow, shift_of]
    have e2 : ∀ j : ℤ, (of 2 : FreeGroup ℕ) ^ j = shift 1 (of 1 ^ j) := fun j => by
      rw [map_zpow, shift_of]
    have h1 : ∀ i j : ℤ, chainMk m 1 v ≠ chainMk m 1 (of 0 ^ i * of 1 ^ j) := by
      intro i j hij
      refine h (of 1 ^ i) (Subgroup.zpow_mem_zpowers _ i) j ?_
      rw [map_zpow, shortPair_true, e1, e2, ← map_mul]
      exact chainMk_shift hij
    refine ((B.sep v h1).comp (lifts_stepView A B)).mono' fun n x hx e he => ?_
    obtain ⟨c, hc, hcx⟩ := (orb_eq_iff _).1 he
    obtain ⟨i, rfl⟩ := mem_mid_iff.1 hc
    obtain ⟨r, hr⟩ := upper_acts_as_mid A n hg
    obtain ⟨h2, -, h3⟩ := shortRel_act A B n e x
    have hfst : (stepAct A B n (shortPair e) x).1 = x.1 := by
      have h4 : (stepAct A B n (shortPair e) x).1 = A.φ n (of 1 ^ (i + r)) x.1 := by
        rw [← hcx, stepAct_mid, stepAct_fst, hr, zpow_add, map_mul, Equiv.Perm.mul_apply]
      rw [h4] at h2 ⊢
      rw [map_zpow, zpow_eq_one_of_dvd (A.pow_last n) (A.last_eq_self h2),
        Equiv.Perm.one_apply]
    obtain ⟨q, hq⟩ := h3 x.1 (SameCycle.refl _ _)
    have h5 : stepView A B n (x.1, (stepAct A B n (shortPair e) x).2) =
        stepView A B n (stepAct A B n (shortPair e) x) :=
      congrArg (stepView A B n) (Prod.ext hfst.symm rfl)
    rw [h5, ← hcx, e1, stepView_act, stepView_act] at hq
    apply hx (-i) q
    rw [map_mul, Equiv.Perm.mul_apply, zpow_neg, map_inv, eq_comm, Equiv.Perm.inv_eq_iff_eq,
      map_zpow (B.φ n) (of 1)]
    exact hq

end Short

end HigmanSofic
