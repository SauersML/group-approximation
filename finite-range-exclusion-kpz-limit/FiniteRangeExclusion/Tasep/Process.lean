/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.TasepKernel
public import FiniteRangeExclusion.Growth.Rings.Semigroup

/-!
# The transition probabilities of finitely many TASEP particles

The Markov chain of `m + 1` particles with Poisson clocks has Schütz's transition probabilities.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix
open scoped Nat

namespace FiniteRangeExclusion.Tasep

open Growth

variable {N : ℕ}

open scoped Classical in
/-- Particle `i` jumps one step to the right when its clock rings, if the order is kept. -/
noncomputable def tasepRings (N : ℕ) : Rings (Fin N → ℤ) (Fin N) where
  rate _ := 1
  move i x := if StrictAnti (Function.update x i (x i + 1)) then
    Function.update x i (x i + 1) else x

/-- The indicator of one state. -/
def point (x z : Fin N → ℤ) : ℝ := if z = x then 1 else 0

/-- The probability to be at `x` at time `t`, from `y`. -/
noncomputable def transP (y : Fin N → ℤ) (t : ℝ) (x : Fin N → ℤ) : ℝ :=
  (tasepRings N).semi t (point x) y

theorem tasep_move_strictAnti (i : Fin N) {x : Fin N → ℤ} (hx : StrictAnti x) :
    StrictAnti ((tasepRings N).move i x) := by
  simp only [tasepRings]
  split_ifs with h
  · exact h
  · exact hx

theorem tasep_move_le (i : Fin N) (x : Fin N → ℤ) : x ≤ (tasepRings N).move i x := by
  simp only [tasepRings]
  split_ifs
  · intro k
    rw [Function.update_apply]
    split_ifs with h
    · rw [h]
      exact (lt_add_one _).le
    · exact le_rfl
  · exact le_rfl

theorem tasep_run (l : List (Fin N)) : ∀ {y : Fin N → ℤ}, StrictAnti y →
    StrictAnti ((tasepRings N).run y l) ∧ y ≤ (tasepRings N).run y l := by
  induction l with
  | nil => exact fun hy => ⟨hy, le_rfl⟩
  | cons i l ih =>
    intro y hy
    have h := ih (tasep_move_strictAnti i hy)
    exact ⟨h.1, (tasep_move_le i y).trans h.2⟩

theorem abs_point_le (x z : Fin N → ℤ) : |point x z| ≤ 1 := by
  unfold point
  split_ifs <;> simp

theorem tame_point (x : Fin N → ℤ) : (tasepRings N).Tame (point x) :=
  Rings.tame_of_bounded (abs_point_le x)

theorem weight_nonneg_tasep {t : ℝ} (ht : 0 ≤ t) (l : List (Fin N)) :
    0 ≤ (tasepRings N).weight t l := by
  unfold Rings.weight
  have : 0 ≤ (l.map (tasepRings N).rate).prod := by
    refine List.prod_nonneg fun a ha => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 ha
    exact zero_le_one
  positivity

open scoped Classical in
/-- The generator applied to the indicator of `x`, seen from an ordered state. -/
theorem gen_point {x z : Fin N → ℤ} (hx : StrictAnti x) (hz : StrictAnti z) :
    (tasepRings N).gen (point x) z
      = (∑ i, if StrictAnti (Function.update x i (x i - 1)) then
          point (Function.update x i (x i - 1)) z else 0)
        - ∑ i, if StrictAnti (Function.update x i (x i + 1)) then point x z else 0 := by
  rw [Rings.gen_apply, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hback : ∀ w : Fin N → ℤ, Function.update w i (w i + 1) = x ↔ w = Function.update x i (x i - 1)
      := by
    intro w
    constructor
    · intro h
      subst h
      simp
    · intro h
      subst h
      simp
  change 1 * (point x ((tasepRings N).move i z) - point x z) = _
  rw [one_mul]
  by_cases hfree : StrictAnti (Function.update z i (z i + 1))
  · have hm : (tasepRings N).move i z = Function.update z i (z i + 1) := if_pos hfree
    rw [hm]
    have h1 : point x (Function.update z i (z i + 1))
        = if StrictAnti (Function.update x i (x i - 1)) then
          point (Function.update x i (x i - 1)) z else 0 := by
      unfold point
      by_cases h : z = Function.update x i (x i - 1)
      · rw [if_pos ((hback z).2 h), if_pos (h ▸ hz), if_pos h]
      · rw [if_neg (fun e => h ((hback z).1 e)), if_neg h, ite_self]
    have h2 : point x z = if StrictAnti (Function.update x i (x i + 1)) then point x z else 0 := by
      unfold point
      by_cases h : z = x
      · subst h
        rw [if_pos hfree]
      · rw [if_neg h, ite_self]
    rw [h1, ← h2]
  · have hm : (tasepRings N).move i z = z := if_neg hfree
    rw [hm, sub_self]
    have h1 : (if StrictAnti (Function.update x i (x i - 1)) then
        point (Function.update x i (x i - 1)) z else 0) = 0 := by
      unfold point
      by_cases h : z = Function.update x i (x i - 1)
      · exact absurd (((hback z).2 h).symm ▸ hx) hfree
      · rw [if_neg h, ite_self]
    have h2 : (if StrictAnti (Function.update x i (x i + 1)) then point x z else 0) = 0 := by
      unfold point
      by_cases h : z = x
      · subst h
        rw [if_neg hfree]
      · rw [if_neg h, ite_self]
    rw [h1, h2, sub_self]

theorem summable_weight_mul (y : Fin N → ℤ) (t : ℝ) {f : (Fin N → ℤ) → ℝ} {M : ℝ}
    (hf : ∀ z, |f z| ≤ M) :
    Summable fun l => (tasepRings N).weight t l * f ((tasepRings N).run y l) :=
  (Rings.tame_of_bounded hf : (tasepRings N).Tame f).summable t y

open scoped Classical in
/-- **The forward equation.** -/
theorem hasDerivAt_transP {y x : Fin N → ℤ} (hy : StrictAnti y) (hx : StrictAnti x) (t : ℝ) :
    HasDerivAt (fun s => transP y s x) (forward (transP y t) x) t := by
  refine ((tasepRings N).hasDerivAt_semi (tame_point x) t y).congr_deriv ?_
  set a : Fin N → List (Fin N) → ℝ := fun i l =>
    if StrictAnti (Function.update x i (x i - 1)) then
      (tasepRings N).weight t l * point (Function.update x i (x i - 1)) ((tasepRings N).run y l)
    else 0 with ha
  set b : Fin N → List (Fin N) → ℝ := fun i l =>
    if StrictAnti (Function.update x i (x i + 1)) then
      (tasepRings N).weight t l * point x ((tasepRings N).run y l) else 0 with hb
  have hsa : ∀ i, Summable (a i) := by
    intro i
    simp only [ha]
    split_ifs
    · exact summable_weight_mul y t (abs_point_le _)
    · exact summable_zero
  have hsb : ∀ i, Summable (b i) := by
    intro i
    simp only [hb]
    split_ifs
    · exact summable_weight_mul y t (abs_point_le _)
    · exact summable_zero
  have e : ∀ l, (tasepRings N).weight t l * (tasepRings N).gen (point x) ((tasepRings N).run y l)
      = (∑ i, a i l) - ∑ i, b i l := by
    intro l
    rw [gen_point hx (tasep_run l hy).1, mul_sub, mul_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      simp only [ha]
      split_ifs <;> simp
    · refine sum_congr rfl fun i _ => ?_
      simp only [hb]
      split_ifs <;> simp
  change ∑' l, (tasepRings N).weight t l * (tasepRings N).gen (point x) ((tasepRings N).run y l) = _
  rw [tsum_congr e, Summable.tsum_sub (summable_sum fun i _ => hsa i)
      (summable_sum fun i _ => hsb i), Summable.tsum_finsetSum fun i _ => hsa i,
    Summable.tsum_finsetSum fun i _ => hsb i]
  unfold forward
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    simp only [ha]
    split_ifs
    · rfl
    · exact tsum_zero
  · refine sum_congr rfl fun i _ => ?_
    simp only [hb]
    split_ifs
    · rfl
    · exact tsum_zero

theorem transP_zero (y x : Fin N → ℤ) : transP y 0 x = if y = x then 1 else 0 := by
  unfold transP
  rw [(tasepRings N).semi_zero (tame_point x)]
  rfl

theorem transP_eq_zero_of_last_lt {m : ℕ} {y : Fin (m + 1) → ℤ} (hy : StrictAnti y) (t : ℝ)
    {x : Fin (m + 1) → ℤ} (h : x (Fin.last m) < y (Fin.last m)) : transP y t x = 0 := by
  refine (tsum_congr fun l => ?_).trans tsum_zero
  have hr := (tasep_run l hy).2 (Fin.last m)
  have : (tasepRings (m + 1)).run y l ≠ x := by
    intro e
    rw [e] at hr
    exact absurd h (not_lt.2 hr)
  rw [point, if_neg this, mul_zero]

/-- **Schütz's formula for the Markov chain.** -/
theorem transP_eq_D {m : ℕ} {y x : Fin (m + 1) → ℤ} (hy : StrictAnti y) (hx : StrictAnti x)
    (t : ℝ) : transP y t x = D y t x := by
  classical
  have key : ∀ (n : ℕ) (x : Fin (m + 1) → ℤ), StrictAnti x →
      (∑ i, (x i - y (Fin.last m))).toNat = n → ∀ t, transP y t x - D y t x = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx hn t
      by_cases hlast : x (Fin.last m) < y (Fin.last m)
      · rw [transP_eq_zero_of_last_lt hy t hlast, D_eq_zero_of_last_lt hy t hlast, sub_self]
      have hge : ∀ i, 0 ≤ x i - y (Fin.last m) := by
        intro i
        have := hx.antitone (Fin.le_last i)
        omega
      set c : ℝ := ∑ k : Fin (m + 1),
        if StrictAnti (Function.update x k (x k + 1)) then (1 : ℝ) else 0 with hc
      set E : ℝ → ℝ := fun s => transP y s x - D y s x with hE
      have hder : ∀ s, HasDerivAt E (-c * E s) s := by
        intro s
        have h := (hasDerivAt_transP hy hx s).sub (hasDerivAt_D_forward y s hx)
        refine h.congr_deriv ?_
        have h1 : ∀ k, (if StrictAnti (Function.update x k (x k - 1)) then
              transP y s (Function.update x k (x k - 1)) else 0)
            = if StrictAnti (Function.update x k (x k - 1)) then
              D y s (Function.update x k (x k - 1)) else 0 := by
          intro k
          split_ifs with hs
          swap
          · rfl
          refine sub_eq_zero.1 ?_
          by_cases hl : Function.update x k (x k - 1) (Fin.last m) < y (Fin.last m)
          · rw [transP_eq_zero_of_last_lt hy s hl, D_eq_zero_of_last_lt hy s hl, sub_self]
          refine ih _ ?_ _ hs rfl s
          have hsum : ∑ i, (Function.update x k (x k - 1) i - y (Fin.last m))
              = ∑ i, (x i - y (Fin.last m)) - 1 := by
            have : ∀ i, Function.update x k (x k - 1) i - y (Fin.last m)
                = (x i - y (Fin.last m)) - if i = k then 1 else 0 := by
              intro i
              rw [Function.update_apply]
              split_ifs with h
              · rw [h]
                ring
              · ring
            simp only [this, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
          have hpos : 0 ≤ ∑ i, (Function.update x k (x k - 1) i - y (Fin.last m)) := by
            refine sum_nonneg fun i _ => ?_
            have := hs.antitone (Fin.le_last i)
            omega
          omega
        have h2 : ∀ u : (Fin (m + 1) → ℤ) → ℝ, (∑ k : Fin (m + 1),
            if StrictAnti (Function.update x k (x k + 1)) then u x else 0) = c * u x := by
          intro u
          rw [hc, sum_mul]
          exact sum_congr rfl fun k _ => by split_ifs <;> simp
        unfold forward
        rw [sum_congr rfl fun k _ => h1 k, h2, h2]
        simp only [hE]
        ring
      have hE0 : E 0 = 0 := by
        simp only [hE, transP_zero, D_zero hy hx]
        rw [sub_eq_zero]
        exact if_congr eq_comm rfl rfl
      have hG : ∀ s, HasDerivAt (fun s => Real.exp (c * s) * E s) 0 s := by
        intro s
        have h := (((hasDerivAt_id s).const_mul c).exp).mul (hder s)
        refine h.congr_deriv ?_
        simp only [id_eq]
        ring
      have hconst := is_const_of_deriv_eq_zero (fun s => (hG s).differentiableAt)
        (fun s => (hG s).deriv) t 0
      rw [hE0, mul_zero] at hconst
      exact (mul_eq_zero.1 hconst).resolve_left (Real.exp_ne_zero _)
  exact sub_eq_zero.1 (key _ x hx rfl t)

open scoped Classical in
set_option maxHeartbeats 1600000 in
/-- **The determinantal formula for TASEP.** The probability that for every `k` the particle `k`
is at least `a k` to the right of the start of the last particle. -/
theorem tasep_prob_eq_det {m : ℕ} {y : Fin (m + 1) → ℤ} (hy : StrictAnti y) (a : ℕ → ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    (tasepRings (m + 1)).semi t
        (fun x => if ∀ k : Fin (m + 1), y (Fin.last m) + a k ≤ x k then 1 else 0) y
      = (1 - Kfin a (m + 1) (ftas y t)).det := by
  set S : Set (Fin (m + 1) → ℕ) := {z | StrictAnti z ∧ ∀ k : Fin (m + 1), a k ≤ z k} with hS
  set e : (Fin (m + 1) → ℕ) → Fin (m + 1) → ℤ := fun z k => y (Fin.last m) + z k with he
  have hes : ∀ z, StrictAnti z → StrictAnti (e z) := by
    intro z hz i j hij
    have := hz hij
    simp only [he]
    omega
  set G : (Fin (m + 1) → ℕ) → List (Fin (m + 1)) → ℝ := fun z l =>
    if z ∈ S then (tasepRings (m + 1)).weight t l * point (e z) ((tasepRings (m + 1)).run y l)
    else 0 with hG
  have hG0 : ∀ z l, 0 ≤ G z l := by
    intro z l
    simp only [hG, point]
    split_ifs
    · exact mul_nonneg (weight_nonneg_tasep ht l) zero_le_one
    · rw [mul_zero]
    · exact le_rfl
  have hrow : ∀ l, HasSum (fun z => G z l) ((tasepRings (m + 1)).weight t l *
      if ∀ k : Fin (m + 1), y (Fin.last m) + a k ≤ (tasepRings (m + 1)).run y l k then 1
      else 0) := by
    intro l
    set x := (tasepRings (m + 1)).run y l with hx
    have hxs := (tasep_run l hy).1
    have hxy := (tasep_run l hy).2
    rw [← hx] at hxs hxy
    set z0 : Fin (m + 1) → ℕ := fun k => (x k - y (Fin.last m)).toNat with hz0
    have hge : ∀ k, y (Fin.last m) ≤ x k := fun k =>
      (hy.antitone (Fin.le_last k)).trans (hxy k)
    have hez : e z0 = x := by
      funext k
      have := hge k
      simp only [he, hz0]
      omega
    have hz0s : StrictAnti z0 := by
      intro i j hij
      have h1 := hxs hij
      have h2 := hge j
      simp only [hz0]
      omega
    have huniq : ∀ z, z ≠ z0 → G z l = 0 := by
      intro z hz
      have : x ≠ e z := by
        intro h
        apply hz
        funext k
        have := congrFun h k
        simp only [he] at this
        simp only [hz0]
        omega
      simp only [hG, point, ← hx, if_neg this, mul_zero, ite_self]
    have hval : G z0 l = (tasepRings (m + 1)).weight t l *
        if ∀ k : Fin (m + 1), y (Fin.last m) + a k ≤ x k then 1 else 0 := by
      have hiff : z0 ∈ S ↔ ∀ k : Fin (m + 1), y (Fin.last m) + a k ≤ x k := by
        rw [hS]
        refine ⟨fun h k => ?_, fun h => ⟨hz0s, fun k => ?_⟩⟩
        · have h1 := h.2 k
          have h2 := hge k
          simp only [hz0] at h1
          omega
        · have := h k
          simp only [hz0]
          omega
      simp only [hG, point, ← hx, hez, if_true, mul_one]
      by_cases h : z0 ∈ S
      · rw [if_pos h, if_pos (hiff.1 h), mul_one]
      · rw [if_neg h, if_neg (mt hiff.2 h), mul_zero]
    rw [← hval]
    exact hasSum_single z0 huniq
  have hsum : Summable (Function.uncurry fun l z => G z l) := by
    refine (summable_prod_of_nonneg fun q => hG0 q.2 q.1).2
      ⟨fun l => (hrow l).summable, ?_⟩
    have h := summable_weight_mul y t (f := fun x =>
      if ∀ k : Fin (m + 1), y (Fin.last m) + a k ≤ x k then (1 : ℝ) else 0) (M := 1)
      fun x => by split_ifs <;> simp
    exact h.congr fun l => (hrow l).tsum_eq.symm
  have h1 : (tasepRings (m + 1)).semi t
      (fun x => if ∀ k : Fin (m + 1), y (Fin.last m) + a k ≤ x k then 1 else 0) y
      = ∑' l, ∑' z, G z l := tsum_congr fun l => (hrow l).tsum_eq.symm
  rw [h1, ← hsum.tsum_comm, ← tsum_D_eq_det y t hy a]
  refine tsum_congr fun z => ?_
  by_cases h : z ∈ S
  swap
  · have h' : ¬ (StrictAnti z ∧ ∀ k : Fin (m + 1), a k ≤ z k) := h
    rw [if_neg h']
    simp only [hG, if_neg h]
    exact tsum_zero
  have h' : StrictAnti z ∧ ∀ k : Fin (m + 1), a k ≤ z k := h
  rw [if_pos h']
  simp only [hG, if_pos h]
  exact transP_eq_D hy (hes z h'.1) t

end FiniteRangeExclusion.Tasep
