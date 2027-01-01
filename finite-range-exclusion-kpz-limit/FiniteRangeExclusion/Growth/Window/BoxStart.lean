/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Exact.BoxWindow
public import FiniteRangeExclusion.Growth.Variance.Exchange
public import FiniteRangeExclusion.Growth.Variance.Steps
public import FiniteRangeExclusion.Growth.Window.NearZero

/-!
# The start in a box and on a ring, with the height at `0` summed

* `box_start`: let `E` be a function of the heights in `[-L, L]` that is not negative and vanishes if the
  height at `0` is larger than `D`, up or down.  In a box that contains `[-L, L]` the sum of `E` over all
  starts is exactly `limitMean L D E`, the limit on large rings (`near_mean`).
* `box_heights`, `ring_heights`: sums over all starts of a function of the height at `0` only.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Window

open Line (Sees)

/-! ### Fair steps near `0` -/

/-- **The start in the box near `0`**: independent fair steps. -/
theorem cornerMean_sees {L L' : ℕ} (hL : L ≤ L' + 1) {E : Front → ℝ}
    (hE : Sees (Icc (-(L : ℤ)) L) E) (u : ℤ) :
    cornerMean (L' + 1) 0 0 (fun h ↦ E (h.shift u)) =
      ∑ Q ∈ (Ico (-(L : ℤ)) L).powerset, (1 / 2) ^ (2 * L) * readOff L E (2 * u, Q) := by
  obtain ⟨place, hp⟩ : ∃ place : ℕ → ℤ, ∀ i, place i = (i : ℤ) - L := ⟨_, fun _ ↦ rfl⟩
  have inj : Function.Injective place := fun a b e ↦ by
    rw [hp, hp] at e
    omega
  have range_eq : Ico (-(L : ℤ)) L = (range (2 * L)).image place := by
    ext x
    rw [mem_image, mem_Ico]
    constructor
    · intro h
      exact ⟨(x + L).toNat, mem_range.2 (by omega), by rw [hp]; omega⟩
    · rintro ⟨i, hi, rfl⟩
      have h1 := mem_range.1 hi
      rw [hp]
      omega
  have step : ∀ (A : Finset ℕ) (i : ℕ), i < 2 * L →
      ((Exact.frontOf L' A).shift u (place i + 1) = (Exact.frontOf L' A).shift u (place i) + 1 ↔
        L' + 1 - L + i ∈ A) := by
    intro A i hi
    have k := Exact.frontOf_step (L := L') A (k := L' + 1 - L + i) (by omega)
    have e : ((L' + 1 - L + i : ℕ) : ℤ) - ((L' + 1 : ℕ) : ℤ) = place i := by
      rw [hp]
      omega
    rw [e] at k
    rw [Front.shift_apply, Front.shift_apply, k]
    by_cases hA : L' + 1 - L + i ∈ A
    · rw [if_pos hA]
      exact ⟨fun _ ↦ hA, fun _ ↦ by ring⟩
    · rw [if_neg hA]
      exact ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h hA⟩
  have codes : ∀ A : Finset ℕ, code L ((Exact.frontOf L' A).shift u) =
      (2 * u, ({i ∈ range (2 * L) | L' + 1 - L + i ∈ A} : Finset ℕ).image place) := by
    intro A
    have h0 : Exact.frontOf L' A 0 = 0 := Corner.cornerFront_zero L' _
    have h1 : (Exact.frontOf L' A).shift u 0 = 2 * u := by
      rw [Front.shift_apply, h0, zero_add]
    refine Prod.ext h1 ?_
    change upsIn L ((Exact.frontOf L' A).shift u) = _
    ext x
    unfold upsIn
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨a, b⟩
      rw [range_eq] at a
      obtain ⟨i, hi, rfl⟩ := mem_image.1 a
      exact ⟨i, mem_filter.2 ⟨hi, (step A i (mem_range.1 hi)).1 b⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨h2, h3⟩ := mem_filter.1 hi
      refine ⟨?_, (step A i (mem_range.1 h2)).2 h3⟩
      rw [range_eq]
      exact mem_image_of_mem _ h2
  have e1 := Variance.cornerMean_eq_coin (L := L') 0 0 (f := fun h ↦ E (h.shift u))
    (G := fun A ↦ readOff L E
      (2 * u, ({i ∈ range (2 * L) | L' + 1 - L + i ∈ A} : Finset ℕ).image place)) fun σ ↦ by
    have h1 : E ((Corner.cornerFront L' σ).shift u) = readOff L E (2 * u,
        ({i ∈ range (2 * L) | L' + 1 - L + i ∈ Variance.upSet σ} : Finset ℕ).image place) := by
      rw [Exact.cornerFront_eq, ← codes (Variance.upSet σ), readOff_code hE]
    exact h1
  have e2 : Variance.split (L' + 1) (stepUp 0) (stepUp 0) = fun _ ↦ 1 / 2 := by
    funext k
    rw [Exact.stepUp_zero, Variance.split, ite_self]
  refine e1.trans ?_
  rw [e2]
  refine (Exact.coin_window (a := L' + 1 - L) (n := 2 * L) (m := 2 * (L' + 1)) (by omega) (1 / 2)
    fun B ↦ readOff L E (2 * u, B.image place)).trans ?_
  rw [Variance.coin_eq_sum, range_eq, powerset_image, sum_image (image_injective inj).injOn]
  refine sum_congr rfl fun B _ ↦ ?_
  have e3 : ∏ k ∈ range (2 * L), (if k ∈ B then (1 / 2 : ℝ) else 1 - 1 / 2) = (1 / 2) ^ (2 * L) := by
    have e4 : ∀ k ∈ range (2 * L), (if k ∈ B then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 := by
      intro k _
      split_ifs <;> norm_num
    rw [prod_congr rfl e4, prod_const, card_range]
  exact congrArg (· * readOff L E (2 * u, B.image place)) e3

theorem readOff_eq_zero {L D : ℕ} {E : Front → ℝ} (hD : ∀ f : Front, (D : ℤ) < |f 0| → E f = 0)
    {v : ℤ} (hv : (D : ℤ) < |v|) (Q : Finset ℤ) : readOff L E (v, Q) = 0 := by
  by_cases e : ∃ f : Front, code L f = (v, Q)
  · have h1 : readOff L E (v, Q) = E e.choose := dif_pos e
    have h2 : e.choose 0 = v := congrArg Prod.fst e.choose_spec
    rw [h1]
    exact hD _ (by rwa [h2])
  · exact dif_neg e

/-- A sum over the even numbers. -/
theorem hasSum_even {φ : ℤ → ℝ} {s : ℝ} :
    HasSum (fun u : ℤ ↦ φ (2 * u)) s ↔ HasSum (fun v : ℤ ↦ if Even v then φ v else 0) s := by
  have inj : Function.Injective fun u : ℤ ↦ 2 * u := fun a b e ↦ by
    have e' : 2 * a = 2 * b := e
    omega
  have h0 : ∀ v ∉ Set.range (fun u : ℤ ↦ 2 * u), (if Even v then φ v else 0) = 0 := by
    intro v hv
    refine if_neg fun h ↦ hv ?_
    obtain ⟨u, hu⟩ := h.two_dvd
    exact ⟨u, hu.symm⟩
  have h1 := inj.hasSum_iff (a := s) h0
  have e : ((fun v : ℤ ↦ if Even v then φ v else 0) ∘ fun u : ℤ ↦ 2 * u) = fun u : ℤ ↦ φ (2 * u) :=
    funext fun u ↦ if_pos (even_two_mul u)
  rwa [e] at h1

/-- **All starts in the box, for a function of the heights near `0`.** -/
theorem box_start {L D L' : ℕ} (hL : L ≤ L' + 1) {E : Front → ℝ}
    (hE : Sees (Icc (-(L : ℤ)) L) E) (h0 : ∀ f, 0 ≤ E f)
    (hD : ∀ f : Front, (D : ℤ) < |f 0| → E f = 0) :
    HasSum (fun h ↦ boxWeight (L' + 1) 0 0 h * E h) (limitMean L D E) := by
  obtain ⟨W, hW⟩ : ∃ W : ℤ → ℝ, ∀ v, W v =
      ∑ Q ∈ (Ico (-(L : ℤ)) L).powerset, (1 / 2) ^ (2 * L) * readOff L E (v, Q) := ⟨_, fun _ ↦ rfl⟩
  have h1 : limitMean L D E = ∑ v ∈ Icc (-(D : ℤ)) D, if Even v then W v else 0 := by
    rw [limitMean, sum_product]
    refine sum_congr rfl fun v _ ↦ ?_
    by_cases hv : Even v
    · rw [if_pos hv, hW]
      exact sum_congr rfl fun Q _ ↦ by rw [if_pos hv]
    · rw [if_neg hv]
      exact sum_eq_zero fun Q _ ↦ by rw [if_neg hv, zero_mul]
  have h2 : HasSum (fun v : ℤ ↦ if Even v then W v else 0) (limitMean L D E) := by
    rw [h1]
    refine hasSum_sum_of_ne_finset_zero fun v hv ↦ ?_
    have h3 : (D : ℤ) < |v| := by
      by_contra h4
      exact hv (mem_Icc.2 (abs_le.1 (not_lt.1 h4)))
    have h5 : W v = 0 := by
      rw [hW]
      exact sum_eq_zero fun Q _ ↦ by rw [readOff_eq_zero hD h3, mul_zero]
    rw [h5, ite_self]
  refine hasSum_fronts h0 ?_
  have e : (fun u : ℤ ↦ cornerMean (L' + 1) 0 0 fun h ↦ E (h.shift u)) = fun u ↦ W (2 * u) :=
    funext fun u ↦ (cornerMean_sees hL hE u).trans (hW (2 * u)).symm
  rw [e]
  exact hasSum_even.2 h2

/-! ### Functions of the height at `0` only -/

/-- **All starts in the box, for a function of the height at `0`.** -/
theorem box_heights (L : ℕ) {φ : ℤ → ℝ} (h0 : ∀ v, 0 ≤ φ v) {s : ℝ}
    (hs : HasSum (fun v : ℤ ↦ if Even v then φ v else 0) s) :
    HasSum (fun h : Front ↦ boxWeight (L + 1) 0 0 h * φ (h 0)) s := by
  refine hasSum_fronts (fun h ↦ h0 (h 0)) ?_
  have e : (fun u : ℤ ↦ cornerMean (L + 1) 0 0 fun h ↦ φ (h.shift u 0)) = fun u ↦ φ (2 * u) := by
    funext u
    refine (flat_congr (g := fun _ ↦ φ (2 * u)) fun h hh ↦ ?_).trans (flat_const L _)
    rw [Front.shift_apply, hh, zero_add]
  rw [e]
  exact hasSum_even.2 hs

/-- **All closed paths, for a function of the height at `0`.** -/
theorem ring_heights {N : ℕ} [NeZero N] (he : Even N) {φ : ℤ → ℝ} (h0 : ∀ v, 0 ≤ φ v) {s : ℝ}
    (hs : HasSum (fun v : ℤ ↦ if Even v then φ v else 0) s) :
    HasSum (fun h : RingHeight N ↦ φ (h.1 0)) (shapes N * s) := by
  obtain ⟨M, hM⟩ := he
  have hM' : N = 2 * M := by omega
  refine hasSum_swap (f := fun (v : ℤ) (h : RingHeight N) ↦ if h.1 0 = v then φ v else 0)
    (fun v h ↦ ?_) (fun v ↦ ?_) (hs.mul_left (shapes N)) fun h ↦ ?_
  · split_ifs
    · exact h0 v
    · exact le_rfl
  · have fin : {h : RingHeight N | h.1 0 = v}.Finite :=
      (finite_heights (N := N) |v|).subset fun h hh ↦ le_of_eq (congrArg abs hh)
    have c1 : Nat.card {h : RingHeight N // h.1 0 = v} = #fin.toFinset :=
      Nat.subtype_card _ fun h ↦ fin.mem_toFinset
    have c : (#fin.toFinset : ℝ) * φ v = shapes N * if Even v then φ v else 0 := by
      rw [← c1]
      by_cases hv : Even v
      · rw [card_height hv hM', if_pos hv, shapes_eq hM']
      · rw [card_odd hv _ fun _ e ↦ e, if_neg hv, Nat.cast_zero, zero_mul, mul_zero]
    have e : ∑ h ∈ fin.toFinset, (if h.1 0 = v then φ v else 0) = (#fin.toFinset : ℝ) * φ v := by
      have e1 : ∀ h ∈ fin.toFinset, (if h.1 0 = v then φ v else 0) = φ v := fun h hh ↦ by
        have h1 : h.1 0 = v := fin.mem_toFinset.1 hh
        rw [if_pos h1]
      rw [sum_congr rfl e1, sum_const, nsmul_eq_mul]
    have main : HasSum (fun h : RingHeight N ↦ if h.1 0 = v then φ v else 0)
        (shapes N * if Even v then φ v else 0) := by
      rw [← c, ← e]
      exact hasSum_sum_of_ne_finset_zero fun h hh ↦ if_neg fun a ↦ hh (fin.mem_toFinset.2 a)
    exact main
  · have h1 : HasSum (fun v : ℤ ↦ if h.1 0 = v then φ v else 0)
        (if h.1 0 = h.1 0 then φ (h.1 0) else 0) :=
      hasSum_single (h.1 0) fun v hv ↦ if_neg (Ne.symm hv)
    rwa [if_pos rfl] at h1

/-- What the heights above `0` weigh, with an exponential weight. -/
theorem exists_high_sum : ∃ s : ℝ, 0 ≤ s ∧
    HasSum (fun v : ℤ ↦ if Even v then (if 0 < v then Real.exp (-(v : ℝ) / 2) else 0) else 0) s := by
  have h0 : ∀ v : ℤ, 0 ≤ if Even v then (if 0 < v then Real.exp (-(v : ℝ) / 2) else 0) else 0 := by
    intro v
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
    · exact le_rfl
  have h1 : Summable fun v : ℤ ↦
      if Even v then (if 0 < v then Real.exp (-(v : ℝ) / 2) else 0) else 0 := by
    refine (Nat.cast_injective (R := ℤ)).summable_iff (fun v hv ↦ ?_) |>.1 ?_
    · have h2 : ¬ 0 < v := fun h3 ↦ hv ⟨v.toNat, Int.toNat_of_nonneg h3.le⟩
      rw [if_neg h2, ite_self]
    · have hr : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
      refine Summable.of_nonneg_of_le (fun n ↦ h0 (n : ℤ)) (fun n ↦ ?_)
        (summable_geometric_of_lt_one (Real.exp_pos (-1 / 2)).le hr)
      have h2 : Real.exp (-1 / 2) ^ n = Real.exp (-(((n : ℕ) : ℤ) : ℝ) / 2) := by
        rw [← Real.exp_nat_mul, Int.cast_natCast]
        congr 1
        ring
      change (if Even (n : ℤ) then (if 0 < (n : ℤ) then Real.exp (-(((n : ℕ) : ℤ) : ℝ) / 2) else 0)
        else 0) ≤ Real.exp (-1 / 2) ^ n
      rw [h2]
      split_ifs
      · exact le_rfl
      · exact (Real.exp_pos _).le
      · exact (Real.exp_pos _).le
  exact ⟨_, tsum_nonneg h0, h1.hasSum⟩

end FiniteRangeExclusion.Growth.Window
