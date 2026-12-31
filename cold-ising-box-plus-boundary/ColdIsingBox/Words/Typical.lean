/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Words.Regular

/-!
# The true step

Estimate (9) of section 6 of the paper on surfaces, the cost of conditioning on the end point,
and the variance under the true law with all assumptions on the typical words proved.

* `Kinds.sum_bad_le` (estimate (9)): the words which are not regular have small weight, also
  with the density `rho`.
* `Kinds.free_mass_ge`: **the cost of conditioning on the end point** is polynomial.  The paper
  uses the local limit theorem; here the defects are symmetric and a word of duration `T` with a
  given end is made of two halves, so Cauchy-Schwarz suffices.
* `Kinds.variance_regular_le`: the variance under the true law of the words.

The caller (P7) supplies the symmetry of the kinds of defects (`Kinds.Symm`) and the two bounds
on `rho`, by the costs `Kinds.cost1` of the two halves of the word, the second one read backwards.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov

namespace ColdIsing.Words

attribute [local instance 2000] sumBEq optionBEq

namespace Kinds

variable {A : Type*} [Fintype A] [DecidableEq A] (K : Kinds A)

/-! ## 1. Regular words and halves of words -/

/-- No beginning at a middle time is fast. -/
def NoFast (w : List (Bool ⊕ A)) : Prop :=
  ∀ j, K.l₁ ≤ 2 * K.wdur (w.take j) → 2 * K.wdur (w.take j) ≤ K.T + 4 * K.l + 2 →
    ¬K.Fast (w.take j)

/-- The letters of the first stretch of time have a small total size. -/
def Light (w : List (Bool ⊕ A)) : Prop :=
  ∀ j, K.wdur (w.take j) ≤ 2 * K.l₁ + 2 * K.l + 1 → K.zsum (w.take j) ≤ 5 * K.l₁

/-- **Regular words**: the typical words of the paper. -/
def Regular (w : List (Bool ⊕ A)) : Prop :=
  K.NoFast w ∧ K.NoFast w.reverse ∧ K.Light w ∧ K.Light w.reverse

/-- A beginning of about half of the duration. -/
def Win (u : List (Bool ⊕ A)) : Prop :=
  K.T ≤ 2 * K.wdur u + 8 * K.l + 4 ∧ 2 * K.wdur u ≤ K.T + 8 * K.l + 4

/-- The cost of the two parts of a word, each from its own end. -/
noncomputable def cost2 (κ : ℕ) (u v : List (Bool ⊕ A)) : ℝ :=
  K.cost1 κ u + K.cost1 κ v.reverse

open scoped Classical in
/-- The number of letters up to the first time `t` with `c ≤ 2 t`. -/
noncomputable def cutT (c : ℕ) (w : List (Bool ⊕ A)) : ℕ :=
  if h : ∃ j, c ≤ 2 * K.wdur (w.take j) then Nat.find h else 0

/-- The beginning up to that time. -/
noncomputable def half (c : ℕ) (w : List (Bool ⊕ A)) : List (Bool ⊕ A) := w.take (K.cutT c w)

variable {K} (h : K.Good)
include h

theorem half_spec {c : ℕ} {w : List (Bool ⊕ A)} (hw : c ≤ 2 * K.wdur w) :
    c ≤ 2 * K.wdur (K.half c w) ∧ 2 * K.wdur (K.half c w) ≤ c + 4 * K.l + 2 ∧
      K.cutT c w ≤ w.length ∧ ∀ j, c ≤ 2 * K.wdur (w.take j) → K.cutT c w ≤ j := by
  classical
  have ex : ∃ j, c ≤ 2 * K.wdur (w.take j) := ⟨w.length, by rwa [List.take_length]⟩
  have e : K.cutT c w = Nat.find ex := dif_pos ex
  unfold half
  rw [e]
  refine ⟨Nat.find_spec ex, ?_, Nat.find_min' ex (by rwa [List.take_length]),
    fun j hj ↦ Nat.find_min' ex hj⟩
  rcases Nat.eq_zero_or_pos (Nat.find ex) with z | z
  · rw [z]
    simp [wdur]
  obtain ⟨j, hj⟩ : ∃ j, Nat.find ex = j + 1 := ⟨Nat.find ex - 1, by omega⟩
  have low := Nat.find_min ex (show j < Nat.find ex by omega)
  rw [hj]
  rcases lt_or_ge j w.length with l | l
  · rw [List.take_succ_eq_append_getElem l, wdur_append]
    have d : K.wdur [w[j]] = K.dur w[j] := by simp [wdur]
    have := dur_le h w[j]
    omega
  · rw [List.take_of_length_le (by omega)]
    rw [List.take_of_length_le l] at low
    exact absurd hw low

/-- A beginning that is not longer in time lies in the half. -/
theorem prefix_half {c : ℕ} {w : List (Bool ⊕ A)} (hw : c ≤ 2 * K.wdur w) {j : ℕ}
    (hj : 2 * K.wdur (w.take j) ≤ c) : w.take j <+: K.half c w := by
  obtain ⟨a, -, -, d⟩ := half_spec h hw
  rcases le_or_gt j (K.cutT c w) with q | q
  · have e : w.take j = (K.half c w).take j := by
      unfold half
      rw [List.take_take, Nat.min_eq_left q]
    rw [e]
    exact List.take_prefix _ _
  · have m := K.wdur_take_mono w q.le
    have p : K.half c w <+: w.take j := by
      have e : K.half c w = (w.take j).take (K.cutT c w) := by
        unfold half
        rw [List.take_take, Nat.min_eq_left q.le]
      rw [e]
      exact List.take_prefix _ _
    unfold half at a p ⊢
    have e := eq_of_prefix_of_wdur h p (by omega)
    rw [e]

theorem half_prefix_free {c : ℕ} {a b : List (Bool ⊕ A)} (ha : c ≤ 2 * K.wdur a)
    (hb : c ≤ 2 * K.wdur b) (p : K.half c a <+: K.half c b) : K.half c a = K.half c b := by
  have p' : K.half c a <+: b := p.trans (List.take_prefix _ _)
  have e : K.half c a = b.take (K.half c a).length := List.prefix_iff_eq_take.1 p'
  have q := (half_spec h hb).2.2.2 (K.half c a).length (by
    rw [← e]
    exact (half_spec h ha).1)
  refine p.eq_of_length_le ?_
  have : (K.half c b).length ≤ K.cutT c b := by
    unfold half
    rw [List.length_take]
    exact min_le_left _ _
  exact this.trans q

/-! ## 2. Estimate (9) -/

/-- Beginnings with a large total size at an early time are very rare. -/
theorem sum_heavy_le (hl : 100 * (K.l + 1) ≤ K.l₁) (S : Finset (List (Bool ⊕ A)))
    (hS : ∀ v ∈ S, ∀ w ∈ S, v <+: w → v = w) (hb : ∀ u ∈ S, ¬K.Light u) :
    ∑ u ∈ S, K.wwt u ≤ Real.exp (-(K.l₁ : ℝ) / 2) := by
  classical
  have ex : ∀ u : List (Bool ⊕ A), ∃ j, ¬K.Light u →
      K.wdur (u.take j) ≤ 2 * K.l₁ + 2 * K.l + 1 ∧ 5 * K.l₁ < K.zsum (u.take j) := by
    intro u
    by_cases c : K.Light u
    · exact ⟨0, fun d ↦ absurd c d⟩
    · unfold Light at c
      simp only [not_forall, not_le, exists_prop] at c
      obtain ⟨j, hj⟩ := c
      exact ⟨j, fun _ ↦ hj⟩
  set n : List (Bool ⊕ A) → ℕ := fun u ↦ Nat.find (ex u) with hn
  set V := S.image fun u ↦ u.take (n u) with hV
  have props : ∀ v ∈ V, K.wdur v ≤ 2 * K.l₁ + 2 * K.l + 1 ∧ 5 * K.l₁ < K.zsum v := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
    exact Nat.find_spec (ex u) (hb u hu)
  have minimal : ∀ u ∈ S, ∀ j, 5 * K.l₁ < K.zsum (u.take j) → (u.take (n u)).length ≤ j := by
    intro u hu j hj
    refine (List.length_take_le _ _).trans ?_
    by_contra c
    have c' : j < n u := not_le.1 c
    have spec := Nat.find_spec (ex u) (hb u hu)
    have m := K.wdur_take_mono u c'.le
    exact Nat.find_min (ex u) c' fun _ ↦ ⟨m.trans spec.1, hj⟩
  have Vfree : ∀ v ∈ V, ∀ w ∈ V, v <+: w → v = w := by
    intro v hv w hw p
    obtain ⟨u, -, hw'⟩ := mem_image.1 hw
    obtain ⟨u', hu, hv'⟩ := mem_image.1 hv
    have u0 : u' ∈ S := hu
    obtain ⟨u1, hu1, e1⟩ := mem_image.1 hw
    have p1 : v <+: u1 := p.trans (e1 ▸ List.take_prefix _ _)
    have e : v = u1.take v.length := List.prefix_iff_eq_take.1 p1
    have q := minimal u1 hu1 v.length (e ▸ (props v hv).2)
    rw [e1] at q
    exact p.eq_of_length_le q
  have step := sum_split_le S hS n (fun u ↦ K.wwt u) (fun v ↦ K.wwt v) (fun _ x ↦ K.wwt x)
    (fun v _ ↦ wwt_nonneg h v) (fun u _ ↦ by
      rw [← wwt_append, List.take_append_drop]) 1 (fun v _ T hT _ ↦
      kraft (q := K.wt) (wt_nonneg h) (sum_wt (K := K)).le T hT)
  rw [one_mul] at step
  refine step.trans ?_
  set q : Bool ⊕ A → ℝ := fun x ↦ K.wt x * Real.exp (K.sz x - 2 * K.dur x) with hq
  have total : ∑ x, q x ≤ 1 := by
    have signs : ∀ b : Bool, q (.inl b) = K.P * Real.exp (-1) := by
      intro b
      rw [hq]
      simp only [wt, sz, dur]
      norm_num
    have defects : ∑ a : A, q (.inr a) ≤ 1 / 1000 := by
      refine sum_p_exp_le h (c := fun a ↦ (K.w a : ℝ) - 2 * K.t a) fun a ↦ ?_
      have t0 : (0 : ℝ) ≤ (K.t a : ℝ) := Nat.cast_nonneg _
      have w0 : (0 : ℝ) ≤ (K.w a : ℝ) := Nat.cast_nonneg _
      linarith
    have e : Real.exp (-1) ≤ 1 / 2 := by
      have := Real.exp_neg_one_lt_d9
      norm_num at this ⊢
      linarith
    have P2 := (P_close h).2
    have pa := mul_le_mul P2 e (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Fintype.sum_sum_type, Fintype.sum_bool, signs, signs]
    linarith
  have kr := kraft (q := q) (fun x ↦ mul_nonneg (wt_nonneg h x) (Real.exp_pos _).le) total V Vfree
  have prod : ∀ w : List (Bool ⊕ A),
      (w.map q).prod = K.wwt w * Real.exp (K.zsum w - 2 * K.wdur w) := by
    intro w
    induction w with
    | nil => simp [wwt, wdur, zsum]
    | cons x w ih =>
      have a : K.wwt (x :: w) = K.wt x * K.wwt w := by simp [wwt]
      have c : K.wdur (x :: w) = K.dur x + K.wdur w := by simp [wdur]
      have d : K.zsum (x :: w) = K.sz x + K.zsum w := by simp [zsum]
      rw [List.map_cons, List.prod_cons, ih, a, c, d]
      have e : Real.exp (((K.sz x + K.zsum w : ℕ) : ℝ) - 2 * ((K.dur x + K.wdur w : ℕ) : ℝ)) =
          Real.exp (K.sz x - 2 * K.dur x) * Real.exp (K.zsum w - 2 * K.wdur w) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [e, hq]
      ring
  have each : ∀ v ∈ V, K.wwt v ≤ Real.exp (-(K.l₁ : ℝ) / 2) * (v.map q).prod := by
    intro v hv
    obtain ⟨d, z⟩ := props v hv
    rw [prod, ← mul_assoc, mul_comm (Real.exp _) (K.wwt v), mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_right (wwt_nonneg h v) (Real.one_le_exp ?_)
    have z' : 5 * (K.l₁ : ℝ) ≤ K.zsum v := by exact_mod_cast z.le
    have d' : (K.wdur v : ℝ) ≤ 2 * K.l₁ + 2 * K.l + 1 := by exact_mod_cast d
    have l' : 100 * ((K.l : ℝ) + 1) ≤ K.l₁ := by exact_mod_cast hl
    have l0 : (0 : ℝ) ≤ K.l := Nat.cast_nonneg _
    linarith
  refine (sum_le_sum each).trans ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (Real.exp_pos _).le kr

/-- **Estimate (9)**, one side: the words with a fast middle beginning or a heavy first stretch,
with a density bounded by the costs of the two halves. -/
theorem sum_bad_side_le (κ : ℕ) {ε C0 : ℝ} (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1 / 10000)
    (εκ : ε * (κ + 66) ≤ 1 / 8) (hl : 100 * (K.l + 1) ≤ K.l₁) (hT : 8 * K.l₁ ≤ K.T)
    {ρ : List (Bool ⊕ A) → ℝ}
    (hup : ∀ u v, u ++ v ∈ K.full → K.Win u → ρ (u ++ v) ≤ Real.exp (C0 + ε * K.cost2 κ u v))
    (S : Finset (List (Bool ⊕ A))) (hS : ∀ w ∈ S, w ∈ K.full ∧ (¬K.NoFast w ∨ ¬K.Light w)) :
    ∑ w ∈ S, K.wwt w * ρ w ≤ 3000 * Real.exp (C0 - K.l₁ / 20) := by
  classical
  set c := K.T + 4 * K.l + 2 with hc
  have Tl := h.T_large
  have ll := h.l_le
  have long : ∀ w ∈ S, c ≤ 2 * K.wdur w := by
    intro w hw
    rw [((mem_full h).1 (hS w hw).1).1]
    omega
  have Sfree : ∀ v ∈ S, ∀ w ∈ S, v <+: w → v = w := fun v hv w hw p ↦
    eq_of_prefix_of_wdur h p
      (((mem_full h).1 (hS v hv).1).1.trans ((mem_full h).1 (hS w hw).1).1.symm)
  set U := S.image fun w ↦ w.take (K.cutT c w) with hU
  set bad : List (Bool ⊕ A) → Prop := fun u ↦ K.l₁ ≤ 2 * K.wdur (K.head u) ∨ ¬K.Light u with hbad
  set a1 : List (Bool ⊕ A) → ℝ := fun u ↦ K.wwt u * Real.exp (ε * K.cost1 κ u) with ha1
  have a10 : ∀ u, 0 ≤ a1 u := fun u ↦ mul_nonneg (wwt_nonneg h u) (Real.exp_pos _).le
  -- the halves of the bad words are bad
  have Ubad : ∀ u ∈ U, bad u := by
    intro u hu
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hu
    change bad (K.half c w)
    have ins : ∀ j, 2 * K.wdur (w.take j) ≤ c →
        w.take j = (K.half c w).take (w.take j).length ∧ (w.take j).length ≤ (K.half c w).length := by
      intro j hj
      have p := prefix_half h (long w hw) hj
      exact ⟨List.prefix_iff_eq_take.1 p, p.length_le⟩
    rcases (hS w hw).2 with b | b
    · left
      unfold NoFast at b
      simp only [not_forall, not_not, exists_prop] at b
      obtain ⟨j, j1, j2, j3⟩ := b
      obtain ⟨e, le⟩ := ins j j2
      have m := K.le_lastFast le (e ▸ j3)
      have mono := K.wdur_take_mono (K.half c w) m
      rw [← e] at mono
      unfold head
      omega
    · right
      intro light
      unfold Light at b
      simp only [not_forall, not_le, exists_prop] at b
      obtain ⟨j, j1, j2⟩ := b
      obtain ⟨e, -⟩ := ins j (by omega)
      have := light (w.take j).length (e ▸ j1)
      rw [← e] at this
      omega
  have split := sum_split_le S Sfree (K.cutT c) (fun w ↦ K.wwt w * ρ w) a1
    (fun _ x ↦ Real.exp C0 * (K.wwt x.reverse * Real.exp (ε * K.cost1 κ x.reverse)))
    (fun v _ ↦ a10 v) (by
      intro w hw
      have full := (hS w hw).1
      have e := List.take_append_drop (K.cutT c w) w
      have win : K.Win (w.take (K.cutT c w)) := by
        obtain ⟨p, q, -⟩ := half_spec h (long w hw)
        unfold half at p q
        exact ⟨by omega, by omega⟩
      have r := hup _ _ (e.symm ▸ full) win
      rw [e] at r
      have m := mul_le_mul_of_nonneg_left r (wwt_nonneg h w)
      refine m.trans_eq ?_
      have ww : K.wwt w = K.wwt (w.take (K.cutT c w)) * K.wwt (w.drop (K.cutT c w)) := by
        rw [← wwt_append, e]
      rw [ha1]
      dsimp only
      unfold cost2
      rw [ww, K.wwt_reverse, Real.exp_add, mul_add, Real.exp_add]
      ring) (Real.exp C0 * 50) (by
      intro v _ X _ hX
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have inj : Set.InjOn (List.reverse : List (Bool ⊕ A) → _) X :=
        fun _ _ _ _ e ↦ List.reverse_injective e
      rw [← sum_image (f := fun y ↦ K.wwt y * Real.exp (ε * K.cost1 κ y)) inj]
      have dur : ∀ y ∈ X.image List.reverse, K.wdur y = K.T - K.wdur v := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
        have := ((mem_full h).1 (hS _ (hX x hx)).1).1
        rw [wdur_append] at this
        rw [wdur_reverse]
        omega
      have r := sum_cost1_le h κ ε0 (by linarith) (by linarith) 0 (X.image List.reverse)
        (fun a ha b hb p ↦ eq_of_prefix_of_wdur h p ((dur a ha).trans (dur b hb).symm))
        (fun _ _ ↦ Nat.zero_le _)
      simpa using r)
  refine split.trans ?_
  have Ufree : ∀ a ∈ U, ∀ b ∈ U, a <+: b → a = b := by
    intro a ha b hb p
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
    exact half_prefix_free h (long x hx) (long y hy) p
  have l0 : (0 : ℝ) ≤ K.l₁ := Nat.cast_nonneg _
  have fast : ∑ u ∈ U with K.l₁ ≤ 2 * K.wdur (K.head u), a1 u ≤
      50 * Real.exp (-(K.l₁ : ℝ) / 20) := by
    have r := sum_cost1_le h κ ε0 (by linarith) (by linarith) ((K.l₁ + 1) / 2)
      (U.filter fun u ↦ K.l₁ ≤ 2 * K.wdur (K.head u))
      (fun a ha b hb p ↦ Ufree a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 p)
      (fun u hu ↦ by
        have := (mem_filter.1 hu).2
        omega)
    refine r.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
    have : (K.l₁ : ℝ) ≤ 2 * (((K.l₁ + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show K.l₁ ≤ 2 * ((K.l₁ + 1) / 2) by omega)
    linarith
  have heavy : ∑ u ∈ U with ¬K.Light u, a1 u ≤ 8 * Real.exp (-(K.l₁ : ℝ) / 20) := by
    set X := U.filter fun u ↦ ¬K.Light u with hX
    have Xfree : ∀ a ∈ X, ∀ b ∈ X, a <+: b → a = b :=
      fun a ha b hb p ↦ Ufree a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 p
    have mass := sum_heavy_le h hl X Xfree fun u hu ↦ (mem_filter.1 hu).2
    have sq : ∑ u ∈ X, K.wwt u * Real.exp (2 * ε * K.cost1 κ u) ≤ 50 := by
      have r := sum_cost1_le h κ (ε := 2 * ε) (by linarith) (by linarith) (by linarith) 0 X Xfree
        (fun _ _ ↦ Nat.zero_le _)
      simpa using r
    have cs := sum_mul_sq_le_sq_mul_sq X
      (fun u ↦ Real.sqrt (K.wwt u) * Real.exp (ε * K.cost1 κ u)) (fun u ↦ Real.sqrt (K.wwt u))
    have e1 : ∑ u ∈ X, Real.sqrt (K.wwt u) * Real.exp (ε * K.cost1 κ u) * Real.sqrt (K.wwt u) =
        ∑ u ∈ X, a1 u := by
      refine sum_congr rfl fun u _ ↦ ?_
      rw [ha1]
      dsimp only
      rw [mul_right_comm, Real.mul_self_sqrt (wwt_nonneg h u)]
    have e2 : ∑ u ∈ X, (Real.sqrt (K.wwt u) * Real.exp (ε * K.cost1 κ u)) ^ 2 =
        ∑ u ∈ X, K.wwt u * Real.exp (2 * ε * K.cost1 κ u) := by
      refine sum_congr rfl fun u _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (wwt_nonneg h u), sq, ← Real.exp_add]
      congr 2
      ring
    have e3 : ∑ u ∈ X, Real.sqrt (K.wwt u) ^ 2 = ∑ u ∈ X, K.wwt u :=
      sum_congr rfl fun u _ ↦ Real.sq_sqrt (wwt_nonneg h u)
    rw [e1, e2, e3] at cs
    have bound : (∑ u ∈ X, a1 u) ^ 2 ≤ (8 * Real.exp (-(K.l₁ : ℝ) / 20)) ^ 2 := by
      refine cs.trans ?_
      have m := mul_le_mul sq mass (sum_nonneg fun u _ ↦ wwt_nonneg h u)
        (by norm_num : (0 : ℝ) ≤ 50)
      refine m.trans ?_
      have ex : Real.exp (-(K.l₁ : ℝ) / 2) ≤ Real.exp (-(K.l₁ : ℝ) / 20) ^ 2 := by
        rw [_root_.sq, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      rw [mul_pow]
      exact mul_le_mul (by norm_num) ex (Real.exp_pos _).le (by norm_num)
    exact (sq_le_sq₀ (sum_nonneg fun u _ ↦ a10 u) (by positivity)).1 bound
  have all : ∑ u ∈ U, a1 u ≤ 58 * Real.exp (-(K.l₁ : ℝ) / 20) := by
    have le : ∑ u ∈ U, a1 u ≤
        ∑ u ∈ U with K.l₁ ≤ 2 * K.wdur (K.head u), a1 u + ∑ u ∈ U with ¬K.Light u, a1 u := by
      rw [sum_filter, sum_filter, ← sum_add_distrib]
      refine sum_le_sum fun u hu ↦ ?_
      have z := a10 u
      rcases Ubad u hu with b | b
      · rw [if_pos b]
        refine le_add_of_nonneg_right ?_
        split_ifs
        · exact le_rfl
        · exact z
      · rw [if_pos b]
        refine le_add_of_nonneg_left ?_
        split_ifs
        · exact z
        · exact le_rfl
    linarith
  have m := mul_le_mul_of_nonneg_left all
    (show (0 : ℝ) ≤ Real.exp C0 * 50 by positivity)
  refine m.trans ?_
  have e : Real.exp (C0 - K.l₁ / 20) = Real.exp C0 * Real.exp (-(K.l₁ : ℝ) / 20) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e]
  have p := mul_pos (Real.exp_pos C0) (Real.exp_pos (-(K.l₁ : ℝ) / 20))
  linarith

omit h [DecidableEq A] in
theorem wdur_reverse' (w : List (Bool ⊕ A)) : K.wdur w.reverse = K.wdur w := wdur_reverse w

theorem reverse_mem_full {w : List (Bool ⊕ A)} (hw : w ∈ K.full) : w.reverse ∈ K.full := by
  rw [mem_full h] at hw ⊢
  rw [wdur_reverse, K.wdisp_reverse]
  exact hw

/-- **Estimate (9)**: the words which are not regular have small weight, also with a density
bounded by the costs of the two halves. -/
theorem sum_bad_le (κ : ℕ) {ε C0 : ℝ} (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1 / 10000)
    (εκ : ε * (κ + 66) ≤ 1 / 8) (hl : 100 * (K.l + 1) ≤ K.l₁) (hT : 8 * K.l₁ ≤ K.T)
    {ρ : List (Bool ⊕ A) → ℝ} (ρ0 : ∀ x ∈ K.full, 0 ≤ ρ x)
    (hup : ∀ u v, u ++ v ∈ K.full → K.Win u → ρ (u ++ v) ≤ Real.exp (C0 + ε * K.cost2 κ u v))
    (S : Finset (List (Bool ⊕ A))) (hS : ∀ w ∈ S, w ∈ K.full ∧ ¬K.Regular w) :
    ∑ w ∈ S, K.wwt w * ρ w ≤ 6000 * Real.exp (C0 - K.l₁ / 20) := by
  classical
  set S1 := S.filter fun w ↦ ¬K.NoFast w ∨ ¬K.Light w with h1
  set S2 := S.filter fun w ↦ ¬K.NoFast w.reverse ∨ ¬K.Light w.reverse with h2
  have nn : ∀ w ∈ S, 0 ≤ K.wwt w * ρ w := fun w hw ↦
    mul_nonneg (wwt_nonneg h w) (ρ0 w (hS w hw).1)
  have le : ∑ w ∈ S, K.wwt w * ρ w ≤ ∑ w ∈ S1, K.wwt w * ρ w + ∑ w ∈ S2, K.wwt w * ρ w := by
    rw [h1, h2, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun w hw ↦ ?_
    have z := nn w hw
    have r := (hS w hw).2
    unfold Regular at r
    by_cases a : ¬K.NoFast w ∨ ¬K.Light w
    · rw [if_pos a]
      refine le_add_of_nonneg_right ?_
      split_ifs
      · exact z
      · exact le_rfl
    · have b : ¬K.NoFast w.reverse ∨ ¬K.Light w.reverse := by
        rw [not_or, not_not, not_not] at a
        by_contra c
        rw [not_or, not_not, not_not] at c
        exact r ⟨a.1, c.1, a.2, c.2⟩
      rw [if_neg a, if_pos b, zero_add]
  have first := sum_bad_side_le h κ ε0 ε1 εκ hl hT hup S1 fun w hw ↦
    ⟨(hS w (mem_filter.1 hw).1).1, (mem_filter.1 hw).2⟩
  have second : ∑ w ∈ S2, K.wwt w * ρ w ≤ 3000 * Real.exp (C0 - K.l₁ / 20) := by
    have inj : Set.InjOn (List.reverse : List (Bool ⊕ A) → _) S2 :=
      fun _ _ _ _ e ↦ List.reverse_injective e
    have e : ∑ w ∈ S2, K.wwt w * ρ w =
        ∑ y ∈ S2.image List.reverse, K.wwt y * ρ y.reverse := by
      rw [sum_image inj]
      exact sum_congr rfl fun w _ ↦ by rw [K.wwt_reverse, List.reverse_reverse]
    rw [e]
    refine sum_bad_side_le h κ ε0 ε1 εκ hl hT (ρ := fun y ↦ ρ y.reverse) ?_ _ ?_
    · intro u v full win
      have full' := reverse_mem_full h full
      rw [List.reverse_append] at full'
      have d := ((mem_full h).1 full).1
      rw [wdur_append] at d
      have win' : K.Win v.reverse := by
        obtain ⟨p, q⟩ := win
        unfold Win
        rw [wdur_reverse]
        omega
      have r := hup _ _ full' win'
      rw [← List.reverse_append] at r
      refine r.trans_eq ?_
      unfold cost2
      rw [List.reverse_reverse, add_comm (K.cost1 κ v.reverse)]
    · intro y hy
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hy
      exact ⟨reverse_mem_full h (hS w (mem_filter.1 hw).1).1, (mem_filter.1 hw).2⟩
  linarith

end Kinds

end ColdIsing.Words
