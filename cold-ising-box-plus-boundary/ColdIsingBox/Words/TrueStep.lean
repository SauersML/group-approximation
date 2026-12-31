/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Words.Typical

/-!
# The variance of the true step

The end of section 6 of the paper on surfaces.

* `Kinds.free_mass_ge`: **the cost of conditioning on the end point** is polynomial.  The paper
  uses the local limit theorem; here the defects are symmetric and a word of duration `T` with a
  given end is made of two halves, so Cauchy-Schwarz suffices.
* `Kinds.variance_regular_le`: the variance under the true law of the words, with all the
  assumptions of `Kinds.variance_true_le` on the typical words proved.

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

/-- The kinds of defects are symmetric under the exchange of up and down. -/
def Symm (K : Kinds A) : Prop :=
  ∃ σ : A → A, Function.Involutive σ ∧
    ∀ a, K.p (σ a) = K.p a ∧ K.t (σ a) = K.t a ∧ K.s (σ a) = -K.s a

/-- The words of duration `n`, with any end. -/
noncomputable def durWords (n : ℕ) : Finset (List (Bool ⊕ A)) :=
  ((range (n + 1)).biUnion fun m ↦
    (univ : Finset (Fin m → Bool ⊕ A)).image List.ofFn).filter fun w ↦ K.wdur w = n

variable {K} (h : K.Good)
include h

theorem mem_durWords {n : ℕ} {w : List (Bool ⊕ A)} : w ∈ K.durWords n ↔ K.wdur w = n := by
  unfold durWords
  rw [mem_filter, mem_biUnion]
  refine ⟨fun x ↦ x.2, fun x ↦ ⟨⟨w.length, mem_range.2 ?_, mem_image.2 ⟨fun i ↦ w[(i : ℕ)],
    mem_univ _, List.ofFn_getElem⟩⟩, x⟩⟩
  have := length_le_wdur h w
  omega

/-- **The renewal theorem**, in the weak form that is needed: at each time there is almost surely
a renewal. -/
theorem durWords_mass (n : ℕ) : 999 / 1000 ≤ ∑ w ∈ K.durWords n, K.wwt w := by
  set u : ℕ → ℝ := fun n ↦ ∑ w ∈ K.durWords n, K.wwt w with hu
  set Q : ℕ → ℝ := fun k ↦ ∑ x, if k < K.dur x then K.wt x else 0 with hQ
  have u0 : ∀ n, 0 ≤ u n := fun n ↦ sum_nonneg fun w _ ↦ wwt_nonneg h w
  have u1 : ∀ n, u n ≤ 1 := by
    intro n
    exact kraft (q := K.wt) (wt_nonneg h) (sum_wt (K := K)).le _ fun v hv w hw p ↦
      eq_of_prefix_of_wdur h p (((mem_durWords h).1 hv).trans ((mem_durWords h).1 hw).symm)
  have base : u 0 = 1 := by
    have e : K.durWords 0 = {[]} := by
      ext w
      rw [mem_durWords h, mem_singleton]
      refine ⟨fun e ↦ ?_, fun e ↦ by rw [e]; rfl⟩
      have := length_le_wdur h w
      exact List.eq_nil_of_length_eq_zero (by omega)
    rw [hu]
    dsimp only
    rw [e, sum_singleton]
    rfl
  have rec' : ∀ n, u (n + 1) =
      ∑ x, if K.dur x ≤ n + 1 then K.wt x * u (n + 1 - K.dur x) else 0 := by
    intro n
    set I : Bool ⊕ A → Finset (List (Bool ⊕ A)) := fun x ↦
      if K.dur x ≤ n + 1 then (K.durWords (n + 1 - K.dur x)).image (List.cons x) else ∅ with hI
    have dc : ∀ x w, K.wdur (x :: w) = K.dur x + K.wdur w := fun x w ↦ by simp [wdur]
    have split : K.durWords (n + 1) = univ.biUnion I := by
      ext w
      rw [mem_durWords h, mem_biUnion]
      constructor
      · intro e
        cases w with
        | nil => simp [wdur] at e
        | cons x w =>
          rw [dc] at e
          refine ⟨x, mem_univ _, ?_⟩
          rw [hI]
          dsimp only
          rw [if_pos (by omega)]
          exact mem_image.2 ⟨w, (mem_durWords h).2 (by omega), rfl⟩
      · rintro ⟨x, -, m⟩
        rw [hI] at m
        dsimp only at m
        split_ifs at m with c
        · obtain ⟨v, hv, rfl⟩ := mem_image.1 m
          rw [mem_durWords h] at hv
          rw [dc]
          omega
        · exact absurd m (notMem_empty _)
    have disj : ((univ : Finset (Bool ⊕ A)) : Set (Bool ⊕ A)).PairwiseDisjoint I := by
      intro x _ y _ hxy
      rw [Function.onFun, disjoint_left]
      intro w hx hy
      rw [hI] at hx hy
      dsimp only at hx hy
      split_ifs at hx with cx
      swap
      · exact notMem_empty _ hx
      split_ifs at hy with cy
      swap
      · exact notMem_empty _ hy
      obtain ⟨a, -, rfl⟩ := mem_image.1 hx
      obtain ⟨b, -, e⟩ := mem_image.1 hy
      exact hxy (List.cons.inj e).1.symm
    have e : u (n + 1) = ∑ x, ∑ w ∈ I x, K.wwt w := by
      rw [hu]
      dsimp only
      rw [split, sum_biUnion disj]
    rw [e]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [hI]
    dsimp only
    split_ifs
    · rw [sum_image fun _ _ _ _ e ↦ (List.cons.inj e).2, hu]
      dsimp only
      rw [mul_sum]
      exact sum_congr rfl fun w _ ↦ by simp [wwt]
    · exact sum_empty
  -- the identity of renewal theory
  have Qstep : ∀ k, Q (k + 1) = Q k - ∑ x, if K.dur x = k + 1 then K.wt x else 0 := by
    intro k
    rw [hQ]
    dsimp only
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases a : k + 1 < K.dur x
    · rw [if_pos a, if_pos (by omega), if_neg (by omega), sub_zero]
    · by_cases b : K.dur x = k + 1
      · rw [if_neg a, if_pos (by omega), if_pos b, sub_self]
      · rw [if_neg a, if_neg (by omega), if_neg b, sub_zero]
  have Q0 : Q 0 = 1 := by
    rw [hQ]
    dsimp only
    rw [← sum_wt (K := K)]
    exact sum_congr rfl fun x _ ↦ if_pos (dur_pos h x)
  have conv : ∀ n, u (n + 1) =
      ∑ m ∈ range (n + 1), u m * ∑ x, if K.dur x = n - m + 1 then K.wt x else 0 := by
    intro n
    rw [rec']
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    have d := dur_pos h x
    have e : ∀ m ∈ range (n + 1), (u m * if K.dur x = n - m + 1 then K.wt x else 0) =
        if m = n + 1 - K.dur x then (if K.dur x ≤ n + 1 then K.wt x * u (n + 1 - K.dur x) else 0)
          else 0 := by
      intro m hm
      rw [mem_range] at hm
      by_cases a : K.dur x = n - m + 1
      · have b : m = n + 1 - K.dur x := by omega
        rw [if_pos a, if_pos b, if_pos (by omega), ← b, mul_comm]
      · rw [if_neg a, mul_zero]
        split_ifs with b c
        · omega
        · rfl
        · rfl
    rw [sum_congr rfl e, sum_ite_eq', if_pos (mem_range.2 (show n + 1 - K.dur x < n + 1 by omega))]
  have S : ∀ n, ∑ m ∈ range (n + 1), u m * Q (n - m) = 1 := by
    intro n
    induction n with
    | zero => simp [base, Q0]
    | succ n ih =>
      rw [sum_range_succ, Nat.sub_self, Q0, mul_one]
      have e : ∑ m ∈ range (n + 1), u m * Q (n + 1 - m) =
          ∑ m ∈ range (n + 1), u m * Q (n - m) -
            ∑ m ∈ range (n + 1), u m * ∑ x, if K.dur x = n - m + 1 then K.wt x else 0 := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun m hm ↦ ?_
        rw [mem_range] at hm
        rw [show n + 1 - m = n - m + 1 by omega, Qstep, mul_sub]
      rw [e, ih, ← conv, sub_add_cancel]
  -- the tail of the durations is small
  have tail : ∑ k ∈ range n, Q (k + 1) ≤ 1 / 1000 := by
    rw [hQ]
    dsimp only
    rw [sum_comm]
    have each : ∀ x : Bool ⊕ A, ∑ k ∈ range n, (if k + 1 < K.dur x then K.wt x else 0) ≤
        ((K.dur x - 1 : ℕ) : ℝ) * K.wt x := by
      intro x
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (wt_nonneg h x)
      have sub : (range n).filter (fun k ↦ k + 1 < K.dur x) ⊆ range (K.dur x - 1) := by
        intro k hk
        have := (mem_filter.1 hk).2
        exact mem_range.2 (by omega)
      exact_mod_cast (card_le_card sub).trans_eq (card_range _)
    refine (sum_le_sum fun x _ ↦ each x).trans ?_
    rw [Fintype.sum_sum_type]
    have signs : ∑ b : Bool, ((K.dur (.inl b : Bool ⊕ A) - 1 : ℕ) : ℝ) * K.wt (.inl b) = 0 :=
      sum_eq_zero fun b _ ↦ by simp [dur]
    rw [signs, zero_add]
    refine le_trans (sum_le_sum fun a _ ↦ ?_) h.small
    change ((K.t a - 1 : ℕ) : ℝ) * K.p a ≤ K.p a * Real.exp (30 * K.w a)
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (h.p_pos a).le
    have t : ((K.t a - 1 : ℕ) : ℝ) ≤ 30 * K.w a := by
      have := h.t_le a
      exact_mod_cast (show K.t a - 1 ≤ 30 * K.w a by omega)
    have := Real.add_one_le_exp (30 * (K.w a : ℝ))
    linarith
  have main := S n
  rw [sum_range_succ, Nat.sub_self, Q0, mul_one] at main
  have rest : ∑ m ∈ range n, u m * Q (n - m) ≤ ∑ k ∈ range n, Q (k + 1) := by
    have Qn : ∀ k, 0 ≤ Q k := fun k ↦ sum_nonneg fun x _ ↦ by
      split_ifs
      · exact wt_nonneg h x
      · exact le_rfl
    refine (sum_le_sum fun m _ ↦ mul_le_of_le_one_left (Qn _) (u1 m)).trans_eq ?_
    rw [← sum_range_reflect (fun k ↦ Q (k + 1)) n]
    refine sum_congr rfl fun m hm ↦ ?_
    rw [mem_range] at hm
    rw [show n - 1 - m + 1 = n - m by omega]
  change 999 / 1000 ≤ u n
  linarith

/-- **The cost of conditioning on the end point**: the words with quiet ends which end at the
right place have a weight that is not small. -/
theorem free_mass_ge (sym : K.Symm) :
    Real.exp (-(K.l₁ : ℝ) / 50) / (3 * (K.T + 1)) ≤ ∑ w ∈ K.free, K.wwt w := by
  obtain ⟨σ, inv, sp⟩ := sym
  set m : Bool ⊕ A → Bool ⊕ A := Sum.map not σ with hm
  have minv : Function.Involutive m := by
    intro x
    rcases x with b | a
    · simp [hm]
    · simp [hm, inv a]
  have mw : ∀ w : List (Bool ⊕ A), K.wdur (w.map m) = K.wdur w ∧
      K.wdisp (w.map m) = -K.wdisp w ∧ K.wwt (w.map m) = K.wwt w := by
    intro w
    have d : ∀ x, K.dur (m x) = K.dur x ∧ K.disp (m x) = -K.disp x ∧ K.wt (m x) = K.wt x := by
      intro x
      rcases x with b | a
      · cases b <;> simp [hm, dur, disp, wt]
      · simp [hm, dur, disp, wt, (sp a).1, (sp a).2.1, (sp a).2.2]
    induction w with
    | nil => simp [wdur, wdisp, wwt]
    | cons x w ih =>
      have a : ∀ (y : Bool ⊕ A) z, K.wdur (y :: z) = K.dur y + K.wdur z := by simp [wdur]
      have b : ∀ (y : Bool ⊕ A) z, K.wdisp (y :: z) = K.disp y + K.wdisp z := by simp [wdisp]
      have c : ∀ (y : Bool ⊕ A) z, K.wwt (y :: z) = K.wt y * K.wwt z := by simp [wwt]
      rw [List.map_cons, a, a, b, b, c, c, ih.1, ih.2.1, ih.2.2, (d x).1, (d x).2.1, (d x).2.2,
        neg_add]
      exact ⟨rfl, rfl, rfl⟩
  have Y1 := abs_le.1 h.Y_le
  have Tl := h.T_large
  have l1 := h.l₁_le
  obtain ⟨y0, hy0⟩ := h.even_TY
  set δ := K.Y.natAbs with hδ
  set n := (K.T - 2 * K.l₁ - δ) / 2 with hn
  have dY : δ ≤ 1 + K.l₁ / 100 := by omega
  have len : 2 * n + 2 * K.l₁ + δ = K.T := by omega
  -- the signs in front
  set e : List (Bool ⊕ A) := List.replicate δ (.inl (decide (0 ≤ K.Y))) with he
  have ep : K.wdur e = δ ∧ K.wdisp e = K.Y ∧ K.wwt e = K.P ^ δ ∧ e.length = δ ∧
      ∀ x ∈ e, ∃ b, x = .inl b := by
    refine ⟨?_, ?_, ?_, by rw [he, List.length_replicate],
      fun x hx ↦ ⟨_, List.eq_of_mem_replicate hx⟩⟩
    · rw [he]
      simp [wdur, dur]
    · rw [he]
      by_cases c : 0 ≤ K.Y
      · simp [wdisp, disp, c]
        omega
      · simp [wdisp, disp, c]
        omega
    · rw [he]
      simp [wwt, wt]
  -- the signs of the end
  set Sg : Finset (List (Bool ⊕ A)) :=
    (univ : Finset (Fin K.l₁ → Bool)).image fun f ↦ (List.ofFn f).map Sum.inl with hSg
  have sg : ∀ s ∈ Sg, K.wdur s = K.l₁ ∧ s.length = K.l₁ ∧ ∀ x ∈ s, ∃ b, x = .inl b := by
    intro s hs
    obtain ⟨f, -, rfl⟩ := mem_image.1 hs
    refine ⟨?_, by simp, fun x hx ↦ ?_⟩
    · have : ∀ z : List Bool, K.wdur (z.map Sum.inl) = z.length := by
        intro z
        induction z with
        | nil => simp [wdur]
        | cons b z ih =>
          have c : K.wdur ((b :: z).map Sum.inl) = 1 + K.wdur (z.map Sum.inl) := by
            simp [wdur, dur]
          rw [c, ih, List.length_cons, add_comm]
      rw [this, List.length_ofFn]
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨b, rfl⟩
  have sgm : ∑ s ∈ Sg, K.wwt s = (2 * K.P) ^ K.l₁ := by
    have w : ∀ z : List Bool, K.wwt (z.map Sum.inl) = K.P ^ z.length := by
      intro z
      induction z with
      | nil => simp [wwt]
      | cons b z ih =>
        have c : K.wwt ((b :: z).map Sum.inl) = K.P * K.wwt (z.map Sum.inl) := by
          simp [wwt, wt]
        rw [c, ih, List.length_cons, pow_succ']
    rw [hSg, sum_image]
    · rw [sum_congr rfl fun f _ ↦ by rw [w, List.length_ofFn], sum_const, card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_pow]
      push_cast
      ring
    · intro f _ g _ q
      exact List.ofFn_injective (List.map_injective_iff.2 Sum.inl_injective q)
  -- the half words
  set Wn := (K.durWords n).filter fun w ↦ |K.wdisp w| ≤ (n : ℤ) with hWn
  have Wmass : 998 / 1000 ≤ ∑ w ∈ Wn, K.wwt w := by
    have n240 : 240 ≤ n := by omega
    have fast := sum_weight_fast_le h (τ := n)
      ((K.durWords n).filter fun w ↦ ¬|K.wdisp w| ≤ (n : ℤ))
      (fun w hw ↦ (mem_durWords h).1 (mem_filter.1 hw).1)
      (fun w hw ↦ by
        have := (mem_filter.1 hw).2
        omega)
    have small : Real.exp (-(n : ℝ) / 5) ≤ 1 / 2000 := by
      have h1 : (2000 : ℝ) ≤ Real.exp 8 := by
        have a := Real.exp_one_gt_d9
        have e : Real.exp 8 = Real.exp 1 ^ 8 := by
          rw [← Real.exp_nat_mul]
          norm_num
        rw [e]
        exact le_trans (by norm_num)
          (pow_le_pow_left₀ (by norm_num) (show (2.7 : ℝ) ≤ Real.exp 1 by linarith) 8)
      have h2 : -(n : ℝ) / 5 ≤ -8 := by
        have : (240 : ℝ) ≤ n := by exact_mod_cast n240
        linarith
      refine (Real.exp_le_exp.2 h2).trans ?_
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h1
    have split := sum_filter_add_sum_filter_not (K.durWords n)
      (fun w ↦ |K.wdisp w| ≤ (n : ℤ)) K.wwt
    have all := durWords_mass h n
    rw [← hWn] at split
    linarith
  set X : Finset (List (Bool ⊕ A)) := (Sg ×ˢ Wn).image fun p ↦ p.1 ++ p.2 with hX
  have inj : Set.InjOn (fun p : List (Bool ⊕ A) × List (Bool ⊕ A) ↦ p.1 ++ p.2)
      (Sg ×ˢ Wn : Finset _) := by
    intro p hp q hq w
    have a := (mem_product.1 hp).1
    have b := (mem_product.1 hq).1
    obtain ⟨u, v⟩ := List.append_inj w (((sg _ a).2.1).trans ((sg _ b).2.1).symm)
    exact Prod.ext u v
  have Xm : ∑ x ∈ X, K.wwt x = (2 * K.P) ^ K.l₁ * ∑ w ∈ Wn, K.wwt w := by
    rw [hX, sum_image inj, sum_product, ← sgm, sum_mul_sum]
    exact sum_congr rfl fun s _ ↦ sum_congr rfl fun w _ ↦ wwt_append s w
  have Xp : ∀ x ∈ X, K.wdur x = K.l₁ + n ∧ ∀ i b, x[i]? = some (.inr b) → K.l₁ ≤ i := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    obtain ⟨a, b⟩ := mem_product.1 hp
    obtain ⟨s1, s2, s3⟩ := sg _ a
    refine ⟨by rw [wdur_append, s1, (mem_durWords h).1 (mem_filter.1 b).1], fun i c hi ↦ ?_⟩
    by_contra q
    rw [List.getElem?_append_left (by omega)] at hi
    obtain ⟨b', e'⟩ := s3 _ (List.mem_of_getElem? hi)
    exact Sum.inr_ne_inl e'
  -- two half words with the same end make a word
  set glue : List (Bool ⊕ A) × List (Bool ⊕ A) → List (Bool ⊕ A) :=
    fun p ↦ e ++ p.1 ++ (p.2.map m).reverse with hg
  set Pr := (X ×ˢ X).filter fun p ↦ K.wdisp p.1 = K.wdisp p.2 with hPr
  have maps : ∀ p ∈ Pr, glue p ∈ K.free := by
    intro p hp
    obtain ⟨a, d⟩ := mem_filter.1 hp
    obtain ⟨a1, a2⟩ := mem_product.1 a
    obtain ⟨d1, q1⟩ := Xp _ a1
    obtain ⟨d2, q2⟩ := Xp _ a2
    have dr : K.wdur (p.2.map m).reverse = K.l₁ + n := by rw [wdur_reverse, (mw p.2).1, d2]
    have dp : K.wdisp (p.2.map m).reverse = -K.wdisp p.1 := by
      rw [K.wdisp_reverse, (mw p.2).2.1, d]
    refine (mem_free h).2 ⟨(mem_full h).2 ⟨?_, ?_⟩, fun i b hi ↦ ?_⟩
    · rw [hg]
      dsimp only
      rw [wdur_append, wdur_append, ep.1, d1, dr]
      omega
    · rw [hg]
      dsimp only
      rw [wdisp_append, wdisp_append, ep.2.1, dp]
      ring
    · rw [hg] at hi ⊢
      dsimp only at hi ⊢
      have el := ep.2.2.2.1
      have L : (e ++ p.1 ++ (p.2.map m).reverse).length = δ + p.1.length + p.2.length := by
        simp only [List.length_append, List.length_reverse, List.length_map, el]
      rw [L]
      rcases lt_or_ge i (δ + p.1.length) with c | c
      · rw [List.getElem?_append_left (by rw [List.length_append, el]; exact c)] at hi
        rcases lt_or_ge i δ with c' | c'
        · rw [List.getElem?_append_left (by omega)] at hi
          obtain ⟨b', e'⟩ := ep.2.2.2.2 _ (List.mem_of_getElem? hi)
          exact absurd e' Sum.inr_ne_inl
        · rw [List.getElem?_append_right (by omega), el] at hi
          have := q1 _ _ hi
          have lx : K.l₁ ≤ p.2.length := by
            obtain ⟨z, hz, ez⟩ := mem_image.1 a2
            have := (sg _ (mem_product.1 hz).1).2.1
            rw [← ez, List.length_append]
            omega
          omega
      · rw [List.getElem?_append_right (by rw [List.length_append, el]; exact c),
          List.length_append, el] at hi
        set j := i - (δ + p.1.length) with hj
        have jl : j < p.2.length := by
          have := (List.getElem?_eq_some_iff.1 hi).1
          simpa using this
        rw [List.getElem?_reverse (by simpa using jl), List.length_map, List.getElem?_map] at hi
        obtain ⟨y, hy, ey⟩ := Option.map_eq_some_iff.1 hi
        have : ∃ b', y = .inr b' := by
          rcases y with c' | c'
          · simp [hm] at ey
          · exact ⟨c', rfl⟩
        obtain ⟨b', rfl⟩ := this
        have := q2 _ _ hy
        have lx1 : K.l₁ ≤ p.1.length := by
          obtain ⟨z, hz, ez⟩ := mem_image.1 a1
          have := (sg _ (mem_product.1 hz).1).2.1
          rw [← ez, List.length_append]
          omega
        omega
  have ginj : Set.InjOn glue Pr := by
    intro p hp q hq w
    have a := mem_product.1 (mem_filter.1 hp).1
    have b := mem_product.1 (mem_filter.1 hq).1
    rw [hg] at w
    dsimp only at w
    rw [List.append_assoc, List.append_assoc] at w
    have w' := List.append_cancel_left w
    have d : K.wdur p.1 = K.wdur q.1 := (Xp _ a.1).1.trans (Xp _ b.1).1.symm
    have pre : p.1 = q.1 := by
      have x1 : p.1 <+: q.1 ++ (q.2.map m).reverse := w' ▸ List.prefix_append _ _
      have x2 : q.1 <+: q.1 ++ (q.2.map m).reverse := List.prefix_append _ _
      rcases List.prefix_or_prefix_of_prefix x1 x2 with c | c
      · exact eq_of_prefix_of_wdur h c d
      · exact (eq_of_prefix_of_wdur h c d.symm).symm
    rw [pre] at w'
    have s := List.reverse_injective (List.append_cancel_left w')
    exact Prod.ext pre (List.map_injective_iff.2 minv.injective s)
  have weight : ∀ p ∈ Pr, K.wwt (glue p) = K.P ^ δ * (K.wwt p.1 * K.wwt p.2) := by
    intro p _
    rw [hg]
    dsimp only
    rw [wwt_append, wwt_append, K.wwt_reverse, (mw p.2).2.2, ep.2.2.1, mul_assoc]
  have low : K.P ^ δ * ∑ p ∈ Pr, K.wwt p.1 * K.wwt p.2 ≤ ∑ w ∈ K.free, K.wwt w := by
    rw [mul_sum, ← sum_congr rfl weight, ← sum_image ginj]
    refine sum_le_sum_of_subset_of_nonneg (fun w hw ↦ ?_) fun w _ _ ↦ wwt_nonneg h w
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hw
    exact maps p hp
  -- Cauchy-Schwarz over the ends
  set D := X.image K.wdisp with hD
  set a : ℤ → ℝ := fun y ↦ ∑ x ∈ X with K.wdisp x = y, K.wwt x with ha
  have mapsD : ∀ x ∈ X, K.wdisp x ∈ D := fun x hx ↦ mem_image_of_mem _ hx
  have tot : ∑ y ∈ D, a y = ∑ x ∈ X, K.wwt x := sum_fiberwise_of_maps_to mapsD _
  have pairs : ∑ p ∈ Pr, K.wwt p.1 * K.wwt p.2 = ∑ y ∈ D, a y ^ 2 := by
    rw [hPr, sum_filter, sum_product]
    have inner : ∀ x ∈ X, (∑ z ∈ X, if K.wdisp x = K.wdisp z then K.wwt x * K.wwt z else 0) =
        K.wwt x * a (K.wdisp x) := by
      intro x _
      rw [ha]
      dsimp only
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun z _ ↦ ?_
      by_cases c : K.wdisp x = K.wdisp z
      · rw [if_pos c, if_pos c.symm]
      · rw [if_neg c, if_neg (Ne.symm c), mul_zero]
    rw [sum_congr rfl inner, ← sum_fiberwise_of_maps_to mapsD]
    refine sum_congr rfl fun y _ ↦ ?_
    have : ∀ x ∈ X.filter (fun x ↦ K.wdisp x = y), K.wwt x * a (K.wdisp x) = K.wwt x * a y :=
      fun x hx ↦ by rw [(mem_filter.1 hx).2]
    rw [sum_congr rfl this, ← sum_mul, sq]
  have card : D.card ≤ K.T + 1 := by
    have sub : D ⊆ Icc (-((K.l₁ + n : ℕ) : ℤ)) ((K.l₁ + n : ℕ) : ℤ) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      have b : |K.wdisp x| ≤ ((K.l₁ + n : ℕ) : ℤ) := by
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
        obtain ⟨a, b⟩ := mem_product.1 hp
        have signs : |K.wdisp p.1| ≤ (K.l₁ : ℤ) := by
          obtain ⟨f, -, e⟩ := mem_image.1 a
          have : ∀ z : List Bool, |K.wdisp (z.map Sum.inl)| ≤ (z.length : ℤ) := by
            intro z
            induction z with
            | nil => simp [wdisp]
            | cons b z ih =>
              have c : K.wdisp ((b :: z).map Sum.inl) =
                  K.disp (.inl b) + K.wdisp (z.map Sum.inl) := by simp [wdisp]
              have d : |K.disp (.inl b : Bool ⊕ A)| = 1 := by cases b <;> simp [disp]
              rw [c, List.length_cons]
              refine (abs_add_le _ _).trans ?_
              rw [d]
              push_cast
              linarith
          rw [← e]
          simpa using this (List.ofFn f)
        rw [wdisp_append, Nat.cast_add]
        exact (abs_add_le _ _).trans (add_le_add signs (mem_filter.1 b).2)
      exact mem_Icc.2 (abs_le.1 b)
    refine (card_le_card sub).trans ?_
    rw [Int.card_Icc]
    omega
  have cs : (∑ y ∈ D, a y) ^ 2 ≤ (D.card : ℝ) * ∑ y ∈ D, a y ^ 2 := sq_sum_le_card_mul_sum_sq
  -- the numbers
  obtain ⟨P1, P2⟩ := P_close h
  have sp' : ∑ a, K.p a ≤ 1 / 1000 := sum_p_small h
  have two : Real.exp (-(1 / 800)) ≤ 2 * K.P := by
    have b : 999 / 1000 ≤ 2 * K.P := by linarith
    refine le_trans ?_ b
    have c := Real.add_one_le_exp (1 / 800 : ℝ)
    rw [Real.exp_neg]
    refine (inv_anti₀ (by norm_num) c).trans ?_
    norm_num
  have pw : Real.exp (-(K.l₁ : ℝ) / 400) ≤ (2 * K.P) ^ K.l₁ := by
    have c := pow_le_pow_left₀ (Real.exp_pos _).le two K.l₁
    refine le_trans (Real.exp_le_exp.2 ?_) (le_of_eq_of_le (Real.exp_natCast_mul _ _) c)
    have : (0 : ℝ) ≤ K.l₁ := Nat.cast_nonneg _
    linarith
  have mass : Real.exp (-(K.l₁ : ℝ) / 400) * (998 / 1000) ≤ ∑ y ∈ D, a y := by
    rw [tot, Xm]
    exact mul_le_mul pw Wmass (by norm_num) (pow_nonneg (by linarith) _)
  have sqm : Real.exp (-(K.l₁ : ℝ) / 200) * (996 / 1000) ≤ (∑ y ∈ D, a y) ^ 2 := by
    have c := pow_le_pow_left₀ (by positivity) mass 2
    refine le_trans ?_ c
    have ex : Real.exp (-(K.l₁ : ℝ) / 400) ^ 2 = Real.exp (-(K.l₁ : ℝ) / 200) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [mul_pow, ex]
    exact mul_le_mul_of_nonneg_left (by norm_num) (Real.exp_pos _).le
  have T0 : (0 : ℝ) < K.T + 1 := by positivity
  have sq0 : 0 ≤ ∑ y ∈ D, a y ^ 2 := sum_nonneg fun y _ ↦ sq_nonneg _
  have c' : (D.card : ℝ) ≤ K.T + 1 := by exact_mod_cast card
  have s2 := sqm.trans (cs.trans (mul_le_mul_of_nonneg_right c' sq0))
  have half : 0.499 * Real.exp (-(7 * K.l₁ / 1000)) ≤ K.P ^ δ := by
    have p0 : (0.499 : ℝ) ≤ K.P := by
      norm_num
      linarith
    have p1 : K.P ≤ 1 := by linarith [(P_bounds h).2]
    have x7 : Real.exp (-(7 / 10)) ≤ (0.499 : ℝ) := by
      have c : (1000 / 499 : ℝ) ≤ Real.exp (7 / 10) :=
        le_trans (by norm_num [sum_range_succ, Nat.factorial])
          (Real.sum_le_exp_of_nonneg (by norm_num) 6)
      rw [Real.exp_neg]
      refine (inv_anti₀ (by norm_num) c).trans ?_
      norm_num
    set k := δ - 1 with hk
    refine le_trans ?_ (pow_le_pow_of_le_one (P_pos h).le p1 (show δ ≤ k + 1 by omega))
    rw [pow_succ, mul_comm]
    refine mul_le_mul ?_ p0 (by norm_num) (pow_nonneg (P_pos h).le _)
    have c := pow_le_pow_left₀ (Real.exp_pos _).le (x7.trans p0) k
    refine le_trans (Real.exp_le_exp.2 ?_) (le_of_eq_of_le (Real.exp_nat_mul _ _) c)
    have : 100 * (k : ℝ) ≤ K.l₁ := by exact_mod_cast (show 100 * k ≤ K.l₁ by omega)
    linarith
  have final := mul_le_mul half (le_refl (∑ y ∈ D, a y ^ 2)) sq0 (pow_nonneg (P_pos h).le _)
  rw [← pairs] at final s2
  refine le_trans ?_ (final.trans low)
  rw [div_le_iff₀ (by positivity)]
  have ex : Real.exp (-(7 * K.l₁ / 1000)) * Real.exp (-(K.l₁ : ℝ) / 200) =
      Real.exp (-(12 * K.l₁ / 1000)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have le : Real.exp (-(K.l₁ : ℝ) / 50) ≤ Real.exp (-(12 * K.l₁ / 1000)) := by
    refine Real.exp_le_exp.2 ?_
    have : (0 : ℝ) ≤ K.l₁ := Nat.cast_nonneg _
    linarith
  have c := mul_le_mul_of_nonneg_left s2 (show (0 : ℝ) ≤ 0.499 * Real.exp (-(7 * K.l₁ / 1000)) by
    have := (Real.exp_pos (-(7 * (K.l₁ : ℝ) / 1000))).le
    positivity)
  have c' : 0.499 * 0.996 * Real.exp (-(12 * K.l₁ / 1000)) ≤
      (K.T + 1) * (0.499 * Real.exp (-(7 * K.l₁ / 1000)) * ∑ p ∈ Pr, K.wwt p.1 * K.wwt p.2) := by
    rw [← ex]
    linarith
  have := (Real.exp_pos (-(12 * (K.l₁ : ℝ) / 1000))).le
  linarith

/-! ## The costs of the halves of typical words -/

omit h in
/-- The cost of a beginning whose longest fast beginning is short, and which is light. -/
theorem cost1_le (h : K.Good) (κ : ℕ) (hκ : κ * (K.l + 1) ≤ K.l₁) (hl : 100 * (K.l + 1) ≤ K.l₁)
    (u : List (Bool ⊕ A)) {a Z : ℕ} (ha : K.wdur (K.head u) ≤ a) (ha' : a ≤ 2 * K.l₁)
    (hZ : ∀ j, K.wdur (u.take j) ≤ 2 * K.l₁ + 2 * K.l + 1 → K.zsum (u.take j) ≤ Z) :
    K.cost1 κ u ≤ 2 * (Z : ℝ) + 65 * ((K.l : ℝ) + 1) := by
  have e : u = K.head u ++ u.drop (K.lastFast u) := (List.take_append_drop _ _).symm
  have l0 : (0 : ℝ) ≤ K.l := Nat.cast_nonneg _
  by_cases short : K.wdur u ≤ 2 * K.l₁ + 2 * K.l + 1
  · have z := hZ u.length (by rwa [List.take_length])
    rw [List.take_length] at z
    have split : K.zsum u = K.zsum (K.head u) + K.zsum (u.drop (K.lastFast u)) := by
      rw [← zsum_append, ← e]
    have c := K.costF_le_two κ (K.wdur (K.head u)) (u.drop (K.lastFast u))
    have z' : (K.zsum (K.head u) : ℝ) + K.zsum (u.drop (K.lastFast u)) ≤ Z := by
      exact_mod_cast (show K.zsum (K.head u) + K.zsum (u.drop (K.lastFast u)) ≤ Z by omega)
    unfold cost1
    linarith
  have c : 4 * K.l₁ ≤ 2 * K.wdur u := by omega
  obtain ⟨p, q, le, -⟩ := half_spec h c
  set j := K.cutT (4 * K.l₁) u with hj
  have pd : K.wdur (u.take j) = K.wdur (K.half (4 * K.l₁) u) := rfl
  have nj : K.lastFast u ≤ j := by
    by_contra c'
    have c'' : j < K.lastFast u := not_le.1 c'
    have m := K.wdur_take_mono u c''.le
    have eq : K.wdur (u.take j) = K.wdur (u.take (K.lastFast u)) := by
      have : K.wdur (u.take (K.lastFast u)) ≤ a := ha
      omega
    have pre : u.take j <+: u.take (K.lastFast u) := by
      have r : u.take j = (u.take (K.lastFast u)).take j := by
        rw [List.take_take, Nat.min_eq_left c''.le]
      rw [r]
      exact List.take_prefix _ _
    have same := congrArg List.length (eq_of_prefix_of_wdur h pre eq)
    rw [List.length_take, List.length_take] at same
    have := K.lastFast_le u
    omega
  set m := (u.take j).drop (K.lastFast u) with hm
  have tj : u.take j = K.head u ++ m := by
    have r : (u.take j).take (K.lastFast u) = K.head u := by
      unfold head
      rw [List.take_take, Nat.min_eq_left nj]
    rw [← r, hm, List.take_append_drop]
  have dr : u.drop (K.lastFast u) = m ++ u.drop j := by
    have r : u = K.head u ++ (m ++ u.drop j) := by
      rw [← List.append_assoc, ← tj, List.take_append_drop]
    have len : (K.head u).length = K.lastFast u := by
      unfold head
      rw [List.length_take, Nat.min_eq_left (K.lastFast_le u)]
    have t := List.drop_left (l₁ := K.head u) (l₂ := m ++ u.drop j)
    rw [← r, len] at t
    exact t
  have z := hZ j (by rw [pd]; omega)
  rw [tj, zsum_append] at z
  have late : ∀ (v : List (Bool ⊕ A)) (τ : ℕ), 2 * K.l₁ ≤ τ →
      K.costF κ τ v ≤ ((K.l : ℝ) + 1) *
        ∑ t ∈ Ico τ (τ + K.wdur v), Real.exp (-(t : ℝ) / 64) := by
    intro v
    induction v with
    | nil =>
      intro τ _
      simp [costF, wdur]
    | cons x v ih =>
      intro τ hτ
      have d := dur_pos h x
      have zx : K.sz x ≤ K.l + 1 := by
        rcases x with b | a'
        · exact Nat.le_add_left 1 _
        · exact (h.w_le a').trans (Nat.le_succ _)
      have off : ¬ τ ≤ κ * K.sz x := by
        intro c'
        have := (c'.trans (Nat.mul_le_mul_left κ zx)).trans hκ
        omega
      have wc : K.wdur (x :: v) = K.dur x + K.wdur v := by simp [wdur]
      have r := ih (τ + K.dur x) (by omega)
      simp only [costF]
      have first : (K.sz x : ℝ) * gfac κ τ (K.sz x) ≤
          ((K.l : ℝ) + 1) * Real.exp (-(τ : ℝ) / 64) := by
        unfold gfac
        rw [if_neg off, add_zero]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast zx) (Real.exp_pos _).le
      have sub : Ico (τ + K.dur x) (τ + K.dur x + K.wdur v) ⊆
          Ico (τ + 1) (τ + K.wdur (x :: v)) := by
        rw [wc, ← add_assoc]
        exact Ico_subset_Ico_left (by omega)
      have s := sum_le_sum_of_subset_of_nonneg (f := fun t : ℕ ↦ Real.exp (-(t : ℝ) / 64)) sub
        fun _ _ _ ↦ (Real.exp_pos _).le
      rw [sum_eq_sum_Ico_succ_bot (show τ < τ + K.wdur (x :: v) by rw [wc]; omega), mul_add]
      exact add_le_add first (r.trans (mul_le_mul_of_nonneg_left s (by positivity)))
  have dj : 2 * K.l₁ ≤ K.wdur (u.take j) := by
    rw [pd]
    omega
  have rest : K.costF κ (K.wdur (u.take j)) (u.drop j) ≤ 65 * ((K.l : ℝ) + 1) := by
    refine (late _ _ dj).trans ?_
    have sub : Ico (K.wdur (u.take j)) (K.wdur (u.take j) + K.wdur (u.drop j)) ⊆
        range (K.wdur (u.take j) + K.wdur (u.drop j)) := fun t ht ↦
      mem_range.2 (mem_Ico.1 ht).2
    have s := (sum_le_sum_of_subset_of_nonneg (f := fun t : ℕ ↦ Real.exp (-(t : ℝ) / 64)) sub
      fun _ _ _ ↦ (Real.exp_pos _).le).trans (sum_exp_neg_div_le (by norm_num : (0 : ℝ) < 64) _)
    have := mul_le_mul_of_nonneg_left s (show (0 : ℝ) ≤ (K.l : ℝ) + 1 by positivity)
    linarith
  have mid := K.costF_le_two κ (K.wdur (K.head u)) m
  have wj : K.wdur (K.head u) + K.wdur m = K.wdur (u.take j) := by
    rw [← wdur_append, ← tj]
  have z' : (K.zsum (K.head u) : ℝ) + K.zsum m ≤ Z := by exact_mod_cast z
  have m0 : (0 : ℝ) ≤ K.zsum m := Nat.cast_nonneg _
  unfold cost1
  rw [dr, costF_append, wj]
  linarith

omit h in
/-- The beginnings of a regular word are cheap. -/
theorem cost1_regular (h : K.Good) (κ : ℕ) (hκ : κ * (K.l + 1) ≤ K.l₁)
    (hl : 100 * (K.l + 1) ≤ K.l₁) {x u : List (Bool ⊕ A)} (nf : K.NoFast x) (li : K.Light x)
    (p : u <+: x) (d : 2 * K.wdur u ≤ K.T + 4 * K.l + 2) : K.cost1 κ u ≤ 11 * (K.l₁ : ℝ) := by
  have take : ∀ j, u.take j = x.take (u.take j).length := fun j ↦
    List.prefix_iff_eq_take.1 ((List.take_prefix _ _).trans p)
  have mono : ∀ j, K.wdur (u.take j) ≤ K.wdur u := by
    intro j
    have := wdur_append (K := K) (u.take j) (u.drop j)
    rw [List.take_append_drop] at this
    omega
  have hd : K.wdur (K.head u) ≤ K.l₁ := by
    rcases K.head_nil_or_fast u with e | f
    · rw [e]
      exact Nat.zero_le _
    · by_contra c
      unfold head at c f
      have m := mono (K.lastFast u)
      rw [take (K.lastFast u)] at c f m
      exact nf _ (by omega) (by omega) f
  have r := cost1_le h κ hκ hl u (a := K.l₁) (Z := 5 * K.l₁) hd (by omega) (fun j hj ↦ by
    rw [take j] at hj ⊢
    exact li _ hj)
  have l' : 100 * ((K.l : ℝ) + 1) ≤ K.l₁ := by exact_mod_cast hl
  have l0 : (0 : ℝ) ≤ K.l := Nat.cast_nonneg _
  push_cast at r
  linarith

omit h in
/-- The beginnings of a regular word whose two ends have been replaced by signs are cheap. -/
theorem cost1_replaced (h : K.Good) (κ : ℕ) (hκ : κ * (K.l + 1) ≤ K.l₁)
    (hl : 100 * (K.l + 1) ≤ K.l₁) (hT : 8 * K.l₁ ≤ K.T) {a a' m c c' u : List (Bool ⊕ A)}
    (nf : K.NoFast (a ++ m ++ c)) (li : K.Light (a ++ m ++ c))
    (total : K.wdur (a ++ m ++ c) = K.T) (signs : ∀ x ∈ a', ∃ b, x = .inl b)
    (da : K.wdur a' = K.wdur a) (sa : K.wdisp a' = K.wdisp a) (a1 : K.l₁ ≤ K.wdur a)
    (a2 : K.wdur a ≤ K.l₁ + 2 * K.l) (dc : K.wdur c' = K.wdur c)
    (c2 : K.wdur c ≤ K.l₁ + 2 * K.l) (p : u <+: a' ++ m ++ c')
    (d : 2 * K.wdur u ≤ K.T + 4 * K.l + 2) : K.cost1 κ u ≤ 15 * (K.l₁ : ℝ) := by
  have mono : ∀ (v : List (Bool ⊕ A)) j, K.wdur (v.take j) ≤ K.wdur v := by
    intro v j
    have := wdur_append (K := K) (v.take j) (v.drop j)
    rw [List.take_append_drop] at this
    omega
  have take : ∀ j, u.take j = (a' ++ m ++ c').take (u.take j).length := fun j ↦
    List.prefix_iff_eq_take.1 ((List.take_prefix _ _).trans p)
  have za : K.zsum a' = K.wdur a' := by
    have : ∀ z : List (Bool ⊕ A), (∀ x ∈ z, ∃ b, x = .inl b) → K.zsum z = K.wdur z := by
      intro z hz
      induction z with
      | nil => simp [zsum, wdur]
      | cons x z ih =>
        obtain ⟨b, rfl⟩ := hz x List.mem_cons_self
        have r := ih fun y hy ↦ hz y (List.mem_cons_of_mem _ hy)
        have e1 : K.zsum (.inl b :: z) = 1 + K.zsum z := by simp [zsum, sz]
        have e2 : K.wdur (.inl b :: z) = 1 + K.wdur z := by simp [wdur, dur]
        rw [e1, e2, r]
    exact this a' signs
  rw [wdur_append, wdur_append] at total
  -- a beginning of the new word is in the first block, or goes on as the old word
  have cases' : ∀ j, K.wdur (u.take j) ≤ K.wdur u →
      (K.wdur (u.take j) ≤ K.wdur a' ∧ K.zsum (u.take j) ≤ K.zsum a') ∨
      ∃ k, u.take j = a' ++ m.take k := by
    intro j hj
    set v := u.take j with hv
    have e := take j
    rw [← hv] at e
    rcases le_or_gt v.length a'.length with q | q
    · left
      have pre : v <+: a' := by
        rw [e, List.append_assoc, List.take_append_of_le_length q]
        exact List.take_prefix _ _
      obtain ⟨r, hr⟩ := pre
      rw [← hr, wdur_append, zsum_append]
      omega
    · right
      refine ⟨v.length - a'.length, ?_⟩
      have p1 : v <+: a' ++ m ++ c' := (List.take_prefix _ _).trans p
      rcases le_or_gt v.length (a' ++ m).length with q' | q'
      · have pre : v <+: a' ++ m :=
          List.prefix_of_prefix_length_le p1 (List.prefix_append _ _) q'
        have t := List.prefix_iff_eq_take.1 pre
        rwa [List.take_append, List.take_of_length_le q.le] at t
      · exfalso
        have long : K.wdur (a' ++ m) ≤ K.wdur v := by
          have pre : a' ++ m <+: v :=
            List.prefix_of_prefix_length_le (List.prefix_append _ _) p1 q'.le
          obtain ⟨r, hr⟩ := pre
          have := congrArg K.wdur hr
          rw [wdur_append (K := K) (a' ++ m) r] at this
          omega
        rw [wdur_append] at long
        omega
  have hd : K.wdur (K.head u) ≤ K.l₁ + 2 * K.l := by
    rcases K.head_nil_or_fast u with e | f
    · rw [e]
      exact Nat.zero_le _
    · by_contra con
      unfold head at con f
      have mn := mono u (K.lastFast u)
      rcases cases' (K.lastFast u) mn with ⟨q, -⟩ | ⟨k, q⟩
      · omega
      · rw [q] at con f mn
        rw [wdur_append, da] at con mn
        have old : (a ++ m ++ c).take (a ++ m.take k).length = a ++ m.take k := by
          have pre : a ++ m.take k <+: a ++ m ++ c := by
            rw [List.append_assoc]
            exact (List.prefix_append_right_inj a).2
              ((List.take_prefix _ _).trans (List.prefix_append _ _))
          exact (List.prefix_iff_eq_take.1 pre).symm
        have od : K.wdur (a ++ m.take k) = K.wdur a + K.wdur (m.take k) := wdur_append _ _
        refine nf (a ++ m.take k).length (by rw [old, od]; omega) (by rw [old, od]; omega) ?_
        rw [old]
        unfold Fast at f ⊢
        rwa [wdur_append, wdisp_append, da, sa, ← wdur_append, ← wdisp_append] at f
  have zz : ∀ j, K.wdur (u.take j) ≤ 2 * K.l₁ + 2 * K.l + 1 → K.zsum (u.take j) ≤ 7 * K.l₁ := by
    intro j hj
    rcases cases' j (mono u j) with ⟨-, q⟩ | ⟨k, q⟩
    · omega
    · rw [q] at hj ⊢
      rw [wdur_append, da] at hj
      have old : (a ++ m ++ c).take (a ++ m.take k).length = a ++ m.take k := by
        have pre : a ++ m.take k <+: a ++ m ++ c := by
          rw [List.append_assoc]
          exact (List.prefix_append_right_inj a).2
            ((List.take_prefix _ _).trans (List.prefix_append _ _))
        exact (List.prefix_iff_eq_take.1 pre).symm
      have r := li (a ++ m.take k).length (by rw [old, wdur_append]; exact hj)
      rw [old, zsum_append] at r
      rw [zsum_append]
      omega
  have r := cost1_le h κ hκ hl u (a := K.l₁ + 2 * K.l) (Z := 7 * K.l₁) hd (by omega) zz
  have l' : 100 * ((K.l : ℝ) + 1) ≤ K.l₁ := by exact_mod_cast hl
  have l0 : (0 : ℝ) ≤ K.l := Nat.cast_nonneg _
  push_cast at r
  linarith

/-! ## The variance under the true law -/

omit h in
open scoped Classical in
/-- **The true step** (estimate (8) of section 6 of the paper on surfaces, before the moves of the
true step).  The assumptions on `rho` are a bound from above by the costs of the two halves of the
word, and the same bound from below on regular words and on those obtained from them by replacing
the two ends. -/
theorem variance_regular_le (h : K.Good) (sym : K.Symm) (κ : ℕ) {ε C0 : ℝ} (ε0 : 0 ≤ ε)
    (ε1 : ε ≤ 1 / 10000) (εκ : ε * (κ + 66) ≤ 1 / 8) (C00 : 0 ≤ C0)
    (hκ : κ * (K.l + 1) ≤ K.l₁) (hl : 100 * (K.l + 1) ≤ K.l₁) (hT : 8 * K.l₁ ≤ K.T)
    {ρ : List (Bool ⊕ A) → ℝ} (ρ0 : ∀ x ∈ K.full, 0 ≤ ρ x)
    (hup : ∀ u v, u ++ v ∈ K.full → K.Win u → ρ (u ++ v) ≤ Real.exp (C0 + ε * K.cost2 κ u v))
    (hlow : ∀ u v, u ++ v ∈ K.full → K.Win u →
      (K.Regular (u ++ v) ∨ ∃ x ∈ K.full, K.Regular x ∧ K.ker x (u ++ v) ≠ 0) →
      Real.exp (-(C0 + ε * K.cost2 κ u v)) ≤ ρ (u ++ v))
    (h1 : Real.exp (1 - K.T / 250) ≤ 1 / 2)
    (h2 : (K.T + 1) ^ 2 * Real.exp (2 - 5 * K.T / 1000) ≤ 1 / 2)
    (h3 : 100000 * (K.T + 1) * Real.exp (3 * C0 + 90 * ε * K.l₁ - 3 * K.l₁ / 100) ≤ 1)
    (g : List (Bool ⊕ A) → ℝ) (lo hi : ℝ) (hg : ∀ x, lo ≤ g x ∧ g x ≤ hi) :
    variance (K.trueLaw ρ) (fun x ↦ g x.1) ≤
      2 * (∑ x : ↥K.full, ∑ y : ↥K.full, K.trueLaw ρ x *
          (if x.1 ∈ K.full.filter K.Regular then K.ker x.1 y.1
            else condLaw (K.trueLaw ρ) K.quietSet y) * (g x.1 - g y.1) ^ 2)
      + 6 * (K.B10 * Real.exp (2 * (C0 + 30 * ε * K.l₁)))
        * (2 * Real.exp (4 * (C0 + 30 * ε * K.l₁)) *
            (2000 * (K.T : ℝ) ^ 8 * 200 ^ K.l *
                K.wordEnergy (fun w ↦ if w ∈ K.full.filter K.Regular then g w else lo)
              + (4 * Real.exp (1 - K.T / 250)
                  + 2 * ((K.T + 1) ^ 2 * Real.exp (2 - 5 * K.T / 1000))) * (hi - lo) ^ 2)
          + 2 * (K.B10 * Real.exp (2 * (C0 + 30 * ε * K.l₁)))
            * (36000 * (K.T + 1) *
                Real.exp (C0 + (C0 + 30 * ε * K.l₁) - 3 * K.l₁ / 100)) * (hi - lo) ^ 2) := by
  set G := K.full.filter K.Regular with hGd
  set B := C0 + 30 * ε * K.l₁ with hB
  have Tl := h.T_large
  have ll := h.l_le
  have l1 : (0 : ℝ) ≤ K.l₁ := Nat.cast_nonneg _
  have B0 : 0 ≤ B := add_nonneg C00 (mul_nonneg (mul_nonneg (by norm_num) ε0) l1)
  have memG : ∀ x, x ∈ G ↔ x ∈ K.full ∧ K.Regular x := fun x ↦ mem_filter
  have halves : ∀ y ∈ K.full, K.half K.T y ++ y.drop (K.cutT K.T y) = y ∧
      K.Win (K.half K.T y) ∧ 2 * K.wdur (K.half K.T y) ≤ K.T + 4 * K.l + 2 ∧
      2 * K.wdur (y.drop (K.cutT K.T y)).reverse ≤ K.T + 4 * K.l + 2 ∧
      (y.drop (K.cutT K.T y)).reverse <+: y.reverse ∧ K.half K.T y <+: y := by
    intro y hy
    have d := ((mem_full h).1 hy).1
    have e : K.half K.T y ++ y.drop (K.cutT K.T y) = y := List.take_append_drop _ _
    obtain ⟨p, q, -⟩ := half_spec h (c := K.T) (w := y) (by omega)
    have s := wdur_append (K := K) (K.half K.T y) (y.drop (K.cutT K.T y))
    rw [e, d] at s
    refine ⟨e, ⟨by omega, by omega⟩, by omega, by rw [wdur_reverse]; omega, ?_,
      List.take_prefix _ _⟩
    rw [List.reverse_prefix]
    exact List.drop_suffix _ _
  -- the density on the typical words
  have dens : ∀ y ∈ K.full, (K.Regular y ∨ ∃ x ∈ K.full, K.Regular x ∧ K.ker x y ≠ 0) →
      K.cost2 κ (K.half K.T y) (y.drop (K.cutT K.T y)) ≤ 30 * K.l₁ →
      Real.exp (-B) ≤ ρ y ∧ ρ y ≤ Real.exp B := by
    intro y hy c cost
    obtain ⟨e, win, -⟩ := halves y hy
    have le : C0 + ε * K.cost2 κ (K.half K.T y) (y.drop (K.cutT K.T y)) ≤ B := by
      have := mul_le_mul_of_nonneg_left cost ε0
      rw [hB]
      linarith
    have a := hup _ _ (e.symm ▸ hy) win
    have b := hlow _ _ (e.symm ▸ hy) win (e.symm ▸ c)
    rw [e] at a b
    exact ⟨(Real.exp_le_exp.2 (neg_le_neg le)).trans b, a.trans (Real.exp_le_exp.2 le)⟩
  have reg : ∀ x ∈ G, Real.exp (-B) ≤ ρ x ∧ ρ x ≤ Real.exp B := by
    intro x hx
    obtain ⟨full, r⟩ := (memG x).1 hx
    obtain ⟨-, -, d1, d2, s, p⟩ := halves x full
    refine dens x full (Or.inl r) ?_
    have a := cost1_regular h κ hκ hl r.1 r.2.2.1 p d1
    have b := cost1_regular h κ hκ hl r.2.1 r.2.2.2 s d2
    unfold cost2
    linarith
  have slow : ∀ x ∈ G, K.Slow x := by
    intro x hx
    obtain ⟨full, r⟩ := (memG x).1 hx
    have d := ((mem_full h).1 full).1
    obtain ⟨⟨e1, e2⟩, e3, e4⟩ := ends_spec h d
    constructor
    · have p : K.pre x = x.take (K.pre x).length :=
        List.prefix_iff_eq_take.1 (List.take_prefix _ _)
      have nf := r.1 (K.pre x).length (by rw [← p]; omega) (by rw [← p]; omega)
      rw [← p] at nf
      exact not_lt.1 nf
    · have sp : (K.suf x).reverse <+: x.reverse := by
        rw [List.reverse_prefix]
        refine ⟨K.pre x ++ K.mid x, ?_⟩
        exact pre_mid_suf x
      have p : (K.suf x).reverse = x.reverse.take (K.suf x).reverse.length :=
        List.prefix_iff_eq_take.1 sp
      have nf := r.2.1 (K.suf x).reverse.length
        (by rw [← p, wdur_reverse]; omega) (by rw [← p, wdur_reverse]; omega)
      rw [← p] at nf
      unfold Fast at nf
      rw [wdur_reverse, K.wdisp_reverse] at nf
      exact not_lt.1 nf
  have new : ∀ x ∈ G, ∀ y, K.ker x y ≠ 0 → y ∈ K.full ∧ Real.exp (-B) ≤ ρ y := by
    intro x hx y hk
    obtain ⟨full, r⟩ := (memG x).1 hx
    have yf := ((mem_free h).1 (mem_free_of_ker h full (slow x hx) hk)).1
    refine ⟨yf, (dens y yf (Or.inr ⟨x, full, r, hk⟩) ?_).1⟩
    obtain ⟨-, -, d1, d2, s, p⟩ := halves y yf
    obtain ⟨q, hq, eq⟩ := of_ker_ne_zero hk
    obtain ⟨q1, q2⟩ := mem_product.1 hq
    obtain ⟨m1, s1, -, -, g1⟩ := block_spec h (abs_le_of_slow (slow x hx).1) q1
    obtain ⟨m2, s2, -, -, g2⟩ := block_spec h (abs_le_of_slow (slow x hx).2) q2
    have d := ((mem_full h).1 full).1
    obtain ⟨⟨e1, e2⟩, e3, e4⟩ := ends_spec h d
    have x3 := pre_mid_suf (K := K) x
    have a := cost1_replaced h κ hκ hl hT (a := K.pre x) (a' := q.1) (m := K.mid x) (c := K.suf x)
      (c' := q.2) (u := K.half K.T y) (x3.symm ▸ r.1) (x3.symm ▸ r.2.2.1) (x3.symm ▸ d) g1 m1 s1
      e1 e2 m2 e4 (eq.symm ▸ p) d1
    have rx : (K.suf x).reverse ++ (K.mid x).reverse ++ (K.pre x).reverse = x.reverse := by
      conv_rhs => rw [← x3]
      rw [List.reverse_append, List.reverse_append, List.append_assoc]
    have ry : q.2.reverse ++ (K.mid x).reverse ++ q.1.reverse = y.reverse := by
      rw [← eq, List.reverse_append, List.reverse_append, List.append_assoc]
    have b := cost1_replaced h κ hκ hl hT (a := (K.suf x).reverse) (a' := q.2.reverse)
      (m := (K.mid x).reverse) (c := (K.pre x).reverse) (c' := q.1.reverse)
      (u := (y.drop (K.cutT K.T y)).reverse) (rx.symm ▸ r.2.1) (rx.symm ▸ r.2.2.2)
      (by rw [rx, wdur_reverse]; exact d) (fun z hz ↦ g2 z (List.mem_reverse.1 hz))
      (by rw [wdur_reverse, wdur_reverse]; exact m2)
      (by rw [K.wdisp_reverse, K.wdisp_reverse]; exact s2)
      (by rw [wdur_reverse]; exact e3) (by rw [wdur_reverse]; exact e4)
      (by rw [wdur_reverse, wdur_reverse]; exact m1) (by rw [wdur_reverse]; exact e2)
      (ry.symm ▸ s) d2
    unfold cost2
    linarith
  -- the masses
  set Zf := ∑ w ∈ K.free, K.wwt w with hZf
  have Zfpos : 0 < Zf := sum_free_pos h
  have Zlow := free_mass_ge h sym
  rw [← hZf] at Zlow
  have T0 : (0 : ℝ) < K.T + 1 := by positivity
  have gap : 36000 * (K.T + 1) * Real.exp (C0 + B - 3 * K.l₁ / 100) ≤ 36 / 100 := by
    have le : C0 + B - 3 * K.l₁ / 100 ≤ 3 * C0 + 90 * ε * K.l₁ - 3 * K.l₁ / 100 := by
      have := mul_nonneg ε0 l1
      rw [hB]
      linarith
    have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 le)
      (show (0 : ℝ) ≤ 36000 * (K.T + 1) by positivity)
    linarith
  have badfree : ∑ w ∈ K.free with w ∉ G, K.wwt w ≤ 6000 * Real.exp (-(K.l₁ : ℝ) / 20) := by
    have r := sum_bad_le h κ (ε := 0) (C0 := 0) le_rfl (by norm_num) (by rw [zero_mul]; norm_num)
      hl hT (ρ := fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
      (fun _ _ _ _ ↦ by rw [zero_mul, add_zero, Real.exp_zero])
      (K.free.filter fun w ↦ w ∉ G) (fun w hw ↦ by
        obtain ⟨a, b⟩ := mem_filter.1 hw
        have f := ((mem_free h).1 a).1
        exact ⟨f, fun c ↦ b ((memG w).2 ⟨f, c⟩)⟩)
    simp only [mul_one, zero_sub] at r
    rwa [neg_div]
  have hG : Zf / 2 ≤ ∑ w ∈ K.free.filter (· ∈ G), K.wwt w := by
    have split := sum_filter_add_sum_filter_not K.free (· ∈ G) K.wwt
    rw [← hZf] at split
    have small : 6000 * Real.exp (-(K.l₁ : ℝ) / 20) ≤ Zf / 2 := by
      have a : Real.exp (-(K.l₁ : ℝ) / 20) =
          Real.exp (-(3 * (K.l₁ : ℝ) / 100)) * Real.exp (-(K.l₁ : ℝ) / 50) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have b : 36000 * (K.T + 1) * Real.exp (-(3 * (K.l₁ : ℝ) / 100)) ≤ 1 := by
        have le : -(3 * (K.l₁ : ℝ) / 100) ≤ 3 * C0 + 90 * ε * K.l₁ - 3 * K.l₁ / 100 := by
          have := mul_nonneg ε0 l1
          linarith
        have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 le)
          (show (0 : ℝ) ≤ 36000 * (K.T + 1) by positivity)
        have z := mul_nonneg T0.le
          (Real.exp_pos (3 * C0 + 90 * ε * K.l₁ - 3 * K.l₁ / 100)).le
        linarith
      rw [div_le_iff₀ (by positivity)] at Zlow
      have c := mul_le_mul_of_nonneg_right b (Real.exp_pos (-(K.l₁ : ℝ) / 50)).le
      have e : 36000 * (K.T + 1) * Real.exp (-(K.l₁ : ℝ) / 20) ≤ 3 * (K.T + 1) * Zf := by
        rw [a]
        linarith
      have f : (K.T + 1 : ℝ) * (12000 * Real.exp (-(K.l₁ : ℝ) / 20)) ≤ (K.T + 1) * Zf := by
        linarith
      have := le_of_mul_le_mul_left f T0
      linarith
    linarith
  -- the true law
  set π := K.trueLaw ρ with hπ
  set Zt := ∑ y : ↥K.full, K.wwt y.1 * ρ y.1 with hZt
  have wr0 : ∀ y : ↥K.full, 0 ≤ K.wwt y.1 * ρ y.1 := fun y ↦
    mul_nonneg (wwt_nonneg h _) (ρ0 _ y.2)
  have ZtG : Real.exp (-B) * (Zf / 2) ≤ Zt := by
    refine (mul_le_mul_of_nonneg_left hG (Real.exp_pos _).le).trans ?_
    rw [mul_sum, hZt, sum_coe_sort K.full fun w ↦ K.wwt w * ρ w]
    refine (sum_le_sum fun w hw ↦ ?_).trans
      (sum_le_sum_of_subset_of_nonneg (s := K.free.filter (· ∈ G)) (fun w hw ↦ ?_)
        fun w hw _ ↦ mul_nonneg (wwt_nonneg h w) (ρ0 w hw))
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (reg w (mem_filter.1 hw).2).1 (wwt_nonneg h w)
    · exact ((memG w).1 (mem_filter.1 hw).2).1
  have Ztpos : 0 < Zt := lt_of_lt_of_le (mul_pos (Real.exp_pos _) (by positivity)) ZtG
  have πv : ∀ x, π x = K.wwt x.1 * ρ x.1 / Zt := fun x ↦ rfl
  have πP : IsProbability π := by
    refine ⟨fun x ↦ ?_, ?_⟩
    · rw [πv]
      exact div_nonneg (wr0 x) Ztpos.le
    · rw [sum_congr rfl fun x _ ↦ πv x, ← sum_div, div_self Ztpos.ne']
  set η := 36000 * (K.T + 1) * Real.exp (C0 + B - 3 * K.l₁ / 100) with hη
  have η0 : 0 ≤ η := mul_nonneg (by positivity) (Real.exp_pos _).le
  have badπ : ∑ x : ↥K.full with x.1 ∉ G, π x ≤ η := by
    have r := sum_bad_le h κ ε0 ε1 εκ hl hT ρ0 hup (K.full.filter fun w ↦ w ∉ G) (fun w hw ↦ by
      obtain ⟨f, b⟩ := mem_filter.1 hw
      exact ⟨f, fun c ↦ b ((memG w).2 ⟨f, c⟩)⟩)
    have e : ∑ x : ↥K.full with x.1 ∉ G, π x =
        (∑ w ∈ K.full with w ∉ G, K.wwt w * ρ w) / Zt := by
      rw [sum_congr rfl fun x _ ↦ πv x, ← sum_div, sum_filter, sum_filter,
        sum_coe_sort K.full fun w ↦ if w ∉ G then K.wwt w * ρ w else 0]
    rw [e, div_le_iff₀ Ztpos]
    refine r.trans (le_trans ?_ (mul_le_mul_of_nonneg_left ZtG η0))
    have a : η * (Real.exp (-B) * (Zf / 2)) =
        18000 * Real.exp (C0 - 3 * K.l₁ / 100) * ((K.T + 1) * Zf) := by
      have : Real.exp (C0 + B - 3 * K.l₁ / 100) * Real.exp (-B) =
          Real.exp (C0 - 3 * K.l₁ / 100) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [← this, hη]
      ring
    have b : Real.exp (C0 - K.l₁ / 20) =
        Real.exp (C0 - 3 * K.l₁ / 100) * Real.exp (-(K.l₁ : ℝ) / 50) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have c : Real.exp (-(K.l₁ : ℝ) / 50) ≤ 3 * ((K.T + 1) * Zf) := by
      rw [div_le_iff₀ (by positivity)] at Zlow
      linarith
    rw [a, b]
    have := mul_le_mul_of_nonneg_left c (Real.exp_pos (C0 - 3 * K.l₁ / 100)).le
    linarith
  -- the words with quiet ends have a large part of the true law
  have B10pos : 1 ≤ K.B10 := by
    unfold B10
    have a : (1 : ℝ) ≤ (2 * K.l + 1) ^ 2 := by
      refine one_le_pow₀ ?_
      have : (0 : ℝ) ≤ K.l := Nat.cast_nonneg _
      linarith
    have b : (1 : ℝ) ≤ ((K.l₁ + 2 * K.l + 1) * Real.exp ((K.l₁ + 2 * K.l : ℕ) / 500)) ^ 2 := by
      refine one_le_pow₀ (one_le_mul_of_one_le_of_one_le ?_ (Real.one_le_exp (by positivity)))
      have : (0 : ℝ) ≤ K.l := Nat.cast_nonneg _
      linarith
    exact one_le_mul_of_one_le_of_one_le a b
  set D := K.B10 * Real.exp (2 * B) with hD
  have Dpos : 0 < D := mul_pos (by linarith) (Real.exp_pos _)
  set Q := K.quietSet with hQ
  have hrep : ∀ x ∈ G, x ∈ K.full → ∀ y, K.ker x y ≠ 0 → ρ x ≤ Real.exp (2 * B) * ρ y := by
    intro x hx _ y hk
    have a := (reg x hx).2
    have b := (new x hx y hk).2
    refine a.trans ?_
    have e : Real.exp B = Real.exp (2 * B) * Real.exp (-B) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left b (Real.exp_pos _).le
  have πGQ : ∑ x : ↥K.full with x.1 ∈ G, π x ≤ D * ∑ y ∈ Q, π y := by
    have e : ∑ x : ↥K.full with x.1 ∈ G, π x = ∑ y ∈ Q, ∑ x : ↥K.full with x.1 ∈ G,
        π x * K.ker x.1 y.1 := by
      rw [sum_comm]
      refine sum_congr rfl fun x hx ↦ ?_
      have a : ∑ y ∈ Q, K.ker x.1 y.1 = 1 := by
        have b : ∑ y ∈ Q, K.ker x.1 y.1 =
            ∑ y : ↥K.full, if y.1 ∈ K.free then K.ker x.1 y.1 else 0 := by
          have c : ∑ y ∈ Q, K.ker x.1 y.1 =
              ∑ y : ↥K.full, if y ∈ Q then K.ker x.1 y.1 else 0 := by
            rw [sum_ite_mem, univ_inter]
          rw [c]
          exact sum_congr rfl fun y _ ↦ if_congr (mem_quietSet h) rfl rfl
        rw [b, sum_full_free h fun w ↦ K.ker x.1 w,
          sum_ker h x.2 (slow _ (mem_filter.1 hx).2)]
      rw [← mul_sum, a, mul_one]
    rw [e, mul_sum]
    refine sum_le_sum fun y _ ↦ ?_
    have key := sum_replace_le h G (y := y.1) fun x hx ↦ ⟨((memG x).1 hx).1, slow x hx⟩
    have pt : ∀ x : ↥K.full, x.1 ∈ G → π x * K.ker x.1 y.1 ≤
        Real.exp (2 * B) * ρ y.1 / Zt * (K.wwt x.1 * K.ker x.1 y.1) := by
      intro x hx
      by_cases c : K.ker x.1 y.1 = 0
      · rw [c, mul_zero, mul_zero, mul_zero]
      have r := hrep x.1 hx x.2 y.1 c
      have w := mul_le_mul_of_nonneg_left r
        (mul_nonneg (wwt_nonneg h x.1) (ker_nonneg (K := K) x.1 y.1))
      have d := div_le_div_of_nonneg_right w Ztpos.le
      rw [πv]
      refine le_trans (le_of_eq ?_) (d.trans_eq ?_) <;> ring
    refine (sum_le_sum fun x hx ↦ pt x (mem_filter.1 hx).2).trans ?_
    rw [← mul_sum]
    have e' : ∑ x : ↥K.full with x.1 ∈ G, K.wwt x.1 * K.ker x.1 y.1 =
        ∑ x ∈ G, K.wwt x * K.ker x y.1 := by
      rw [sum_filter, sum_coe_sort K.full fun w ↦ if w ∈ G then K.wwt w * K.ker w y.1 else 0,
        sum_ite_mem, inter_eq_right.2 fun w hw ↦ ((memG w).1 hw).1]
    rw [e']
    have c0 : 0 ≤ Real.exp (2 * B) * ρ y.1 / Zt :=
      div_nonneg (mul_nonneg (Real.exp_pos _).le (ρ0 _ y.2)) Ztpos.le
    refine (mul_le_mul_of_nonneg_left key c0).trans_eq ?_
    rw [πv, hD]
    ring
  have half : 1 / 2 ≤ ∑ x : ↥K.full with x.1 ∈ G, π x := by
    have split := sum_filter_add_sum_filter_not univ (fun x : ↥K.full ↦ x.1 ∈ G) π
    rw [πP.sum_eq_one] at split
    linarith
  have πQ : 1 / (2 * D) ≤ ∑ y ∈ Q, π y := by
    rw [div_le_iff₀ (by positivity)]
    have := half.trans πGQ
    linarith
  have πQpos : 0 < ∑ y ∈ Q, π y := lt_of_lt_of_le (by positivity) πQ
  have invQ : 1 / ∑ y ∈ Q, π y ≤ 2 * D := by
    refine (one_div_le_one_div_of_le (by positivity) πQ).trans_eq ?_
    rw [one_div_one_div]
  have badQ : ∑ x : ↥K.full with x.1 ∉ G, condLaw π Q x ≤ 2 * D * η := by
    have le : ∀ x, condLaw π Q x ≤ (1 / ∑ y ∈ Q, π y) * π x := by
      intro x
      unfold condLaw
      split_ifs
      · rw [one_div_mul_eq_div]
      · exact mul_nonneg (div_nonneg zero_le_one πQpos.le) (πP.nonneg x)
    refine (sum_le_sum fun x _ ↦ le x).trans ?_
    rw [← mul_sum]
    exact mul_le_mul invQ badπ (sum_nonneg fun x _ ↦ πP.nonneg x) (by positivity)
  have main := variance_true_le h ρ0 (b := 2 * B) G slow
    (fun x hx _ ↦ (Real.exp_le_exp.2 (by linarith)).trans (reg x hx).1)
    (fun x hx _ ↦ (reg x hx).2.trans (Real.exp_le_exp.2 (by linarith))) hrep hG h1 h2 g lo hi hg
  rw [← hπ, ← hQ] at main
  refine main.trans (add_le_add le_rfl ?_)
  have e4 : Real.exp (2 * (2 * B)) = Real.exp (4 * B) := by
    congr 1
    ring
  have eE : 0 ≤ K.wordEnergy (fun w ↦ if w ∈ G then g w else lo) := by
    unfold wordEnergy
    refine sum_nonneg fun n _ ↦ mul_nonneg ?_ (div_nonneg (sum_nonneg fun x _ ↦
      add_nonneg ?_ (sum_nonneg fun i _ ↦ sq_nonneg _)) (Nat.cast_nonneg _))
    · exact div_nonneg (exact_nonneg h n) (sum_nonneg fun m _ ↦ exact_nonneg h m)
    · unfold swapSum
      exact sum_nonneg fun i _ ↦ sq_nonneg _
  rw [e4]
  have bad0 : 0 ≤ ∑ x : ↥K.full with x.1 ∉ G, condLaw π Q x :=
    sum_nonneg fun x _ ↦ (condLaw_isProbability πP πQpos).nonneg x
  have inner : 2 * Real.exp (4 * B) *
        (2000 * (K.T : ℝ) ^ 8 * 200 ^ K.l * K.wordEnergy (fun w ↦ if w ∈ G then g w else lo)
          + (4 * Real.exp (1 - K.T / 250)
              + 2 * ((K.T + 1) ^ 2 * Real.exp (2 - 5 * K.T / 1000))) * (hi - lo) ^ 2)
        + (∑ x : ↥K.full with x.1 ∉ G, condLaw π Q x) * (hi - lo) ^ 2 ≤
      2 * Real.exp (4 * B) *
        (2000 * (K.T : ℝ) ^ 8 * 200 ^ K.l * K.wordEnergy (fun w ↦ if w ∈ G then g w else lo)
          + (4 * Real.exp (1 - K.T / 250)
              + 2 * ((K.T + 1) ^ 2 * Real.exp (2 - 5 * K.T / 1000))) * (hi - lo) ^ 2)
        + 2 * D * η * (hi - lo) ^ 2 :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right badQ (sq_nonneg _))
  have outer : 2 * (K.B10 * Real.exp (2 * B) + 1 / ∑ y ∈ Q, π y) ≤ 6 * D := by
    rw [← hD]
    linarith
  refine mul_le_mul outer inner ?_ (by positivity)
  refine add_nonneg (mul_nonneg (by positivity) (add_nonneg ?_ ?_))
    (mul_nonneg bad0 (sq_nonneg _))
  · exact mul_nonneg (by positivity) eE
  · refine mul_nonneg (add_nonneg ?_ ?_) (sq_nonneg _)
    · positivity
    · positivity

end Kinds

end ColdIsing.Words
