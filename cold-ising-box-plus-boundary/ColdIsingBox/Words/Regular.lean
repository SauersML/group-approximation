/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Words.Replace

/-!
# Typical words: estimate (9)

Section 6 of the paper on surfaces.  `Kinds.variance_true_le` assumes a set `G` of typical words,
bounds on the density `rho` on it, and that `G` carries half of the free mass.  Here `G` is the set
of **regular** words, and all these assumptions are proved from a bound on `log rho` by the sizes
of the letters, each weighted by a factor that decays in time (`Kinds.cost1`).

* `Kinds.sum_cost_le`: tilting the weights of the letters by the cost changes a sum over words,
  none of which starts another, by a bounded factor only.
* `Kinds.sum_bad_le` (estimate (9)): the words which are not regular have small weight, also
  with the density `rho`.
* `Kinds.free_mass_ge`: **the cost of conditioning on the end point** is polynomial.  The paper
  uses the local limit theorem; here the defects are symmetric and a word of duration `T` with a
  given end is made of two halves, so Cauchy-Schwarz suffices.
* `Kinds.variance_regular_le`: the variance under the true law of the words.

The caller (P7) supplies the symmetry of the kinds of defects and the two bounds on `rho`.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov

namespace ColdIsing.Words

attribute [local instance 2000] sumBEq optionBEq

/-! ## 1. Weights that depend on the time -/

/-- The product of the weights of the letters, each taken at the time at which it begins. -/
noncomputable def oprod {α : Type*} (q : ℕ → α → ℝ) (d : α → ℕ) : ℕ → List α → ℝ
  | _, [] => 1
  | t, a :: w => q t a * oprod q d (t + d a) w

theorem oprod_nonneg {α : Type*} {q : ℕ → α → ℝ} (q0 : ∀ t a, 0 ≤ q t a) (d : α → ℕ)
    (t : ℕ) (w : List α) : 0 ≤ oprod q d t w := by
  induction w generalizing t with
  | nil => exact zero_le_one
  | cons a w ih => exact mul_nonneg (q0 _ _) (ih _)

/-- **Kraft's inequality with weights that depend on the time.** -/
theorem kraft_time {α : Type*} [Fintype α] [DecidableEq α] {q : ℕ → α → ℝ} {d : α → ℕ}
    (d1 : ∀ a, 1 ≤ d a) (q0 : ∀ t a, 0 ≤ q t a) {δ : ℕ → ℝ} (δ0 : ∀ t, 0 ≤ δ t)
    (h1 : ∀ t, ∑ a, q t a ≤ 1 + δ t) (E : ℕ) (S : Finset (List α)) (t : ℕ)
    (hS : ∀ v ∈ S, ∀ w ∈ S, v <+: w → v = w) (hE : ∀ w ∈ S, t + (w.map d).sum ≤ E) :
    ∑ w ∈ S, oprod q d t w ≤ Real.exp (∑ τ ∈ Ico t E, δ τ) := by
  have F0 : ∀ t, 0 ≤ ∑ τ ∈ Ico t E, δ τ := fun t ↦ sum_nonneg fun τ _ ↦ δ0 τ
  have Fm : ∀ s t, s ≤ t → ∑ τ ∈ Ico t E, δ τ ≤ ∑ τ ∈ Ico s E, δ τ := fun s t h ↦
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left h) fun τ _ _ ↦ δ0 τ
  have main : ∀ (n : ℕ) (S : Finset (List α)) (t : ℕ), (∀ w ∈ S, w.length ≤ n) →
      (∀ v ∈ S, ∀ w ∈ S, v <+: w → v = w) → (∀ w ∈ S, t + (w.map d).sum ≤ E) →
      ∑ w ∈ S, oprod q d t w ≤ Real.exp (∑ τ ∈ Ico t E, δ τ) := by
    intro n
    induction n with
    | zero =>
      intro S t hn _ _
      have sub : S ⊆ {[]} := fun w hw ↦
        mem_singleton.2 (List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (hn w hw)))
      rcases subset_singleton_iff.1 sub with e | e
      · rw [e, sum_empty]
        exact (Real.exp_pos _).le
      · rw [e, sum_singleton]
        exact Real.one_le_exp (F0 t)
    | succ n ih =>
      intro S t hn hS hE
      by_cases nil : [] ∈ S
      · have e : S = {[]} := by
          refine eq_singleton_iff_unique_mem.2 ⟨nil, fun w hw ↦ ?_⟩
          exact (hS [] nil w hw List.nil_prefix).symm
        rw [e, sum_singleton]
        exact Real.one_le_exp (F0 t)
      rcases S.eq_empty_or_nonempty with e0 | ⟨w0, hw0⟩
      · rw [e0, sum_empty]
        exact (Real.exp_pos _).le
      have tE : t < E := by
        cases w0 with
        | nil => exact absurd hw0 nil
        | cons a w =>
          have := hE _ hw0
          rw [List.map_cons, List.sum_cons] at this
          have := d1 a
          omega
      set T : α → Finset (List α) := fun a ↦ (S.image List.tail).filter fun w ↦ a :: w ∈ S with hT
      have memT : ∀ a w, w ∈ T a ↔ a :: w ∈ S := by
        intro a w
        rw [hT]
        dsimp only
        rw [mem_filter, mem_image]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨a :: w, h, rfl⟩, h⟩⟩
      have split : S = univ.biUnion fun a ↦ (T a).image (List.cons a) := by
        ext w
        rw [mem_biUnion]
        constructor
        · intro hw
          cases w with
          | nil => exact absurd hw nil
          | cons a w => exact ⟨a, mem_univ _, mem_image.2 ⟨w, (memT a w).2 hw, rfl⟩⟩
        · rintro ⟨a, -, h⟩
          obtain ⟨v, hv, rfl⟩ := mem_image.1 h
          exact (memT a v).1 hv
      have disj : ((univ : Finset α) : Set α).PairwiseDisjoint
          fun a ↦ (T a).image (List.cons a) := by
        intro x _ y _ hxy
        rw [Function.onFun, disjoint_left]
        intro w hx hy
        obtain ⟨u, -, rfl⟩ := mem_image.1 hx
        obtain ⟨v, -, e⟩ := mem_image.1 hy
        exact hxy (List.cons.inj e).1.symm
      have each : ∀ a, ∑ w ∈ (T a).image (List.cons a), oprod q d t w ≤
          q t a * Real.exp (∑ τ ∈ Ico (t + 1) E, δ τ) := by
        intro a
        rw [sum_image fun _ _ _ _ e ↦ (List.cons.inj e).2]
        simp only [oprod]
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (q0 _ _)
        refine (ih (T a) (t + d a) (fun w hw ↦ ?_) (fun v hv w hw p ↦ ?_) fun w hw ↦ ?_).trans
          (Real.exp_le_exp.2 (Fm _ _ (by have := d1 a; omega)))
        · have := hn _ ((memT a w).1 hw)
          simpa using this
        · have := hS _ ((memT a v).1 hv) _ ((memT a w).1 hw) (List.cons_prefix_cons.2 ⟨rfl, p⟩)
          exact (List.cons.inj this).2
        · have := hE _ ((memT a w).1 hw)
          rw [List.map_cons, List.sum_cons] at this
          omega
      have eq : ∑ w ∈ S, oprod q d t w =
          ∑ a, ∑ w ∈ (T a).image (List.cons a), oprod q d t w := by
        conv_lhs => rw [split]
        exact sum_biUnion disj
      rw [eq]
      refine (sum_le_sum fun a _ ↦ each a).trans ?_
      rw [← sum_mul, sum_eq_sum_Ico_succ_bot tE, Real.exp_add]
      refine mul_le_mul_of_nonneg_right ((h1 t).trans ?_) (Real.exp_pos _).le
      rw [add_comm]
      exact Real.add_one_le_exp _
  exact main (S.sup List.length) S t (fun w hw ↦ le_sup (f := List.length) hw) hS hE

/-- **Splitting words** after the number of letters `n`. -/
theorem sum_split_le {α : Type*} [DecidableEq α] (S : Finset (List α))
    (hS : ∀ v ∈ S, ∀ w ∈ S, v <+: w → v = w) (n : List α → ℕ) (F A : List α → ℝ)
    (B : List α → List α → ℝ) (A0 : ∀ v ∈ S.image (fun u ↦ u.take (n u)), 0 ≤ A v)
    (hF : ∀ u ∈ S, F u ≤ A (u.take (n u)) * B (u.take (n u)) (u.drop (n u))) (C : ℝ)
    (hB : ∀ v ∈ S.image (fun u ↦ u.take (n u)), ∀ T : Finset (List α),
      (∀ x ∈ T, ∀ y ∈ T, x <+: y → x = y) → (∀ x ∈ T, v ++ x ∈ S) → ∑ x ∈ T, B v x ≤ C) :
    ∑ u ∈ S, F u ≤ C * ∑ v ∈ S.image (fun u ↦ u.take (n u)), A v := by
  rw [← sum_fiberwise_of_maps_to (s := S) (t := S.image fun u ↦ u.take (n u))
    (g := fun u ↦ u.take (n u)) (fun u hu ↦ mem_image_of_mem _ hu), mul_sum]
  refine sum_le_sum fun v hv ↦ ?_
  set X := S.filter fun u ↦ u.take (n u) = v with hX
  have back : ∀ u ∈ X, v ++ u.drop (n u) = u := by
    intro u hu
    rw [← (mem_filter.1 hu).2, List.take_append_drop]
  have inj : Set.InjOn (fun u ↦ u.drop (n u)) X := by
    intro a ha b hb e
    dsimp only at e
    rw [← back a ha, ← back b hb, e]
  have step : ∑ u ∈ X, F u ≤ ∑ u ∈ X, A v * B v (u.drop (n u)) := by
    refine sum_le_sum fun u hu ↦ ?_
    have := hF u (mem_filter.1 hu).1
    rwa [(mem_filter.1 hu).2] at this
  refine step.trans ?_
  rw [← mul_sum, mul_comm C, ← sum_image (f := B v) inj]
  refine mul_le_mul_of_nonneg_left (hB v hv _ (fun x hx y hy p ↦ ?_) fun x hx ↦ ?_) (A0 v hv)
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
    have q : a <+: b := by
      rw [← back a ha, ← back b hb]
      exact (List.prefix_append_right_inj v).2 p
    have e := hS a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 q
    rw [e]
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    rw [back a ha]
    exact (mem_filter.1 ha).1

theorem sum_exp_neg_div_le {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ∑ τ ∈ range n, Real.exp (-(τ : ℝ) / c) ≤ c + 1 := by
  set r := Real.exp (-(1 / c)) with hr
  have e : ∀ τ : ℕ, Real.exp (-(τ : ℝ) / c) = r ^ τ := by
    intro τ
    rw [hr, ← Real.exp_nat_mul]
    congr 1
    ring
  have r0 : 0 ≤ r := (Real.exp_pos _).le
  have r1 : r ≤ c / (c + 1) := by
    have a : (c + 1) / c ≤ Real.exp (1 / c) := by
      have := Real.add_one_le_exp (1 / c)
      have b : (c + 1) / c = 1 / c + 1 := by
        field_simp
        ring
      rw [b]
      exact this
    rw [hr, Real.exp_neg]
    refine (inv_anti₀ (div_pos (by linarith) hc) a).trans_eq ?_
    rw [inv_div]
  have gap : 1 / (c + 1) ≤ 1 - r := by
    have a : 1 - c / (c + 1) = 1 / (c + 1) := by
      have : c + 1 ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have g := geom_sum_mul_neg r n
  have s0 : 0 ≤ ∑ τ ∈ range n, r ^ τ := sum_nonneg fun τ _ ↦ pow_nonneg r0 _
  have le : (∑ τ ∈ range n, r ^ τ) * (1 / (c + 1)) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left gap s0).trans ?_
    rw [g]
    have := pow_nonneg r0 n
    linarith
  rw [sum_congr rfl fun τ _ ↦ e τ]
  rw [mul_one_div, div_le_one (by linarith)] at le
  exact le

namespace Kinds

variable {A : Type*} [Fintype A] [DecidableEq A] (K : Kinds A)

/-! ## 2. The cost of a word -/

/-- The size of a letter. -/
def sz : Bool ⊕ A → ℕ
  | .inl _ => 1
  | .inr a => K.w a

/-- The total size. -/
def zsum (w : List (Bool ⊕ A)) : ℕ := (w.map K.sz).sum

/-- The factor of a letter of size `z` that begins at the time `τ`. -/
noncomputable def gfac (κ τ z : ℕ) : ℝ := Real.exp (-(τ : ℝ) / 64) + if τ ≤ κ * z then 1 else 0

/-- The sizes of the letters of a word that begins at the time `τ`, with their factors. -/
noncomputable def costF (κ : ℕ) : ℕ → List (Bool ⊕ A) → ℝ
  | _, [] => 0
  | τ, x :: u => (K.sz x : ℝ) * gfac κ τ (K.sz x) + costF κ (τ + K.dur x) u

/-- A word is **fast** if it moves by more than three quarters of its duration. -/
def Fast (v : List (Bool ⊕ A)) : Prop := 3 * (K.wdur v : ℤ) < 4 * |K.wdisp v|

instance (v : List (Bool ⊕ A)) : Decidable (K.Fast v) := inferInstanceAs (Decidable (_ < _))

/-- The number of letters of the longest fast beginning. -/
noncomputable def lastFast (u : List (Bool ⊕ A)) : ℕ :=
  Nat.findGreatest (fun j ↦ K.Fast (u.take j)) u.length

/-- The longest fast beginning. -/
noncomputable def head (u : List (Bool ⊕ A)) : List (Bool ⊕ A) := u.take (K.lastFast u)

/-- **The cost of a word** that begins at the start of the step: up to its longest fast beginning
the whole sizes (twice), and afterwards the sizes with their factors. -/
noncomputable def cost1 (κ : ℕ) (u : List (Bool ⊕ A)) : ℝ :=
  2 * (K.zsum (K.head u) : ℝ) + K.costF κ (K.wdur (K.head u)) (u.drop (K.lastFast u))

theorem gfac_nonneg (κ τ z : ℕ) : 0 ≤ gfac κ τ z :=
  add_nonneg (Real.exp_pos _).le (by split_ifs <;> norm_num)

theorem gfac_le_two (κ τ z : ℕ) : gfac κ τ z ≤ 2 := by
  have a : Real.exp (-(τ : ℝ) / 64) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : (0 : ℝ) ≤ τ := Nat.cast_nonneg _
    linarith
  unfold gfac
  split_ifs <;> linarith

theorem sum_gfac_le (κ z τ₀ E : ℕ) : ∑ τ ∈ Ico τ₀ E, gfac κ τ z ≤ 65 + (κ * z + 1 : ℕ) := by
  have sub : Ico τ₀ E ⊆ range E := by
    intro x hx
    exact mem_range.2 (mem_Ico.1 hx).2
  refine (sum_le_sum_of_subset_of_nonneg sub fun τ _ _ ↦ gfac_nonneg _ _ _).trans ?_
  unfold gfac
  rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · exact (sum_exp_neg_div_le (by norm_num : (0 : ℝ) < 64) E).trans_eq (by norm_num)
  · rw [sum_boole]
    have : (range E).filter (fun τ ↦ τ ≤ κ * z) ⊆ range (κ * z + 1) := by
      intro x hx
      exact mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hx).2)
    exact_mod_cast (card_le_card this).trans_eq (card_range _)

theorem zsum_append (a b : List (Bool ⊕ A)) : K.zsum (a ++ b) = K.zsum a + K.zsum b := by
  simp [zsum]

theorem zsum_reverse (a : List (Bool ⊕ A)) : K.zsum a.reverse = K.zsum a := by
  simp [zsum, List.sum_reverse]

theorem wdisp_reverse (w : List (Bool ⊕ A)) : K.wdisp w.reverse = K.wdisp w := by
  simp [wdisp, List.sum_reverse]

theorem wwt_reverse (w : List (Bool ⊕ A)) : K.wwt w.reverse = K.wwt w := by
  simp [wwt, List.prod_reverse]

theorem costF_append (κ τ : ℕ) (a b : List (Bool ⊕ A)) :
    K.costF κ τ (a ++ b) = K.costF κ τ a + K.costF κ (τ + K.wdur a) b := by
  induction a generalizing τ with
  | nil => simp [costF, wdur]
  | cons x a ih =>
    have e : K.wdur (x :: a) = K.dur x + K.wdur a := by simp [wdur]
    rw [List.cons_append]
    simp only [costF]
    rw [ih, e, add_assoc τ, add_assoc]

theorem costF_nonneg (κ τ : ℕ) (u : List (Bool ⊕ A)) : 0 ≤ K.costF κ τ u := by
  induction u generalizing τ with
  | nil => exact le_rfl
  | cons x u ih => exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (gfac_nonneg _ _ _)) (ih _)

theorem costF_le_two (κ τ : ℕ) (u : List (Bool ⊕ A)) : K.costF κ τ u ≤ 2 * (K.zsum u : ℝ) := by
  induction u generalizing τ with
  | nil => simp [costF, zsum]
  | cons x u ih =>
    have e : K.zsum (x :: u) = K.sz x + K.zsum u := by simp [zsum]
    simp only [costF]
    rw [e, Nat.cast_add, mul_add]
    refine add_le_add ?_ (ih _)
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (gfac_le_two _ _ _) (Nat.cast_nonneg _)

theorem cost1_nonneg (κ : ℕ) (u : List (Bool ⊕ A)) : 0 ≤ K.cost1 κ u :=
  add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (K.costF_nonneg _ _ _)

theorem head_nil_or_fast (u : List (Bool ⊕ A)) : K.head u = [] ∨ K.Fast (K.head u) := by
  by_cases c : K.lastFast u = 0
  · left
    unfold head
    rw [c, List.take_zero]
  · right
    exact Nat.findGreatest_of_ne_zero (P := fun j ↦ K.Fast (u.take j)) rfl c

theorem le_lastFast {u : List (Bool ⊕ A)} {j : ℕ} (hj : j ≤ u.length) (hf : K.Fast (u.take j)) :
    j ≤ K.lastFast u :=
  Nat.le_findGreatest (P := fun j ↦ K.Fast (u.take j)) hj hf

theorem lastFast_le (u : List (Bool ⊕ A)) : K.lastFast u ≤ u.length := Nat.findGreatest_le _

theorem wdur_take_mono (u : List (Bool ⊕ A)) {i j : ℕ} (h : i ≤ j) :
    K.wdur (u.take i) ≤ K.wdur (u.take j) := by
  have e : u.take j = u.take i ++ (u.take j).drop i := by
    conv_lhs => rw [← List.take_append_drop i (u.take j), List.take_take, Nat.min_eq_left h]
  rw [e, wdur_append]
  exact Nat.le_add_right _ _

/-! ## 3. Tilted weights -/

variable {K} (h : K.Good)
include h

omit [DecidableEq A] h in
theorem sum_wt : ∑ x, K.wt x = 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [wt, P]
  ring

theorem sum_p_exp_le {c : A → ℝ} (hc : ∀ a, c a ≤ 30 * K.w a) :
    ∑ a, K.p a * Real.exp (c a) ≤ 1 / 1000 :=
  le_trans (sum_le_sum fun a _ ↦
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hc a)) (h.p_pos a).le) h.small

/-- The tilt by the cost changes the weights of the letters by a summable amount. -/
theorem sum_cost_le (κ : ℕ) {ε : ℝ} (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1 / 3000)
    (εκ : ε * (κ + 66) ≤ 1 / 4) (τ₀ : ℕ) (S : Finset (List (Bool ⊕ A)))
    (hS : ∀ v ∈ S, ∀ w ∈ S, v <+: w → v = w) :
    ∑ u ∈ S, K.wwt u * Real.exp (ε * K.costF κ τ₀ u) ≤ 2 := by
  set q : ℕ → Bool ⊕ A → ℝ := fun t x ↦
    K.wt x * Real.exp (ε * ((K.sz x : ℝ) * gfac κ t (K.sz x))) with hq
  set δ : ℕ → ℝ := fun t ↦
    ∑ x, K.wt x * (ε * (K.sz x : ℝ) * Real.exp (2 * ε * K.sz x)) * gfac κ t (K.sz x) with hδ
  have q0 : ∀ t x, 0 ≤ q t x := fun t x ↦ mul_nonneg (wt_nonneg h x) (Real.exp_pos _).le
  have c0 : ∀ x, 0 ≤ K.wt x * (ε * (K.sz x : ℝ) * Real.exp (2 * ε * K.sz x)) := fun x ↦
    mul_nonneg (wt_nonneg h x) (mul_nonneg (mul_nonneg ε0 (Nat.cast_nonneg _)) (Real.exp_pos _).le)
  have δ0 : ∀ t, 0 ≤ δ t := fun t ↦ sum_nonneg fun x _ ↦ mul_nonneg (c0 x) (gfac_nonneg _ _ _)
  have h1 : ∀ t, ∑ x, q t x ≤ 1 + δ t := by
    intro t
    have each : ∀ x, q t x ≤ K.wt x +
        K.wt x * (ε * (K.sz x : ℝ) * Real.exp (2 * ε * K.sz x)) * gfac κ t (K.sz x) := by
      intro x
      set y := ε * ((K.sz x : ℝ) * gfac κ t (K.sz x)) with hy
      have z0 : (0 : ℝ) ≤ K.sz x := Nat.cast_nonneg _
      have y0 : 0 ≤ y := mul_nonneg ε0 (mul_nonneg z0 (gfac_nonneg _ _ _))
      have y2 : y ≤ 2 * ε * K.sz x := by
        have := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (gfac_le_two κ t (K.sz x)) z0) ε0
        linarith
      have e : Real.exp y - 1 ≤ y * Real.exp y := by
        have a := Real.add_one_le_exp (-y)
        have b := mul_le_mul_of_nonneg_left a (Real.exp_pos y).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at b
        linarith
      have f : y * Real.exp y ≤ y * Real.exp (2 * ε * K.sz x) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 y2) y0
      have g := mul_le_mul_of_nonneg_left (e.trans f) (wt_nonneg h x)
      have i : K.wt x * (y * Real.exp (2 * ε * K.sz x)) =
          K.wt x * (ε * (K.sz x : ℝ) * Real.exp (2 * ε * K.sz x)) * gfac κ t (K.sz x) := by
        rw [hy]
        ring
      rw [i, mul_sub, mul_one] at g
      have : q t x = K.wt x * Real.exp y := rfl
      linarith
    refine (sum_le_sum fun x _ ↦ each x).trans_eq ?_
    rw [sum_add_distrib, sum_wt]
  set E := τ₀ + S.sup K.wdur with hE
  have kr := kraft_time (d := K.dur) (fun x ↦ dur_pos h x) q0 δ0 h1 E S τ₀ hS (fun w hw ↦ by
    have : K.wdur w ≤ S.sup K.wdur := le_sup hw
    change τ₀ + K.wdur w ≤ E
    omega)
  have prod : ∀ (u : List (Bool ⊕ A)) (τ : ℕ),
      K.wwt u * Real.exp (ε * K.costF κ τ u) = oprod q K.dur τ u := by
    intro u
    induction u with
    | nil => simp [wwt, costF, oprod]
    | cons x u ih =>
      intro τ
      have a : K.wwt (x :: u) = K.wt x * K.wwt u := by simp [wwt]
      simp only [costF, oprod]
      rw [← ih, a, mul_add, Real.exp_add, hq]
      ring
  have D : ∑ t ∈ Ico τ₀ E, δ t ≤ 1 / 2 := by
    have swap : ∑ t ∈ Ico τ₀ E, δ t = ∑ x, K.wt x * (ε * (K.sz x : ℝ) *
        Real.exp (2 * ε * K.sz x)) * ∑ t ∈ Ico τ₀ E, gfac κ t (K.sz x) := by
      rw [hδ]
      dsimp only
      rw [sum_comm]
      exact sum_congr rfl fun x _ ↦ (mul_sum _ _ _).symm
    have each : ∀ x, K.wt x * (ε * (K.sz x : ℝ) * Real.exp (2 * ε * K.sz x)) *
        ∑ t ∈ Ico τ₀ E, gfac κ t (K.sz x) ≤
        ε * (κ + 66) * (K.wt x * ((K.sz x : ℝ) ^ 2 * Real.exp (2 * ε * K.sz x))) := by
      intro x
      have z1 : 1 ≤ K.sz x := by
        rcases x with b | a
        · exact le_rfl
        · exact h.w_pos a
      have z1' : (1 : ℝ) ≤ K.sz x := by exact_mod_cast z1
      have s : ∑ t ∈ Ico τ₀ E, gfac κ t (K.sz x) ≤ (κ + 66) * (K.sz x : ℝ) := by
        refine (sum_gfac_le _ _ _ _).trans ?_
        push_cast
        have := mul_le_mul_of_nonneg_left z1' (show (0 : ℝ) ≤ 66 by norm_num)
        linarith
      refine (mul_le_mul_of_nonneg_left s (c0 x)).trans_eq ?_
      ring
    have signs : ∀ b : Bool, K.wt (.inl b) *
        ((K.sz (.inl b) : ℝ) ^ 2 * Real.exp (2 * ε * K.sz (.inl b))) =
        K.P * Real.exp (2 * ε) := by
      intro b
      simp [wt, sz]
    have total : ∑ x, K.wt x * ((K.sz x : ℝ) ^ 2 * Real.exp (2 * ε * K.sz x)) ≤ 2 := by
      rw [Fintype.sum_sum_type, Fintype.sum_bool, signs, signs]
      have a : Real.exp (2 * ε) ≤ 1.5 := by
        have b : |2 * ε| ≤ 1 := by
          rw [abs_of_nonneg (by linarith)]
          linarith
        have c := (abs_le.1 (Real.abs_exp_sub_one_le b)).2
        rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 * ε by linarith)] at c
        linarith
      have d : ∑ a : A, K.wt (.inr a) *
          ((K.sz (.inr a) : ℝ) ^ 2 * Real.exp (2 * ε * K.sz (.inr a))) ≤ 1 / 1000 := by
        refine le_trans (sum_le_sum fun a _ ↦ ?_) (sum_p_exp_le h
          (c := fun a ↦ (2 + 2 * ε) * K.w a) fun a ↦ ?_)
        · change K.p a * ((K.w a : ℝ) ^ 2 * Real.exp (2 * ε * K.w a)) ≤ _
          refine mul_le_mul_of_nonneg_left ?_ (h.p_pos a).le
          have w0 : (0 : ℝ) ≤ K.w a := Nat.cast_nonneg _
          have we : (K.w a : ℝ) ≤ Real.exp (K.w a) := by
            have := Real.add_one_le_exp (K.w a : ℝ)
            linarith
          have sq := pow_le_pow_left₀ w0 we 2
          refine (mul_le_mul_of_nonneg_right sq (Real.exp_pos _).le).trans_eq ?_
          rw [sq, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        · exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      have P2 := (P_close h).2
      have P0 : 0 ≤ K.P := le_trans (by norm_num) (P_close h).1
      have pa := mul_le_mul P2 a (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith
    rw [swap]
    refine (sum_le_sum fun x _ ↦ each x).trans ?_
    rw [← mul_sum]
    have k0 : (0 : ℝ) ≤ ε * (κ + 66) := mul_nonneg ε0 (by positivity)
    have := mul_le_mul_of_nonneg_left total k0
    linarith
  rw [sum_congr rfl fun u _ ↦ prod u τ₀]
  refine kr.trans ((Real.exp_le_exp.2 D).trans ?_)
  have b : |(1 / 2 : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg] <;> norm_num
  have c := (abs_le.1 (Real.abs_exp_sub_one_le b)).2
  rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)] at c
  linarith

/-- **Fast words are rare**, also with a tilt by their sizes. -/
theorem sum_fast_tilt_le {η : ℝ} (η0 : 0 ≤ η) (η1 : η ≤ 1 / 1500) {τ : ℕ}
    (S : Finset (List (Bool ⊕ A))) (hS : ∀ w ∈ S, K.wdur w = τ) (hfast : ∀ w ∈ S, K.Fast w) :
    ∑ w ∈ S, K.wwt w * Real.exp (η * K.zsum w) ≤ 2 * Real.exp (-(τ : ℝ) / 5) := by
  obtain ⟨P1, P2⟩ := P_close h
  have side : ∀ u : ℝ, |u| = 1 → ∀ T : Finset (List (Bool ⊕ A)), T ⊆ S →
      (∀ w ∈ T, 3 * (τ : ℝ) / 4 ≤ u * K.wdisp w) →
      ∑ w ∈ T, K.wwt w * Real.exp (η * K.zsum w) ≤ Real.exp (-(τ : ℝ) / 5) := by
    intro u hu T hT hz
    set l := Real.log (2 * K.P * Real.cosh u) + 1 / 300 with hl
    have c1 : 1 ≤ Real.cosh u := Real.one_le_cosh u
    have pos : 0 < 2 * K.P * Real.cosh u := mul_pos (by linarith) (by linarith)
    have low : -(1 / 100) ≤ l := by
      have a : (999 : ℝ) / 1000 ≤ 2 * K.P * Real.cosh u := by
        have := mul_le_mul (show (999 : ℝ) / 1000 ≤ 2 * K.P by linarith) c1 zero_le_one
          (by linarith)
        linarith
      have b : -(1 / 100 : ℝ) ≤ Real.log (999 / 1000) := by
        have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 999 / 1000 by norm_num)
        norm_num at this ⊢
        linarith
      have := b.trans (Real.log_le_log (by norm_num) a)
      rw [hl]
      linarith
    set q : Bool ⊕ A → ℝ := fun x ↦
      K.wt x * Real.exp (η * K.sz x + u * K.disp x - l * K.dur x) with hq
    have signs : ∑ b : Bool, q (.inl b) = Real.exp (η - 1 / 300) := by
      have e : Real.exp l = 2 * K.P * Real.cosh u * Real.exp (1 / 300) := by
        rw [hl, Real.exp_add, Real.exp_log pos]
      have c : Real.exp u + Real.exp (-u) = 2 * Real.cosh u := by
        rw [Real.cosh_eq]
        ring
      have one : ∀ v : ℝ, Real.exp (η + v - l) = Real.exp η * Real.exp v / Real.exp l := by
        intro v
        rw [Real.exp_sub, Real.exp_add]
      rw [Fintype.sum_bool, hq]
      simp only [wt, disp, dur, sz, Int.cast_one, Int.cast_neg, Nat.cast_one, mul_one, mul_neg]
      rw [one, one, Real.exp_sub η, e]
      have p0 : K.P ≠ 0 := by
        intro z
        rw [z] at P1
        norm_num at P1
      have c0 : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
      have x0 := (Real.exp_pos (1 / 300 : ℝ)).ne'
      have s : K.P * (Real.exp η * Real.exp u / (2 * K.P * Real.cosh u * Real.exp (1 / 300)))
          + K.P * (Real.exp η * Real.exp (-u) / (2 * K.P * Real.cosh u * Real.exp (1 / 300)))
          = K.P * Real.exp η * (Real.exp u + Real.exp (-u))
            / (2 * K.P * Real.cosh u * Real.exp (1 / 300)) := by ring
      rw [s, c]
      field_simp
    have defects : ∑ a : A, q (.inr a) ≤ 1 / 1000 := by
      refine sum_p_exp_le h (c := fun a ↦ η * K.w a + u * K.s a - l * K.t a) fun a ↦ ?_
      have s : |(K.s a : ℝ)| ≤ (K.t a : ℝ) := by exact_mod_cast h.s_le a
      have t : (K.t a : ℝ) ≤ 2 * (K.w a : ℝ) := by exact_mod_cast h.t_le a
      have t0 : (0 : ℝ) ≤ (K.t a : ℝ) := Nat.cast_nonneg _
      have us : u * (K.s a : ℝ) ≤ (K.t a : ℝ) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, hu, one_mul]
        exact s
      have lt := mul_le_mul_of_nonneg_right low t0
      have w0 : (0 : ℝ) ≤ (K.w a : ℝ) := Nat.cast_nonneg _
      have ew := mul_le_mul_of_nonneg_right (show η ≤ 1 by linarith) w0
      linarith
    have total : ∑ x, q x ≤ 1 := by
      have e : Real.exp (η - 1 / 300) ≤ 999 / 1000 := by
        refine (Real.exp_le_exp.2 (show η - 1 / 300 ≤ -(1 / 500) by linarith)).trans ?_
        have a : (501 : ℝ) / 500 ≤ Real.exp (1 / 500) := by
          have := Real.add_one_le_exp (1 / 500 : ℝ)
          linarith
        rw [Real.exp_neg]
        refine (inv_anti₀ (by norm_num) a).trans ?_
        norm_num
      rw [Fintype.sum_sum_type, signs]
      linarith
    have kr := kraft (q := q) (fun x ↦ mul_nonneg (wt_nonneg h x) (Real.exp_pos _).le) total T
      fun v hv w hw p ↦ eq_of_prefix_of_wdur h p ((hS v (hT hv)).trans (hS w (hT hw)).symm)
    have prod : ∀ w : List (Bool ⊕ A), (w.map q).prod =
        K.wwt w * Real.exp (η * K.zsum w + u * K.wdisp w - l * K.wdur w) := by
      intro w
      induction w with
      | nil => simp [wwt, wdisp, wdur, zsum]
      | cons x w ih =>
        have a : K.wwt (x :: w) = K.wt x * K.wwt w := by simp [wwt]
        have b : K.wdisp (x :: w) = K.disp x + K.wdisp w := by simp [wdisp]
        have c : K.wdur (x :: w) = K.dur x + K.wdur w := by simp [wdur]
        have d : K.zsum (x :: w) = K.sz x + K.zsum w := by simp [zsum]
        rw [List.map_cons, List.prod_cons, ih, a, b, c, d]
        have e : Real.exp (η * ((K.sz x + K.zsum w : ℕ) : ℝ)
              + u * ((K.disp x + K.wdisp w : ℤ) : ℝ) - l * ((K.dur x + K.wdur w : ℕ) : ℝ)) =
            Real.exp (η * K.sz x + u * K.disp x - l * K.dur x) *
              Real.exp (η * K.zsum w + u * K.wdisp w - l * K.wdur w) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring
        rw [e, hq]
        ring
    have each : ∀ w ∈ T, K.wwt w * Real.exp (η * K.zsum w) ≤
        Real.exp (l * τ - 3 * (τ : ℝ) / 4) * (w.map q).prod := by
      intro w hw
      rw [prod, hS w (hT hw), ← mul_assoc, mul_comm (Real.exp _) (K.wwt w), mul_assoc,
        ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (wwt_nonneg h w)
      have := hz w hw
      linarith
    refine (sum_le_sum each).trans ?_
    rw [← mul_sum]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le kr).trans (Real.exp_le_exp.2 ?_)
    have c : Real.cosh u = Real.cosh 1 := by
      rw [← Real.cosh_abs u, hu]
    have c2 : Real.cosh 1 ≤ 1.5431 := by
      rw [Real.cosh_eq]
      have a := Real.exp_one_lt_d9
      have b := Real.exp_neg_one_lt_d9
      norm_num at a b ⊢
      linarith
    have lg : Real.log (2 * K.P * Real.cosh u) ≤ 0.44 := by
      rw [Real.log_le_iff_le_exp pos, c]
      have a : 2 * K.P * Real.cosh 1 ≤ 1.5431 := by
        have := mul_le_mul (show 2 * K.P ≤ 1 by linarith) c2 (Real.cosh_pos 1).le zero_le_one
        linarith
      refine a.trans ?_
      have q := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.44 by norm_num) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at q ⊢
      linarith
    have t0 : (0 : ℝ) ≤ τ := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_right (show l ≤ 0.45 by rw [hl]; norm_num at lg ⊢; linarith) t0
    norm_num at this ⊢
    linarith
  set S1 := S.filter fun w ↦ 0 ≤ K.wdisp w with h1
  set S2 := S.filter fun w ↦ ¬0 ≤ K.wdisp w with h2
  have a := side 1 (by norm_num) S1 (filter_subset _ _) fun w hw ↦ by
    obtain ⟨m, p⟩ := mem_filter.1 hw
    have f := hfast w m
    unfold Fast at f
    rw [abs_of_nonneg p, hS w m] at f
    have f' : 3 * (τ : ℝ) < 4 * (K.wdisp w : ℝ) := by exact_mod_cast f
    linarith
  have b := side (-1) (by norm_num) S2 (filter_subset _ _) fun w hw ↦ by
    obtain ⟨m, p⟩ := mem_filter.1 hw
    have f := hfast w m
    unfold Fast at f
    rw [abs_of_neg (not_le.1 p), hS w m] at f
    have f' : 3 * (τ : ℝ) < 4 * (-(K.wdisp w : ℝ)) := by exact_mod_cast f
    linarith
  rw [← sum_filter_add_sum_filter_not S (fun w ↦ 0 ≤ K.wdisp w), two_mul]
  exact add_le_add a b

/-- **The mean of the exponential of the cost is bounded**, and it is small on the words whose
longest fast beginning is long. -/
theorem sum_cost1_le (κ : ℕ) {ε : ℝ} (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1 / 3000)
    (εκ : ε * (κ + 66) ≤ 1 / 4) (m : ℕ) (S : Finset (List (Bool ⊕ A)))
    (hS : ∀ v ∈ S, ∀ w ∈ S, v <+: w → v = w) (hm : ∀ u ∈ S, m ≤ K.wdur (K.head u)) :
    ∑ u ∈ S, K.wwt u * Real.exp (ε * K.cost1 κ u) ≤ 50 * Real.exp (-(m : ℝ) / 10) := by
  set A1 : List (Bool ⊕ A) → ℝ := fun v ↦ K.wwt v * Real.exp (2 * ε * K.zsum v) with hA
  have A0 : ∀ v, 0 ≤ A1 v := fun v ↦ mul_nonneg (wwt_nonneg h v) (Real.exp_pos _).le
  have split := sum_split_le S hS K.lastFast
    (fun u ↦ K.wwt u * Real.exp (ε * K.cost1 κ u)) A1
    (fun v x ↦ K.wwt x * Real.exp (ε * K.costF κ (K.wdur v) x)) (fun v _ ↦ A0 v) (by
      intro u _
      refine le_of_eq ?_
      have w : K.wwt u = K.wwt (u.take (K.lastFast u)) * K.wwt (u.drop (K.lastFast u)) := by
        rw [← wwt_append, List.take_append_drop]
      have c : ε * K.cost1 κ u = 2 * ε * K.zsum (u.take (K.lastFast u))
          + ε * K.costF κ (K.wdur (u.take (K.lastFast u))) (u.drop (K.lastFast u)) := by
        unfold cost1 head
        ring
      rw [hA]
      dsimp only
      rw [c, Real.exp_add, w]
      ring) 2 (fun v _ T hT _ ↦ sum_cost_le h κ ε0 ε1 εκ _ T hT)
  refine split.trans ?_
  set V := S.image fun u ↦ u.take (K.lastFast u) with hV
  have Vm : ∀ v ∈ V, m ≤ K.wdur v ∧ (v = [] ∨ K.Fast v) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
    exact ⟨hm u hu, K.head_nil_or_fast u⟩
  set N := V.sup K.wdur + 1 with hN
  have maps : ∀ v ∈ V, K.wdur v ∈ range N := by
    intro v hv
    have : K.wdur v ≤ V.sup K.wdur := le_sup hv
    exact mem_range.2 (by omega)
  have each : ∀ τ ∈ range N, ∑ v ∈ V with K.wdur v = τ, A1 v ≤
      2 * Real.exp (-(m : ℝ) / 10) * Real.exp (-(τ : ℝ) / 10) := by
    intro τ _
    have R0 : 0 ≤ 2 * Real.exp (-(m : ℝ) / 10) * Real.exp (-(τ : ℝ) / 10) := by positivity
    rcases (V.filter fun v ↦ K.wdur v = τ).eq_empty_or_nonempty with e | ⟨v0, hv0⟩
    · rw [e, sum_empty]
      exact R0
    have mτ : m ≤ τ := by
      obtain ⟨a, b⟩ := mem_filter.1 hv0
      exact b ▸ (Vm v0 a).1
    have mτ' : (m : ℝ) ≤ τ := by exact_mod_cast mτ
    have e2 : 2 * Real.exp (-(τ : ℝ) / 5) ≤
        2 * Real.exp (-(m : ℝ) / 10) * Real.exp (-(τ : ℝ) / 10) := by
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) zero_le_two
    refine le_trans ?_ e2
    rcases Nat.eq_zero_or_pos τ with z | z
    · have sub : (V.filter fun v ↦ K.wdur v = τ) ⊆ {[]} := by
        intro v hv
        obtain ⟨-, b⟩ := mem_filter.1 hv
        rw [mem_singleton]
        exact (eq_of_prefix_of_wdur h (v := []) (w := v) List.nil_prefix
          (by rw [b, z]; rfl)).symm
      refine (sum_le_sum_of_subset_of_nonneg sub fun v _ _ ↦ A0 v).trans ?_
      rw [sum_singleton, hA, z]
      simp [wwt, zsum]
    · refine sum_fast_tilt_le h (by linarith) (by linarith) _ (fun v hv ↦ (mem_filter.1 hv).2) ?_
      intro v hv
      obtain ⟨a, b⟩ := mem_filter.1 hv
      rcases (Vm v a).2 with e | f
      · rw [e] at b
        simp [wdur] at b
        omega
      · exact f
  rw [← sum_fiberwise_of_maps_to maps]
  have total := sum_le_sum each
  rw [← mul_sum] at total
  have geo := sum_exp_neg_div_le (show (0 : ℝ) < 10 by norm_num) N
  have c0 : 0 ≤ 2 * Real.exp (-(m : ℝ) / 10) := by positivity
  have := total.trans (mul_le_mul_of_nonneg_left geo c0)
  have e0 := (Real.exp_pos (-(m : ℝ) / 10)).le
  linarith

end Kinds

end ColdIsing.Words
