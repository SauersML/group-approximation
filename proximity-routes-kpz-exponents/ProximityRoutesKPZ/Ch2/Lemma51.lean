/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Scales
public import ProximityRoutesKPZ.Contacts

/-!
# Chapter 2, Lemma 5.1: the directions of cheap routes

A route of the cut map from a point of the left face to the right face which is nearly optimal
leaves the left face near its start, and then stays in a cone around the horizontal direction.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Cut
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

variable {E : Set ℂ → ℂ → ℂ → Prop} {V : Set ℂ} {μ α : ℝ}

/-- The source on the left face at height `a`. -/
noncomputable def src (a : ℝ) : ℂ := ⟨0, a⟩

/-- The conclusion of Lemma 5.1 for routes from `(0, a)` in the cut map of width `n`. -/
def Dirs (M : Map) (a R0 : ℝ) : Prop :=
  ∀ y l, Walk M (src a) y l → y.re = M.n → cost M l ≤ toRight M (src a) + √R0 →
    (∀ pre z post, l = pre ++ z :: post → z.re = 0 → (∀ w ∈ post, w.re ≠ 0) →
      dist z (src a) ≤ R0 ^ (3 / 5 : ℝ)) ∧
    ∀ x ∈ l, R0 ≤ dist x (src a) → dist x (src a) / 2 ≤ (x - src a).re

/-! ### Pieces of a walk -/

lemma seg_walk {M : Map} {x y : ℂ} {l : List ℂ} (w : Walk M x y l) {i j : ℕ} (hij : i ≤ j)
    (hj : j < l.length) :
    Walk M (l.getD i 0) (l.getD j 0) ((l.take (j + 1)).drop i) ∧
      cost M ((l.take (j + 1)).drop i) = cost M (l.take (j + 1)) - cost M (l.take (i + 1)) := by
  have hi : i < l.length := hij.trans_lt hj
  have gi : l.getD i 0 = l[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have gj : l.getD j 0 = l[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  have len : (l.take (j + 1)).length = j + 1 := by
    rw [List.length_take]
    omega
  have hhead : ((l.take (j + 1)).drop i).head? = some l[i] := by
    rw [List.head?_drop, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hi]
  have hlast : ((l.take (j + 1)).drop i).getLast? = some l[j] := by
    rw [List.getLast?_drop, if_neg (by omega), List.getLast?_eq_getElem?, len,
      List.getElem?_take_of_lt (by omega), show j + 1 - 1 = j by omega,
      List.getElem?_eq_getElem hj]
  have walk : Walk M l[i] l[j] ((l.take (j + 1)).drop i) :=
    ⟨(w.chain.take _).drop _, hhead, hlast⟩
  refine ⟨gi ▸ gj ▸ walk, ?_⟩
  have e1 : (l.take (j + 1)).drop i = l[i] :: (l.take (j + 1)).drop (i + 1) := by
    rw [List.drop_eq_getElem_cons (by omega), List.getElem_take]
  have e2 : l.take (j + 1) = l.take (i + 1) ++ (l.take (j + 1)).drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop (i + 1) (l.take (j + 1))]
    rw [List.take_take, min_eq_left (by omega)]
  have last : (l.take (i + 1)).getLast? = some l[i] := by
    rw [List.getLast?_eq_getElem?, List.length_take, min_eq_left (by omega),
      show i + 1 - 1 = i by omega, List.getElem?_take_of_lt (by omega),
      List.getElem?_eq_getElem hi]
  have c := cost_append (M := M) (l.take (i + 1)) ((l.take (j + 1)).drop (i + 1)) l[i] last
  rw [← e2, ← e1] at c
  linarith

/-! ### The deterministic lemma -/

set_option maxHeartbeats 2000000 in
/-- On the good event, every nearly optimal route has the two properties. -/
lemma dirs_of_good (hE : IsNetworkRule E) {μ K K2 A C1 : ℝ} (hμ : 1 ≤ μ) (hK : 1 ≤ K)
    (hK2 : 0 < K2) (hA : 0 < A) (hC1 : C1 = 100 * μ * (K2 + 1)) :
    ∃ R1 : ℝ, ∀ R0 : ℝ, R1 ≤ R0 → ∀ (V : Set ℂ) (n : ℕ) (a : ℝ), GeneralPosition V →
      toRight ⟨E, V, n, μ, K⟩ (src a) ≤ K2 * (n + 2 + √R0) →
      (∀ k : ℕ, √R0 ≤ (2 : ℝ) ^ k → ∀ i ∈ sqr (4 ^ k + 4),
        Low E V μ C1 (netpt (src a) i) ((2 : ℝ) ^ k)) →
      (∀ k : ℕ, √R0 ≤ (2 : ℝ) ^ k → ∀ i ∈ sqr (4 ^ k + 4), (2 : ℝ) ^ k ≤ C1 * n →
        Up ⟨E, V, n, μ, K⟩ C1 A (netpt (src a) i) ((2 : ℝ) ^ k)) →
      Dirs ⟨E, V, n, μ, K⟩ a R0 := by
  have hμ0 : 0 < μ := one_pos.trans_le hμ
  have hK0 : 0 < K := one_pos.trans_le hK
  set Λ : ℝ := 2 * μ * (K2 + 1) with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have hC1Λ : C1 = 50 * Λ := by rw [hC1, hΛ]; ring
  have hΛ2 : 2 ≤ Λ := by
    have h1 : 1 ≤ μ * (K2 + 1) := one_le_mul_of_one_le_of_one_le hμ (by linarith)
    linarith [show Λ = 2 * (μ * (K2 + 1)) by rw [hΛ]; ring]
  have hC11 : 1 ≤ C1 := by rw [hC1Λ]; linarith
  have hC10 : 0 ≤ C1 := zero_le_one.trans hC11
  set B : ℝ := 2 * (A + 2) + 1 with hB
  have hB0 : 0 ≤ B := by positivity
  set Ed : ℝ := √(2 * B) / (1 - 2 ^ (-(1 / 50) : ℝ)) with hEd
  have hρ1 : (2 : ℝ) ^ (-(1 / 50) : ℝ) < 1 :=
    rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hEd0 : 0 ≤ Ed := div_nonneg (Real.sqrt_nonneg _) (by linarith)
  have p : ∀ e : ℝ, 0 < e → ∀ b : ℝ, ∀ᶠ r : ℝ in atTop, b ≤ r ^ e := fun e he b =>
    (tendsto_rpow_atTop he).eventually_ge_atTop b
  have small : ∀ e : ℝ, 0 < e → ∀ b c : ℝ, 0 < c → ∀ᶠ r : ℝ in atTop, b * r ^ (-e) ≤ c := by
    intro e he b c hc
    have := (tendsto_rpow_neg_atTop he).const_mul b
    rw [mul_zero] at this
    exact this.eventually_le_const hc
  -- scales which are large enough
  obtain ⟨ρ1, hρbig⟩ := eventually_atTop.1 (eventually_big hC11)
  -- distances which are large enough
  have dbig : ∀ᶠ d : ℝ in atTop, 1 ≤ d ∧ B * d ^ (24 / 25 : ℝ) ≤ d ∧
      8 * (2 * d) ^ (1 / 10 : ℝ) ≤ d / 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), p (1 / 25) (by norm_num) B,
      p (9 / 10) (by norm_num) 32] with d h1 h2 h3
    have d0 : 0 < d := one_pos.trans_le h1
    refine ⟨h1, ?_, ?_⟩
    · have e : d ^ (1 / 25 : ℝ) * d ^ (24 / 25 : ℝ) = d := by
        rw [← rpow_add d0]; norm_num
      exact (mul_le_mul_of_nonneg_right h2 (rpow_nonneg d0.le _)).trans_eq e
    · have e : d ^ (9 / 10 : ℝ) * d ^ (1 / 10 : ℝ) = d := by
        rw [← rpow_add d0]; norm_num
      have h4 : (2 * d) ^ (1 / 10 : ℝ) ≤ 2 * d ^ (1 / 10 : ℝ) := by
        rw [mul_rpow zero_le_two d0.le]
        refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg d0.le _)
        have := rpow_le_rpow_of_exponent_le one_le_two (show (1 / 10 : ℝ) ≤ 1 by norm_num)
        rwa [rpow_one] at this
      have h5 := mul_le_mul_of_nonneg_right h3 (rpow_nonneg d0.le (1 / 10))
      rw [e] at h5
      linarith
  obtain ⟨d1, hdbig⟩ := eventually_atTop.1 dbig
  -- lengths `y₀` which are large enough
  have ybig : ∀ᶠ y : ℝ in atTop, 1 ≤ y ∧
      8 * μ * (Ed + √(2 * B)) * y ^ (49 / 50 : ℝ) + (A + 1) * (8 * μ) * y ^ (24 / 25 : ℝ)
        + y ^ (5 / 6 : ℝ) < 7 / 8 * (y / μ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      small (1 / 50) (by norm_num) (8 * μ * (Ed + √(2 * B))) (1 / (4 * μ)) (by positivity),
      small (1 / 25) (by norm_num) ((A + 1) * (8 * μ)) (1 / (4 * μ)) (by positivity),
      small (1 / 6) (by norm_num) 1 (1 / (4 * μ)) (by positivity)] with y h1 h2 h3 h4
    have y0 : 0 < y := one_pos.trans_le h1
    have split : ∀ e f : ℝ, e + f = 1 → ∀ b : ℝ, b * y ^ (-e) ≤ 1 / (4 * μ) →
        b * y ^ f ≤ y / μ / 4 := by
      intro e f hef b hb
      have e1 : y ^ f = y ^ (-e) * y := by
        conv_rhs => arg 2; rw [← rpow_one y]
        rw [← rpow_add y0]
        congr 1
        linarith
      rw [e1, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hb y0.le).trans_eq (by field_simp)
    have a1 := split (1 / 50) (49 / 50) (by norm_num) _ h2
    have a2 := split (1 / 25) (24 / 25) (by norm_num) _ h3
    have a3 := split (1 / 6) (5 / 6) (by norm_num) _ h4
    rw [one_mul] at a3
    refine ⟨h1, ?_⟩
    have : 0 < y / μ := div_pos y0 hμ0
    linarith
  obtain ⟨y1, hybig⟩ := eventually_atTop.1 ybig
  -- widths which are large enough
  have nbig : ∀ᶠ m : ℝ in atTop, 1 ≤ m ∧ μ * B * m ^ (24 / 25 : ℝ) ≤ m / (8 * μ) ∧
      √(2 * B) * m ^ (-(1 / 50) : ℝ) ≤ 1 / 8 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      small (1 / 25) (by norm_num) (μ * B) (1 / (8 * μ)) (by positivity),
      small (1 / 50) (by norm_num) (√(2 * B)) (1 / 8) (by norm_num)] with m h1 h2 h3
    have m0 : 0 < m := one_pos.trans_le h1
    refine ⟨h1, ?_, h3⟩
    have e : m ^ (24 / 25 : ℝ) = m ^ (-(1 / 25) : ℝ) * m := by
      conv_rhs => arg 2; rw [← rpow_one m]
      rw [← rpow_add m0]
      norm_num
    rw [e, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h2 m0.le).trans_eq (by ring)
  obtain ⟨m1, hnbig⟩ := eventually_atTop.1 nbig
  have Rbig : ∀ᶠ R0 : ℝ in atTop, 1 ≤ R0 ∧ ρ1 ≤ √R0 ∧ d1 ≤ R0 ^ (27 / 50 : ℝ) ∧
      y1 ≤ R0 ^ (3 / 5 : ℝ) ∧ m1 ≤ R0 ^ (27 / 50 : ℝ) ∧
      2 * μ * K2 + μ * (K2 + 1) * R0 ^ (1 / 2 : ℝ) ≤ R0 ^ (3 / 5 : ℝ) / 2 ∧
      2 * Λ * (R0 ^ (1 / 2 : ℝ) + 2) ≤ R0 ^ (3 / 5 : ℝ) ∧
      2 * Λ * R0 ^ (27 / 50 : ℝ) ≤ R0 ^ (3 / 5 : ℝ) ∧
      (8 + 8 * μ * K) * R0 ^ (3 / 5 : ℝ) + 8 * μ * R0 ^ (1 / 2 : ℝ) + 4 ≤ R0 ∧
      4 * R0 ^ (27 / 50 : ℝ) ≤ R0 ∧ Ed * (R0 / 4) ^ (-(1 / 50) : ℝ) ≤ 1 / 8 := by
    have lt : ∀ e f : ℝ, e < f → ∀ b c : ℝ, 0 < c →
        ∀ᶠ r : ℝ in atTop, b * r ^ e ≤ c * r ^ f := by
      intro e f hef b c hc
      filter_upwards [small (f - e) (by linarith) b c hc, eventually_gt_atTop (0 : ℝ)]
        with r h r0
      have e1 : r ^ e = r ^ (-(f - e)) * r ^ f := by
        rw [← rpow_add r0]
        congr 1
        ring
      rw [e1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h (rpow_nonneg r0.le _)
    have half : Tendsto (fun r : ℝ => √r) atTop atTop := tendsto_sqrt_atTop
    have quarter : ∀ᶠ R0 : ℝ in atTop, Ed * (R0 / 4) ^ (-(1 / 50) : ℝ) ≤ 1 / 8 :=
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4)).eventually
        (small (1 / 50) (by norm_num) Ed (1 / 8) (by norm_num))
    filter_upwards [eventually_ge_atTop (1 : ℝ), half.eventually_ge_atTop ρ1,
      p (27 / 50) (by norm_num) d1, p (3 / 5) (by norm_num) y1, p (27 / 50) (by norm_num) m1,
      p (3 / 5) (by norm_num) (8 * μ * K2),
      lt (1 / 2) (3 / 5) (by norm_num) (μ * (K2 + 1)) (1 / 4) (by norm_num),
      lt (1 / 2) (3 / 5) (by norm_num) (2 * Λ) (1 / 2) (by norm_num),
      p (3 / 5) (by norm_num) (8 * Λ),
      lt (27 / 50) (3 / 5) (by norm_num) (2 * Λ) 1 one_pos,
      lt (3 / 5) 1 (by norm_num) (8 + 8 * μ * K) (1 / 4) (by norm_num),
      lt (1 / 2) 1 (by norm_num) (8 * μ) (1 / 4) (by norm_num),
      eventually_ge_atTop (16 : ℝ),
      lt (27 / 50) 1 (by norm_num) 4 1 one_pos, quarter]
      with R h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    rw [rpow_one] at h11 h12 h14
    refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_, ?_, h15⟩
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
  obtain ⟨R1, hR1⟩ := eventually_atTop.1 Rbig
  refine ⟨R1, fun R0 hR V n a hGP hF hlow hup y l hw hyn hcost => ?_⟩
  obtain ⟨hR01, hRρ, hRd, hRy, hRm, hsm1, hsm2, hsm3, hsm4, hsm5, hsm6⟩ := hR1 R0 hR
  have R00 : 0 < R0 := one_pos.trans_le hR01
  set M : Map := ⟨E, V, n, μ, K⟩ with hM
  have hval : Valid M := ⟨hμ, hK, Nat.cast_nonneg _⟩
  set o : ℂ := src a with ho
  have ore : o.re = 0 := rfl
  set F : ℝ := toRight M o with hFdef
  have sq0 : 0 ≤ √R0 := Real.sqrt_nonneg _
  have sqr_eq : √R0 = R0 ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow R0
  set N : ℕ := l.length - 1 with hN
  have l0 : l ≠ [] := by
    intro h
    have := hw.head
    rw [h] at this
    simp at this
  have len : l.length = N + 1 := by
    have := List.length_pos_of_ne_nil l0
    omega
  set q : ℕ → ℂ := fun i => l.getD i 0 with hq
  set g : ℕ → ℝ := fun i => cost M (l.take (i + 1)) with hg
  have q_eq : ∀ i (h : i < l.length), q i = l[i] := by
    intro i h
    change l.getD i 0 = l[i]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  have q0 : q 0 = o := by
    have h := hw.head
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
    rw [q_eq 0 (by omega)]
    exact Option.some.inj h
  have qN : q N = y := by
    have h := hw.last
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
    rw [q_eq N (by omega)]
    exact Option.some.inj h
  have seg : ∀ i j, i ≤ j → j ≤ N → Walk M (q i) (q j) ((l.take (j + 1)).drop i) ∧
      cost M ((l.take (j + 1)).drop i) = g j - g i := fun i j hij hj =>
    seg_walk hw hij (by omega)
  have g0 : g 0 = 0 := by
    have e : l.take 1 = [l[0]'(by omega)] := by
      have := List.take_succ_eq_append_getElem (l := l) (i := 0) (by omega)
      simpa using this
    change cost M (l.take (0 + 1)) = 0
    rw [zero_add, e]
    rfl
  have gN : g N = cost M l := by
    change cost M (l.take (N + 1)) = cost M l
    rw [List.take_of_length_le (by omega)]
  have gmono : ∀ i j, i ≤ j → j ≤ N → g i ≤ g j := by
    intro i j hij hj
    have h := (seg i j hij hj).2
    have := cost_nonneg hval ((l.take (j + 1)).drop i)
    linarith
  -- the cost along the route is not less than the distance
  have gdist : ∀ i j, i ≤ j → j ≤ N → dist (q i) (q j) ≤ μ * (g j - g i) := by
    intro i j hij hj
    obtain ⟨w, e⟩ := seg i j hij hj
    have h := dist_le_cost hval _ _ _ w.head w.last
    rw [e, div_le_iff₀ hμ0] at h
    rwa [mul_comm]
  have strip0 : o ∈ strip M := by
    refine ⟨le_of_eq ore.symm, ?_⟩
    change o.re ≤ (n : ℝ)
    rw [ore]
    exact Nat.cast_nonneg _
  have F_le : ∀ z, Cut.Joined M o z → z ∈ strip M → z.re = n → F ≤ d M o z := fun z _ hz e =>
    toRight_le hval o hz e
  have gNle : g N ≤ F + √R0 := by rw [gN]; exact hcost
  -- every piece is nearly optimal
  have nearopt : ∀ i j, i ≤ j → j ≤ N → y ∈ strip M → g j - g i ≤ d M (q i) (q j) + √R0 := by
    intro i j hij hj ys
    have key : g j - g i - √R0 ≤ d M (q i) (q j) := by
      refine le_d ⟨_, (seg i j hij hj).1⟩ fun w hww => ?_
      obtain ⟨w1, e1⟩ := seg 0 i (Nat.zero_le _) (hij.trans hj)
      obtain ⟨w3, e3⟩ := seg j N hj le_rfl
      rw [q0] at w1
      rw [qN] at w3
      obtain ⟨w12, e12⟩ := w1.trans hww
      obtain ⟨w123, e123⟩ := w12.trans w3
      have h1 := (toRight_le hval o ys hyn).trans (d_le_cost hval w123)
      rw [e123, e12, e1, e3, g0] at h1
      change F ≤ g i - 0 + cost M w + (g N - g j) at h1
      linarith
    linarith
  have ys : y ∈ strip M := by
    have h0 : (0 : ℝ) ≤ y.re := by rw [hyn]; exact Nat.cast_nonneg _
    exact ⟨h0, le_of_eq hyn⟩
  have from0 : ∀ k ≤ N, dist (q k) o ≤ μ * g k := by
    intro k hk
    have := gdist 0 k (Nat.zero_le _) hk
    rwa [q0, g0, sub_zero, dist_comm] at this
  have qmem : ∀ x ∈ l, ∃ k ≤ N, q k = x := by
    intro x hx
    obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 hx
    exact ⟨k, by omega, by rw [q_eq k hk, e]⟩
  have index : ∀ pre z post, l = pre ++ z :: post →
      pre.length ≤ N ∧ q pre.length = z ∧ ∀ k, pre.length < k → k ≤ N → q k ∈ post := by
    intro pre z post e
    have hl : l.length = pre.length + (post.length + 1) := by rw [e]; simp
    refine ⟨by omega, ?_, fun k hk hkN => ?_⟩
    · change l.getD pre.length 0 = z
      rw [e]
      simp [List.getD_eq_getElem?_getD]
    · have e' : l = (pre ++ [z]) ++ post := by rw [e]; simp
      change l.getD k 0 ∈ post
      have hk' : k - (pre.length + 1) < post.length := by omega
      rw [e', List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
      simp only [List.length_append, List.length_singleton]
      rw [List.getElem?_eq_getElem hk', Option.getD_some]
      exact List.getElem_mem hk'
  have hF' : F ≤ K2 * (n + 2 + √R0) := hF
  have gF : ∀ k ≤ N, g k ≤ K2 * (n + 2 + √R0) + √R0 := fun k hk => by
    have := gmono k N hk le_rfl
    linarith
  by_cases hsmall : (n : ℝ) * Λ ≤ R0 ^ (3 / 5 : ℝ) / 2
  · have all : ∀ k ≤ N, dist (q k) o ≤ R0 ^ (3 / 5 : ℝ) := by
      intro k hk
      have h1 := (from0 k hk).trans (mul_le_mul_of_nonneg_left (gF k hk) hμ0.le)
      have e : μ * (K2 * (n + 2 + √R0) + √R0)
          = μ * K2 * n + (2 * μ * K2 + μ * (K2 + 1) * √R0) := by ring
      have h2 : μ * K2 * n ≤ n * Λ := by
        rw [hΛ, mul_comm (n : ℝ)]
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have : 0 ≤ μ * K2 := by positivity
        linarith [show 2 * μ * (K2 + 1) = 2 * (μ * K2) + 2 * μ by ring]
      rw [e] at h1
      rw [sqr_eq] at h1
      linarith
    refine ⟨fun pre z post e _ _ => ?_, fun x hx hfar => ?_⟩
    · obtain ⟨hk, ek, -⟩ := index pre z post e
      rw [← ek]
      exact all _ hk
    · obtain ⟨k, hk, ek⟩ := qmem x hx
      have h1 := all k hk
      rw [ek] at h1
      have h2 : 0 ≤ R0 ^ (3 / 5 : ℝ) := rpow_nonneg R00.le _
      have h3 : 0 ≤ μ * K * R0 ^ (3 / 5 : ℝ) := by positivity
      have h4 : 0 ≤ μ * R0 ^ (1 / 2 : ℝ) := mul_nonneg hμ0.le (rpow_nonneg R00.le _)
      linarith [show (8 + 8 * μ * K) * R0 ^ (3 / 5 : ℝ)
          = 8 * R0 ^ (3 / 5 : ℝ) + 8 * (μ * K * R0 ^ (3 / 5 : ℝ)) by ring,
        show 8 * μ * R0 ^ (1 / 2 : ℝ) = 8 * (μ * R0 ^ (1 / 2 : ℝ)) by ring]
  · rw [not_le] at hsmall
    have nΛ : R0 ^ (3 / 5 : ℝ) < 2 * Λ * n := by
      linarith [show 2 * Λ * n = 2 * (n * Λ) by ring]
    have n2 : R0 ^ (1 / 2 : ℝ) + 2 ≤ n := by
      have := hsm2.trans_lt nΛ
      exact (lt_of_mul_lt_mul_left this (by positivity)).le
    have n54 : R0 ^ (27 / 50 : ℝ) ≤ n := by
      have := hsm3.trans_lt nΛ
      exact (lt_of_mul_lt_mul_left this (by positivity)).le
    have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (rpow_pos_of_pos R00 _) n54
    have hn1 : (1 : ℝ) ≤ n := by
      have : 0 ≤ R0 ^ (1 / 2 : ℝ) := rpow_nonneg R00.le _
      linarith
    obtain ⟨-, hnμ, hnE⟩ := hnbig n (hRm.trans n54)
    -- everything is within `Λ n` of the source
    have gΛ : ∀ k ≤ N, dist (q k) o ≤ Λ * n := by
      intro k hk
      refine (from0 k hk).trans ((mul_le_mul_of_nonneg_left (gF k hk) hμ0.le).trans ?_)
      have h1 : (n : ℝ) + 2 + √R0 ≤ 2 * n := by rw [sqr_eq]; linarith
      have h2 : K2 * (n + 2 + √R0) + √R0 ≤ K2 * (2 * n) + 2 * n := by
        refine add_le_add (mul_le_mul_of_nonneg_left h1 hK2.le) ?_
        rw [sqr_eq]
        linarith
      refine (mul_le_mul_of_nonneg_left h2 hμ0.le).trans_eq ?_
      rw [hΛ]
      ring
    classical
    set i0 : ℕ := Nat.findGreatest (fun i => (q i).re = 0) N with hi0
    have z0 : (q i0).re = 0 :=
      Nat.findGreatest_spec (P := fun i => (q i).re = 0) (Nat.zero_le N) (by rw [q0]; exact ore)
    have i0N : i0 ≤ N := Nat.findGreatest_le N
    have after : ∀ k, i0 < k → k ≤ N → (q k).re ≠ 0 := fun k hk hkN =>
      Nat.findGreatest_is_greatest hk hkN
    have ex1 : ∃ i, i0 ≤ i ∧ (q i).re = n := ⟨N, i0N, by rw [qN]; exact hyn⟩
    set i1 : ℕ := Nat.find ex1 with hi1
    obtain ⟨i01, f1⟩ := Nat.find_spec ex1
    rw [← hi1] at i01 f1
    have i1N : i1 ≤ N := Nat.find_min' ex1 ⟨i0N, by rw [qN]; exact hyn⟩
    have i0lt : i0 < i1 := by
      rcases eq_or_lt_of_le i01 with h | h
      · rw [← h, z0] at f1
        linarith
      · exact h
    have before : ∀ i, i0 ≤ i → i < i1 → (q i).re ≠ n := by
      intro i h0 h1 e
      exact Nat.find_min ex1 h1 ⟨h0, e⟩
    have stp : ∀ i < N, Step M (q i) (q (i + 1)) := by
      intro i hi
      have := hw.chain.getElem i (by omega : i + 1 < l.length)
      rwa [← q_eq i (by omega), ← q_eq (i + 1) (by omega)] at this
    have onstep : ∀ i, i0 ≤ i → i < i1 → On E V (q i) (q (i + 1)) := by
      intro i h0 h1
      obtain ⟨-, -, h | ⟨e, face⟩⟩ := stp i (by omega)
      · exact h
      exfalso
      rcases face with face | face
      · exact after (i + 1) (by omega) (by omega) (e ▸ face)
      · exact before i h0 h1 face
    have onpt : ∀ i, i0 ≤ i → i ≤ i1 → On E V (q i) (q i) := by
      intro i h0 h1
      rcases eq_or_lt_of_le h1 with h | h
      · have := (onstep (i1 - 1) (by omega) (by omega)).right
        rw [show i1 - 1 + 1 = i1 by omega] at this
        rwa [h]
      · exact (onstep i h0 h).left
    have onmap : ∀ i ≤ N, OnMap M (q i) := by
      intro i hi
      have hN0 : 0 < N := by omega
      have key : ∀ x z : ℂ, Step M x z → OnMap M x ∧ OnMap M z := by
        rintro x z ⟨sx, sz, h | ⟨e, face⟩⟩
        · exact ⟨⟨sx, Or.inl (show On E V x z from h).left⟩,
            ⟨sz, Or.inl (show On E V x z from h).right⟩⟩
        · exact ⟨⟨sx, Or.inr face⟩, ⟨sz, Or.inr (e ▸ face)⟩⟩
      rcases eq_or_lt_of_le hi with h | h
      · have := (key _ _ (stp (N - 1) (by omega))).2
        rw [show N - 1 + 1 = N by omega] at this
        rwa [h]
      · exact (key _ _ (stp i h)).1
    -- between the two faces the route runs along edges
    have edges : ∀ i j, i0 ≤ i → i ≤ j → j ≤ i1 →
        ((l.take (j + 1)).drop i).IsChain (On E V) ∧
          g j - g i = pathLength ((l.take (j + 1)).drop i) / μ := by
      intro i j h0 hij h1
      obtain ⟨w, e⟩ := seg i j hij (h1.trans i1N)
      have chain : ((l.take (j + 1)).drop i).IsChain (On E V) := by
        rw [List.isChain_iff_getElem]
        intro k hk
        have hk' : i + k + 1 < j + 1 := by
          simp only [List.length_drop, List.length_take] at hk
          omega
        simp only [List.getElem_drop, List.getElem_take]
        have := onstep (i + k) (by omega) (by omega)
        rw [q_eq (i + k) (by omega), q_eq (i + k + 1) (by omega)] at this
        exact this
      refine ⟨chain, ?_⟩
      have mem : ∀ x ∈ (l.take (j + 1)).drop i, x ∈ strip M := by
        intro x hx
        obtain ⟨k, hk, ek⟩ := qmem x (List.mem_of_mem_take (List.mem_of_mem_drop hx))
        exact ek ▸ (onmap k hk).1
      have := (walk_of_route hval _ _ _ chain mem w.head w.last).2
      rw [← e, this]
    -- the lower bound along the edges
    have lower : ∀ (c : ℂ) (ρ : ℝ), Big C1 ρ → Low E V μ C1 c ρ → ∀ i j, i0 ≤ i → i ≤ j →
        j ≤ i1 → dist (q i) c ≤ C1 * ρ → dist (q j) c ≤ C1 * ρ →
          dist (q i) (q j) - ρ ^ (24 / 25 : ℝ) ≤ g j - g i := by
      intro c ρ hb hL i j h0 hij h1 di dj
      obtain ⟨chain, e⟩ := edges i j h0 hij h1
      obtain ⟨w, -⟩ := seg i j hij (h1.trans i1N)
      rw [e]
      exact hL.lower hGP hE hμ hb hC11 chain w.head w.last (onpt i h0 (hij.trans h1))
        (onpt j (h0.trans hij) h1) di dj
    set z : ℂ := q i0 with hz
    set y0 : ℝ := ‖z - o‖ with hy0
    set f : ℂ := q i1 with hf
    have zfre : (f - z).re = n := by rw [Complex.sub_re, f1, z0, sub_zero]
    have fz : (n : ℝ) ≤ ‖f - z‖ := zfre ▸ Complex.re_le_norm _
    have F_up : ∀ (ρ : ℝ), √R0 ≤ ρ → (∃ k : ℕ, ρ = 2 ^ k) → (n : ℝ) ≤ ρ → ρ ≤ C1 * n →
        Λ * n ≤ C1 * ρ → F ≤ n + A * ρ ^ (24 / 25 : ℝ) := by
      intro ρ hρs ⟨k, hk⟩ hnρ hρn hΛρ
      have U := hup k (hk ▸ hρs) (0, 0) (zero_mem_sqr _) (hk ▸ hρn)
      rw [netpt_zero, ← hk] at U
      set e : ℂ := ⟨n, a⟩ with he
      have ere : e.re = n := rfl
      have oe : dist o e = n := by
        have : o - e = ((-n : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [ho, he, src]
        rw [dist_eq_norm, this, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (Nat.cast_nonneg _)]
      have es : e ∈ strip M := by
        have h0 : (0 : ℝ) ≤ e.re := Nat.cast_nonneg _
        exact ⟨h0, le_of_eq ere⟩
      have nΛn : (n : ℝ) ≤ Λ * n := le_mul_of_one_le_left hn0.le (by linarith)
      have C := U o e ⟨strip0, Or.inr (Or.inl ore)⟩ ⟨es, Or.inr (Or.inr ere)⟩
        (by rw [dist_self]; exact mul_nonneg hC10 (by linarith))
        (by rw [dist_comm, oe]; linarith)
      have := (F_le e C.1 es ere).trans C.2
      rwa [oe] at this
    -- the direction of the end
    have sqR : R0 ^ (1 / 2 : ℝ) ≤ n := by linarith
    obtain ⟨kn, kn1, kn2⟩ := exists_dyadic hn1
    set ρn : ℝ := 2 ^ kn with hρn
    have nsq : √R0 ≤ ρn := by rw [sqr_eq]; linarith
    have bn : Big C1 ρn := hρbig ρn (hRρ.trans nsq)
    have C1n : ρn ≤ C1 * n := by
      refine kn2.trans (mul_le_mul_of_nonneg_right ?_ hn0.le)
      rw [hC1Λ]; linarith
    have ΛC : Λ * n ≤ C1 * ρn := by
      refine mul_le_mul ?_ kn1 hn0.le hC10
      rw [hC1Λ]; linarith
    have ρn96 : ρn ^ (24 / 25 : ℝ) ≤ 2 * (n : ℝ) ^ (24 / 25 : ℝ) := by
      refine (rpow_le_rpow (by positivity) kn2 (by norm_num)).trans ?_
      rw [mul_rpow zero_le_two hn0.le]
      refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hn0.le _)
      have := rpow_le_rpow_of_exponent_le one_le_two (show (24 / 25 : ℝ) ≤ 1 by norm_num)
      rwa [rpow_one] at this
    have sqn : √R0 ≤ (n : ℝ) ^ (24 / 25 : ℝ) := by
      have h1 : R0 ^ (1 / 2 : ℝ) ≤ (R0 ^ (27 / 50 : ℝ)) ^ (24 / 25 : ℝ) := by
        rw [← rpow_mul R00.le]
        exact rpow_le_rpow_of_exponent_le hR01 (by norm_num)
      rw [sqr_eq]
      exact h1.trans (rpow_le_rpow (rpow_nonneg R00.le _) n54 (by norm_num))
    have endcost : y0 / μ + ‖f - z‖ ≤ n + B * (n : ℝ) ^ (24 / 25 : ℝ) := by
      have U := F_up ρn nsq ⟨kn, rfl⟩ kn1 C1n ΛC
      have Lw := hlow kn nsq (0, 0) (zero_mem_sqr _)
      rw [netpt_zero, ← hρn] at Lw
      have L := lower o ρn bn Lw i0 i1 le_rfl i01 le_rfl ((gΛ i0 i0N).trans ΛC)
        ((gΛ i1 i1N).trans ΛC)
      have h0 : y0 ≤ μ * g i0 := by
        rw [hy0, ← dist_eq_norm]
        exact from0 i0 i0N
      have h0' : y0 / μ ≤ g i0 := (div_le_iff₀ hμ0).2 (by rwa [mul_comm])
      have hg1 : g i1 ≤ F + √R0 := (gmono i1 N i1N le_rfl).trans gNle
      have dzf : dist z f = ‖f - z‖ := by rw [dist_comm, dist_eq_norm]
      change dist z f - ρn ^ (24 / 25 : ℝ) ≤ g i1 - g i0 at L
      have h1 := mul_le_mul_of_nonneg_left ρn96 (show 0 ≤ A + 1 by linarith)
      have n96 : 0 ≤ (n : ℝ) ^ (24 / 25 : ℝ) := rpow_nonneg hn0.le _
      have e1 : B * (n : ℝ) ^ (24 / 25 : ℝ) = (A + 1) * (2 * (n : ℝ) ^ (24 / 25 : ℝ))
          + (n : ℝ) ^ (24 / 25 : ℝ) + 2 * (n : ℝ) ^ (24 / 25 : ℝ) := by rw [hB]; ring
      have e2 : (A + 1) * ρn ^ (24 / 25 : ℝ)
          = A * ρn ^ (24 / 25 : ℝ) + ρn ^ (24 / 25 : ℝ) := by ring
      linarith
    have y0nn : 0 ≤ y0 := norm_nonneg _
    have y0le : y0 ≤ n / (8 * μ) := by
      have h1 : y0 / μ ≤ B * (n : ℝ) ^ (24 / 25 : ℝ) := by linarith
      rw [div_le_iff₀ hμ0] at h1
      refine h1.trans (le_trans (le_of_eq ?_) hnμ)
      ring
    have y0n : y0 ≤ n := by
      refine y0le.trans (div_le_self hn0.le ?_)
      linarith
    have enddir : ‖udir (f - z) - 1‖ ≤ √(2 * B) * (n : ℝ) ^ (-(1 / 50) : ℝ) := by
      have he : ‖f - z‖ ≤ n + B * (n : ℝ) ^ (24 / 25 : ℝ) := by
        have : 0 ≤ y0 / μ := div_nonneg y0nn hμ0.le
        linarith
      have h := sq_norm_udir_sub_one_le hn0 zfre he
      have rhs : 0 ≤ √(2 * B) * (n : ℝ) ^ (-(1 / 50) : ℝ) :=
        mul_nonneg (Real.sqrt_nonneg _) (rpow_nonneg hn0.le _)
      refine (sq_le_sq₀ (norm_nonneg _) rhs).1 (h.trans (le_of_eq ?_))
      have e1 : ((n : ℝ) ^ (-(1 / 50) : ℝ)) ^ 2 = (n : ℝ) ^ (24 / 25 : ℝ) / n := by
        rw [← rpow_natCast ((n : ℝ) ^ (-(1 / 50) : ℝ)) 2, ← rpow_mul hn0.le]
        nth_rewrite 3 [← rpow_one (n : ℝ)]
        rw [← rpow_sub hn0]
        norm_num
      rw [mul_pow, Real.sq_sqrt (by positivity), e1]
      ring
    -- stable directions
    set Y : ℝ := max y0 (R0 ^ (3 / 5 : ℝ)) with hY
    set D0 : ℝ := Y ^ (9 / 10 : ℝ) with hD0
    have R35 : 1 ≤ R0 ^ (3 / 5 : ℝ) := one_le_rpow hR01 (by norm_num)
    have Y1 : 1 ≤ Y := R35.trans (le_max_right _ _)
    have Y0 : 0 < Y := one_pos.trans_le Y1
    have D054 : R0 ^ (27 / 50 : ℝ) ≤ D0 := by
      have e : R0 ^ (27 / 50 : ℝ) = (R0 ^ (3 / 5 : ℝ)) ^ (9 / 10 : ℝ) := by
        rw [← rpow_mul R00.le]
        norm_num
      rw [e]
      exact rpow_le_rpow (rpow_nonneg R00.le _) (le_max_right _ _) (by norm_num)
    have D01 : 1 ≤ D0 := one_le_rpow Y1 (by norm_num)
    have scale : ∀ d : ℝ, D0 ≤ d → ∃ k : ℕ, d ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ 2 * d ∧
        √R0 ≤ (2 : ℝ) ^ k ∧ Big C1 ((2 : ℝ) ^ k) := by
      intro d hd
      obtain ⟨k, k1, k2⟩ := exists_dyadic (D01.trans hd)
      have h1 : R0 ^ (1 / 2 : ℝ) ≤ R0 ^ (27 / 50 : ℝ) :=
        rpow_le_rpow_of_exponent_le hR01 (by norm_num)
      have h2 : √R0 ≤ (2 : ℝ) ^ k := by rw [sqr_eq]; linarith
      exact ⟨k, k1, k2, h2, hρbig _ (hRρ.trans h2)⟩
    have netz : ∀ d : ℝ, D0 ≤ d → ∀ k : ℕ, d ≤ (2 : ℝ) ^ k →
        ∃ i ∈ sqr (4 ^ k + 4), dist (netpt o i) z ≤ 2 := by
      intro d hd k hk
      refine exists_netpt ?_
      have h1 : Y ^ (9 / 10 : ℝ) ≤ (2 : ℝ) ^ k := hd.trans hk
      have h2 : Y ≤ ((2 : ℝ) ^ k) ^ 2 := by
        have h3 := pow_le_pow_left₀ (rpow_nonneg Y0.le _) h1 2
        refine le_trans ?_ h3
        rw [← rpow_natCast (Y ^ (9 / 10 : ℝ)) 2, ← rpow_mul Y0.le]
        conv_lhs => rw [← rpow_one Y]
        exact rpow_le_rpow_of_exponent_le Y1 (by norm_num)
      have e4 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have h4 : y0 ≤ Y := le_max_left _ _
      push_cast
      linarith
    have stab : ∀ i, i0 ≤ i → i ≤ i1 → D0 ≤ ‖q i - z‖ →
        ‖udir (q i - z) - udir (f - z)‖ ≤ Ed * ‖q i - z‖ ^ (-(1 / 50) : ℝ) := by
      refine chain_directions hB0 D01 (fun d hd => (hdbig d (hRd.trans (D054.trans hd))).2.1)
        ?_ ?_
      · intro i j h0 hij h1 d hd hdi hdi3 hdj
        obtain ⟨k, k1, k2, ks, kb⟩ := scale d hd
        obtain ⟨c, hc, cz⟩ := netz d hd k k1
        set ρ : ℝ := 2 ^ k with hρ
        have d1' : 1 ≤ d := D01.trans hd
        have d0 : 0 < d := one_pos.trans_le d1'
        have near : ∀ x : ℂ, ‖x - z‖ ≤ 3 * d → dist x (netpt o c) ≤ C1 * ρ := by
          intro x hx
          have h2 := dist_triangle x z (netpt o c)
          rw [dist_comm z (netpt o c), dist_eq_norm x z] at h2
          have h3 : 5 * ρ ≤ C1 * ρ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [hC1Λ]; linarith
          linarith
        have zc : ‖z - z‖ ≤ 3 * d := by rw [sub_self, norm_zero]; linarith
        have Lw := hlow k ks c hc
        rw [← hρ] at Lw
        have L1 := lower _ ρ kb Lw i0 i le_rfl h0 (hij.trans h1) (near z zc) (near _ hdi3)
        have L2 := lower _ ρ kb Lw i j h0 hij h1 (near _ hdi3) (near _ hdj)
        have ρn' : ρ ≤ C1 * n := by
          have h2 : ‖q i - z‖ ≤ 2 * Λ * n := by
            have h3 := norm_sub_le_norm_sub_add_norm_sub (q i) o z
            rw [norm_sub_rev o z, ← dist_eq_norm (q i) o] at h3
            have h4 := gΛ i (hij.trans (h1.trans i1N))
            have h5 := gΛ i0 i0N
            rw [← hz, dist_eq_norm z o] at h5
            linarith [show 2 * Λ * n = Λ * n + Λ * n by ring]
          have h6 : 4 * Λ * n ≤ C1 * n := by
            refine mul_le_mul_of_nonneg_right ?_ hn0.le
            rw [hC1Λ]; linarith
          linarith [show 4 * Λ * n = 2 * (2 * Λ * n) by ring]
        have U := hup k ks c hc ρn'
        rw [← hρ] at U
        have Ch := U z (q j) (onmap i0 i0N) (onmap j (h1.trans i1N)) (near z zc) (near _ hdj)
        have no := nearopt i0 j (h0.trans hij) (h1.trans i1N) ys
        have e1 : dist z (q i) = ‖q i - z‖ := by rw [dist_comm, dist_eq_norm]
        have e2 : dist (q i) (q j) = ‖q j - q i‖ := by rw [dist_comm, dist_eq_norm]
        have e3 : dist z (q j) = ‖q j - z‖ := by rw [dist_comm, dist_eq_norm]
        have Ch2' := Ch.2
        rw [← hz] at L1 no
        rw [e1] at L1
        rw [e2] at L2
        rw [e3] at Ch2'
        have d96 : 0 ≤ d ^ (24 / 25 : ℝ) := rpow_nonneg d0.le _
        have ρd : ρ ^ (24 / 25 : ℝ) ≤ 2 * d ^ (24 / 25 : ℝ) := by
          refine (rpow_le_rpow (by positivity) k2 (by norm_num)).trans ?_
          rw [mul_rpow zero_le_two d0.le]
          refine mul_le_mul_of_nonneg_right ?_ d96
          have := rpow_le_rpow_of_exponent_le one_le_two (show (24 / 25 : ℝ) ≤ 1 by norm_num)
          rwa [rpow_one] at this
        have sd : √R0 ≤ d ^ (24 / 25 : ℝ) := by
          have h7 : R0 ^ (1 / 2 : ℝ) ≤ (R0 ^ (27 / 50 : ℝ)) ^ (24 / 25 : ℝ) := by
            rw [← rpow_mul R00.le]
            exact rpow_le_rpow_of_exponent_le hR01 (by norm_num)
          rw [sqr_eq]
          exact h7.trans (rpow_le_rpow (rpow_nonneg R00.le _) (D054.trans hd) (by norm_num))
        have m := mul_le_mul_of_nonneg_left ρd (show 0 ≤ A + 2 by linarith)
        have e4 : B * d ^ (24 / 25 : ℝ)
            = (A + 2) * (2 * d ^ (24 / 25 : ℝ)) + d ^ (24 / 25 : ℝ) := by rw [hB]; ring
        have e5 : (A + 2) * ρ ^ (24 / 25 : ℝ)
            = A * ρ ^ (24 / 25 : ℝ) + ρ ^ (24 / 25 : ℝ) + ρ ^ (24 / 25 : ℝ) := by ring
        linarith
      · intro i h0 h1 d hd hdi
        obtain ⟨k, k1, k2, ks, kb⟩ := scale d hd
        obtain ⟨c, hc, cz⟩ := netz d hd k k1
        have d1' : 1 ≤ d := D01.trans hd
        have Lw := hlow k ks c hc
        have near : dist (q i) (netpt o c) ≤ C1 * (2 : ℝ) ^ k := by
          have h2 := dist_triangle (q i) z (netpt o c)
          rw [dist_comm z (netpt o c), dist_eq_norm (q i) z] at h2
          have h3 : 4 * (2 : ℝ) ^ k ≤ C1 * (2 : ℝ) ^ k := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [hC1Λ]; linarith
          linarith
        have st := Lw.step hE kb hC11 (onstep i h0 h1) near
        rw [norm_sub_rev, ← dist_eq_norm]
        refine st.trans (le_trans ?_ (hdbig d (hRd.trans (D054.trans hd))).2.2)
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) k2 (by norm_num))
          (by norm_num)
    have dir : ∀ i, i0 ≤ i → i ≤ i1 → D0 ≤ ‖q i - z‖ → ‖udir (q i - z) - 1‖
        ≤ Ed * ‖q i - z‖ ^ (-(1 / 50) : ℝ) + √(2 * B) * (n : ℝ) ^ (-(1 / 50) : ℝ) := by
      intro i h0 h1 h
      exact (norm_sub_le_norm_sub_add_norm_sub _ (udir (f - z)) _).trans
        (add_le_add (stab i h0 h1 h) enddir)
    -- item 1
    have item1 : y0 ≤ R0 ^ (3 / 5 : ℝ) := by
      by_contra hcon
      rw [not_le] at hcon
      have Ye : Y = y0 := max_eq_left hcon.le
      obtain ⟨hy1, hyineq⟩ := hybig y0 (hRy.trans hcon.le)
      have y00 : 0 < y0 := one_pos.trans_le hy1
      set d0 : ℝ := 4 * μ * y0 with hd0
      have y0d0 : y0 ≤ d0 := le_mul_of_one_le_left y00.le (by linarith)
      have D0y : D0 ≤ d0 := by
        rw [hD0, Ye]
        refine le_trans ?_ y0d0
        have := rpow_le_rpow_of_exponent_le hy1 (show (9 / 10 : ℝ) ≤ 1 by norm_num)
        rwa [rpow_one] at this
      have d0n : d0 ≤ n / 2 := by
        have h1 := mul_le_mul_of_nonneg_left y0le (show 0 ≤ 4 * μ by positivity)
        refine h1.trans_eq ?_
        field_simp
        ring
      have d00 : 0 < d0 := y00.trans_le y0d0
      have ex : ∃ i, i0 ≤ i ∧ d0 ≤ ‖q i - z‖ := ⟨i1, i01, by
        change d0 ≤ ‖f - z‖
        linarith⟩
      set i := Nat.find ex with hi
      obtain ⟨h0, hfar⟩ := Nat.find_spec ex
      rw [← hi] at h0 hfar
      have h1 : i ≤ i1 := Nat.find_min' ex ⟨i01, by
        change d0 ≤ ‖f - z‖
        linarith⟩
      have i0i : i0 < i := by
        rcases eq_or_lt_of_le h0 with h | h
        · rw [← h, ← hz, sub_self, norm_zero] at hfar
          linarith
        · exact h
      have prev : ‖q (i - 1) - z‖ < d0 := by
        have := Nat.find_min ex (show i - 1 < Nat.find ex by omega)
        rw [not_and, not_le] at this
        exact this (by omega)
      have D2 : ‖q i - z‖ ≤ 2 * d0 := by
        obtain ⟨k, k1, k2, ks, kb⟩ := scale d0 D0y
        obtain ⟨c, hc, cz⟩ := netz d0 D0y k k1
        have near : dist (q (i - 1)) (netpt o c) ≤ C1 * (2 : ℝ) ^ k := by
          have h2 := dist_triangle (q (i - 1)) z (netpt o c)
          rw [dist_comm z (netpt o c), dist_eq_norm (q (i - 1)) z] at h2
          have h3 : 4 * (2 : ℝ) ^ k ≤ C1 * (2 : ℝ) ^ k := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [hC1Λ]; linarith
          have : 1 ≤ d0 := D01.trans D0y
          linarith
        have st := (hlow k ks c hc).step hE kb hC11 (onstep (i - 1) (by omega) (by omega)) near
        rw [show i - 1 + 1 = i by omega] at st
        have h4 : 8 * ((2 : ℝ) ^ k) ^ (1 / 10 : ℝ) ≤ d0 / 2 := by
          refine le_trans ?_ (hdbig d0 (hRd.trans (D054.trans D0y))).2.2
          exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) k2 (by norm_num))
            (by norm_num)
        have h5 := dist_triangle (q i) (q (i - 1)) z
        rw [dist_comm (q i) (q (i - 1)), dist_eq_norm (q i) z,
          dist_eq_norm (q (i - 1)) z] at h5
        linarith
      set D : ℝ := ‖q i - z‖ with hD
      have D0' : 0 < D := d00.trans_le hfar
      have ε : ‖udir (q i - z) - 1‖ ≤ (Ed + √(2 * B)) * y0 ^ (-(1 / 50) : ℝ) := by
        refine (dir i h0 h1 (D0y.trans hfar)).trans ?_
        rw [add_mul, ← hD]
        exact add_le_add
          (mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_nonpos y00 (y0d0.trans hfar) (by norm_num)) hEd0)
          (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos y00 y0n (by norm_num))
            (Real.sqrt_nonneg _))
      have io : ‖q i - o‖ ≤ D + y0 / (8 * μ) + D * ((Ed + √(2 * B)) * y0 ^ (-(1 / 50) : ℝ)) := by
        have e : q i - o = ((D : ℂ) + (z - o)) + (D : ℂ) * (udir (q i - z) - 1) := by
          have h2 := norm_smul_udir (q i - z)
          rw [← hD, Complex.real_smul] at h2
          linear_combination -h2
        have h3 : ‖(D : ℂ) + (z - o)‖ ≤ D + y0 / (8 * μ) := by
          have zo : (z - o).re = 0 := by rw [Complex.sub_re, z0, ore, sub_zero]
          have sqz : y0 ^ 2 = (z - o).im ^ 2 := by
            rw [hy0, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, zo]
            ring
          have h4 : ‖(D : ℂ) + (z - o)‖ ≤ D + y0 ^ 2 / (2 * D) := by
            have rhs : 0 ≤ D + y0 ^ 2 / (2 * D) := by positivity
            refine (sq_le_sq₀ (norm_nonneg _) rhs).1 ?_
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
              Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zo, add_zero, zero_add, sqz]
            have e1 : (D + (z - o).im ^ 2 / (2 * D)) ^ 2
                = D * D + (z - o).im * (z - o).im + ((z - o).im ^ 2 / (2 * D)) ^ 2 := by
              field_simp
              ring
            rw [e1]
            exact le_add_of_nonneg_right (sq_nonneg _)
          have h5 : y0 ^ 2 / (2 * D) ≤ y0 / (8 * μ) := by
            have h6 : y0 ^ 2 / (2 * D) ≤ y0 ^ 2 / (2 * d0) :=
              div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
            refine h6.trans_eq ?_
            rw [hd0]
            field_simp
            ring
          linarith
        have h7 : ‖(D : ℂ) * (udir (q i - z) - 1)‖
            ≤ D * ((Ed + √(2 * B)) * y0 ^ (-(1 / 50) : ℝ)) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos D0']
          exact mul_le_mul_of_nonneg_left ε D0'.le
        rw [e]
        exact (norm_add_le _ _).trans (add_le_add h3 h7)
      obtain ⟨k, k1, k2, ks, kb⟩ := scale d0 D0y
      set ρ : ℝ := 2 ^ k with hρ
      have Lw := hlow k ks (0, 0) (zero_mem_sqr _)
      rw [netpt_zero, ← hρ] at Lw
      have zo' : dist z o ≤ C1 * ρ := by
        rw [dist_eq_norm, ← hy0]
        refine y0d0.trans (k1.trans (le_mul_of_one_le_left (by positivity) hC11))
      have io' : dist (q i) o ≤ C1 * ρ := by
        have h2 := norm_sub_le_norm_sub_add_norm_sub (q i) z o
        rw [← hD, ← hy0, ← dist_eq_norm] at h2
        have h3 : 3 * ρ ≤ C1 * ρ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [hC1Λ]; linarith
        linarith
      have L := lower o ρ kb Lw i0 i le_rfl h0 h1 zo' io'
      have ρn' : ρ ≤ C1 * n := by
        have h2 : (n : ℝ) ≤ C1 * n := le_mul_of_one_le_left hn0.le hC11
        linarith
      have U := hup k ks (0, 0) (zero_mem_sqr _) ρn'
      rw [netpt_zero, ← hρ] at U
      have Ch := U o (q i) ⟨strip0, Or.inr (Or.inl ore)⟩ (onmap i (h1.trans i1N))
        (by rw [dist_self]; positivity) io'
      have no := nearopt 0 i (Nat.zero_le _) (h1.trans i1N) ys
      rw [q0, g0, sub_zero] at no
      have Ch2' := Ch.2
      have e1 : dist o (q i) = ‖q i - o‖ := by rw [dist_comm, dist_eq_norm]
      rw [e1] at Ch2'
      have e2 : dist z (q i) = D := by rw [dist_comm, dist_eq_norm]
      rw [← hz, e2] at L
      have h0' : y0 / μ ≤ g i0 := by
        refine (div_le_iff₀ hμ0).2 ?_
        rw [mul_comm, hy0, ← dist_eq_norm]
        exact from0 i0 i0N
      have t1 : D * ((Ed + √(2 * B)) * y0 ^ (-(1 / 50) : ℝ))
          ≤ 8 * μ * (Ed + √(2 * B)) * y0 ^ (49 / 50 : ℝ) := by
        have e3 : y0 * y0 ^ (-(1 / 50) : ℝ) = y0 ^ (49 / 50 : ℝ) := by
          conv_lhs => arg 1; rw [← rpow_one y0]
          rw [← rpow_add y00]
          norm_num
        have h2 : 0 ≤ (Ed + √(2 * B)) * y0 ^ (-(1 / 50) : ℝ) :=
          mul_nonneg (add_nonneg hEd0 (Real.sqrt_nonneg _)) (rpow_nonneg y00.le _)
        refine (mul_le_mul_of_nonneg_right D2 h2).trans_eq ?_
        rw [← e3, hd0]
        ring
      have t2 : (A + 1) * ρ ^ (24 / 25 : ℝ) ≤ (A + 1) * (8 * μ) * y0 ^ (24 / 25 : ℝ) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have h2 : ρ ≤ 8 * μ * y0 := by
          refine k2.trans_eq ?_
          rw [hd0]; ring
        refine (rpow_le_rpow (by positivity) h2 (by norm_num)).trans ?_
        rw [mul_rpow (by positivity) y00.le]
        refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg y00.le _)
        have h3 : 1 ≤ 8 * μ := by linarith
        have := rpow_le_rpow_of_exponent_le h3 (show (24 / 25 : ℝ) ≤ 1 by norm_num)
        rwa [rpow_one] at this
      have t3 : √R0 ≤ y0 ^ (5 / 6 : ℝ) := by
        have h2 : R0 ^ (1 / 2 : ℝ) = (R0 ^ (3 / 5 : ℝ)) ^ (5 / 6 : ℝ) := by
          rw [← rpow_mul R00.le]
          norm_num
        rw [sqr_eq, h2]
        exact rpow_le_rpow (rpow_nonneg R00.le _) hcon.le (by norm_num)
      have e6 : (A + 1) * ρ ^ (24 / 25 : ℝ) = A * ρ ^ (24 / 25 : ℝ) + ρ ^ (24 / 25 : ℝ) := by
        ring
      have e7 : y0 / (8 * μ) = y0 / μ / 8 := by
        field_simp
      linarith
    -- item 2
    have Ye : Y = R0 ^ (3 / 5 : ℝ) := max_eq_right item1
    have R35' : 0 ≤ R0 ^ (3 / 5 : ℝ) := rpow_nonneg R00.le _
    have R12 : 0 ≤ R0 ^ (1 / 2 : ℝ) := rpow_nonneg R00.le _
    have R54 : 0 ≤ R0 ^ (27 / 50 : ℝ) := rpow_nonneg R00.le _
    have t1 : 0 ≤ μ * K * R0 ^ (3 / 5 : ℝ) := by positivity
    have t2 : 0 ≤ μ * R0 ^ (1 / 2 : ℝ) := mul_nonneg hμ0.le R12
    have hsm4' : 8 * R0 ^ (3 / 5 : ℝ) + 8 * (μ * K * R0 ^ (3 / 5 : ℝ))
        + 8 * (μ * R0 ^ (1 / 2 : ℝ)) + 4 ≤ R0 := by
      refine le_trans (le_of_eq ?_) hsm4
      ring
    have cone : ∀ i, i0 ≤ i → i ≤ i1 → R0 / 4 ≤ ‖q i - z‖ → ‖udir (q i - z) - 1‖ ≤ 1 / 4 := by
      intro i h0 h1 h
      have hD : D0 ≤ ‖q i - z‖ := by
        have e : D0 = R0 ^ (27 / 50 : ℝ) := by
          rw [hD0, Ye, ← rpow_mul R00.le]
          norm_num
        rw [e]
        linarith
      refine (dir i h0 h1 hD).trans ?_
      have h2 : Ed * ‖q i - z‖ ^ (-(1 / 50) : ℝ) ≤ 1 / 8 :=
        (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by positivity) h (by norm_num))
          hEd0).trans hsm6
      linarith
    refine ⟨fun pre x post e xre hpost => ?_, fun x hx hfar => ?_⟩
    · obtain ⟨hk, ek, hkpost⟩ := index pre x post e
      have h1 : pre.length ≤ i0 :=
        Nat.le_findGreatest hk (by rw [ek]; exact xre)
      have h2 : pre.length = i0 := by
        rcases eq_or_lt_of_le h1 with h | h
        · exact h
        · exact absurd z0 (hpost _ (hkpost i0 h i0N))
      rw [← ek, h2, ← hz, dist_eq_norm]
      exact item1
    · obtain ⟨k, hk, ek⟩ := qmem x hx
      have xre : (x - o).re = x.re := by rw [Complex.sub_re, ore, sub_zero]
      by_cases h0 : k ≤ i0
      · exfalso
        have h1 : g k ≤ g i0 := gmono k i0 h0 i0N
        have h2 := nearopt 0 i0 (Nat.zero_le _) i0N ys
        rw [q0, g0, sub_zero, ← hz] at h2
        have h3 : d M o z ≤ K * R0 ^ (3 / 5 : ℝ) := by
          have st : Step M o z := ⟨strip0, (onmap i0 i0N).1,
            Or.inr ⟨by rw [ore, z0], Or.inl ore⟩⟩
          refine (Cheap.of_step hval st).2.trans (mul_le_mul_of_nonneg_left ?_ hK0.le)
          rw [dist_comm, dist_eq_norm, ← hy0]
          exact item1
        have h4 := from0 k hk
        rw [ek] at h4
        have h5 : μ * g k ≤ μ * (K * R0 ^ (3 / 5 : ℝ) + √R0) :=
          mul_le_mul_of_nonneg_left (by linarith) hμ0.le
        rw [sqr_eq] at h5
        have e : μ * (K * R0 ^ (3 / 5 : ℝ) + R0 ^ (1 / 2 : ℝ))
            = μ * K * R0 ^ (3 / 5 : ℝ) + μ * R0 ^ (1 / 2 : ℝ) := by ring
        linarith
      rw [not_le] at h0
      have zo : dist z o ≤ R0 ^ (3 / 5 : ℝ) := by
        rw [dist_eq_norm, ← hy0]
        exact item1
      have tri : ∀ w : ℂ, dist w o ≤ ‖w - z‖ + R0 ^ (3 / 5 : ℝ) := by
        intro w
        have := dist_triangle w z o
        rw [dist_eq_norm w z] at this
        linarith
      by_cases h1 : k ≤ i1
      · have hz' : R0 / 4 ≤ ‖q k - z‖ := by
          have := tri (q k)
          rw [ek] at this ⊢
          linarith
        have c := cone k h0.le h1 hz'
        rw [ek] at c
        rw [dist_eq_norm x o]
        refine half_le_re_of_udir (o := o) (z := z) ?_ ?_ c
        · rw [← hy0, ← dist_eq_norm]
          linarith
        · intro h
          rw [h, dist_self] at hfar
          linarith
      rw [not_le] at h1
      have fF : F ≤ g i1 := by
        obtain ⟨w, e⟩ := seg 0 i1 (Nat.zero_le _) i1N
        rw [q0, ← hf] at w
        rw [g0, sub_zero] at e
        exact (F_le f ⟨_, w⟩ (hf ▸ (onmap i1 i1N).1) f1).trans ((d_le_cost hval w).trans_eq e)
      have fx : dist f x ≤ μ * √R0 := by
        have h2 := gdist i1 k h1.le hk
        rw [ek, ← hf] at h2
        refine h2.trans (mul_le_mul_of_nonneg_left ?_ hμ0.le)
        have h3 := gmono k N hk le_rfl
        linarith
      rw [sqr_eq] at fx
      have hfz : ‖x - o‖ - μ * R0 ^ (1 / 2 : ℝ) - R0 ^ (3 / 5 : ℝ) ≤ ‖f - z‖ := by
        have h2 := dist_triangle x f o
        rw [dist_comm x f] at h2
        have h3 := tri f
        rw [← dist_eq_norm x o]
        linarith
      rw [dist_eq_norm x o] at hfar ⊢
      have c := cone i1 i01 le_rfl (show R0 / 4 ≤ ‖q i1 - z‖ by
        rw [← hf]; linarith)
      rw [← hf] at c
      have h2 : 3 / 4 ≤ (udir (f - z)).re := by
        have := (Complex.abs_re_le_norm (udir (f - z) - 1)).trans c
        rw [Complex.sub_re, Complex.one_re, abs_le] at this
        linarith [this.1]
      have h3 : 3 / 4 * ‖f - z‖ ≤ (f - z).re := by
        have h4 := congrArg Complex.re (norm_smul_udir (f - z))
        rw [Complex.smul_re, smul_eq_mul] at h4
        rw [← h4, mul_comm (3 / 4 : ℝ)]
        exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      have h5 : f.re - x.re ≤ μ * R0 ^ (1 / 2 : ℝ) := by
        have := (Complex.re_le_norm (f - x)).trans (dist_eq_norm f x ▸ fx)
        rwa [Complex.sub_re] at this
      have h6 : (f - z).re = f.re := by rw [Complex.sub_re, z0, sub_zero]
      rw [xre]
      linarith

/-! ### The lemma -/

/-- **Lemma 5.1.** Uniformly in the width `n` and the height `a` of the source: outside an event of
probability at most `C exp (-c R₀^(1/60))` every route from `(0, a)` to the right face which costs
at most `√R₀` more than necessary leaves the left face within `R₀^(3/5)` of its start, and all its
points at distance at least `R₀` from the start lie in the cone of angle `60°`. -/
theorem exists_directions (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ)
    (hα : 0 < α) (hα3 : α ≤ 1 / 3) (μ : ℝ) (hμ : 1 ≤ μ) (K : ℝ) (hK : 1 ≤ K)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ω : Ω → Set ℂ)
    (hω : IsPoissonProcess P ω)
    (hr : ∃ Cr : ℝ, 0 < Cr ∧ ∀ s t : ℝ, 1 ≤ s → s ≤ t →
      Rq (fun n : ℕ => qdev E μ P ω n) α t
        ≤ Cr * (t / s) ^ (7 / 10 : ℝ) * Rq (fun n : ℕ => qdev E μ P ω n) α s) :
    ∃ C c R1 : ℝ, 0 < C ∧ 0 < c ∧ ∀ R0 : ℝ, R1 ≤ R0 → ∀ (n : ℕ) (a : ℝ),
      P {w | ¬ Dirs ⟨E, ω w, n, μ, K⟩ a R0}
        ≤ ENNReal.ofReal (C * exp (-c * R0 ^ (1 / 60 : ℝ))) := by
  obtain ⟨K2, Cc, cc, h0, hK2, hCc, hcc, hconn⟩ := exists_connections.{u} K hK
  set C1 : ℝ := 100 * μ * (K2 + 1) with hC1def
  have hC11 : 1 ≤ C1 := by
    have h1 : 1 ≤ μ * (K2 + 1) := one_le_mul_of_one_le_of_one_le hμ (by linarith)
    linarith [show C1 = 100 * (μ * (K2 + 1)) by rw [hC1def]; ring]
  obtain ⟨Cl, cl, rl, hCl, hcl, hlow⟩ :=
    exists_low.{u} E hE α hα hα3 μ hμ Ω P ω hω hr C1 hC11
  obtain ⟨A, Cu, cu, ru, hA, hCu, hcu, hup⟩ :=
    exists_shape_cut.{u} E hE α hα hα3 μ hμ K hK Ω P ω hω hr C1 hC11
  obtain ⟨Cl', ρl, hCl', hρl, Ulow⟩ := exists_union_scales.{u} (r0 := rl) hCl hcl
  obtain ⟨Cu', ρu, hCu', hρu, Uup⟩ := exists_union_scales.{u} (r0 := ru) hCu hcu
  obtain ⟨R1, hdet⟩ := dirs_of_good (E := E) hE (C1 := C1) hμ hK hK2 hA hC1def
  set c' : ℝ := min (cl / 2) (min (cu / 2) cc) with hc'
  have hc'0 : 0 < c' := lt_min (half_pos hcl) (lt_min (half_pos hcu) hcc)
  have big : ∀ᶠ R0 : ℝ in atTop, 1 ≤ R0 ∧ R1 ≤ R0 ∧ ρl ≤ √R0 ∧ ρu ≤ √R0 ∧ h0 ≤ √R0 := by
    have half : Tendsto (fun r : ℝ => √r) atTop atTop := tendsto_sqrt_atTop
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop R1,
      half.eventually_ge_atTop ρl, half.eventually_ge_atTop ρu, half.eventually_ge_atTop h0]
      with r a b c d e
    exact ⟨a, b, c, d, e⟩
  obtain ⟨R2, hR2⟩ := eventually_atTop.1 big
  refine ⟨Cl' + Cu' + Cc, c', R2, by positivity, hc'0, fun R0 hR n a => ?_⟩
  obtain ⟨hR01, hR1, hRl, hRu, hRh⟩ := hR2 R0 hR
  have R00 : 0 < R0 := one_pos.trans_le hR01
  set o : ℂ := src a with ho
  set M : Ω → Map := fun w => ⟨E, ω w, n, μ, K⟩ with hM
  set e : ℝ := exp (-c' * R0 ^ (1 / 60 : ℝ)) with he
  have expo : ∀ c t : ℝ, c' ≤ c → R0 ^ (1 / 60 : ℝ) ≤ t → exp (-c * t) ≤ e := by
    intro c t h1 h2
    rw [he, neg_mul, neg_mul]
    exact exp_le_exp.2 (neg_le_neg (mul_le_mul h1 h2 (rpow_nonneg R00.le _) (hc'0.le.trans h1)))
  have s30 : (√R0) ^ (1 / 30 : ℝ) = R0 ^ (1 / 60 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← rpow_mul R00.le]
    norm_num
  -- the bad events
  set B1 : Set Ω := ⋃ (k : ℕ) (_ : √R0 ≤ (2 : ℝ) ^ k), ⋃ i ∈ sqr (4 ^ k + 4),
    {w | ¬ Low E (ω w) μ C1 (netpt o i) ((2 : ℝ) ^ k)} with hB1
  set B2 : Set Ω := ⋃ (k : ℕ) (_ : √R0 ≤ (2 : ℝ) ^ k), ⋃ i ∈ sqr (4 ^ k + 4),
    {w | (2 : ℝ) ^ k ≤ C1 * n ∧ ¬ Up (M w) C1 A (netpt o i) ((2 : ℝ) ^ k)} with hB2
  set B3 : Set Ω := {w | ¬ toRight (M w) o ≤ K2 * (n + 2 + √R0)} with hB3
  have P1 : P B1 ≤ ENNReal.ofReal (Cl' * e) := by
    refine (Ulow Ω P (fun k x => {w | ¬ Low E (ω w) μ C1 x ((2 : ℝ) ^ k)})
      (fun k hk x => hlow _ hk x) (√R0) hRl o).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hCl'.le))
    exact expo _ _ (min_le_left _ _) (le_of_eq s30.symm)
  have P2 : P B2 ≤ ENNReal.ofReal (Cu' * e) := by
    refine (Uup Ω P (fun k x => {w | (2 : ℝ) ^ k ≤ C1 * n ∧
        ¬ Up (M w) C1 A x ((2 : ℝ) ^ k)}) (fun k hk x => ?_) (√R0) hRu o).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hCu'.le))
    · by_cases h : (2 : ℝ) ^ k ≤ C1 * n
      · refine le_trans (measure_mono fun w hw => hw.2) (hup _ hk x n ?_)
        rwa [div_le_iff₀ (one_pos.trans_le hC11), mul_comm]
      · refine le_of_eq_of_le (measure_mono_null (t := ∅) (fun w hw => ?_) measure_empty) bot_le
        exact h hw.1
    · exact expo _ _ ((min_le_right _ _).trans (min_le_left _ _)) (le_of_eq s30.symm)
  have P3 : P B3 ≤ ENNReal.ofReal (Cc * e) := by
    have orefl : ∀ w, toRight (M w) o ≤ d (M w) o o → n = 0 →
        toRight (M w) o ≤ K2 * (n + 2 + √R0) := by
      intro w h hn
      have v : Valid (M w) := ⟨hμ, hK, Nat.cast_nonneg _⟩
      have h1 := (Cheap.refl v o).2
      have h2 : 0 ≤ K2 * (n + 2 + √R0) := by
        have : 0 ≤ √R0 := Real.sqrt_nonneg _
        positivity
      linarith
    rcases Nat.eq_zero_or_pos n with hn | hn
    · refine le_of_eq_of_le (measure_mono_null (t := ∅) (fun w hw => ?_) measure_empty) bot_le
      have v : Valid (M w) := ⟨hμ, hK, Nat.cast_nonneg _⟩
      have os : o ∈ strip (M w) := ⟨le_rfl, Nat.cast_nonneg _⟩
      have ore : o.re = (M w).n := by
        change (0 : ℝ) = (n : ℝ)
        rw [hn, Nat.cast_zero]
      exact hw (orefl w (toRight_le v o os ore) hn)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    set q : ℤ × ℤ := (0, ⌊a⌋) with hq
    set q' : ℤ × ℤ := ((n : ℤ) - 1, ⌊a⌋) with hq'
    have q1 : (xc q).re = 1 / 2 := by
      change ((0 : ℤ) : ℝ) + 1 / 2 = 1 / 2
      simp
    have q2 : (xc q').re = n - 1 / 2 := by
      change (((n : ℤ) - 1 : ℤ) : ℝ) + 1 / 2 = n - 1 / 2
      push_cast
      ring
    have s1 : xc q ∈ strip ⟨E, ∅, n, μ, K⟩ := by
      refine ⟨by rw [q1]; norm_num, ?_⟩
      change (xc q).re ≤ (n : ℝ)
      rw [q1]; linarith
    have s2 : xc q' ∈ strip ⟨E, ∅, n, μ, K⟩ := by
      refine ⟨by rw [q2]; linarith, ?_⟩
      change (xc q').re ≤ (n : ℝ)
      rw [q2]; linarith
    have X := hconn Ω P ω hω E hE n μ (Nat.cast_nonneg _) hμ q q' s1 s2 (√R0) hRh
    refine le_trans (measure_mono fun w hw => ?_) (X.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left ?_ hCc.le)))
    swap
    · refine expo _ _ ((min_le_right _ _).trans (min_le_right _ _)) ?_
      rw [Real.sqrt_eq_rpow, ← rpow_mul R00.le]
      exact rpow_le_rpow_of_exponent_le hR01 (by norm_num)
    intro hall
    refine hw ?_
    have v : Valid (M w) := ⟨hμ, hK, Nat.cast_nonneg _⟩
    set f : ℂ := ⟨n, a⟩ with hf
    have os : o ∈ strip (M w) := ⟨le_rfl, Nat.cast_nonneg _⟩
    have fs : f ∈ strip (M w) := ⟨Nat.cast_nonneg _, le_rfl⟩
    have a1 := Int.floor_le a
    have a2 := Int.lt_floor_add_one a
    have him : |a - (xc q).im| ≤ 1 / 2 := by
      change |a - ((⌊a⌋ : ℝ) + 1 / 2)| ≤ 1 / 2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have d1 : dist o (xc q) ≤ 1 := by
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re, Complex.sub_im, q1]
      change |(0 : ℝ) - 1 / 2| + |a - (xc q).im| ≤ 1
      rw [zero_sub, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    have d2 : dist f (xc q') ≤ 1 := by
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re, Complex.sub_im, q2]
      change |(n : ℝ) - (n - 1 / 2)| + |a - (xc q).im| ≤ 1
      rw [sub_sub_cancel, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    have C := hall o f ⟨os, Or.inr (Or.inl rfl)⟩ d1 ⟨fs, Or.inr (Or.inr rfl)⟩ d2
    have dqq : dist (xc q) (xc q') ≤ n := by
      have : xc q - xc q' = ((1 - n : ℝ) : ℂ) := by
        apply Complex.ext
        · rw [Complex.sub_re, q1, q2, Complex.ofReal_re]
          ring
        · rw [Complex.sub_im, Complex.ofReal_im]
          exact sub_self _
      rw [dist_eq_norm, this, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    refine (toRight_le v o fs rfl).trans (C.2.trans (mul_le_mul_of_nonneg_left ?_ hK2.le))
    linarith
  have total : P (B1 ∪ B2 ∪ B3) ≤ ENNReal.ofReal ((Cl' + Cu' + Cc) * e) := by
    have e0 : 0 ≤ e := (exp_pos _).le
    refine (measure_union_le _ _).trans ?_
    refine (add_le_add ((measure_union_le _ _).trans (add_le_add P1 P2)) P3).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have good : ∀ᵐ w ∂P, w ∉ B1 ∪ B2 ∪ B3 → Dirs (M w) a R0 := by
    filter_upwards [hω.ae_generalPosition] with w hgp hbad
    simp only [mem_union, not_or] at hbad
    obtain ⟨⟨g1, g2⟩, g3⟩ := hbad
    refine hdet R0 hR1 (ω w) n a hgp (not_not.1 g3) (fun k hk i hi => ?_)
      (fun k hk i hi hkn => ?_)
    · by_contra hcon
      exact g1 (mem_iUnion₂.2 ⟨k, hk, mem_iUnion₂.2 ⟨i, hi, hcon⟩⟩)
    · by_contra hcon
      exact g2 (mem_iUnion₂.2 ⟨k, hk, mem_iUnion₂.2 ⟨i, hi, hkn, hcon⟩⟩)
  refine le_trans (measure_mono_ae ?_) total
  filter_upwards [good] with w hw hfail
  by_contra hcon
  exact hfail (hw hcon)

end Ch2
end ProximityRoutesKPZ
