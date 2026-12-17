/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EverySpectralRadius.Converse
public import EverySpectralRadius.Rad
public import Mathlib

/-!
# An upper bound for the radius of a walk on a free product

For a walk on a group `M i` let `φ i` be its Green function at a point `w i`, divided by the value at
`1`. The function on the free product which multiplies the numbers `φ i m` over the letters `m` of a
reduced word is superharmonic up to a factor `lam`, and this bounds the return probabilities
(`cert`). Together with `converse` this compares two free products with a common factor: it is enough
to compare the return series of the other factors at a single point (`compare`).
-/

@[expose] public section

set_option autoImplicit false

open Finset Filter Topology Monoid Monoid.CoprodI EverySpectralRadius.FreeProduct

namespace EverySpectralRadius

section General

variable {G : Type*} [Group G]

/-- A superharmonic function bounds the probabilities of all places. -/
theorem prob_le_of_super (L : Law G) {f : G → ℝ} {lam : ℝ} (hl : 0 ≤ lam) (h0 : ∀ x, 0 ≤ f x)
    (h1 : f 1 = 1) (h : ∀ x, L.T f x ≤ lam * f x) (n : ℕ) (x : G) :
    L.prob n x ≤ lam ^ n * f x := by
  induction n generalizing x with
  | zero =>
    rw [L.prob_zero, pow_zero, one_mul]
    by_cases hx : x = 1
    · rw [hx, dirac_one, h1]
    · rw [dirac_of_ne hx]; exact h0 x
  | succ n ih =>
    rw [L.prob_succ]
    calc L.T (L.prob n) x ≤ L.T (lam ^ n • f) x :=
          sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (ih _) (L.w_pos s).le
      _ = lam ^ n * L.T f x := by rw [L.T_smul]; rfl
      _ ≤ lam ^ n * (lam * f x) := mul_le_mul_of_nonneg_left (h x) (pow_nonneg hl n)
      _ = lam ^ (n + 1) * f x := by rw [pow_succ]; ring

/-- A superharmonic function bounds the return probabilities. -/
theorem bdd_of_super (L : Law G) {f : G → ℝ} {lam : ℝ} (hl : 0 ≤ lam) (h0 : ∀ x, 0 ≤ f x)
    (h1 : f 1 = 1) (h : ∀ x, L.T f x ≤ lam * f x) : Bdd L lam := fun n => by
  have h2 := prob_le_of_super L hl h0 h1 h n 1
  rwa [h1, mul_one] at h2

/-- If the return series of a symmetric walk converges at `w`, then so do the series of the other
places. -/
theorem summable_at {L : Law G} (hL : L.Symm) {w : ℝ} (hw : 0 < w)
    (h : Summable fun k => L.prob k 1 * w ^ k) (x : G) : Summable fun k => L.prob k x * w ^ k := by
  rw [← summable_nat_add_iff 1]
  have h1 : Summable fun k => L.prob (k + 1) 1 * w ^ (k + 1) :=
    (summable_nat_add_iff (f := fun k => L.prob k 1 * w ^ k) 1).2 h
  have h2 : Summable fun k => L.prob (k + 2) 1 * w ^ (k + 2) :=
    (summable_nat_add_iff (f := fun k => L.prob k 1 * w ^ k) 2).2 h
  have h0 : ∀ k, 0 ≤ L.prob k 1 * w ^ k := fun k =>
    mul_nonneg (L.prob_nonneg k 1) (pow_nonneg hw.le k)
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (L.prob_nonneg _ x) (pow_nonneg hw.le _))
    (fun k => ?_) ((h1.add (h.mul_left w)).add (h2.mul_left w⁻¹))
  have e1 : w * (L.prob k 1 * w ^ k) = L.prob k 1 * w ^ (k + 1) := by ring
  have e2 : w⁻¹ * (L.prob (k + 2) 1 * w ^ (k + 2)) = L.prob (k + 2) 1 * w ^ (k + 1) := by
    have e3 : w⁻¹ * (L.prob (k + 2) 1 * w ^ (k + 2)) =
        L.prob (k + 2) 1 * w ^ (k + 1) * (w * w⁻¹) := by ring
    rw [e3, mul_inv_cancel₀ hw.ne', mul_one]
  have n1 := h0 (k + 1)
  have n2 := mul_nonneg hw.le (h0 k)
  have n3 := mul_nonneg (inv_pos.2 hw).le (h0 (k + 2))
  show L.prob (k + 1) x * w ^ (k + 1) ≤ L.prob (k + 1) 1 * w ^ (k + 1) +
    w * (L.prob k 1 * w ^ k) + w⁻¹ * (L.prob (k + 2) 1 * w ^ (k + 2))
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have h3 := mul_le_mul_of_nonneg_right (prob_odd_le hL m x) (pow_nonneg hw.le (2 * m + 1))
    rw [e1] at n2 ⊢
    rw [e2] at n3 ⊢
    linarith
  · have h3 := prob_even_le hL (m + 1) x
    have e3 : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    rw [e3] at h3
    have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hw.le (2 * m + 1 + 1))
    linarith

/-- The Green function at `w`, divided by its value at `1`. -/
theorem exists_green (L : Law G) {w : ℝ} (hw : 0 < w)
    (hs : ∀ x, Summable fun k => L.prob k x * w ^ k) :
    ∃ φ : G → ℝ, φ 1 = 1 ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, x ≠ 1 → L.T φ x = φ x / w) ∧
      L.T φ 1 = (1 - 1 / gf L w) / w := by
  obtain ⟨g, hg⟩ : ∃ g : G → ℝ, ∀ x, g x = ∑' k, L.prob k x * w ^ k := ⟨_, fun _ => rfl⟩
  have hY : 0 < g 1 := by rw [hg]; exact one_pos.trans_le (one_le_gf L hw.le (hs 1))
  have hT : ∀ x, ∑' k, L.prob (k + 1) x * w ^ (k + 1) = w * L.T g x := by
    intro x
    have h1 : L.T g x = ∑' k, ∑ s, L.w s * (L.prob k ((L.g s)⁻¹ * x) * w ^ k) := by
      rw [Summable.tsum_finsetSum fun s _ => (hs ((L.g s)⁻¹ * x)).mul_left (L.w s)]
      refine sum_congr rfl fun s _ => ?_
      rw [tsum_mul_left, hg]
    rw [h1, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [L.prob_succ, Law.T, sum_mul, mul_sum]
    exact sum_congr rfl fun s _ => by ring
  have hrec : ∀ x, g x = dirac x + w * L.T g x := by
    intro x
    rw [hg, (hs x).tsum_eq_zero_add, hT, L.prob_zero, pow_zero, mul_one]
  have hTφ : ∀ x, L.T (fun y => g y / g 1) x = L.T g x / g 1 := by
    intro x
    rw [Law.T, Law.T, sum_div]
    exact sum_congr rfl fun s _ => (mul_div_assoc _ _ _).symm
  refine ⟨fun y => g y / g 1, div_self hY.ne', fun x => div_nonneg ?_ hY.le, fun x hx => ?_, ?_⟩
  · rw [hg]; exact tsum_nonneg fun k => mul_nonneg (L.prob_nonneg k x) (pow_nonneg hw.le k)
  · have h1 := hrec x
    rw [dirac_of_ne hx, zero_add] at h1
    have h2 : L.T g x = g x / w := by
      rw [eq_div_iff hw.ne', mul_comm]; exact h1.symm
    rw [hTφ, h2, div_right_comm]
  · have h1 := hrec 1
    rw [dirac_one] at h1
    have h2 : L.T g 1 = (g 1 - 1) / w := by rw [eq_div_iff hw.ne']; linarith
    have h3 : gf L w = g 1 := (hg 1).symm
    rw [hTφ, h2, h3, div_right_comm, sub_div, div_self hY.ne']

end General

section Words

variable {M : Bool → Type*} [∀ i, Group (M i)]

/-- The product of the numbers `φ i m` over the letters `m` of a word. -/
noncomputable def fw (φ : ∀ i, M i → ℝ) (v : Word M) : ℝ :=
  (v.toList.map fun l => φ l.1 l.2).prod

variable {φ : ∀ i, M i → ℝ} (h1 : ∀ i, φ i 1 = 1)

theorem fw_nonneg (h0 : ∀ i x, 0 ≤ φ i x) (v : Word M) : 0 ≤ fw φ v := by
  refine List.prod_nonneg fun a ha => ?_
  obtain ⟨l, _, rfl⟩ := List.mem_map.1 ha
  exact h0 _ _

include h1

theorem fw_rcons {j : Bool} (p : Word.Pair M j) :
    open Classical in fw φ (Word.rcons p) = φ j p.head * fw φ p.tail := by
  classical
  unfold Word.rcons
  split_ifs with h
  · rw [h, h1, one_mul]
  · have h2 : (Word.cons p.head p.tail p.fstIdx_ne h).toList = ⟨j, p.head⟩ :: p.tail.toList := rfl
    unfold fw
    rw [h2, List.map_cons, List.prod_cons]

theorem fw_of_mul (j : Bool) (m : M j) (x : CoprodI M) :
    open Classical in fw φ (wd (of m * x)) =
      φ j (m * (Word.equivPair j (wd x)).head) * fw φ (Word.equivPair j (wd x)).tail := by
  classical
  rw [wd_of_mul, fw_rcons h1]

theorem fw_eq (j : Bool) (x : CoprodI M) :
    open Classical in fw φ (wd x) =
      φ j (Word.equivPair j (wd x)).head * fw φ (Word.equivPair j (wd x)).tail := by
  classical
  have h := fw_of_mul h1 j 1 x
  rwa [_root_.map_one, one_mul, one_mul] at h

theorem side_T (L : ∀ i, Law (M i)) (j : Bool) (x : CoprodI M) :
    open Classical in (side L j).T (fun y => fw φ (wd y)) x =
      (L j).T (φ j) (Word.equivPair j (wd x)).head * fw φ (Word.equivPair j (wd x)).tail := by
  classical
  have h : (side L j).T (fun y => fw φ (wd y)) x =
      ∑ s, (L j).w s * fw φ (wd ((of ((L j).g s))⁻¹ * x)) := rfl
  rw [h, Law.T, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [← _root_.map_inv, fw_of_mul h1, mul_assoc]

omit h1 in
/-- A word does not begin with letters of both factors. -/
theorem exists_head_eq_one (x : CoprodI M) :
    open Classical in ∃ i : Bool, (Word.equivPair (!i) (wd x)).head = 1 := by
  classical
  by_cases h : Word.fstIdx (wd x) = some true
  · refine ⟨true, ?_⟩
    have h2 : Word.fstIdx (wd x) ≠ some (!true) := by rw [h]; simp
    rw [Word.equivPair_eq_of_fstIdx_ne h2]
  · exact ⟨false, by rw [Word.equivPair_eq_of_fstIdx_ne (i := !false) h]⟩

end Words

section FreeProducts

variable {M : Bool → Type*} [∀ i, Group (M i)] {α : Bool → ℝ} (hα : ∀ i, 0 < α i)
  (hs : α false + α true = 1)

/-- An upper bound for the radius of a walk on a free product. -/
theorem cert (L : ∀ i, Law (M i)) {w : Bool → ℝ} (hw : ∀ i, 0 < w i)
    (hsum : ∀ i x, Summable fun k => (L i).prob k x * w i ^ k) {lam : ℝ}
    (hl : ∀ i, α i / w i + α (!i) * ((1 - 1 / gf (L (!i)) (w (!i))) / w (!i)) ≤ lam) :
    Bdd (mix L α hα hs) lam := by
  classical
  choose φ h1 h0 hT hT1 using fun i => exists_green (L i) (hw i) (hsum i)
  have hY : ∀ i, 1 ≤ gf (L i) (w i) := fun i => one_le_gf (L i) (hw i).le (hsum i 1)
  have hc0 : ∀ i, 0 ≤ (1 - 1 / gf (L i) (w i)) / w i := fun i =>
    div_nonneg (sub_nonneg.2 ((div_le_one (one_pos.trans_le (hY i))).2 (hY i))) (hw i).le
  have hc1 : ∀ i, (1 - 1 / gf (L i) (w i)) / w i ≤ 1 / w i := fun i =>
    div_le_div_of_nonneg_right
      (sub_le_self _ (div_nonneg zero_le_one (zero_le_one.trans (hY i)))) (hw i).le
  have hlam : 0 ≤ lam := (add_nonneg (div_nonneg (hα false).le (hw false).le)
    (mul_nonneg (hα _).le (hc0 _))).trans (hl false)
  refine bdd_of_super _ hlam (f := fun x => fw φ (wd x)) (fun x => fw_nonneg h0 _) ?_ fun x => ?_
  · have h2 : wd (1 : CoprodI M) = Word.empty := one_smul _ _
    show fw φ (wd (1 : CoprodI M)) = 1
    rw [h2]; rfl
  · obtain ⟨i, hi⟩ := exists_head_eq_one x
    have e1 : (mix L α hα hs).T (fun x => fw φ (wd x)) x =
        α i * (side L i).T (fun x => fw φ (wd x)) x +
          α (!i) * (side L (!i)).T (fun x => fw φ (wd x)) x :=
      congrFun (mix_T L α hα hs i fun x => fw φ (wd x)) x
    have e2 := fw_eq h1 (!i) x
    have e3 := fw_eq h1 i x
    have hF := fw_nonneg h0 (wd x)
    rw [hi, h1, one_mul] at e2
    rw [e1, side_T h1, side_T h1, hi, hT1, ← e2]
    by_cases ha : (Word.equivPair i (wd x)).head = 1
    · rw [ha, h1, one_mul] at e3
      rw [ha, hT1, ← e3]
      calc α i * ((1 - 1 / gf (L i) (w i)) / w i * fw φ (wd x)) +
            α (!i) * ((1 - 1 / gf (L (!i)) (w (!i))) / w (!i) * fw φ (wd x))
          ≤ α i * (1 / w i * fw φ (wd x)) +
            α (!i) * ((1 - 1 / gf (L (!i)) (w (!i))) / w (!i) * fw φ (wd x)) := by
            have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hc1 i) hF) (hα i).le
            linarith
        _ = (α i / w i + α (!i) * ((1 - 1 / gf (L (!i)) (w (!i))) / w (!i))) * fw φ (wd x) := by
            ring
        _ ≤ lam * fw φ (wd x) := mul_le_mul_of_nonneg_right (hl i) hF
    · rw [hT i _ ha]
      calc α i * (φ i (Word.equivPair i (wd x)).head / w i *
              fw φ (Word.equivPair i (wd x)).tail) +
            α (!i) * ((1 - 1 / gf (L (!i)) (w (!i))) / w (!i) * fw φ (wd x))
          = α i / w i * (φ i (Word.equivPair i (wd x)).head *
              fw φ (Word.equivPair i (wd x)).tail) +
            α (!i) * ((1 - 1 / gf (L (!i)) (w (!i))) / w (!i) * fw φ (wd x)) := by ring
        _ = (α i / w i + α (!i) * ((1 - 1 / gf (L (!i)) (w (!i))) / w (!i))) * fw φ (wd x) := by
            rw [← e3]; ring
        _ ≤ lam * fw φ (wd x) := mul_le_mul_of_nonneg_right (hl i) hF

/-- The points `w i` of `converse` give equality in `cert`. -/
theorem weight_identity {a b w v X Y t : ℝ} (hw : 0 < w) (hv : 0 < v) (hY : 0 < Y)
    (ht : 0 < t) (h1 : w * X = a * t) (h2 : v * Y = b * t) :
    a / w + b * ((1 - 1 / Y) / v) = (X + Y - 1) / t := by
  have e1 : a / w = X / t := by rw [div_eq_div_iff hw.ne' ht.ne']; linarith
  have e2 : b / v = Y / t := by rw [div_eq_div_iff hv.ne' ht.ne']; linarith
  have e3 : Y * (1 - 1 / Y) = Y - 1 := by rw [mul_sub, mul_one, mul_one_div_cancel hY.ne']
  calc a / w + b * ((1 - 1 / Y) / v) = a / w + b / v * (1 - 1 / Y) := by ring
    _ = (X + Y * (1 - 1 / Y)) / t := by rw [e1, e2]; ring
    _ = (X + Y - 1) / t := by rw [e3, add_sub_assoc]

/-- If the return series of the walk on the free product converges at `z`, then there are points at
which both sums in `cert` are equal to `1 / z`. -/
theorem converse_weights (L : ∀ i, Law (M i)) {z : ℝ} (hz : 0 < z)
    (hP : Summable fun n => (mix L α hα hs).prob n 1 * z ^ n) :
    ∃ w : Bool → ℝ, (∀ i, α i * z ≤ w i) ∧
      (∀ i, Summable fun k => (L i).prob k 1 * w i ^ k) ∧ (∀ i, 1 ≤ gf (L i) (w i)) ∧
      w false * gf (L false) (w false) =
        α false * (z * (gf (L false) (w false) + gf (L true) (w true) - 1)) ∧
      α false / w false + α true * ((1 - 1 / gf (L true) (w true)) / w true) = 1 / z ∧
      α true / w true + α false * ((1 - 1 / gf (L false) (w false)) / w false) = 1 / z := by
  obtain ⟨w, h1, h2, h3, h4⟩ := converse L α hα hs hz hP
  have hw0 : ∀ i, 0 < w i := fun i => (mul_pos (hα i) hz).trans_le (h1 i)
  have hY : ∀ i, 1 ≤ gf (L i) (w i) := fun i => one_le_gf (L i) (hw0 i).le (h2 i)
  have hP1 : 1 ≤ gf (mix L α hα hs) z := one_le_gf _ hz.le hP
  have ht0 : 0 < z * gf (mix L α hα hs) z := mul_pos hz (one_pos.trans_le hP1)
  have hP0 : (gf (L false) (w false) + gf (L true) (w true) - 1) /
      (z * gf (mix L α hα hs) z) = 1 / z := by
    rw [← h4, div_eq_div_iff ht0.ne' hz.ne']; ring
  have i1 := weight_identity (hw0 false) (hw0 true) (one_pos.trans_le (hY true)) ht0 (h3 false) (h3 true)
  have i2 := weight_identity (hw0 true) (hw0 false) (one_pos.trans_le (hY false)) ht0 (h3 true) (h3 false)
  rw [add_comm (gf (L true) (w true))] at i2
  rw [hP0] at i1 i2
  exact ⟨w, h1, h2, hY, by rw [h3, h4], i1, i2⟩

/-- **Comparison of two free products.** The first factor is changed. If its return series grows by
at most `e` at the point that belongs to `z`, then the radius is at most `(1 + e) / z`. -/
theorem compare {L L' : ∀ i, Law (M i)} (hsym : ∀ i, (L' i).Symm) (ht : L' true = L true)
    {z e hi : ℝ} (hz : 0 < z) (he : 0 ≤ e) (hhi : hi < 1)
    (hP : Summable fun n => (mix L α hα hs).prob n 1 * z ^ n)
    (hw : ∀ w v : ℝ, α false * z ≤ w → α true * z ≤ v →
      (Summable fun k => (L true).prob k 1 * v ^ k) →
      w * gf (L false) w = α false * (z * (gf (L false) w + gf (L true) v - 1)) →
      1 ≤ gf (L false) w → w ≤ hi)
    (hU : ∀ w, α false * z ≤ w → w ≤ hi → gf (L' false) w ≤ gf (L false) w + e) :
    Bdd (mix L' α hα hs) ((1 + e) / z) := by
  obtain ⟨w, h1, h2, hY, h3, i1, i2⟩ := converse_weights hα hs L hz hP
  have hw0 : ∀ i, 0 < w i := fun i => (mul_pos (hα i) hz).trans_le (h1 i)
  have hhi' : w false ≤ hi := hw _ _ (h1 false) (h1 true) (h2 true) h3 (hY false)
  have hsum : ∀ i x, Summable fun k => (L' i).prob k x * w i ^ k := by
    intro i x
    refine summable_at (hsym i) (hw0 i) ?_ x
    cases i with
    | true => rw [ht]; exact h2 true
    | false =>
      refine Summable.of_nonneg_of_le
        (fun k => mul_nonneg ((L' false).prob_nonneg k 1) (pow_nonneg (hw0 false).le k))
        (fun k => mul_le_of_le_one_left (pow_nonneg (hw0 false).le k) ((L' false).prob_le_one k 1))
        (summable_geometric_of_lt_one (hw0 false).le (hhi'.trans_lt hhi))
  have hY' : 1 ≤ gf (L' false) (w false) := one_le_gf _ (hw0 false).le (hsum false 1)
  have hUw := hU _ (h1 false) hhi'
  have hz1 : 1 / z ≤ (1 + e) / z := div_le_div_of_nonneg_right (by linarith) hz.le
  refine cert hα hs L' hw0 hsum fun i => ?_
  cases i with
  | false =>
    show α false / w false + α true * ((1 - 1 / gf (L' true) (w true)) / w true) ≤ _
    rw [ht, i1]; exact hz1
  | true =>
    show α true / w true + α false * ((1 - 1 / gf (L' false) (w false)) / w false) ≤ _
    have k1 : 1 / gf (L false) (w false) - e ≤ 1 / gf (L' false) (w false) := by
      have p1 := one_pos.trans_le (hY false)
      have p2 := one_pos.trans_le hY'
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', div_sub_div _ _ p1.ne' p2.ne',
        div_le_iff₀ (mul_pos p1 p2)]
      have k2 : 1 ≤ gf (L false) (w false) * gf (L' false) (w false) :=
        one_le_mul_of_one_le_of_one_le (hY false) hY'
      have k3 := mul_le_mul_of_nonneg_left k2 he
      linarith
    have k4 : α false / w false ≤ 1 / z := by
      rw [div_le_div_iff₀ (hw0 false) hz]; linarith [h1 false]
    have k5 := mul_le_mul_of_nonneg_right k4 he
    have k6 : α false * ((1 - 1 / gf (L' false) (w false)) / w false) ≤
        α false * ((1 - 1 / gf (L false) (w false)) / w false) + α false / w false * e := by
      have k7 : (1 - 1 / gf (L' false) (w false)) / w false ≤
          (1 - 1 / gf (L false) (w false) + e) / w false :=
        div_le_div_of_nonneg_right (by linarith) (hw0 false).le
      calc _ ≤ α false * ((1 - 1 / gf (L false) (w false) + e) / w false) :=
            mul_le_mul_of_nonneg_left k7 (hα false).le
        _ = _ := by ring
    calc _ ≤ 1 / z + 1 / z * e := by linarith
      _ = (1 + e) / z := by ring

end FreeProducts

end EverySpectralRadius
