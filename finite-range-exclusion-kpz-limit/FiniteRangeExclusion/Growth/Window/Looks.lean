/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Analytic.Tests
public import FiniteRangeExclusion.Growth.Rings.Order
public import FiniteRangeExclusion.Growth.Window.LineTests
public import FiniteRangeExclusion.Growth.Window.PairNear

/-!
# Looks at the height at late times

A `Look` waits for some time, then reads the height at one site and applies a function to it.  The waiting
time is counted in units of `R ^ 3`, the site may depend on the scale `R`, and the function sees the
height minus `s * R ^ 3 / 2`, divided by `R`, where `s * R ^ 3` is the time (`Look.value`).  This is the mean
height on the line for a jump law with drift `1`.  `ringMean N q R P` is the mean of the product of
the looks `P` for the exclusion process with jump law `q` on the ring `ZMod N`, started from a uniform closed path
with the height `0` at the site `0`.

`ringMean_sub_le` compares two jump laws.  In sums over all starts the height of the start is counted as
well.  If the first look at time `0` sees only starts with small heights at `0`, raising or lowering the start to
the height `0` changes little.  So a bound for such sums gives a bound for the means.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth

namespace Rings

variable {Ω I : Type*} [Fintype I] {R : Rings Ω I}

theorem semi_mul_left (R : Rings Ω I) (t c : ℝ) (f : Ω → ℝ) (x : Ω) :
    R.semi t (fun y ↦ c * f y) x = c * R.semi t f x := by
  change ∑' l : List I, R.weight t l * (c * f (R.run x l)) =
    c * ∑' l : List I, R.weight t l * f (R.run x l)
  rw [← tsum_mul_left]
  exact tsum_congr fun l ↦ by ring

theorem later_cons (R : Rings Ω I) (p : ℝ × (Ω → ℝ)) (l : List (ℝ × (Ω → ℝ))) (x : Ω) :
    R.later (p :: l) 1 x = R.semi p.1 (fun y ↦ p.2 y * R.later l 1 y) x :=
  rfl

/-- A product of bounded functions is bounded. -/
theorem abs_later_le (hR : R.Nonneg) {B : ℝ} : ∀ l : List (ℝ × (Ω → ℝ)),
    (∀ p ∈ l, 0 ≤ p.1 ∧ ∀ x, |p.2 x| ≤ B) → ∀ x, |R.later l 1 x| ≤ B ^ l.length := by
  intro l
  induction l with
  | nil =>
    intro _ x
    change |(1 : ℝ)| ≤ B ^ 0
    rw [abs_one, pow_zero]
  | cons p l ih =>
    intro h x
    obtain ⟨h1, h2⟩ := h p List.mem_cons_self
    have h3 := ih fun q hq ↦ h q (List.mem_cons_of_mem p hq)
    rw [later_cons, List.length_cons, pow_succ']
    refine abs_semi_le hR h1 (fun y ↦ ?_) x
    rw [abs_mul]
    exact mul_le_mul (h2 y) (h3 y) (abs_nonneg _) ((abs_nonneg _).trans (h2 y))

/-- Two starts that are joined by a symmetry `σ` of the rule: if `σ` changes the functions by at most `δ`,
it changes the mean of their product by little. -/
theorem abs_later_shift_le (hR : R.Nonneg) {σ : Ω → Ω}
    (hσ : ∀ i x, R.move i (σ x) = σ (R.move i x)) {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ) :
    ∀ l : List (ℝ × (Ω → ℝ)),
      (∀ p ∈ l, 0 ≤ p.1 ∧ ∀ x, |p.2 x| ≤ B ∧ |p.2 (σ x) - p.2 x| ≤ δ) →
        ∀ x, |R.later l 1 (σ x) - R.later l 1 x| ≤ l.length * B ^ l.length * δ := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  intro l
  induction l with
  | nil =>
    intro _ x
    change |(1 : ℝ) - 1| ≤ _
    rw [sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB0 _)) hδ
  | cons p l ih =>
    intro h x
    obtain ⟨h1, h2⟩ := h p List.mem_cons_self
    have h3 := ih fun q hq ↦ h q (List.mem_cons_of_mem p hq)
    have h4 := abs_later_le hR l fun q hq ↦
      ⟨(h q (List.mem_cons_of_mem p hq)).1, fun x ↦ ((h q (List.mem_cons_of_mem p hq)).2 x).1⟩
    obtain ⟨f, hf⟩ : ∃ f : Ω → ℝ, ∀ y, f y = p.2 y * R.later l 1 y := ⟨_, fun _ ↦ rfl⟩
    have hf' : (fun y ↦ p.2 y * R.later l 1 y) = f := funext fun y ↦ (hf y).symm
    have bound : ∀ y, |f y| ≤ B * B ^ l.length := fun y ↦ by
      rw [hf, abs_mul]
      exact mul_le_mul (h2 y).1 (h4 y) (abs_nonneg _) hB0
    have e : R.semi p.1 f (σ x) - R.semi p.1 f x =
        R.semi p.1 (fun y ↦ (-1) * f y + f (σ y)) x := by
      rw [semi_comm hσ, semi_mul_add (tame_of_bounded bound) (tame_of_bounded fun y ↦ bound (σ y))]
      ring
    rw [later_cons, later_cons, hf', e]
    refine abs_semi_le hR h1 (fun y ↦ ?_) x
    have e2 : (-1) * f y + f (σ y) = (p.2 (σ y) - p.2 y) * R.later l 1 (σ y) +
        p.2 y * (R.later l 1 (σ y) - R.later l 1 y) := by
      rw [hf, hf]
      ring
    have h5 := mul_le_mul (h2 y).2 (h4 (σ y)) (abs_nonneg _) hδ
    have h6 := mul_le_mul (h2 y).1 (h3 y) (abs_nonneg _) hB0
    have h7 : 1 * B ^ l.length ≤ B * B ^ l.length :=
      mul_le_mul_of_nonneg_right hB (pow_nonneg hB0 _)
    have h8 := mul_le_mul_of_nonneg_left h7 hδ
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, List.length_cons, pow_succ']
    push_cast
    linarith

end Rings

namespace Window

variable {N : ℕ}

/-! ### Raising a closed path -/

/-- All heights raised by the even number `c`. -/
def lifted (c : ℤ) (hc : Even c) : RingHeight N ≃ RingHeight N where
  toFun h := ⟨fun i ↦ h.1 i + c, h.2.1.add hc, fun i ↦ by
    have h1 := h.2.2 i
    change h.1 (i + 1) + c = h.1 i + c + 1 ∨ h.1 (i + 1) + c = h.1 i + c - 1
    omega⟩
  invFun h := ⟨fun i ↦ h.1 i - c, h.2.1.sub hc, fun i ↦ by
    have h1 := h.2.2 i
    change h.1 (i + 1) - c = h.1 i - c + 1 ∨ h.1 (i + 1) - c = h.1 i - c - 1
    omega⟩
  left_inv h := Subtype.ext (funext fun i ↦ add_sub_cancel_right (h.1 i) c)
  right_inv h := Subtype.ext (funext fun i ↦ sub_add_cancel (h.1 i) c)

theorem lifted_apply (c : ℤ) (hc : Even c) (h : RingHeight N) (i : ZMod N) :
    (lifted c hc h).1 i = h.1 i + c :=
  rfl

theorem isHeight_of_add {c : ℤ} (hc : Even c) {f g : ZMod N → ℤ} (e : ∀ i, f i = g i + c)
    (hg : Loops.IsHeight g) : Loops.IsHeight f := by
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [e]
    exact hg.1.add hc
  · have h1 := hg.2 i
    rw [e, e]
    omega

/-- Jumps depend on differences of heights only. -/
theorem jumpPath_lifted (i : ZMod N) (v c : ℤ) (hc : Even c) (h : RingHeight N) :
    jumpPath i v (lifted c hc h) = lifted c hc (jumpPath i v h) := by
  have e1 : ∀ j, Loops.hop i v (lifted c hc h).1 j = Loops.hop i v h.1 j + c := by
    intro j
    rw [Loops.hop_apply, Loops.hop_apply, lifted_apply]
    ring
  have e2 : ∀ j, Loops.hop i v h.1 j = Loops.hop i v (lifted c hc h).1 j + -c := fun j ↦ by
    rw [e1]
    ring
  have e3 : Allowed i v (lifted c hc h) ↔ Allowed i v h := by
    change (h.1 (i + 1) + c = h.1 i + c - 1 ∧
      h.1 (i + (v : ZMod N) + 1) + c = h.1 (i + (v : ZMod N)) + c + 1) ↔
        (h.1 (i + 1) = h.1 i - 1 ∧ h.1 (i + (v : ZMod N) + 1) = h.1 (i + (v : ZMod N)) + 1)
    omega
  by_cases e : Allowed i v h ∧ Loops.IsHeight (Loops.hop i v h.1)
  · have e' : Allowed i v (lifted c hc h) ∧ Loops.IsHeight (Loops.hop i v (lifted c hc h).1) :=
      ⟨e3.2 e.1, isHeight_of_add hc e1 e.2⟩
    have h1 : jumpPath i v h = ⟨Loops.hop i v h.1, e.2⟩ := dif_pos e
    have h2 : jumpPath i v (lifted c hc h) = ⟨Loops.hop i v (lifted c hc h).1, e'.2⟩ := dif_pos e'
    rw [h1, h2]
    exact Subtype.ext (funext e1)
  · have e' : ¬ (Allowed i v (lifted c hc h) ∧ Loops.IsHeight (Loops.hop i v (lifted c hc h).1)) :=
      fun a ↦ e ⟨e3.1 a.1, isHeight_of_add hc.neg e2 a.2⟩
    have h1 : jumpPath i v h = h := dif_neg e
    have h2 : jumpPath i v (lifted c hc h) = lifted c hc h := dif_neg e'
    rw [h1, h2]

/-- The closed path lowered or raised to the height `0` at `0`. -/
def grounded (h : RingHeight N) : RingHeight N :=
  lifted (-h.1 0) h.2.1.neg h

theorem grounded_lifted (c : ℤ) (hc : Even c) (h : RingHeight N) :
    grounded (lifted c hc h) = grounded h := by
  refine Subtype.ext (funext fun i ↦ ?_)
  change h.1 i + c + -(h.1 0 + c) = h.1 i + -h.1 0
  ring

theorem grounded_of_zero {h : RingHeight N} (h0 : h.1 0 = 0) : grounded h = h := by
  refine Subtype.ext (funext fun i ↦ ?_)
  change h.1 i + -h.1 0 = h.1 i
  rw [h0, neg_zero, add_zero]

/-! ### Sums over all closed paths, sorted by the height at `0` -/

section Sums

variable [NeZero N]

theorem summable_zero (b : RingHeight N → ℝ) : Summable fun h ↦ if h.1 0 = 0 then b h else 0 :=
  LocalClimb.summable_of_high (D := 0) fun h hh ↦ if_neg fun e ↦ by
    rw [e, abs_zero] at hh
    exact lt_irrefl _ hh

/-- If `b` does not depend on the height at `0`, the sum over all closed paths is a product. -/
theorem hasSum_by_height {D : ℕ} {a : ℤ → ℝ} (ha : ∀ v, (D : ℤ) < |v| → a v = 0)
    {b : RingHeight N → ℝ} (hb : ∀ c (hc : Even c) h, b (lifted c hc h) = b h) :
    HasSum (fun h ↦ a (h.1 0) * b h) ((∑ v ∈ Icc (-(D : ℤ)) D, if Even v then a v else 0) *
      ∑' h : RingHeight N, if h.1 0 = 0 then b h else 0) := by
  obtain ⟨s, hs⟩ : ∃ s, s = ∑' h : RingHeight N, if h.1 0 = 0 then b h else 0 := ⟨_, rfl⟩
  have h0 : HasSum (fun h : RingHeight N ↦ if h.1 0 = 0 then b h else 0) s := by
    rw [hs]
    exact (summable_zero b).hasSum
  have h1 : ∀ v : ℤ, HasSum (fun h : RingHeight N ↦ if h.1 0 = v then b h else 0)
      (if Even v then s else 0) := by
    intro v
    by_cases hv : Even v
    · rw [if_pos hv]
      refine (lifted v hv).hasSum_iff.1 (h0.congr_fun fun h ↦ ?_)
      change (if h.1 0 + v = v then b (lifted v hv h) else 0) = if h.1 0 = 0 then b h else 0
      rw [hb]
      by_cases e : h.1 0 = 0
      · rw [if_pos e, if_pos (by omega)]
      · rw [if_neg e, if_neg (by omega)]
    · rw [if_neg hv]
      refine hasSum_zero.congr_fun fun h ↦ if_neg fun e ↦ hv ?_
      rw [← e]
      exact h.2.1
  have h2 := hasSum_sum (s := Icc (-(D : ℤ)) D) fun v _ ↦ (h1 v).mul_left (a v)
  have h3 : ∑ v ∈ Icc (-(D : ℤ)) D, a v * (if Even v then s else 0) =
      (∑ v ∈ Icc (-(D : ℤ)) D, if Even v then a v else 0) * s := by
    rw [sum_mul]
    exact sum_congr rfl fun v _ ↦ by split_ifs <;> ring
  rw [← hs, ← h3]
  refine h2.congr_fun fun h ↦ ?_
  by_cases e : |h.1 0| ≤ (D : ℤ)
  · rw [sum_eq_single (h.1 0) (fun v _ hv ↦ by rw [if_neg (Ne.symm hv), mul_zero])
      fun hv ↦ absurd (mem_Icc.2 (abs_le.1 e)) hv, if_pos rfl]
  · rw [ha _ (not_le.1 e), zero_mul]
    refine (sum_eq_zero fun v hv ↦ ?_).symm
    rw [if_neg fun a ↦ e ?_, mul_zero]
    rw [a]
    exact abs_le.2 (mem_Icc.1 hv)

theorem tsum_shapes : ∑' h : RingHeight N, (if h.1 0 = 0 then (1 : ℝ) else 0) = shapes N := by
  have fin : {h : RingHeight N | h.1 0 = 0}.Finite :=
    (finite_heights (N := N) 0).subset fun h hh ↦ by
      change |h.1 0| ≤ 0
      rw [show h.1 0 = 0 from hh, abs_zero]
  have c1 : Nat.card {h : RingHeight N // h.1 0 = 0} = #fin.toFinset :=
    Nat.subtype_card _ fun h ↦ fin.mem_toFinset
  have h0 : ∀ h ∉ fin.toFinset, (if h.1 0 = 0 then (1 : ℝ) else 0) = 0 := fun h hh ↦
    if_neg fun a ↦ hh (fin.mem_toFinset.2 a)
  have h1 : ∀ h ∈ fin.toFinset, (if h.1 0 = 0 then (1 : ℝ) else 0) = 1 := fun h hh ↦
    if_pos (fin.mem_toFinset.1 hh)
  rw [tsum_eq_sum h0, sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one, shapes, c1]

end Sums

/-! ### Looks -/

/-- One look at the height at a late time, on the scale `R`. -/
structure Look where
  /-- the time since the look before, or since the start, in units of `R ^ 3` -/
  wait : ℝ
  /-- the site, which may depend on the scale -/
  site : ℝ → ℤ
  /-- a function of the height minus `s * R ^ 3 / 2`, divided by `R`, at the time `s * R ^ 3` -/
  test : ℝ → ℝ

/-- The value of a look at the time `s * R ^ 3`.  For a jump law with drift `1` the mean height on the line
grows at the rate `1 / 2`. -/
noncomputable def Look.value (r : Look) (R s : ℝ) (h : Front) : ℝ :=
  r.test ((((h (r.site R) : ℤ) : ℝ) - s * R ^ 3 / 2) / R)

/-- The looks `P` on a ring, each with its waiting time; the first starts at the time `s * R ^ 3`. -/
noncomputable def plan (N : ℕ) (R : ℝ) : ℝ → List Look → List (ℝ × (RingHeight N → ℝ))
  | _, [] => []
  | s, r :: P => (r.wait * R ^ 3, fun h ↦ r.value R (s + r.wait) (unroll h)) ::
      plan N R (s + r.wait) P

/-- **The mean of a product of looks** on the ring `ZMod N`, for the exclusion process with jump law `q`.
The start is uniform among the closed paths with the height `0` at the site `0`. -/
noncomputable def ringMean (N : ℕ) [NeZero N] (q : ℤ →₀ ℝ) (R : ℝ) (P : List Look) : ℝ :=
  (shapes N)⁻¹ * ∑' h : RingHeight N,
    if h.1 0 = 0 then (exclusionRings N q).later (plan N R 0 P) 1 h else 0

theorem length_plan (R : ℝ) : ∀ (P : List Look) (s : ℝ), (plan N R s P).length = P.length := by
  intro P
  induction P with
  | nil => exact fun _ ↦ rfl
  | cons r P ih =>
    intro s
    change (plan N R (s + r.wait) P).length + 1 = P.length + 1
    rw [ih]

theorem mem_plan {R : ℝ} : ∀ {P : List Look} {s : ℝ} {p : ℝ × (RingHeight N → ℝ)}, p ∈ plan N R s P →
    ∃ r ∈ P, ∃ s', p = (r.wait * R ^ 3, fun h ↦ r.value R s' (unroll h)) := by
  intro P
  induction P with
  | nil => exact fun {_ _} hp ↦ absurd hp List.not_mem_nil
  | cons r P ih =>
    intro s p hp
    rcases List.mem_cons.1 hp with e | hp
    · exact ⟨r, List.mem_cons_self, _, e⟩
    · obtain ⟨r', h1, h2⟩ := ih hp
      exact ⟨r', List.mem_cons_of_mem r h1, h2⟩

/-- A look whose function is bounded by `B` and Lipschitz with the constant `Λ`. -/
structure Look.Tame (B Λ : ℝ) (r : Look) : Prop where
  wait_nonneg : 0 ≤ r.wait
  bound : ∀ u, |r.test u| ≤ B
  lipschitz : ∀ u v, |r.test u - r.test v| ≤ Λ * |u - v|

theorem Look.Tame.value_lifted {B Λ : ℝ} {r : Look} (hr : r.Tame B Λ) {R : ℝ} (hR : 0 < R) (s : ℝ)
    (c : ℤ) (hc : Even c) (h : RingHeight N) :
    |r.value R s (unroll (lifted c hc h)) - r.value R s (unroll h)| ≤ Λ * (|(c : ℝ)| / R) := by
  refine (hr.lipschitz _ _).trans (le_of_eq ?_)
  have e : ((unroll (lifted c hc h) (r.site R) : ℤ) : ℝ) = ((unroll h (r.site R) : ℤ) : ℝ) + c := by
    rw [← Int.cast_add]
    rfl
  rw [e, ← sub_div, abs_div, abs_of_pos hR]
  congr 3
  ring

section Compare

variable [NeZero N]

/-- Raising or lowering the start to the height `0` changes little if the start is near `0`. -/
theorem later_grounded {q : ℤ →₀ ℝ} (hq : ∀ v, 0 ≤ q v) {B Λ : ℝ} (hB : 1 ≤ B) (hΛ : 0 ≤ Λ)
    {P : List Look} (hP : ∀ r ∈ P, r.Tame B Λ) {R : ℝ} (hR : 0 < R) (s : ℝ) (h : RingHeight N) :
    |(exclusionRings N q).later (plan N R s P) 1 (grounded h) -
      (exclusionRings N q).later (plan N R s P) 1 h| ≤
        P.length * B ^ P.length * (Λ * (|((h.1 0 : ℤ) : ℝ)| / R)) := by
  have h1 := Rings.abs_later_shift_le (R := exclusionRings N q) (exclusionRings_nonneg hq)
    (σ := fun g ↦ lifted (-h.1 0) h.2.1.neg g)
    (fun e g ↦ jumpPath_lifted e.1 e.2.1 (-h.1 0) h.2.1.neg g) hB
    (δ := Λ * (|(((-h.1 0 : ℤ)) : ℝ)| / R))
    (mul_nonneg hΛ (div_nonneg (abs_nonneg _) hR.le)) (plan N R s P) (fun p hp ↦ by
      obtain ⟨r, hr, s', rfl⟩ := mem_plan hp
      have h2 := hP r hr
      exact ⟨mul_nonneg h2.wait_nonneg (pow_nonneg hR.le 3), fun g ↦
        ⟨h2.bound _, h2.value_lifted hR s' _ _ g⟩⟩) h
  rw [length_plan, Int.cast_neg, abs_neg] at h1
  exact h1

/-- **From sums over all starts to means.**  The function `a` of the height at `0` vanishes outside
`[-δ R, δ R]`, and `μ` is the sum of its values at the even numbers. -/
theorem ringMean_sub_le (he : Even N) {q q' : ℤ →₀ ℝ} (hq : ∀ v, 0 ≤ q v) (hq' : ∀ v, 0 ≤ q' v)
    {B Λ : ℝ} (hB : 1 ≤ B) (hΛ : 0 ≤ Λ) {P : List Look} (hP : ∀ r ∈ P, r.Tame B Λ) {R δ : ℝ}
    (hR : 0 < R) {D : ℕ} (hD : δ * R ≤ D) {a : ℤ → ℝ} (a0 : ∀ v, 0 ≤ a v)
    (ha : ∀ v : ℤ, δ * R < |(v : ℝ)| → a v = 0) {μ Y : ℝ}
    (hμ : μ = ∑ v ∈ Icc (-(D : ℤ)) D, if Even v then a v else 0)
    (hY : |∑' h : RingHeight N, a (h.1 0) * (exclusionRings N q).later (plan N R 0 P) 1 h -
      ∑' h : RingHeight N, a (h.1 0) * (exclusionRings N q').later (plan N R 0 P) 1 h| ≤
        Y * shapes N) :
    μ * |ringMean N q R P - ringMean N q' R P| ≤
      Y + μ * (2 * (P.length * B ^ P.length * (Λ * δ))) := by
  obtain ⟨E, hE⟩ : ∃ E, E = (exclusionRings N q).later (plan N R 0 P) 1 := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E', E' = (exclusionRings N q').later (plan N R 0 P) 1 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = P.length * B ^ P.length := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by
    rw [hC]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hB) _)
  have s0 := shapes_pos he
  have haD : ∀ v : ℤ, (D : ℤ) < |v| → a v = 0 := fun v hv ↦ ha v (hD.trans_lt (by
    have h1 : ((D : ℤ) : ℝ) < ((|v| : ℤ) : ℝ) := Int.cast_lt.2 hv
    rwa [Int.cast_natCast, Int.cast_abs] at h1))
  have near := fun h : RingHeight N ↦ later_grounded (N := N) hq hB hΛ hP hR 0 h
  have near' := fun h : RingHeight N ↦ later_grounded (N := N) hq' hB hΛ hP hR 0 h
  rw [← hE, ← hE'] at hY
  rw [← hE, ← hC] at near
  rw [← hE', ← hC] at near'
  have sum : ∀ b : RingHeight N → ℝ, Summable fun h ↦ a (h.1 0) * b h := fun b ↦
    LocalClimb.summable_of_high fun h hh ↦ by rw [haD _ hh, zero_mul]
  -- the sum of the grounded means is a product
  have h1 := hasSum_by_height haD (b := fun h : RingHeight N ↦ E (grounded h) - E' (grounded h))
    fun c hc h ↦ by rw [grounded_lifted]
  have h2 : ∑' h : RingHeight N, (if h.1 0 = 0 then E (grounded h) - E' (grounded h) else 0) =
      shapes N * (ringMean N q R P - ringMean N q' R P) := by
    have e : ∀ h : RingHeight N, (if h.1 0 = 0 then E (grounded h) - E' (grounded h) else 0) =
        (if h.1 0 = 0 then E h else 0) - if h.1 0 = 0 then E' h else 0 := by
      intro h
      by_cases h0 : h.1 0 = 0
      · rw [if_pos h0, if_pos h0, if_pos h0, grounded_of_zero h0]
      · rw [if_neg h0, if_neg h0, if_neg h0, sub_zero]
    rw [tsum_congr e, (summable_zero E).tsum_sub (summable_zero E'), ringMean, ringMean, ← hE, ← hE',
      ← mul_sub, ← mul_assoc, mul_inv_cancel₀ s0.ne', one_mul]
  rw [h2, ← hμ] at h1
  -- the sum of `a`
  have h3 := hasSum_by_height haD (b := fun _ : RingHeight N ↦ (1 : ℝ)) fun _ _ _ ↦ rfl
  rw [tsum_shapes, ← hμ] at h3
  -- the difference
  have h4 : ∀ h : RingHeight N, ‖a (h.1 0) * (E h - E' h) - a (h.1 0) * (E (grounded h) - E' (grounded h))‖ ≤
      a (h.1 0) * 1 * (2 * (C * (Λ * δ))) := by
    intro h
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (a0 _), mul_one]
    by_cases hh : δ * R < |((h.1 0 : ℤ) : ℝ)|
    · rw [ha _ hh, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (a0 _)
      have g1 : |((h.1 0 : ℤ) : ℝ)| / R ≤ δ := (div_le_iff₀ hR).2 (not_lt.1 hh)
      have g2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g1 hΛ) C0
      have g3 := abs_le.1 ((near h).trans g2)
      have g4 := abs_le.1 ((near' h).trans g2)
      exact abs_le.2 ⟨by linarith [g3.1, g3.2, g4.1, g4.2], by linarith [g3.1, g3.2, g4.1, g4.2]⟩
  have h5 := tsum_of_norm_bounded (h3.mul_right (2 * (C * (Λ * δ)))) h4
  rw [(sum _).tsum_sub (sum _), h1.tsum_eq, Real.norm_eq_abs] at h5
  have h6 : ∑' h : RingHeight N, a (h.1 0) * (E h - E' h) =
      ∑' h : RingHeight N, a (h.1 0) * E h - ∑' h : RingHeight N, a (h.1 0) * E' h := by
    rw [← (sum E).tsum_sub (sum E')]
    exact tsum_congr fun h ↦ mul_sub _ _ _
  rw [h6] at h5
  have μ0 : 0 ≤ μ := by
    rw [hμ]
    refine sum_nonneg fun v _ ↦ ?_
    split_ifs
    · exact a0 v
    · exact le_rfl
  have h7 : |μ * (shapes N * (ringMean N q R P - ringMean N q' R P))| ≤
      Y * shapes N + μ * shapes N * (2 * (C * (Λ * δ))) := by
    have g3 := abs_le.1 h5
    have g4 := abs_le.1 hY
    exact abs_le.2 ⟨by linarith [g3.1, g3.2, g4.1, g4.2], by linarith [g3.1, g3.2, g4.1, g4.2]⟩
  rw [abs_mul, abs_mul, abs_of_nonneg μ0, abs_of_pos s0] at h7
  rw [← hC]
  refine le_of_mul_le_mul_right ?_ s0
  linarith

end Compare

end Window

end FiniteRangeExclusion.Growth
