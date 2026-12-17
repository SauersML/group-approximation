/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Twist.LiftTwist
public import LochNessFiniteQuotients.Twist.Nested

/-!
# A twist is seen by the lines that cross it

`p : P → X` is a covering of a surface by a plane with group `F`, and `l` is a line in `P`, the lift
of a circle. `T` is a twist about this circle, and `k` is a lift of `T` to `P`. In the strip around
`l` it is `(t, r) ↦ (t + θ r, r)`, where `θ` is the integer `j₀` below and the integer `j₁` above.

`IsTwistLift.crosses_translate`: let the line `x` cross `l`, and let `w` be the generator of `l`.
Let the group of `l` be malnormal: only its own elements conjugate a nonzero power of `w` into it.
The lift `k` carries the ends of `x` to the ends of an element `x'` of `F`. Then `x'` crosses the
line `w ^ i x` for every `i` strictly between `j₀` and `j₁`. So a high power of a twist is far from
the identity, if one counts how many of the lines `w ^ i x` cross `x'`.

No minimal position and no exact number is used. The idea: let `q`
be the next translate of `l` on the way to the upper end of `x`. Then `k` acts on the whole
half-plane beyond `q` like `w ^ j₁`, up to a map of the half-plane into itself. The images of this
half-plane under the powers of `w` are disjoint, so the line `w ^ i x` with `i ≠ j₁` meets the image
under `w ^ j₁` in a compact set only. Hence it does not separate the end of `x'` from the end of
`w ^ j₁ x`. In the same way below `l` with `w ^ j₀`. And `w ^ i x` separates `w ^ j₀ x` from
`w ^ j₁ x`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LochNessFiniteQuotients

open Set Topology Filter

variable {F P X : Type*} [TopologicalSpace P] [Group F] [MulAction F P]

/-- Every nonzero integer has a multiple that is a large natural number. -/
theorem exists_large_multiple {i : ℤ} (hi : i ≠ 0) (N : ℕ) :
    ∃ (n : ℕ) (m : ℤ), N ≤ n ∧ (n : ℤ) = i * m := by
  obtain ⟨n, hn | hn⟩ := i.eq_nat_or_neg
  · exact ⟨n * N, N, Nat.le_mul_of_pos_left N (by omega), by rw [hn, Nat.cast_mul]⟩
  · exact ⟨n * N, -N, Nat.le_mul_of_pos_left N (by omega), by rw [hn, Nat.cast_mul, neg_mul_neg]⟩

namespace Line

/-- If the line `r` lies above `l` and an end of `b` below `l`, then `b` and `r` have no common
power. -/
theorem indep_of_side {l r : Line F P} {b : F} (h : ∀ z, r.height z = 0 → 0 < l.height z)
    (hB : l.Below b⁻¹) (i j : ℤ) (e : b ^ i = r.gen ^ j) : i = 0 := by
  by_contra hi
  obtain ⟨z, hz⟩ := r.exists_height 0
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hB z)
  obtain ⟨n, m, hNn, hm⟩ := exists_large_multiple hi N
  have h1 : r.height (b ^ (i * -m) • z) = 0 := by
    rw [zpow_mul, e, ← zpow_mul, r.height_zpow, hz]
  have h2 := hN n hNn
  rw [← zpow_natCast, inv_zpow', hm, ← mul_neg] at h2
  exact lt_asymm h2 (h _ h1)

/-- If the two ends of `b` are on different sides of `r`, then `b` and `r` have no common power. -/
theorem indep_of_points {r : Line F P} {b : F} {z : P}
    (h : ∀ᶠ n : ℕ in atTop, 0 < r.height (b ^ n • z))
    (h' : ∀ᶠ n : ℕ in atTop, r.height (b⁻¹ ^ n • z) < 0) (i j : ℤ) (e : b ^ i = r.gen ^ j) :
    i = 0 := by
  by_contra hi
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.and h')
  obtain ⟨n, m, hNn, hm⟩ := exists_large_multiple hi N
  have h1 : ∀ m : ℤ, r.height (b ^ (i * m) • z) = r.height z := fun m => by
    rw [zpow_mul, e, ← zpow_mul, r.height_zpow]
  obtain ⟨h2, h3⟩ := hN n hNn
  rw [← zpow_natCast, hm, h1] at h2
  rw [← zpow_natCast, inv_zpow', hm, ← mul_neg, h1] at h3
  exact lt_asymm h2 h3

/-- Let `q` and `r` be different translates of `l`, and let `q` lie below `r`, as seen from `r`. If
the strips of height `ε` are disjoint, then the whole strip around `q` has height at most `-ε` over
`r`. -/
theorem far_of_strip {l q r : Line F P} {ε : ℝ} (hd : ∀ (g : F) (x : P), |l.height x| < ε →
      |l.height (g • x)| < ε → g ∈ Subgroup.zpowers l.gen) (hε : 0 < ε) {g h : F}
    (hq : l.IsTranslate q g) (hr : l.IsTranslate r h) (hn : h⁻¹ * g ∉ Subgroup.zpowers l.gen)
    (h0 : ∀ y, q.height y = 0 → r.height y < 0) {y : P} (hy : |q.height y| < ε) :
    r.height y ≤ -ε := by
  have s : ∀ z, |q.height z| < ε → ε ≤ |r.height z| := by
    intro z hz
    by_contra h1
    have e : (h⁻¹ * g) • g⁻¹ • z = h⁻¹ • z := by rw [mul_smul, smul_inv_smul]
    refine hn (hd (h⁻¹ * g) (g⁻¹ • z) (by rwa [← hq.abs_eq]) ?_)
    rw [e, ← hr.abs_eq]
    exact not_le.1 h1
  obtain ⟨y₀, h1⟩ := q.exists_height 0
  have h2 : 0 < r.flip.height y := by
    refine r.flip.pos_of_preconnected (C := {y | q.height y ∈ Ioo (-ε) ε})
      (q.isPreconnected_height isPreconnected_Ioo) (fun z hz h => ?_) (x := y₀) ?_ (abs_lt.1 hy)
      (height_flip_pos.2 (h0 y₀ h1))
    · have h3 := s z (abs_lt.2 hz)
      rw [height_flip_eq_zero.1 h, abs_zero] at h3
      exact absurd hε (not_lt.2 h3)
    · change -ε < q.height y₀ ∧ q.height y₀ < ε
      rw [h1]
      exact ⟨neg_neg_of_pos hε, hε⟩
  have h3 := s y hy
  rw [abs_of_neg (height_flip_pos.1 h2)] at h3
  linarith

/-- The twist in the chart of the flipped line. -/
theorem flip_twist (l : Line F P) (θ : ℝ → ℝ) (x : P) :
    l.flip.chart.symm ((l.flip.chart x).1 + θ (-l.flip.height x), l.flip.height x) =
      l.chart.symm ((l.chart x).1 + θ (l.height x), l.height x) := by
  have e : l.flip.chart.symm ((l.flip.chart x).1 + θ (-l.flip.height x), l.flip.height x) =
      l.chart.symm ((l.chart x).1 + θ (- -l.height x), - -l.height x) := rfl
  rw [e, neg_neg]

end Line

/-- `k` is a lift of a twist `T` about the circle below the line `l`. In the strip of height `ε`,
which meets its translates only by powers of the generator, `k` moves the point `(t, r)` to
`(t + θ r, r)`. The angle `θ` is the integer `j₀` at height `-c` and the integer `j₁` at height `c`,
and `T` is the identity outside the strips of height `c`. -/
structure IsTwistLift (p : P → X) (l : Line F P) (ε c : ℝ) (θ : ℝ → ℝ) (T : X → X) (k : P ≃ₜ P)
    (j₀ j₁ : ℤ) : Prop where
  pos : 0 < c
  lt : c < ε
  strip : ∀ (g : F) (x : P), |l.height x| < ε → |l.height (g • x)| < ε →
    g ∈ Subgroup.zpowers l.gen
  cont : Continuous θ
  low : θ (-c) = j₀
  high : θ c = j₁
  form : ∀ x, |l.height x| < ε →
    T (p x) = p (l.chart.symm ((l.chart x).1 + θ (l.height x), l.height x))
  out : ∀ x, (∀ g : F, c ≤ |l.height (g⁻¹ • x)|) → T (p x) = p x
  lift : ∀ x, p (k x) = T (p x)
  lift_form : ∀ x, |l.height x| < ε →
    k x = l.chart.symm ((l.chart x).1 + θ (l.height x), l.height x)

namespace IsTwistLift

variable {p : P → X} {l : Line F P} {ε c : ℝ} {θ : ℝ → ℝ} {T : X → X} {k : P ≃ₜ P} {j₀ j₁ : ℤ}

/-- The same twist, with above and below exchanged. -/
theorem flip (H : IsTwistLift p l ε c θ T k j₀ j₁) :
    IsTwistLift p l.flip ε c (fun r => θ (-r)) T k j₁ j₀ where
  pos := H.pos
  lt := H.lt
  strip g x h h' := by
    rw [Line.height_flip, abs_neg] at h h'
    exact H.strip g x h h'
  cont := H.cont.comp continuous_neg
  low := by
    have h1 : θ (- -c) = j₁ := by
      rw [neg_neg]
      exact H.high
    exact h1
  high := H.low
  form x h := by
    rw [Line.height_flip, abs_neg] at h
    exact (H.form x h).trans (congrArg p (l.flip_twist θ x).symm)
  out x h := H.out x fun g => by
    have h1 := h g
    rwa [Line.height_flip, abs_neg] at h1
  lift := H.lift
  lift_form x h := by
    rw [Line.height_flip, abs_neg] at h
    exact (H.lift_form x h).trans (l.flip_twist θ x).symm

variable [TopologicalSpace X] [ContinuousConstSMul F P] [ProperlyDiscontinuousSMul F P]

/-- **The half-plane beyond the next translate.** Up to the power `w ^ j₁`, the lift `k` maps the
half-plane beyond `q` into itself. -/
theorem next_side (H : IsTwistLift p l ε c θ T k j₀ j₁) (hp : IsQuotientCoveringMap p F) {g : F}
    {q : Line F P} (hq : l.IsTranslate q g) (h1 : ∀ y, l.height y = 0 → q.height y < 0) {z : P}
    (hz : 0 < l.height z) (hz' : 0 < q.height z)
    (hmin : ∀ (h : F) (r : Line F P), l.IsTranslate r h →
      (∀ y, l.height y = 0 → r.height y < 0) → ∃ y, q.height y = 0 ∧ r.height y ≤ 0) {x : P}
    (hx : 0 < q.height x) : 0 < q.height ((l.gen ^ j₁)⁻¹ • k x) := by
  have hc := H.pos
  have hcε := H.lt
  have hε : 0 < ε := hc.trans hcε
  obtain ⟨a, ha⟩ := l.exists_height c
  obtain ⟨b, hb⟩ := q.exists_height (-c)
  have ha' : |l.height a| < ε := by
    rw [ha, abs_of_pos hc]
    exact hcε
  have hb' : |q.height b| < ε := by
    rw [hb, abs_neg, abs_of_pos hc]
    exact hcε
  have hg := hq.notMem h1
  have hl : l.IsTranslate l 1 := Or.inl fun y => by rw [inv_one, one_smul]
  have hlq : ∀ y, q.height y = 0 → 0 < l.height y := fun y hy =>
    Line.pos_of_next h1 hz hz' hy.ge
  -- no translate separates `a` from `b`
  have hab : ∀ h : F, (c ≤ ht l.chart h a ∧ c ≤ ht l.chart h b) ∨
      (ht l.chart h a ≤ -c ∧ ht l.chart h b ≤ -c) := by
    intro h
    change (c ≤ l.height (h⁻¹ • a) ∧ c ≤ l.height (h⁻¹ • b)) ∨
      (l.height (h⁻¹ • a) ≤ -c ∧ l.height (h⁻¹ • b) ≤ -c)
    by_cases hh : h ∈ Subgroup.zpowers l.gen
    · left
      have h2 := Line.far_of_strip H.strip hε hq hl.flip (by rwa [inv_one, one_mul])
        (fun y hy => Line.height_flip_neg.2 (hlq y hy)) hb'
      rw [Line.height_flip] at h2
      rw [l.height_of_mem (inv_mem hh), l.height_of_mem (inv_mem hh), ha]
      exact ⟨le_rfl, by linarith⟩
    by_cases hgh : h⁻¹ * g ∈ Subgroup.zpowers l.gen
    · have e : ∀ y, l.height (h⁻¹ • y) = l.height (g⁻¹ • y) := fun y => by
        rw [← l.height_of_mem hgh (g⁻¹ • y), mul_smul, smul_inv_smul]
      have h2 := Line.far_of_strip H.strip hε hl hq
        (by rw [mul_one]; exact fun h => hg (inv_mem_iff.1 h)) h1 ha'
      rw [e, e]
      rcases hq with hq' | hq'
      · right
        rw [← hq', ← hq', hb]
        exact ⟨by linarith, le_rfl⟩
      · left
        have e2 : ∀ y, l.height (g⁻¹ • y) = -q.height y := fun y => by rw [hq', neg_neg]
        rw [e2, e2, hb]
        exact ⟨by linarith, by linarith⟩
    · have key : ∀ r : Line F P, l.IsTranslate r h → (∀ y, l.height y = 0 → r.height y < 0) →
          r.height a ≤ -ε ∧ r.height b ≤ -ε := by
        intro r hr hr0
        refine ⟨Line.far_of_strip H.strip hε hl hr
          (by rw [mul_one]; exact fun h => hh (inv_mem_iff.1 h)) hr0 ha',
          Line.far_of_strip H.strip hε hq hr hgh ?_ hb'⟩
        have h2 : ∀ y, q.height y = 0 → r.height y ≠ 0 := by
          intro y hy hy'
          have h3 := (hq.eq_zero_iff y).1 hy
          have h4 := (hr.eq_zero_iff y).1 hy'
          refine hgh (H.strip (h⁻¹ * g) (g⁻¹ • y) (by rw [h3, abs_zero]; exact hε) ?_)
          rw [mul_smul, smul_inv_smul, h4, abs_zero]
          exact hε
        rcases Line.side_of_line h2 with h3 | h3
        · obtain ⟨y, hy, hy'⟩ := hmin h r hr hr0
          exact absurd (h3 y hy) (not_lt.2 hy')
        · exact h3
      have hr : l.IsTranslate (l.translate h) h := Or.inl fun y => rfl
      have h2 : ∀ y, l.height y = 0 → (l.translate h).height y ≠ 0 := fun y hy =>
        l.disjoint h⁻¹ (fun h' => hh (inv_mem_iff.1 h')) y hy
      rcases Line.side_of_line h2 with h3 | h3
      · left
        obtain ⟨h4, h5⟩ := key _ hr.flip fun y hy => Line.height_flip_neg.2 (h3 y hy)
        rw [Line.height_flip, Line.height_translate] at h4 h5
        constructor <;> linarith
      · right
        obtain ⟨h4, h5⟩ := key _ hr h3
        rw [Line.height_translate] at h4 h5
        constructor <;> linarith
  -- so `k` is `w ^ j₁` near the edge of the strip around `q`
  obtain ⟨u, hua, hub⟩ := exists_smul_eq_of_not_separated hp l.chart_gen H.strip hc hcε
    k.continuous H.lift H.out hab
  have hka : k a = l.gen ^ j₁ • a := by
    have h2 := H.lift_form a ha'
    have h3 : θ (l.height a) = j₁ := by
      rw [ha]
      exact H.high
    rw [h3] at h2
    exact h2.trans (symm_add_int l.chart_gen a j₁)
  have hu : u = l.gen ^ j₁ := hp.isCancelSMul.right_cancel' _ _ a (hua.symm.trans hka)
  rw [hu] at hub
  have hhb : |ht l.chart g b| < ε := by
    change |l.height (g⁻¹ • b)| < ε
    rw [← hq.abs_eq]
    exact hb'
  rcases hq with hq' | hq'
  · have h2 : θ (ht l.chart g b) = j₀ := by
      have h3 : ht l.chart g b = -c := (hq' b).symm.trans hb
      rw [h3]
      exact H.low
    have h3 := (lift_half_plane hp hε H.cont l.chart_gen H.form k.continuous k.injective H.lift hhb
      hub h2 x).1
    rw [hq'] at hx
    rw [hq']
    exact h3 hx
  · have h2 : θ (ht l.chart g b) = j₁ := by
      have h3 : ht l.chart g b = c := neg_inj.1 ((hq' b).symm.trans hb)
      rw [h3]
      exact H.high
    have h3 := (lift_half_plane hp hε H.cont l.chart_gen H.form k.continuous k.injective H.lift hhb
      hub h2 x).2
    rw [hq'] at hx
    rw [hq']
    exact neg_pos.2 (h3 (neg_pos.1 hx))

/-- **One end.** `b` is the generator of the line `x` or its inverse, and the end `b^+` lies above
`l`. If the line `w ^ j₁ x` lies above `w ^ i x`, so does the image of the end `b^+` under `k`. All
is moved back by `w ^ i`. -/
theorem eventually_side (H : IsTwistLift p l ε c θ T k j₀ j₁) (hp : IsQuotientCoveringMap p F)
    {x : Line F P} {b : F} (hb : b = x.gen ∨ b = x.gen⁻¹) (hA : l.Above b) (hB : l.Below b⁻¹)
    (hm : ∀ g : F, g ∉ Subgroup.zpowers l.gen → ∀ j : ℤ, j ≠ 0 →
      g⁻¹ * l.gen ^ j * g ∉ Subgroup.zpowers l.gen) {i : ℤ} (hi : j₁ - i ≠ 0)
    (hpos : ∀ z, x.height z = 0 → 0 < x.height (l.gen ^ (j₁ - i) • z)) {y₁ : P}
    (hy₁ : x.height y₁ = 0) :
    ∀ᶠ n : ℕ in atTop, 0 < x.height (l.gen ^ (-i) • k (b ^ n • y₁)) := by
  have hbl : b ∉ Subgroup.zpowers l.gen := by
    intro h
    obtain ⟨n, h1⟩ := (hA y₁).exists
    obtain ⟨n', h2⟩ := (hB y₁).exists
    rw [l.height_of_mem (pow_mem h n)] at h1
    rw [l.height_of_mem (pow_mem (inv_mem h) n')] at h2
    exact lt_asymm h1 h2
  obtain ⟨g, q, hq, h1, h2, hmin⟩ := l.exists_next hA hB hbl y₁
  obtain ⟨n₀, hz, hz'⟩ := ((hA y₁).and h2).exists
  have hup : ∀ y, 0 ≤ q.height y → 0 < l.height y := fun y hy => Line.pos_of_next h1 hz hz' hy
  have hdis : ∀ j : ℤ, j ≠ 0 → ∀ y, 0 ≤ q.height y → q.height (l.gen ^ j • y) < 0 :=
    fun j hj y hy => Line.neg_of_next hq h1 hmin
      (fun j hj y hy => hq.ne_zero (hm g (hq.notMem h1)) hj hy) hj hy
  have hqb : q.Above b := q.above_of_frequently
    (Line.indep_of_side (l := l) (r := q) (fun z hz => hup z hz.ge) hB) h2.frequently
  -- both ends of `x` lie outside the image `R` of the half-plane beyond `q`
  obtain ⟨R, hR⟩ : ∃ R : Line F P, ∀ z, R.height z = q.height (l.gen ^ (-(j₁ - i)) • z) :=
    ⟨q.translate (l.gen ^ (j₁ - i)), fun z => by rw [Line.height_translate, zpow_neg]⟩
  have hR1 : R.Below b := fun z => by
    filter_upwards [hqb z] with n hn
    rw [hR]
    exact hdis _ (neg_ne_zero.2 hi) _ hn.le
  have hR2 : R.Below b⁻¹ := fun z => by
    filter_upwards [hB z] with n hn
    rw [hR]
    by_contra h3
    have h4 := hup _ (not_lt.1 h3)
    rw [l.height_zpow] at h4
    exact lt_asymm h4 hn
  have hind : ∀ i j : ℤ, b ^ i = R.gen ^ j → i = 0 :=
    Line.indep_of_side (l := l) (r := R) (fun z hz => by
      rw [hR] at hz
      have h3 := hup _ hz.ge
      rwa [l.height_zpow] at h3) hB
  have hcomp : ∃ K : Set P, IsCompact K ∧
      ∀ z, x.height z = 0 → R.flip.height z ≤ 0 → z ∈ K := by
    rcases hb with hb | hb
    · refine Line.exists_compact_inter (l := R.flip) (z := x) (fun i j e => hind i j ?_) ?_ ?_
      · rw [hb]
        exact e
      · rw [← hb]
        exact R.above_flip.2 hR1
      · rw [← hb]
        exact R.above_flip.2 hR2
    · have hb' : x.gen = b⁻¹ := by rw [hb, inv_inv]
      refine Line.exists_compact_inter (l := R.flip) (z := x)
        (fun i j e => neg_eq_zero.1 (hind (-i) j ?_)) ?_ ?_
      · rw [← inv_zpow', ← hb']
        exact e
      · rw [hb']
        exact R.above_flip.2 hR2
      · rw [hb', inv_inv]
        exact R.above_flip.2 hR1
  obtain ⟨K, hK, hKz⟩ := hcomp
  have hinf : ∀ i : ℤ, b ^ i = 1 → i = 0 := fun i e => hind i 0 (by rw [e, zpow_zero])
  have hbx : b ∈ Subgroup.zpowers x.gen := by
    rcases hb with hb | hb
    · rw [hb]
      exact Subgroup.mem_zpowers _
    · rw [hb]
      exact inv_mem (Subgroup.mem_zpowers _)
  have hxb : ∀ n : ℕ, x.height (b ^ n • y₁) = 0 := fun n => by
    rw [x.height_of_mem (pow_mem hbx n), hy₁]
  have hlim : ∀ K' : Set P, IsCompact K' → ∀ᶠ n : ℕ in atTop, b ^ n • y₁ ∉ K' :=
    fun K' hK' => eventually_notMem hinf hK' y₁
  refine R.flip.same_side x hK hKz (a := fun n => l.gen ^ (j₁ - i) • b ^ n • y₁)
    (b := fun n => l.gen ^ (-i) • k (b ^ n • y₁)) ?_ ?_ ?_ ?_ ?_
  · intro K' hK'
    filter_upwards [hlim _ (hK'.image (continuous_const_smul (l.gen ^ (j₁ - i))⁻¹))] with n hn h
    exact hn ⟨_, h, inv_smul_smul _ _⟩
  · intro K' hK'
    filter_upwards [hlim _ ((hK'.image (continuous_const_smul (l.gen ^ (-i))⁻¹)).image
      k.symm.continuous)] with n hn h
    have h1 : k.symm ((l.gen ^ (-i))⁻¹ • l.gen ^ (-i) • k (b ^ n • y₁)) = b ^ n • y₁ := by
      rw [inv_smul_smul, k.symm_apply_apply]
    exact hn ⟨_, ⟨_, h, rfl⟩, h1⟩
  · filter_upwards [h2] with n hn
    change -R.height (l.gen ^ (j₁ - i) • b ^ n • y₁) ≤ 0
    rw [hR, zpow_neg, inv_smul_smul]
    linarith
  · filter_upwards [h2] with n hn
    have h3 := H.next_side hp hq h1 hz hz' hmin hn
    have e0 : -(j₁ - i) + -i = -j₁ := by ring
    change -R.height (l.gen ^ (-i) • k (b ^ n • y₁)) ≤ 0
    rw [hR, ← mul_smul, ← zpow_add, e0, zpow_neg]
    linarith
  · exact (Eventually.of_forall fun n => hpos _ (hxb n)).frequently

omit [ContinuousConstSMul F P] [ProperlyDiscontinuousSMul F P] in
theorem pow_of_smul {k : P ≃ₜ P} {g g' : F} (h : ∀ y, k (g • y) = g' • k y) (n : ℕ) (y : P) :
    k (g ^ n • y) = g' ^ n • k y := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_smul, one_smul]
  | succ n ih => rw [pow_succ', mul_smul, h, ih, ← mul_smul, ← pow_succ']

/-- Both ends: if the line `w ^ j₁ x` is above `w ^ i x`, and `w ^ j₀ x` below it, then `w ^ i x`
crosses `x'`. -/
theorem crosses_aux (H : IsTwistLift p l ε c θ T k j₀ j₁) (hp : IsQuotientCoveringMap p F)
    {x : Line F P} (h1 : l.Above x.gen) (h2 : l.Below x.gen⁻¹)
    (hm : ∀ g : F, g ∉ Subgroup.zpowers l.gen → ∀ j : ℤ, j ≠ 0 →
      g⁻¹ * l.gen ^ j * g ∉ Subgroup.zpowers l.gen) {i : ℤ}
    (h3 : ∀ z, x.height z = 0 → 0 < x.height (l.gen ^ (j₁ - i) • z))
    (h4 : ∀ z, x.height z = 0 → x.height (l.gen ^ (j₀ - i) • z) < 0) (hi₁ : j₁ - i ≠ 0)
    (hi₀ : j₀ - i ≠ 0) {x' : F} (hx' : ∀ y, k (x.gen • y) = x' • k y) :
    (x.translate (l.gen ^ i)).Crosses x' := by
  obtain ⟨y₁, hy₁⟩ := x.exists_height 0
  have a1 := H.eventually_side hp (x := x) (b := x.gen) (Or.inl rfl) h1 h2 hm hi₁ h3 hy₁
  have a2 := H.flip.eventually_side hp (x := x.flip) (b := x.gen⁻¹) (Or.inr rfl)
    (l.above_flip.2 h2) (by rw [inv_inv]; exact l.below_flip.2 h1) hm hi₀
    (fun z hz => Line.height_flip_pos.2 (h4 z (Line.height_flip_eq_zero.1 hz)))
    (Line.height_flip_eq_zero.2 hy₁)
  have hinv : ∀ y, k (x.gen⁻¹ • y) = x'⁻¹ • k y := fun y => by
    rw [eq_inv_smul_iff, ← hx', smul_inv_smul]
  have b1 : ∀ᶠ n : ℕ in atTop, 0 < (x.translate (l.gen ^ i)).height (x' ^ n • k y₁) :=
    a1.mono fun n hn => by
      rw [Line.height_translate, ← zpow_neg, ← pow_of_smul hx']
      exact hn
  have b2 : ∀ᶠ n : ℕ in atTop, (x.translate (l.gen ^ i)).height (x'⁻¹ ^ n • k y₁) < 0 :=
    a2.mono fun n hn => by
      rw [Line.height_translate, ← zpow_neg, ← pow_of_smul hinv]
      exact Line.height_flip_pos.1 hn
  have ind := Line.indep_of_points b1 b2
  refine Or.inl ⟨Line.above_of_frequently _ ind b1.frequently, (Line.above_flip _).1
    (Line.above_of_frequently _ (fun i j e => neg_eq_zero.1 (ind (-i) j ?_))
      (b2.mono fun n hn => Line.height_flip_pos.2 hn).frequently)⟩
  rw [← inv_zpow']
  exact e

theorem crosses_of_above (H : IsTwistLift p l ε c θ T k j₀ j₁) (hp : IsQuotientCoveringMap p F)
    {x : Line F P} (h1 : l.Above x.gen) (h2 : l.Below x.gen⁻¹) (hx : x.Crosses l.gen)
    (hlx : l.gen ∉ Subgroup.zpowers x.gen)
    (hm : ∀ g : F, g ∉ Subgroup.zpowers l.gen → ∀ j : ℤ, j ≠ 0 →
      g⁻¹ * l.gen ^ j * g ∉ Subgroup.zpowers l.gen) {i : ℤ}
    (hi : (j₀ < i ∧ i < j₁) ∨ (j₁ < i ∧ i < j₀)) {x' : F}
    (hx' : ∀ y, k (x.gen • y) = x' • k y) : (x.translate (l.gen ^ i)).Crosses x' := by
  -- first for the orientation of `x` for which `w` goes up
  have main : ∀ x₁ : Line F P, x₁.gen = x.gen → x₁.Above l.gen → x₁.Below l.gen⁻¹ →
      (∀ y, x₁.height y = 0 → x₁.height (l.gen • y) ≠ 0) →
      (x₁.translate (l.gen ^ i)).Crosses x' := by
    intro x₁ hg ha hb hd
    have s : ∀ y, 0 ≤ x₁.height y → 0 < x₁.height (l.gen • y) := fun y hy =>
      Line.pos_smul_of_ends ha hb hd hy
    have h1' : l.Above x₁.gen := by
      rw [hg]
      exact h1
    have h2' : l.Below x₁.gen⁻¹ := by
      rw [hg]
      exact h2
    have hx₁ : ∀ y, k (x₁.gen • y) = x' • k y := by
      rw [hg]
      exact hx'
    rcases hi with ⟨i1, i2⟩ | ⟨i1, i2⟩
    · have p1 : 0 < j₁ - i := by omega
      have p0 : j₀ - i < 0 := by omega
      exact H.crosses_aux hp h1' h2' hm
        (fun z hz => Line.iterate_pos (f := x₁.height) s p1 hz.ge)
        (fun z hz => Line.iterate_neg (f := x₁.height) s p0 hz.le) p1.ne' p0.ne hx₁
    · have p1 : j₁ - i < 0 := by omega
      have p0 : 0 < j₀ - i := by omega
      have h3 := H.crosses_aux hp (x := x₁.flip) h1' h2' hm
        (fun z hz => Line.height_flip_pos.2 (Line.iterate_neg (f := x₁.height) s p1
          (Line.height_flip_eq_zero.1 hz).le))
        (fun z hz => Line.height_flip_neg.2 (Line.iterate_pos (f := x₁.height) s p0
          (Line.height_flip_eq_zero.1 hz).ge)) p1.ne p0.ne' hx₁
      rw [Line.crosses_translate] at h3 ⊢
      exact x₁.crosses_flip.1 h3
  rcases hx with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact main x rfl ha hb (x.disjoint _ hlx)
  · have h3 := main x.flip rfl (x.above_flip.2 ha) (x.below_flip.2 hb) fun y hy h' =>
      x.disjoint _ hlx y (Line.height_flip_eq_zero.1 hy) (Line.height_flip_eq_zero.1 h')
    rw [Line.crosses_translate] at h3 ⊢
    exact x.crosses_flip.1 h3

/-- **A twist is seen by the lines that cross it.** The line `x` crosses `l`, and the lift `k` of
the twist carries the generator of `x` to `x'`. Then `x'` crosses `w ^ i x` for all `i` strictly
between `j₀` and `j₁`. The hypothesis `hm` says that a power of `w` is conjugate to an element of
the stabilizer only by the stabilizer; it holds in a free group if `w` is not a proper power. -/
theorem crosses_translate (H : IsTwistLift p l ε c θ T k j₀ j₁) (hp : IsQuotientCoveringMap p F)
    {x : Line F P} (hx : l.Crosses x.gen) (hlx : Indep l.gen x.gen)
    (hm : ∀ g : F, g ∉ Subgroup.zpowers l.gen → ∀ j : ℤ, j ≠ 0 →
      g⁻¹ * l.gen ^ j * g ∉ Subgroup.zpowers l.gen) {i : ℤ}
    (hi : (j₀ < i ∧ i < j₁) ∨ (j₁ < i ∧ i < j₀)) {x' : F}
    (hx' : ∀ y, k (x.gen • y) = x' • k y) : (x.translate (l.gen ^ i)).Crosses x' := by
  have hxl : x.Crosses l.gen := hx.symm hlx
  have hn : l.gen ∉ Subgroup.zpowers x.gen := by
    intro h
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 h
    exact one_ne_zero (hlx 1 n (by rw [zpow_one, hn])).1
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact H.crosses_of_above hp h1 h2 hxl hn hm hi hx'
  · exact H.flip.crosses_of_above hp (l.above_flip.2 h1) (l.below_flip.2 h2) hxl hn hm hi.symm hx'

end IsTwistLift

end LochNessFiniteQuotients

end
