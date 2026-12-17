/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Splitting

/-!
# Closed sets in `ℝ × P` with two ends added

Let `P` be a normed space.  The map `squash : (t, p) ↦ (t, p) / (1 + |t|)` is a homeomorphism from
`ℝ × P` onto the set of all `(τ, p)` with `|τ| < 1`.  For `B ⊆ ℝ × P` let `withEnds B` be the image
of `B` together with the two points `(1, 0)` and `(-1, 0)`.

* `isCompact_withEnds`: if `B` is closed and bounded in the direction of `P`, then `withEnds B` is
  compact.
* `continuous_extendEnds`: a continuous family of maps on `B` that move the first coordinate by a
  bounded amount extends to `withEnds B`; the two ends stay fixed.
* `ShrinksToLine B`: a homotopy with this property moves `B` into a line `ℝ × {p₀} ⊆ B`.
* `isSplit_withEnds`: if `B₁`, `B₂` and `B₁ ∪ B₂` shrink to lines, then `withEnds (B₁ ∩ B₂)` is
  split.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Topology Filter
open scoped unitInterval

noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-! ## 1. The map -/

/-- `1 / (1 + |t|)`. -/
def wgt (t : ℝ) : ℝ := (1 + |t|)⁻¹

theorem wgt_pos (t : ℝ) : 0 < wgt t := inv_pos.2 (add_pos_of_pos_of_nonneg one_pos (abs_nonneg t))

theorem wgt_mul (t : ℝ) : wgt t * (1 + |t|) = 1 :=
  inv_mul_cancel₀ (add_pos_of_pos_of_nonneg one_pos (abs_nonneg t)).ne'

theorem wgt_mul_abs (t : ℝ) : wgt t * |t| = 1 - wgt t := by
  have h := wgt_mul t
  rw [mul_add, mul_one] at h
  linarith

theorem continuous_wgt : Continuous wgt :=
  (continuous_const.add continuous_abs).inv₀ fun t =>
    (add_pos_of_pos_of_nonneg one_pos (abs_nonneg t)).ne'

/-- `(t, p) ↦ (t, p) / (1 + |t|)`. -/
def squash (x : ℝ × P) : ℝ × P := wgt x.1 • x

/-- The inverse of `squash`. -/
def unsquash (y : ℝ × P) : ℝ × P := (1 - |y.1|)⁻¹ • y

theorem continuous_squash : Continuous (squash : ℝ × P → ℝ × P) :=
  (continuous_wgt.comp continuous_fst).smul continuous_id

theorem one_sub_abs_squash (x : ℝ × P) : 1 - |(squash x).1| = wgt x.1 := by
  have h : (squash x).1 = wgt x.1 * x.1 := rfl
  rw [h, abs_mul, abs_of_pos (wgt_pos _), wgt_mul_abs, sub_sub_cancel]

theorem abs_squash_lt (x : ℝ × P) : |(squash x).1| < 1 := by
  have h := one_sub_abs_squash x
  have h' := wgt_pos x.1
  linarith

theorem unsquash_squash (x : ℝ × P) : unsquash (squash x) = x := by
  unfold unsquash
  rw [one_sub_abs_squash]
  exact inv_smul_smul₀ (wgt_pos _).ne' x

theorem squash_unsquash {y : ℝ × P} (h : |y.1| < 1) : squash (unsquash y) = y := by
  have h₀ : 0 < 1 - |y.1| := sub_pos.2 h
  have h₁ : (unsquash y).1 = (1 - |y.1|)⁻¹ * y.1 := rfl
  have h₂ : 1 + |(unsquash y).1| = (1 - |y.1|)⁻¹ := by
    rw [h₁, abs_mul, abs_of_pos (inv_pos.2 h₀)]
    have h₃ : (1 - |y.1|)⁻¹ * (1 - |y.1|) = 1 := inv_mul_cancel₀ h₀.ne'
    linear_combination (-1 : ℝ) * h₃
  have h₄ : wgt (unsquash y).1 = 1 - |y.1| := by
    unfold wgt
    rw [h₂, inv_inv]
  show wgt (unsquash y).1 • unsquash y = y
  rw [h₄]
  exact smul_inv_smul₀ h₀.ne' y

theorem continuousOn_unsquash :
    ContinuousOn (unsquash : ℝ × P → ℝ × P) {y | |y.1| < 1} := by
  have h₁ : Continuous fun y : ℝ × P => 1 - |y.1| :=
    continuous_const.sub (continuous_abs.comp continuous_fst)
  have h₂ : ContinuousOn (fun y : ℝ × P => (1 - |y.1|)⁻¹) {y | |y.1| < 1} :=
    h₁.continuousOn.inv₀ fun y hy => (sub_pos.2 (show |y.1| < 1 from hy)).ne'
  exact h₂.smul continuousOn_id

/-! ## 2. Two ends -/

/-- The image of `B` and the points `(1, 0)` and `(-1, 0)`. -/
def withEnds (B : Set (ℝ × P)) : Set (ℝ × P) := squash '' B ∪ {y | |y.1| = 1 ∧ y.2 = 0}

theorem mem_withEnds_of_lt {B : Set (ℝ × P)} {y : ℝ × P} (h : |y.1| < 1) :
    y ∈ withEnds B ↔ unsquash y ∈ B := by
  constructor
  · rintro (⟨x, hx, rfl⟩ | h')
    · rwa [unsquash_squash]
    · exact absurd h'.1 h.ne
  · intro h'
    exact Or.inl ⟨unsquash y, h', squash_unsquash h⟩

theorem mem_withEnds_of_not_lt {B : Set (ℝ × P)} {y : ℝ × P} (h : ¬ |y.1| < 1) :
    y ∈ withEnds B ↔ |y.1| = 1 ∧ y.2 = 0 := by
  constructor
  · rintro (⟨x, _, rfl⟩ | h')
    · exact absurd (abs_squash_lt x) h
    · exact h'
  · exact fun h' => Or.inr h'

theorem withEnds_inter (B₁ B₂ : Set (ℝ × P)) :
    withEnds B₁ ∩ withEnds B₂ = withEnds (B₁ ∩ B₂) := by
  ext y
  by_cases h : |y.1| < 1
  · exact (and_congr (mem_withEnds_of_lt h) (mem_withEnds_of_lt h)).trans
      (mem_withEnds_of_lt (B := B₁ ∩ B₂) h).symm
  · exact ((and_congr (mem_withEnds_of_not_lt h) (mem_withEnds_of_not_lt h)).trans
      (and_self_iff)).trans (mem_withEnds_of_not_lt h).symm

theorem withEnds_union (B₁ B₂ : Set (ℝ × P)) :
    withEnds B₁ ∪ withEnds B₂ = withEnds (B₁ ∪ B₂) := by
  ext y
  by_cases h : |y.1| < 1
  · exact (or_congr (mem_withEnds_of_lt h) (mem_withEnds_of_lt h)).trans
      (mem_withEnds_of_lt (B := B₁ ∪ B₂) h).symm
  · exact ((or_congr (mem_withEnds_of_not_lt h) (mem_withEnds_of_not_lt h)).trans
      (or_self_iff)).trans (mem_withEnds_of_not_lt h).symm

theorem isCompact_withEnds [FiniteDimensional ℝ P] {B : Set (ℝ × P)} (hB : IsClosed B) {R : ℝ}
    (hR : ∀ x ∈ B, ‖x.2‖ ≤ R) (hR₀ : 0 ≤ R) : IsCompact (withEnds B) := by
  have cabs : Continuous fun y : ℝ × P => |y.1| := continuous_abs.comp continuous_fst
  let D : Set (ℝ × P) := {y | |y.1| ≤ 1 ∧ ‖y.2‖ ≤ R * (1 - |y.1|)}
  have hD : IsClosed D := (isClosed_le cabs continuous_const).inter
    (isClosed_le (continuous_norm.comp continuous_snd)
      (continuous_const.mul (continuous_const.sub cabs)))
  have hDc : IsCompact D := by
    refine (isCompact_Icc.prod (isCompact_closedBall (0 : P) R)).of_isClosed_subset hD
      (s := Set.Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : P) R) ?_
    rintro y ⟨h₁, h₂⟩
    refine ⟨abs_le.1 h₁, mem_closedBall_zero_iff.2 (h₂.trans ?_)⟩
    exact mul_le_of_le_one_right hR₀ (sub_le_self _ (abs_nonneg _))
  have hO : IsOpen ({y : ℝ × P | |y.1| < 1} ∩ unsquash ⁻¹' Bᶜ) :=
    continuousOn_unsquash.isOpen_inter_preimage (isOpen_lt cabs continuous_const) hB.isOpen_compl
  have e : withEnds B = D ∩ ({y : ℝ × P | |y.1| < 1} ∩ unsquash ⁻¹' Bᶜ)ᶜ := by
    ext y
    by_cases h : |y.1| < 1
    · rw [mem_withEnds_of_lt h]
      constructor
      · intro h'
        refine ⟨⟨h.le, ?_⟩, fun h'' => h''.2 h'⟩
        have h₁ : y.2 = (1 - |y.1|) • (unsquash y).2 := by
          show y.2 = (1 - |y.1|) • ((1 - |y.1|)⁻¹ • y.2)
          rw [smul_inv_smul₀ (sub_pos.2 h).ne']
        rw [h₁, norm_smul, Real.norm_of_nonneg (sub_pos.2 h).le, mul_comm]
        exact mul_le_mul_of_nonneg_right (hR _ h') (sub_pos.2 h).le
      · intro h'
        by_contra h''
        exact h'.2 ⟨h, h''⟩
    · rw [mem_withEnds_of_not_lt h]
      constructor
      · rintro ⟨h₁, h₂⟩
        refine ⟨⟨h₁.le, ?_⟩, fun h'' => h h''.1⟩
        rw [h₂, norm_zero, h₁, sub_self, mul_zero]
      · rintro ⟨⟨h₁, h₂⟩, _⟩
        have h₃ : |y.1| = 1 := le_antisymm h₁ (not_lt.1 h)
        rw [h₃, sub_self, mul_zero] at h₂
        exact ⟨h₃, norm_le_zero_iff.1 h₂⟩
  rw [e]
  exact hDc.inter_right hO.isClosed_compl

/-! ## 3. Families of maps that move the first coordinate by a bounded amount -/

theorem wgt_le_of_close {t t' D : ℝ} (h : |t' - t| ≤ D) : wgt t' ≤ (1 + D) * wgt t := by
  have hD : 0 ≤ D := (abs_nonneg _).trans h
  have h₁ : |t| ≤ |t'| + D := by
    have h₂ := abs_sub_abs_le_abs_sub t t'
    rw [abs_sub_comm] at h₂
    linarith
  have h₃ : 1 + |t| ≤ (1 + D) * (1 + |t'|) := by
    have h₄ := mul_nonneg hD (abs_nonneg t')
    linarith
  calc wgt t' = wgt t' * wgt t * (1 + |t|) := by rw [mul_assoc, wgt_mul, mul_one]
    _ ≤ wgt t' * wgt t * ((1 + D) * (1 + |t'|)) :=
      mul_le_mul_of_nonneg_left h₃ (mul_pos (wgt_pos _) (wgt_pos _)).le
    _ = (1 + D) * wgt t * (wgt t' * (1 + |t'|)) := by ring
    _ = (1 + D) * wgt t := by rw [wgt_mul, mul_one]

theorem abs_squash_sub_le {t t' D : ℝ} (h : |t' - t| ≤ D) :
    |wgt t' * t' - wgt t * t| ≤ 2 * D * (1 + D) * wgt t := by
  have hD : 0 ≤ D := (abs_nonneg _).trans h
  have e₁ := wgt_mul t
  have e₂ := wgt_mul t'
  have e : wgt t' * t' - wgt t * t = wgt t' * ((t' - t) + (|t| - |t'|) * (wgt t * t)) := by
    linear_combination (-(wgt t' * t)) * e₁ + (wgt t * t) * e₂
  have h₁ : |wgt t * t| ≤ 1 := by
    rw [abs_mul, abs_of_pos (wgt_pos t), wgt_mul_abs]
    linarith [wgt_pos t]
  have h₂ : |(|t| - |t'|)| ≤ D := by
    refine (abs_abs_sub_abs_le_abs_sub t t').trans ?_
    rwa [abs_sub_comm]
  have h₃ : |(|t| - |t'|) * (wgt t * t)| ≤ D := by
    rw [abs_mul]
    calc |(|t| - |t'|)| * |wgt t * t| ≤ D * 1 := mul_le_mul h₂ h₁ (abs_nonneg _) hD
      _ = D := mul_one D
  have h₄ : |(t' - t) + (|t| - |t'|) * (wgt t * t)| ≤ 2 * D := by
    refine (abs_add_le _ _).trans ?_
    linarith
  rw [e, abs_mul, abs_of_pos (wgt_pos t')]
  calc wgt t' * |(t' - t) + (|t| - |t'|) * (wgt t * t)| ≤ (1 + D) * wgt t * (2 * D) :=
        mul_le_mul (wgt_le_of_close h) h₄ (abs_nonneg _)
          (mul_nonneg (by linarith) (wgt_pos t).le)
    _ = 2 * D * (1 + D) * wgt t := by ring

section Extend

variable {X : Type} {B : Set (ℝ × P)}

/-- Extend a family of maps on `B` to `withEnds B`; the two ends stay fixed. -/
def extendEnds (F : X × B → ℝ × P) (q : X × withEnds B) : ℝ × P :=
  open Classical in
  if h : |(q.2 : ℝ × P).1| < 1 then
    squash (F (q.1, ⟨unsquash (q.2 : ℝ × P), (mem_withEnds_of_lt h).1 q.2.2⟩))
  else (q.2 : ℝ × P)

theorem extendEnds_of_lt (F : X × B → ℝ × P) {q : X × withEnds B}
    (h : |(q.2 : ℝ × P).1| < 1) : extendEnds F q =
      squash (F (q.1, ⟨unsquash (q.2 : ℝ × P), (mem_withEnds_of_lt h).1 q.2.2⟩)) := dif_pos h

theorem extendEnds_of_not_lt (F : X × B → ℝ × P) {q : X × withEnds B}
    (h : ¬ |(q.2 : ℝ × P).1| < 1) : extendEnds F q = (q.2 : ℝ × P) := dif_neg h

theorem extendEnds_mem {F : X × B → ℝ × P} (hF : ∀ q, F q ∈ B) (q : X × withEnds B) :
    extendEnds F q ∈ withEnds B := by
  by_cases h : |(q.2 : ℝ × P).1| < 1
  · rw [extendEnds_of_lt F h]
    exact Or.inl ⟨_, hF _, rfl⟩
  · rw [extendEnds_of_not_lt F h]
    exact q.2.2

/-- Near the ends the extension moves the points only a little. -/
theorem norm_extendEnds_sub_le {F : X × B → ℝ × P} {R D : ℝ} (hR : ∀ x ∈ B, ‖x.2‖ ≤ R)
    (hFR : ∀ q, ‖(F q).2‖ ≤ R) (hD : ∀ q, |(F q).1 - (q.2 : ℝ × P).1| ≤ D) (hD₀ : 0 ≤ D)
    (hR₀ : 0 ≤ R) (q : X × withEnds B) : ‖extendEnds F q - (q.2 : ℝ × P)‖ ≤
      (2 * D * (1 + D) + R * (2 + D)) * (1 - |(q.2 : ℝ × P).1|) := by
  by_cases h : |(q.2 : ℝ × P).1| < 1
  · obtain ⟨b, hb⟩ : ∃ b : B, b = ⟨unsquash (q.2 : ℝ × P), (mem_withEnds_of_lt h).1 q.2.2⟩ :=
      ⟨_, rfl⟩
    have hq : (q.2 : ℝ × P) = squash (b : ℝ × P) := by
      rw [hb]
      exact (squash_unsquash h).symm
    rw [extendEnds_of_lt F h, ← hb, hq, one_sub_abs_squash]
    have hw := wgt_pos (b : ℝ × P).1
    have h₁ := abs_squash_sub_le (hD (q.1, b))
    have h₂ := wgt_le_of_close (hD (q.1, b))
    have h₃ : 0 ≤ 2 * D * (1 + D) := by positivity
    have h₄ : 0 ≤ R * (2 + D) := by positivity
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · refine h₁.trans (mul_le_mul_of_nonneg_right ?_ hw.le)
      linarith
    · have h₅ : ‖wgt (F (q.1, b)).1 • (F (q.1, b)).2‖ ≤ (1 + D) * wgt (b : ℝ × P).1 * R := by
        rw [norm_smul, Real.norm_of_nonneg (wgt_pos _).le]
        exact mul_le_mul h₂ (hFR _) (norm_nonneg _) (mul_nonneg (by linarith) hw.le)
      have h₆ : ‖wgt (b : ℝ × P).1 • (b : ℝ × P).2‖ ≤ wgt (b : ℝ × P).1 * R := by
        rw [norm_smul, Real.norm_of_nonneg hw.le]
        exact mul_le_mul_of_nonneg_left (hR _ b.2) hw.le
      show ‖wgt (F (q.1, b)).1 • (F (q.1, b)).2 - wgt (b : ℝ × P).1 • (b : ℝ × P).2‖ ≤ _
      refine (norm_sub_le _ _).trans ((add_le_add h₅ h₆).trans ?_)
      have h₇ : (1 + D) * wgt (b : ℝ × P).1 * R + wgt (b : ℝ × P).1 * R =
          R * (2 + D) * wgt (b : ℝ × P).1 := by ring
      rw [h₇]
      exact mul_le_mul_of_nonneg_right (by linarith) hw.le
  · have h' := ((mem_withEnds_of_not_lt h).1 q.2.2).1
    rw [extendEnds_of_not_lt F h, sub_self, norm_zero, h', sub_self, mul_zero]

theorem continuous_extendEnds [TopologicalSpace X] {F : X × B → ℝ × P} (hF : Continuous F) {R D : ℝ}
    (hR : ∀ x ∈ B, ‖x.2‖ ≤ R) (hFR : ∀ q, ‖(F q).2‖ ≤ R)
    (hD : ∀ q, |(F q).1 - (q.2 : ℝ × P).1| ≤ D) (hD₀ : 0 ≤ D) (hR₀ : 0 ≤ R) :
    Continuous (extendEnds F) := by
  have c₂ : Continuous fun q : X × withEnds B => (q.2 : ℝ × P) :=
    continuous_subtypeVal.comp continuous_snd
  have cabs : Continuous fun q : X × withEnds B => |(q.2 : ℝ × P).1| :=
    continuous_abs.comp (continuous_fst.comp c₂)
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  by_cases h : |(q₀.2 : ℝ × P).1| < 1
  · -- away from the ends
    have hU : IsOpen {q : X × withEnds B | |(q.2 : ℝ × P).1| < 1} := isOpen_lt cabs continuous_const
    refine ContinuousOn.continuousAt ?_ (hU.mem_nhds h)
    rw [continuousOn_iff_continuous_domRestrict]
    have e : Set.domRestrict {q : X × withEnds B | |(q.2 : ℝ × P).1| < 1} (extendEnds F) =
        fun q => squash (F (q.1.1, ⟨unsquash (q.1.2 : ℝ × P),
          (mem_withEnds_of_lt q.2).1 q.1.2.2⟩)) :=
      funext fun q => extendEnds_of_lt F q.2
    rw [e]
    have cu : Continuous fun q : {q : X × withEnds B | |(q.2 : ℝ × P).1| < 1} =>
        unsquash (q.1.2 : ℝ × P) :=
      continuousOn_unsquash.comp_continuous (c₂.comp continuous_subtypeVal) fun q => q.2
    exact continuous_squash.comp (hF.comp
      ((continuous_fst.comp continuous_subtypeVal).prodMk (cu.subtype_mk _)))
  · -- at the ends
    have h₁ : |(q₀.2 : ℝ × P).1| = 1 := ((mem_withEnds_of_not_lt h).1 q₀.2.2).1
    have h₂ : Tendsto (fun q : X × withEnds B =>
        (2 * D * (1 + D) + R * (2 + D)) * (1 - |(q.2 : ℝ × P).1|)) (𝓝 q₀) (𝓝 0) := by
      have c := (continuous_const (y := 2 * D * (1 + D) + R * (2 + D))).mul
        ((continuous_const (y := (1 : ℝ))).sub cabs)
      have c' : Tendsto (fun q : X × withEnds B =>
          (2 * D * (1 + D) + R * (2 + D)) * (1 - |(q.2 : ℝ × P).1|)) (𝓝 q₀)
          (𝓝 ((2 * D * (1 + D) + R * (2 + D)) * (1 - |(q₀.2 : ℝ × P).1|))) := c.tendsto q₀
      rwa [h₁, sub_self, mul_zero] at c'
    have h₃ := squeeze_zero_norm (norm_extendEnds_sub_le hR hFR hD hD₀ hR₀) h₂
    have h₄ := h₃.add (c₂.tendsto q₀)
    have e : (fun q : X × withEnds B => extendEnds F q - (q.2 : ℝ × P) + (q.2 : ℝ × P)) =
        extendEnds F := funext fun q => sub_add_cancel _ _
    rw [e, zero_add] at h₄
    show Tendsto (extendEnds F) (𝓝 q₀) (𝓝 (extendEnds F q₀))
    rw [extendEnds_of_not_lt F h]
    exact h₄

end Extend

/-! ## 4. Sets that shrink to a line -/

/-- A homotopy moves `B` inside `B` into a line `ℝ × {p₀} ⊆ B`, and it moves the first coordinate by
a bounded amount. -/
def ShrinksToLine (B : Set (ℝ × P)) : Prop :=
  ∃ (p₀ : P) (D : ℝ) (F : I × B → ℝ × P), Continuous F ∧ (∀ q, F q ∈ B) ∧
    (∀ b : B, F (0, b) = b) ∧ (∀ b : B, (F (1, b)).2 = p₀) ∧ (∀ t : ℝ, (t, p₀) ∈ B) ∧
      ∀ q, |(F q).1 - (q.2 : ℝ × P).1| ≤ D

/-- The line with its two ends. -/
theorem line_mem_withEnds {B : Set (ℝ × P)} {p₀ : P} (hp : ∀ t : ℝ, (t, p₀) ∈ B) {r : ℝ}
    (hr : |r| ≤ 1) : ((r, (1 - |r|) • p₀) : ℝ × P) ∈ withEnds B := by
  by_cases h : |r| < 1
  · refine (mem_withEnds_of_lt (y := (r, (1 - |r|) • p₀)) h).2 ?_
    have e : unsquash ((r, (1 - |r|) • p₀) : ℝ × P) = ((1 - |r|)⁻¹ * r, p₀) :=
      Prod.ext rfl (inv_smul_smul₀ (sub_pos.2 h).ne' p₀)
    rw [e]
    exact hp _
  · have h' : |r| = 1 := le_antisymm hr (not_lt.1 h)
    refine Or.inr ⟨h', ?_⟩
    show (1 - |r|) • p₀ = 0
    rw [h', sub_self, zero_smul]

theorem contractibleSpace_withEnds {B : Set (ℝ × P)} {R : ℝ} (hR : ∀ x ∈ B, ‖x.2‖ ≤ R)
    (h : ShrinksToLine B) : ContractibleSpace (withEnds B) := by
  obtain ⟨p₀, D, F, hF, hFB, hF₀, hF₁, hp, hD⟩ := h
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hD (0, ⟨(0, p₀), hp 0⟩))
  have hR₀ : 0 ≤ R := (norm_nonneg _).trans (hR _ (hp 0))
  have hG := continuous_extendEnds hF hR (fun q => hR _ (hFB q)) hD hD₀ hR₀
  -- the height at the end of the homotopy
  let r : withEnds B → ℝ := fun y => (extendEnds F (1, y)).1
  have hr : ∀ y, extendEnds F (1, y) = (r y, (1 - |r y|) • p₀) := by
    intro y
    refine Prod.ext rfl ?_
    show (extendEnds F (1, y)).2 = (1 - |(extendEnds F (1, y)).1|) • p₀
    by_cases h : |(y : ℝ × P).1| < 1
    · rw [extendEnds_of_lt F (q := (1, y)) h, one_sub_abs_squash]
      exact congrArg (fun p : P => wgt (F (1, ⟨unsquash (y : ℝ × P), _⟩)).1 • p) (hF₁ _)
    · have h' := (mem_withEnds_of_not_lt h).1 y.2
      rw [extendEnds_of_not_lt F (q := (1, y)) h]
      show (y : ℝ × P).2 = (1 - |(y : ℝ × P).1|) • p₀
      rw [h'.1, h'.2, sub_self, zero_smul]
  have rc : Continuous r := continuous_fst.comp (hG.comp (continuous_const.prodMk continuous_id))
  have hr₁ : ∀ y, |r y| ≤ 1 := by
    intro y
    have h := extendEnds_mem hFB ((1 : I), y)
    by_cases h' : |(extendEnds F ((1 : I), y)).1| < 1
    · exact h'.le
    · exact ((mem_withEnds_of_not_lt h').1 h).1.le
  let m : C(withEnds B, withEnds B) := ⟨fun y => ⟨extendEnds F (1, y), extendEnds_mem hFB _⟩,
    (hG.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let c : withEnds B := ⟨(0, (1 - |(0 : ℝ)|) • p₀),
    line_mem_withEnds hp (by rw [abs_zero]; exact zero_le_one)⟩
  have h₁ : (ContinuousMap.id (withEnds B)).Homotopic m := Nonempty.intro {
    toFun := fun q => ⟨extendEnds F q, extendEnds_mem hFB q⟩
    continuous_toFun := hG.subtype_mk _
    map_zero_left := fun y => Subtype.ext (by
      show extendEnds F (0, y) = (y : ℝ × P)
      by_cases h : |(y : ℝ × P).1| < 1
      · rw [extendEnds_of_lt F (q := (0, y)) h, hF₀]
        exact squash_unsquash h
      · exact extendEnds_of_not_lt F (q := (0, y)) h)
    map_one_left := fun _ => rfl }
  have hs : ∀ (s : I) (y : withEnds B), |(1 - (s : ℝ)) * r y| ≤ 1 := by
    intro s y
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 s.2.2)]
    exact mul_le_one₀ (sub_le_self _ s.2.1) (abs_nonneg _) (hr₁ y)
  have h₂ : m.Homotopic (ContinuousMap.const (withEnds B) c) := Nonempty.intro {
    toFun := fun q => ⟨((1 - (q.1 : ℝ)) * r q.2, (1 - |(1 - (q.1 : ℝ)) * r q.2|) • p₀),
      line_mem_withEnds hp (hs q.1 q.2)⟩
    continuous_toFun := by
      have c₁ : Continuous fun q : I × withEnds B => (1 - (q.1 : ℝ)) * r q.2 :=
        (continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
          (rc.comp continuous_snd)
      exact (c₁.prodMk ((continuous_const.sub (continuous_abs.comp c₁)).smul
        continuous_const)).subtype_mk _
    map_zero_left := fun y => Subtype.ext (by
      show ((1 - (0 : ℝ)) * r y, (1 - |(1 - (0 : ℝ)) * r y|) • p₀) = extendEnds F (1, y)
      rw [hr y, sub_zero, one_mul])
    map_one_left := fun y => Subtype.ext (by
      show ((1 - (1 : ℝ)) * r y, (1 - |(1 - (1 : ℝ)) * r y|) • p₀) = (0, (1 - |(0 : ℝ)|) • p₀)
      rw [sub_self, zero_mul]) }
  exact (contractible_iff_id_nullhomotopic _).2 ⟨c, h₁.trans h₂⟩

/-- **If `B₁`, `B₂` and `B₁ ∪ B₂` shrink to lines, then `B₁ ∩ B₂` with its two ends is split.** -/
theorem isSplit_withEnds [FiniteDimensional ℝ P] {B₁ B₂ : Set (ℝ × P)} (c₁ : IsClosed B₁)
    (c₂ : IsClosed B₂) {R : ℝ} (r₁ : ∀ x ∈ B₁, ‖x.2‖ ≤ R) (r₂ : ∀ x ∈ B₂, ‖x.2‖ ≤ R)
    (h₁ : ShrinksToLine B₁) (h₂ : ShrinksToLine B₂) (h₃ : ShrinksToLine (B₁ ∪ B₂)) :
    IsSplit ↥(withEnds (B₁ ∩ B₂)) := by
  have hR₀ : 0 ≤ R := by
    obtain ⟨p₀, _, _, _, _, _, _, hp, _⟩ := h₁
    exact (norm_nonneg _).trans (r₁ _ (hp 0))
  refine ⟨ℝ × P, inferInstance, inferInstance, inferInstance, withEnds B₁, withEnds B₂,
    isCompact_withEnds c₁ r₁ hR₀, isCompact_withEnds c₂ r₂ hR₀, contractibleSpace_withEnds r₁ h₁,
    contractibleSpace_withEnds r₂ h₂, ?_, ⟨Homeomorph.setCongr (withEnds_inter B₁ B₂)⟩⟩
  rw [withEnds_union]
  exact contractibleSpace_withEnds (fun x hx => hx.elim (r₁ x) (r₂ x)) h₃

end

end AsphericalHopfQuestion.Aspherical
