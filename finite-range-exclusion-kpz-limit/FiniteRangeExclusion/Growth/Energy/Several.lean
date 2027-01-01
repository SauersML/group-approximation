/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import FiniteRangeExclusion.Growth.Energy.Bound

/-!
# Several times

On an interval between two times the function whose energy is measured is a product of functions, each
at its own time.  Its end value is bounded by the sum of the distances of the single functions from a
number `0` or `1` that is known at the start of the interval: for `u`, `v` in `[0, 1]` and `a = 0` or
`a = 1` one has `|u * v - a| ≤ |u - a| + |v - a|`, and the mean over the clocks keeps this.
-/

@[expose] public section

set_option autoImplicit false

open Finset MeasureTheory
open scoped ENNReal

namespace FiniteRangeExclusion.Growth.Energy

variable {Ω I : Type*} [Fintype I] {R : Rings Ω I}

/-! ### The mean over the clocks -/

theorem semi_nonneg (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x)
    (x : Ω) : 0 ≤ R.semi t f x :=
  tsum_nonneg fun l ↦ mul_nonneg (Rings.weight_nonneg hR ht l) (hf _)

theorem semi_le_add (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) {f f₁ f₂ : Ω → ℝ} {C C₁ C₂ : ℝ}
    (hf : ∀ x, |f x| ≤ C) (hf₁ : ∀ x, |f₁ x| ≤ C₁) (hf₂ : ∀ x, |f₂ x| ≤ C₂)
    (h : ∀ x, f x ≤ f₁ x + f₂ x) (x : Ω) : R.semi t f x ≤ R.semi t f₁ x + R.semi t f₂ x := by
  have h0 := ((Rings.tame_of_bounded (R := R) hf).summable t x).hasSum
  have h1 := ((Rings.tame_of_bounded (R := R) hf₁).summable t x).hasSum
  have h2 := ((Rings.tame_of_bounded (R := R) hf₂).summable t x).hasSum
  refine hasSum_le (fun l ↦ ?_) h0 (h1.add h2)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h _) (Rings.weight_nonneg hR ht l)

/-! ### Numbers between `0` and `1` -/

theorem abs_sub_mem {u a : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (ha : a = 0 ∨ a = 1) :
    0 ≤ |u - a| ∧ |u - a| ≤ 1 := by
  refine ⟨abs_nonneg _, abs_le.2 ?_⟩
  rcases ha with rfl | rfl
  · constructor <;> linarith [hu.1, hu.2]
  · constructor <;> linarith [hu.1, hu.2]

theorem abs_mul_sub_le {u v a : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (ha : a = 0 ∨ a = 1) : |u * v - a| ≤ |u - a| + |v - a| := by
  have h0 : 0 ≤ u * v := mul_nonneg hu.1 hv.1
  have h1 : 0 ≤ (1 - u) * (1 - v) := mul_nonneg (by linarith [hu.2]) (by linarith [hv.2])
  have h2 : 0 ≤ u * (1 - v) := mul_nonneg hu.1 (by linarith [hv.2])
  rcases ha with rfl | rfl
  · refine abs_le.2 ⟨?_, ?_⟩
    · linarith [abs_nonneg (u - 0), abs_nonneg (v - 0)]
    · nlinarith [le_abs_self (u - 0), abs_nonneg (v - 0)]
  · refine abs_le.2 ⟨?_, ?_⟩
    · nlinarith [neg_abs_le (u - 1), neg_abs_le (v - 1)]
    · nlinarith [abs_nonneg (u - 1), abs_nonneg (v - 1), hu.2]

theorem sub_sq_le {u a : ℝ} (ha : a = 0 ∨ a = 1) : u - u ^ 2 ≤ |u - a| := by
  rcases ha with rfl | rfl
  · nlinarith [sq_nonneg u, le_abs_self (u - 0)]
  · nlinarith [sq_nonneg (1 - u), neg_abs_le (u - 1)]

theorem abs_semi_sub_le (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) {f : Ω → ℝ} {a : ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (ha : a = 0 ∨ a = 1) (x : Ω) :
    |R.semi t f x - a| ≤ R.semi t (fun y ↦ |f y - a|) x := by
  have b1 : ∀ y, |f y| ≤ 1 := fun y ↦ abs_le_one_of_mem (hf y)
  have b2 : ∀ y, |(|f y - a|)| ≤ 1 := fun y ↦ abs_le_one_of_mem (abs_sub_mem (hf y) ha)
  have b3 : ∀ _ : Ω, |a| ≤ |a| := fun _ ↦ le_rfl
  have h1 := semi_le_add hR ht (f := f) (f₁ := fun y ↦ |f y - a|) (f₂ := fun _ ↦ a) b1 b2 b3
    (fun y ↦ by
      show f y ≤ |f y - a| + a
      linarith [le_abs_self (f y - a)]) x
  have h2 := semi_le_add hR ht (f := fun _ ↦ a) (f₁ := fun y ↦ |f y - a|) (f₂ := f) b3 b2 b1
    (fun y ↦ by
      show a ≤ |f y - a| + f y
      linarith [neg_abs_le (f y - a)]) x
  rw [Rings.semi_const R t a x] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### Products of functions at several times -/

theorem chain_mem (hR : R.Nonneg) {G : Ω → ℝ} (hG : ∀ x, 0 ≤ G x ∧ G x ≤ 1) :
    ∀ l : List ((Ω → ℝ) × ℝ), (∀ e ∈ l, 0 ≤ e.2 ∧ ∀ x, 0 ≤ e.1 x ∧ e.1 x ≤ 1) →
      ∀ x, 0 ≤ chain R l G x ∧ chain R l G x ≤ 1 := by
  intro l
  induction l with
  | nil => exact fun _ ↦ hG
  | cons e l ih =>
    obtain ⟨H, t⟩ := e
    intro hl x
    have h1 : 0 ≤ t ∧ ∀ x, 0 ≤ H x ∧ H x ≤ 1 := hl (H, t) List.mem_cons_self
    have h2 := Rings.semi_mem hR h1.1 (ih fun e he ↦ hl e (List.mem_cons_of_mem _ he)) x
    have e : chain R ((H, t) :: l) G x = H x * R.semi t (chain R l G) x := rfl
    rw [e]
    refine ⟨mul_nonneg (h1.2 x).1 h2.1, ?_⟩
    nlinarith [(h1.2 x).1, (h1.2 x).2, mul_nonneg (h1.2 x).1 (sub_nonneg.2 h2.2)]

/-- The sum of the distances from the number `a`, for one start. -/
noncomputable def costAt (R : Rings Ω I) (a : ℝ) :
    ℝ → List ((Ω → ℝ) × ℝ) → (Ω → ℝ) → Ω → ℝ
  | s, [], G => fun x ↦ R.semi s (fun y ↦ |G y - a|) x
  | s, (H, t) :: l, G => fun x ↦ R.semi s (fun y ↦ |H y - a|) x + costAt R a (s + t) l G x

theorem semi_chain_le (hR : R.Nonneg) {G : Ω → ℝ} {a : ℝ} (hG : ∀ x, 0 ≤ G x ∧ G x ≤ 1)
    (ha : a = 0 ∨ a = 1) : ∀ (l : List ((Ω → ℝ) × ℝ)) (s : ℝ), 0 ≤ s →
      (∀ e ∈ l, 0 ≤ e.2 ∧ ∀ x, 0 ≤ e.1 x ∧ e.1 x ≤ 1) →
      ∀ x, R.semi s (fun y ↦ |chain R l G y - a|) x ≤ costAt R a s l G x := by
  intro l
  induction l with
  | nil => exact fun _ _ _ _ ↦ le_rfl
  | cons e l ih =>
    obtain ⟨H, t⟩ := e
    intro s hs hl x
    have h1 : 0 ≤ t ∧ ∀ x, 0 ≤ H x ∧ H x ≤ 1 := hl (H, t) List.mem_cons_self
    have hl' : ∀ e ∈ l, 0 ≤ e.2 ∧ ∀ x, 0 ≤ e.1 x ∧ e.1 x ≤ 1 :=
      fun e he ↦ hl e (List.mem_cons_of_mem _ he)
    have hW := chain_mem hR hG l hl'
    have hV := Rings.semi_mem hR h1.1 hW
    have hK0 : ∀ y, 0 ≤ |chain R l G y - a| ∧ |chain R l G y - a| ≤ 1 :=
      fun y ↦ abs_sub_mem (hW y) ha
    have hK := Rings.semi_mem hR h1.1 hK0
    have hc := chain_mem hR hG ((H, t) :: l) hl
    have h2 : R.semi s (fun y ↦ |chain R ((H, t) :: l) G y - a|) x ≤
        R.semi s (fun y ↦ |H y - a|) x +
          R.semi s (R.semi t fun y ↦ |chain R l G y - a|) x := by
      refine semi_le_add hR hs (fun y ↦ abs_le_one_of_mem (abs_sub_mem (hc y) ha))
        (fun y ↦ abs_le_one_of_mem (abs_sub_mem (h1.2 y) ha))
        (fun y ↦ abs_le_one_of_mem (hK y)) (fun y ↦ ?_) x
      have e : chain R ((H, t) :: l) G y = H y * R.semi t (chain R l G) y := rfl
      rw [e]
      exact (abs_mul_sub_le (h1.2 y) (hV y) ha).trans
        (add_le_add le_rfl (abs_semi_sub_le hR h1.1 hW ha y))
    have h3 := ih (s + t) (add_nonneg hs h1.1) hl' x
    rw [Rings.semi_add (Rings.tame_of_bounded fun y ↦ abs_le_one_of_mem (hK0 y)) s t] at h3
    have e : costAt R a s ((H, t) :: l) G x =
        R.semi s (fun y ↦ |H y - a|) x + costAt R a (s + t) l G x := rfl
    rw [e]
    exact h2.trans (add_le_add le_rfl h3)

theorem costAt_nonneg (hR : R.Nonneg) (G : Ω → ℝ) (a : ℝ) : ∀ (l : List ((Ω → ℝ) × ℝ)) (s : ℝ),
    0 ≤ s → (∀ e ∈ l, 0 ≤ e.2) → ∀ x, 0 ≤ costAt R a s l G x := by
  intro l
  induction l with
  | nil =>
    intro s hs _ x
    have e : costAt R a s [] G x = R.semi s (fun y ↦ |G y - a|) x := rfl
    rw [e]
    exact semi_nonneg hR hs (fun y ↦ abs_nonneg _) x
  | cons e l ih =>
    obtain ⟨H, t⟩ := e
    intro s hs hl x
    have ht : 0 ≤ t := hl (H, t) List.mem_cons_self
    exact add_nonneg (semi_nonneg hR hs (fun y ↦ abs_nonneg _) x)
      (ih (s + t) (add_nonneg hs ht) (fun e he ↦ hl e (List.mem_cons_of_mem _ he)) x)

theorem mass_costAt (hR : R.Nonneg) {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) (α G : Ω → ℝ) :
    ∀ (l : List ((Ω → ℝ) × ℝ)) (s : ℝ), 0 ≤ s → (∀ e ∈ l, 0 ≤ e.2) →
      mass μ (fun x ↦ costAt R (α x) s l G x) = costs R μ α s l G := by
  intro l
  induction l with
  | nil => exact fun _ _ _ ↦ rfl
  | cons e l ih =>
    obtain ⟨H, t⟩ := e
    intro s hs hl
    have ht : 0 ≤ t := hl (H, t) List.mem_cons_self
    have hl' : ∀ e ∈ l, 0 ≤ e.2 := fun e he ↦ hl e (List.mem_cons_of_mem _ he)
    have h1 : mass μ (fun x ↦ costAt R (α x) s ((H, t) :: l) G x) =
        mass μ (fun x ↦ R.semi s (fun y ↦ |H y - α x|) x) +
          mass μ (fun x ↦ costAt R (α x) (s + t) l G x) :=
      mass_add hμ (fun x ↦ semi_nonneg hR hs (fun y ↦ abs_nonneg _) x)
        (fun x ↦ costAt_nonneg hR G (α x) l (s + t) (add_nonneg hs ht) hl' x)
    rw [h1, ih (s + t) (add_nonneg hs ht) hl']
    rfl

/-- The variance at the end is at most the distance from a number that is known at the start. -/
theorem mass_sub_sq_le (hR : R.Nonneg) {μ α : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (hα : ∀ x, α x = 0 ∨ α x = 1) {t : ℝ} (ht : 0 ≤ t) {G : Ω → ℝ}
    (hG : ∀ x, 0 ≤ G x ∧ G x ≤ 1) :
    mass μ (fun x ↦ R.semi t G x - R.semi t G x ^ 2) ≤ cost R μ α t G :=
  mass_mono hμ fun x ↦
    (sub_sq_le (hα x)).trans (abs_semi_sub_le hR ht hG (hα x) x)

/-- **The bound on one interval between two times.** -/
theorem energyBoundSeveral {ι : Type*} [Fintype ι] {μ : Ω → ℝ} {lam p q : ℝ}
    {flip : ι → Ω → Ω} {low : ι → Ω → Prop} (hc : (Function.support μ).Countable)
    (h : GrowsAt R μ lam) (hf : HasFlips R μ flip low p q) :
    EnergyBoundSeveral R μ lam flip p q := by
  intro α hα T l G hT hl hG
  have hV := chain_mem h.rates hG l hl
  refine (energyBound hc h hf (chain R l G) hV T hT).trans (mul_le_mul' le_rfl
    ((mass_sub_sq_le h.rates h.nonneg hα hT hV).trans ?_))
  rw [← mass_costAt h.rates h.nonneg α G l T hT fun e he ↦ (hl e he).1]
  exact mass_mono h.nonneg fun x ↦ semi_chain_le h.rates hG (hα x) l T hT hl x

end FiniteRangeExclusion.Growth.Energy
