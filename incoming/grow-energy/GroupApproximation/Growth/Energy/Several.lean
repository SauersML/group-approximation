import Mathlib
import GroupApproximation.Growth.Energy.Bound

/-!
# Several times

On an interval between two times the function whose energy is measured is a product of functions, each
at its own time.  Its end value is bounded by the sum of the distances of the single functions from a
number `0` or `1` that is known at the start of the interval: for `u`, `v` in `[0, 1]` and `a = 0` or
`a = 1` one has `|u * v - a| ≤ |u - a| + |v - a|`, and the mean over the clocks keeps this.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BoundedContinuousFunction ENNReal

namespace GroupApproximation.Growth.Energy

variable {Ω I : Type*} [Fintype I] {R : Rings Ω I}

/-! ### The mean over the clocks for bounded functions -/

theorem semi_nonneg (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x)
    (x : Ω) : 0 ≤ R.semi t f x :=
  tsum_nonneg fun l ↦ mul_nonneg (weight_nonneg hR ht l) (hf _)

theorem summable_semi (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) {f : Ω → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) (x : Ω) : Summable fun l : List I ↦ R.weight t l * f (R.run x l) := by
  letI : TopologicalSpace Ω := ⊥
  haveI : DiscreteTopology Ω := ⟨rfl⟩
  exact (hasSum_semi hR ht (toBdd f C hf) x).summable

/-- The weights of all possible rings add up to one. -/
theorem hasSum_weight (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) (x : Ω) :
    HasSum (R.weight t) 1 := by
  letI : TopologicalSpace Ω := ⊥
  haveI : DiscreteTopology Ω := ⟨rfl⟩
  have h := hasSum_semi hR ht (1 : Ω →ᵇ ℝ) x
  have e1 : flow R t (1 : Ω →ᵇ ℝ) x = 1 := by
    rw [flow_const]
    rfl
  have e2 : (fun l : List I ↦ R.weight t l * (1 : Ω →ᵇ ℝ) (R.run x l)) = R.weight t :=
    funext fun l ↦ mul_one (R.weight t l)
  rw [e1, e2] at h
  exact h

theorem semi_const (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) (c : ℝ) (x : Ω) :
    R.semi t (fun _ ↦ c) x = c := by
  have h := (hasSum_weight hR ht x).mul_right c
  rw [one_mul] at h
  exact h.tsum_eq

theorem semi_le_add (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) {f f₁ f₂ : Ω → ℝ} {C C₁ C₂ : ℝ}
    (hf : ∀ x, |f x| ≤ C) (hf₁ : ∀ x, |f₁ x| ≤ C₁) (hf₂ : ∀ x, |f₂ x| ≤ C₂)
    (h : ∀ x, f x ≤ f₁ x + f₂ x) (x : Ω) : R.semi t f x ≤ R.semi t f₁ x + R.semi t f₂ x := by
  have h0 := (summable_semi hR ht hf x).hasSum
  have h1 := (summable_semi hR ht hf₁ x).hasSum
  have h2 := (summable_semi hR ht hf₂ x).hasSum
  refine hasSum_le (fun l ↦ ?_) h0 (h1.add h2)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h _) (weight_nonneg hR ht l)

theorem semi_mem (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) {f : Ω → ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : Ω) : 0 ≤ R.semi t f x ∧ R.semi t f x ≤ 1 := by
  refine ⟨semi_nonneg hR ht (fun y ↦ (hf y).1) x, ?_⟩
  have h1 : |(0 : ℝ)| ≤ 0 := abs_zero.le
  have h2 : |(1 : ℝ)| ≤ 1 := abs_one.le
  have h := semi_le_add hR ht (f := f) (f₁ := fun _ ↦ 1) (f₂ := fun _ ↦ 0)
    (fun y ↦ abs_le_one_of_mem (hf y)) (fun _ ↦ h2) (fun _ ↦ h1)
    (fun y ↦ by
      show f y ≤ 1 + 0
      linarith [(hf y).2]) x
  rw [semi_const hR ht 1 x, semi_const hR ht 0 x, add_zero] at h
  exact h

/-- The semigroup property for bounded functions. -/
theorem semi_add (hR : R.Nonneg) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {f : Ω → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) : R.semi (s + t) f = R.semi s (R.semi t f) := by
  letI : TopologicalSpace Ω := ⊥
  haveI : DiscreteTopology Ω := ⟨rfl⟩
  have h1 : R.semi (s + t) f = flow R (s + t) (toBdd f C hf) :=
    semi_eq_flow hR (add_nonneg hs ht) (toBdd f C hf)
  have h2 : R.semi t f = flow R t (toBdd f C hf) := semi_eq_flow hR ht (toBdd f C hf)
  rw [h1, h2, semi_eq_flow hR hs, flow_add_apply]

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

theorem sub_sq_le {u a : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (ha : a = 0 ∨ a = 1) : u - u ^ 2 ≤ |u - a| := by
  rcases ha with rfl | rfl
  · nlinarith [sq_nonneg u, le_abs_self (u - 0), hu.1]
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
  rw [semi_const hR ht a x] at h1 h2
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
    have h2 := semi_mem hR h1.1 (ih fun e he ↦ hl e (List.mem_cons_of_mem _ he)) x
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
    have hV := semi_mem hR h1.1 hW
    have hK0 : ∀ y, 0 ≤ |chain R l G y - a| ∧ |chain R l G y - a| ≤ 1 :=
      fun y ↦ abs_sub_mem (hW y) ha
    have hK := semi_mem hR h1.1 hK0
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
    rw [semi_add hR hs h1.1 fun y ↦ abs_le_one_of_mem (hK0 y)] at h3
    have e : costAt R a s ((H, t) :: l) G x =
        R.semi s (fun y ↦ |H y - a|) x + costAt R a (s + t) l G x := rfl
    rw [e]
    exact h2.trans (add_le_add le_rfl h3)

theorem costAt_nonneg (hR : R.Nonneg) (G : Ω → ℝ) (a : ℝ) : ∀ (l : List ((Ω → ℝ) × ℝ)) (s : ℝ),
    0 ≤ s → (∀ e ∈ l, 0 ≤ e.2) → ∀ x, 0 ≤ costAt R a s l G x := by
  intro l
  induction l with
  | nil => exact fun s hs _ x ↦ semi_nonneg hR hs (fun y ↦ abs_nonneg _) x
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

/-- **The bound on one interval between two times.** -/
theorem energyBoundSeveral {ι : Type*} [Fintype ι] {μ : Ω → ℝ} {lam p q : ℝ}
    {flip : ι → Ω → Ω} {low : ι → Ω → Prop} (hc : (Function.support μ).Countable)
    (h : GrowsAt R μ lam) (hf : HasFlips R μ flip low p q) : EnergyBoundSeveral R μ lam flip p q := by
  intro α hα T l G hT hl hG
  have hV := chain_mem h.rates hG l hl
  refine (energyBound hc h hf (chain R l G) hV T hT).trans (mul_le_mul' le_rfl ?_)
  rw [← mass_costAt h.rates h.nonneg α G l T hT fun e he ↦ (hl e he).1]
  refine mass_mono h.nonneg fun x ↦ ?_
  exact ((sub_sq_le (semi_mem h.rates hT hV x) (hα x)).trans
    (abs_semi_sub_le h.rates hT hV (hα x) x)).trans (semi_chain_le h.rates hG (hα x) l T hT hl x)

end GroupApproximation.Growth.Energy
