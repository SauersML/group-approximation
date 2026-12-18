/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# K-exclusion as a growing height function

Let `h i - h (i - 1)` be the number of particles at the place `i`.  Then a ring of the bond `i`
replaces the height `h i` by the smallest of `h i + 1`, `h (i + 1)` and `h (i - 1) + K`: it rises by
one, if there is a particle at `i + 1` and room at `i`, and stays otherwise.  Here the heights are
arbitrary real functions on `ℤ`, and the rule is `ringAt K i`.  `after K l h` is the height after
the rings in the list `l`, the head of the list first.

For all heights, one ring and so any list of rings

* keeps the order, commutes with constants and commutes with minima (`after_mono`,
  `after_add_const`, `after_min`);
* is concave (`after_concave`, `concaveOn_after`);
* keeps the order of the steps: if `h - e` is nondecreasing, it stays so (`after_sub_mono`).

A height is *admissible* if its steps lie between `0` and `K`.  This is kept (`Admissible.after`).
For admissible heights a ring raises one height by at most one and lowers none, and more rings give
larger heights (`Admissible.after_le_after`).

That K-exclusion is a growth rule of this form is due to T. Seppäläinen (Ann. Probab. 27 (1999),
361-415).
-/

@[expose] public section

set_option autoImplicit false

namespace KExclusionFlux.KExclusion

variable {K : ℝ} {i : ℤ} {h g e : ℤ → ℝ}

/-! ### One ring -/

/-- The height at `i` after a ring of the bond `i`. -/
noncomputable def raised (K : ℝ) (i : ℤ) (h : ℤ → ℝ) : ℝ :=
  min (h i + 1) (min (h (i + 1)) (h (i - 1) + K))

/-- The heights after a ring of the bond `i`. -/
noncomputable def ringAt (K : ℝ) (i : ℤ) (h : ℤ → ℝ) : ℤ → ℝ :=
  Function.update h i (raised K i h)

theorem raised_le_self (K : ℝ) (i : ℤ) (h : ℤ → ℝ) : raised K i h ≤ h i + 1 :=
  min_le_left _ _

theorem raised_le_right (K : ℝ) (i : ℤ) (h : ℤ → ℝ) : raised K i h ≤ h (i + 1) :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem raised_le_left (K : ℝ) (i : ℤ) (h : ℤ → ℝ) : raised K i h ≤ h (i - 1) + K :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem le_raised {c : ℝ} (h1 : c ≤ h i + 1) (h2 : c ≤ h (i + 1)) (h3 : c ≤ h (i - 1) + K) :
    c ≤ raised K i h :=
  le_min h1 (le_min h2 h3)

theorem ringAt_same (K : ℝ) (i : ℤ) (h : ℤ → ℝ) : ringAt K i h i = raised K i h :=
  Function.update_self _ _ _

theorem ringAt_of_ne (K : ℝ) {x : ℤ} (hx : x ≠ i) (h : ℤ → ℝ) : ringAt K i h x = h x :=
  Function.update_of_ne hx _ _

theorem ringAt_mono (hg : h ≤ g) : ringAt K i h ≤ ringAt K i g := by
  intro x
  rcases eq_or_ne x i with rfl | hx
  · rw [ringAt_same, ringAt_same]
    exact le_raised ((raised_le_self K x h).trans (by linarith [hg x]))
      ((raised_le_right K x h).trans (hg _))
      ((raised_le_left K x h).trans (by linarith [hg (x - 1)]))
  · rw [ringAt_of_ne K hx, ringAt_of_ne K hx]
    exact hg x

theorem ringAt_add_const (K : ℝ) (i : ℤ) (h : ℤ → ℝ) (c : ℝ) :
    ringAt K i (fun x ↦ h x + c) = fun x ↦ ringAt K i h x + c := by
  funext x
  rcases eq_or_ne x i with rfl | hx
  · rw [ringAt_same, ringAt_same]
    have h1 := raised_le_self K x (fun x ↦ h x + c)
    have h2 := raised_le_right K x (fun x ↦ h x + c)
    have h3 := raised_le_left K x (fun x ↦ h x + c)
    refine le_antisymm ?_ (le_raised ?_ ?_ ?_)
    · have h4 : raised K x (fun x ↦ h x + c) - c ≤ raised K x h :=
        le_raised (by linarith) (by linarith) (by linarith)
      linarith
    · linarith [raised_le_self K x h]
    · linarith [raised_le_right K x h]
    · linarith [raised_le_left K x h]
  · rw [ringAt_of_ne K hx, ringAt_of_ne K hx]

theorem ringAt_min (K : ℝ) (i : ℤ) (h g : ℤ → ℝ) :
    ringAt K i (h ⊓ g) = ringAt K i h ⊓ ringAt K i g := by
  refine le_antisymm (le_inf (ringAt_mono inf_le_left) (ringAt_mono inf_le_right)) fun x ↦ ?_
  rcases eq_or_ne x i with rfl | hx
  · rw [Pi.inf_apply, ringAt_same, ringAt_same, ringAt_same]
    have h1 : raised K x h ⊓ raised K x g ≤ raised K x h := inf_le_left
    have h2 : raised K x h ⊓ raised K x g ≤ raised K x g := inf_le_right
    refine le_raised ?_ ?_ ?_
    · rw [Pi.inf_apply, ← sub_le_iff_le_add]
      exact le_inf (by linarith [raised_le_self K x h]) (by linarith [raised_le_self K x g])
    · exact le_inf (h1.trans (raised_le_right K x h)) (h2.trans (raised_le_right K x g))
    · rw [Pi.inf_apply, ← sub_le_iff_le_add]
      exact le_inf (by linarith [raised_le_left K x h]) (by linarith [raised_le_left K x g])
  · rw [Pi.inf_apply, ringAt_of_ne K hx, ringAt_of_ne K hx, ringAt_of_ne K hx, Pi.inf_apply]

/-- The difference of two heights after a ring lies between the differences at the neighbours. -/
theorem raised_sub_le {c : ℝ} (h1 : h i - e i ≤ c) (h2 : h (i + 1) - e (i + 1) ≤ c)
    (h3 : h (i - 1) - e (i - 1) ≤ c) : raised K i h - raised K i e ≤ c := by
  have h4 : raised K i h - c ≤ raised K i e :=
    le_raised (by linarith [raised_le_self K i h]) (by linarith [raised_le_right K i h])
      (by linarith [raised_le_left K i h])
  linarith

/-- **The order of the steps is kept.** -/
theorem ringAt_sub_mono (hd : Monotone fun x ↦ h x - e x) (K : ℝ) (i : ℤ) :
    Monotone fun x ↦ ringAt K i h x - ringAt K i e x := by
  refine monotone_int_of_le_succ fun n ↦ ?_
  have h1 : h n - e n ≤ h (n + 1) - e (n + 1) := hd (by omega)
  rcases eq_or_ne n i with rfl | hn
  · have h2 : n + 1 ≠ n := by omega
    rw [ringAt_same, ringAt_same, ringAt_of_ne K h2, ringAt_of_ne K h2]
    exact raised_sub_le h1 le_rfl (hd (by omega))
  · rw [ringAt_of_ne K hn, ringAt_of_ne K hn]
    rcases eq_or_ne (n + 1) i with rfl | hn'
    · rw [ringAt_same, ringAt_same]
      have h3 : h n - e n ≤ h (n + 1 + 1) - e (n + 1 + 1) := hd (by omega)
      have h4 : h (n + 1 - 1) - e (n + 1 - 1) = h n - e n := by rw [add_sub_cancel_right]
      have h5 : raised K (n + 1) e - raised K (n + 1) h ≤ -(h n - e n) :=
        raised_sub_le (by linarith) (by linarith) (by linarith)
      linarith
    · rw [ringAt_of_ne K hn', ringAt_of_ne K hn']
      exact h1

theorem ringAt_concave {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (K : ℝ) (i : ℤ)
    (h g : ℤ → ℝ) :
    (fun x ↦ a * ringAt K i h x + b * ringAt K i g x) ≤ ringAt K i fun x ↦ a * h x + b * g x := by
  intro x
  rcases eq_or_ne x i with rfl | hx
  · change a * ringAt K x h x + b * ringAt K x g x ≤ _
    rw [ringAt_same, ringAt_same, ringAt_same]
    have h1 := mul_le_mul_of_nonneg_left (raised_le_self K x h) ha
    have h2 := mul_le_mul_of_nonneg_left (raised_le_right K x h) ha
    have h3 := mul_le_mul_of_nonneg_left (raised_le_left K x h) ha
    have h4 := mul_le_mul_of_nonneg_left (raised_le_self K x g) hb
    have h5 := mul_le_mul_of_nonneg_left (raised_le_right K x g) hb
    have h6 := mul_le_mul_of_nonneg_left (raised_le_left K x g) hb
    have h7 : a * K + b * K = K := by rw [← add_mul, hab, one_mul]
    exact le_raised (by linarith) (by linarith) (by linarith)
  · change a * ringAt K i h x + b * ringAt K i g x ≤ _
    rw [ringAt_of_ne K hx, ringAt_of_ne K hx, ringAt_of_ne K hx]

/-- A ring raises only its own height, and by at most one. -/
theorem ringAt_le (K : ℝ) (i : ℤ) (h : ℤ → ℝ) (x : ℤ) :
    ringAt K i h x ≤ h x + if i = x then 1 else 0 := by
  rcases eq_or_ne x i with rfl | hx
  · rw [ringAt_same, if_pos rfl]
    exact raised_le_self K x h
  · rw [ringAt_of_ne K hx, if_neg hx.symm, add_zero]

/-! ### A list of rings -/

/-- The heights after the rings in the list `l`, the head of the list first. -/
noncomputable def after (K : ℝ) (l : List ℤ) (h : ℤ → ℝ) : ℤ → ℝ :=
  l.foldl (fun g i ↦ ringAt K i g) h

theorem after_nil (K : ℝ) (h : ℤ → ℝ) : after K [] h = h :=
  rfl

theorem after_cons (K : ℝ) (i : ℤ) (l : List ℤ) (h : ℤ → ℝ) :
    after K (i :: l) h = after K l (ringAt K i h) :=
  rfl

theorem after_append (K : ℝ) (l l' : List ℤ) (h : ℤ → ℝ) :
    after K (l ++ l') h = after K l' (after K l h) :=
  List.foldl_append

theorem after_mono (l : List ℤ) (hg : h ≤ g) : after K l h ≤ after K l g := by
  induction l generalizing h g with
  | nil => exact hg
  | cons i l ih => exact ih (ringAt_mono hg)

theorem after_add_const (K : ℝ) (l : List ℤ) (h : ℤ → ℝ) (c : ℝ) :
    after K l (fun x ↦ h x + c) = fun x ↦ after K l h x + c := by
  induction l generalizing h with
  | nil => rfl
  | cons i l ih =>
    rw [after_cons, after_cons, ringAt_add_const]
    exact ih _

/-- **Rings commute with minima.** -/
theorem after_min (K : ℝ) (l : List ℤ) (h g : ℤ → ℝ) :
    after K l (h ⊓ g) = after K l h ⊓ after K l g := by
  induction l generalizing h g with
  | nil => rfl
  | cons i l ih =>
    rw [after_cons, after_cons, after_cons, ringAt_min]
    exact ih _ _

theorem after_sub_mono (hd : Monotone fun x ↦ h x - e x) (K : ℝ) (l : List ℤ) :
    Monotone fun x ↦ after K l h x - after K l e x := by
  induction l generalizing h e with
  | nil => exact hd
  | cons i l ih => exact ih (ringAt_sub_mono hd K i)

theorem after_concave {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (K : ℝ) (l : List ℤ)
    (h g : ℤ → ℝ) :
    (fun x ↦ a * after K l h x + b * after K l g x) ≤ after K l fun x ↦ a * h x + b * g x := by
  induction l generalizing h g with
  | nil => exact le_rfl
  | cons i l ih => exact (ih _ _).trans (after_mono l (ringAt_concave ha hb hab K i h g))

/-- The height at a place after some rings is a concave function of the heights before. -/
theorem concaveOn_after (K : ℝ) (l : List ℤ) (z : ℤ) :
    ConcaveOn ℝ Set.univ fun h : ℤ → ℝ ↦ after K l h z :=
  ⟨convex_univ, fun h _ g _ _ _ ha hb hab ↦ after_concave ha hb hab K l h g z⟩

/-- Two heights that differ by at most `c` do so for ever, if they see the same rings. -/
theorem abs_after_sub_le (l : List ℤ) {c : ℝ} (hc : ∀ x, |h x - g x| ≤ c) (x : ℤ) :
    |after K l h x - after K l g x| ≤ c := by
  have h1 : after K l h x ≤ after K l (fun x ↦ g x + c) x :=
    after_mono l (fun y ↦ by linarith [(abs_le.1 (hc y)).2]) x
  have h2 : after K l g x ≤ after K l (fun x ↦ h x + c) x :=
    after_mono l (fun y ↦ by linarith [(abs_le.1 (hc y)).1]) x
  rw [after_add_const] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem after_le (K : ℝ) (l : List ℤ) (h : ℤ → ℝ) (x : ℤ) :
    after K l h x ≤ h x + l.count x := by
  induction l generalizing h with
  | nil => simp [after_nil]
  | cons i l ih =>
    have h1 := ih (ringAt K i h)
    have h2 := ringAt_le K i h x
    have h3 : (((i :: l).count x : ℕ) : ℝ) = l.count x + if i = x then 1 else 0 := by
      rw [List.count_cons]
      by_cases hx : i = x <;> simp [hx]
    rw [after_cons, h3]
    linarith

/-! ### Admissible heights -/

/-- All steps lie between `0` and `K`: there are at most `K` particles at every place. -/
structure Admissible (K : ℝ) (h : ℤ → ℝ) : Prop where
  up : Monotone h
  room : Monotone fun x : ℤ ↦ K * x - h x

theorem ringAt_zero (hK : 0 ≤ K) (i : ℤ) : ringAt K i (fun _ ↦ 0) = fun _ ↦ 0 := by
  funext x
  rcases eq_or_ne x i with rfl | hx
  · rw [ringAt_same]
    exact le_antisymm (raised_le_right K x _) (le_raised (by norm_num) le_rfl (by linarith))
  · rw [ringAt_of_ne K hx]

theorem ringAt_full (hK : 0 ≤ K) (i : ℤ) :
    ringAt K i (fun x : ℤ ↦ K * (x : ℝ)) = fun x : ℤ ↦ K * (x : ℝ) := by
  funext x
  rcases eq_or_ne x i with rfl | hx
  · rw [ringAt_same]
    have h1 : K * ((x - 1 : ℤ) : ℝ) + K = K * x := by
      push_cast
      ring
    have h2 : K * ((x + 1 : ℤ) : ℝ) = K * x + K := by
      push_cast
      ring
    exact le_antisymm ((raised_le_left K x _).trans_eq h1)
      (le_raised (by linarith) (by rw [h2]; linarith) h1.ge)
  · rw [ringAt_of_ne K hx]

theorem Admissible.ringAt (hh : Admissible K h) (hK : 0 ≤ K) (i : ℤ) :
    Admissible K (ringAt K i h) := by
  constructor
  · have h1 : Monotone fun x ↦ h x - (fun _ : ℤ ↦ (0 : ℝ)) x := by
      simpa only [sub_zero] using hh.up
    have h2 := ringAt_sub_mono h1 K i
    rw [ringAt_zero hK] at h2
    simpa only [sub_zero] using h2
  · have h2 := ringAt_sub_mono (h := fun x : ℤ ↦ K * (x : ℝ)) hh.room K i
    rwa [ringAt_full hK] at h2

theorem Admissible.after (hh : Admissible K h) (hK : 0 ≤ K) (l : List ℤ) :
    Admissible K (after K l h) := by
  induction l generalizing h with
  | nil => exact hh
  | cons i l ih => exact ih (hh.ringAt hK i)

/-- A ring lowers no height. -/
theorem Admissible.le_ringAt (hh : Admissible K h) (i : ℤ) :
    h ≤ KExclusion.ringAt K i h := by
  intro x
  rcases eq_or_ne x i with rfl | hx
  · rw [ringAt_same]
    have h1 : K * ((x - 1 : ℤ) : ℝ) - h (x - 1) ≤ K * x - h x := hh.room (by omega)
    have h2 : K * ((x - 1 : ℤ) : ℝ) + K = K * x := by
      push_cast
      ring
    exact le_raised (by linarith) (hh.up (by omega)) (by linarith)
  · rw [ringAt_of_ne K hx]

/-- More rings give larger heights. -/
theorem Admissible.after_le_after (hK : 0 ≤ K) {l' l : List ℤ} (hl : l'.Sublist l) :
    ∀ {h g : ℤ → ℝ}, h ≤ g → Admissible K g → KExclusion.after K l' h ≤ KExclusion.after K l g := by
  induction hl with
  | slnil => exact fun hg _ ↦ hg
  | cons i _ ih => exact fun hg ha ↦ ih (hg.trans (ha.le_ringAt i)) (ha.ringAt hK i)
  | cons_cons i _ ih => exact fun hg ha ↦ ih (ringAt_mono hg) (ha.ringAt hK i)

end KExclusionFlux.KExclusion
