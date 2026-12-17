/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Contours
public import ColdIsingPlusStart.Ising.Stack

/-!
# Lowering a height function to zero, one site at a time

Let `a` be a surface over the base `ℤ^D`, given by its columns, and let `g` be a function on the
cells with finite support.  Put the column `v` of `a` at the height `g v`.  This file leads from
there back to `a` in small steps.  In each step at most one site changes.

A column comes down by one when, from below to above, each value is replaced by the one above it.
In the middle it is `slid`.  First the levels `K, …, 1` of the positive part of `g` are removed, the
highest first: a *sweep* lowers all columns with `g ≥ k`, one after the other, in the lexicographic
order of the cells.  For the negative part the sweeps that lead from `0` down to `g` are run
backwards.

* `exists_lowering`: the path, as a list of labels that depends on `g` only, not on `a`.  A label is
  a sweep, a cell and a height.
* `conf_site`, `conf_injective`: a step changes only the site named by its label, and `a` can be
  read off from the surface and the label.
* `area_conf_le`: on the way the surface has at most `2 * D * ∑ cross (a v)` plaquettes more than at
  the beginning.  The sum is over the swept cells in one slice.
* `moved_conf`: the surfaces on the way satisfy the hypothesis of `Ising/Pieces`.
* `cost_le_of_area`: from the number of plaquettes over the base to the cost of an interface.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Slide

open LinkedSets Contours Stack

variable {D : ℕ}

/-! ## 1. One column -/

section Column

theorem add_ne_iff : ∀ x y : ZMod 2, x + y ≠ 0 ↔ x ≠ y := by decide

theorem cast_add_one (k : ℕ) : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega

/-- The number of heights at which two columns differ. -/
noncomputable def gap (s t : ℤ → ZMod 2) : ℕ∞ :=
  {y : ℤ | s y ≠ t y}.encard

/-- The number of heights at which a column changes. -/
noncomputable def cross (s : ℤ → ZMod 2) : ℕ∞ :=
  {y : ℤ | s y ≠ s (y + 1)}.encard

/-- The regular column of height `t`. -/
def flat (t y : ℤ) : ZMod 2 :=
  if y < t then 1 else 0

/-- The column `s` at the height `m`, already lowered by one below `z`. -/
def slid (s : ℤ → ZMod 2) (m z y : ℤ) : ZMod 2 :=
  if y < z then s (y + 1 - m) else s (y - m)

theorem gap_comm (s t : ℤ → ZMod 2) : gap s t = gap t s := by
  have h : {y : ℤ | s y ≠ t y} = {y : ℤ | t y ≠ s y} := Set.ext fun y ↦ ne_comm
  exact congrArg Set.encard h

theorem gap_le (s t u : ℤ → ZMod 2) : gap s u ≤ gap s t + gap t u := by
  have h : {y : ℤ | s y ≠ u y} ⊆ {y : ℤ | s y ≠ t y} ∪ {y : ℤ | t y ≠ u y} := by
    intro y hy
    by_cases h' : s y = t y
    · exact Or.inr fun h'' ↦ hy (h'.trans h'')
    · exact Or.inl h'
  exact (Set.encard_le_encard h).trans (Set.encard_union_le _ _)

theorem gap_shift (s t : ℤ → ZMod 2) (m : ℤ) :
    gap (fun y ↦ s (y - m)) (fun y ↦ t (y - m)) = gap s t := by
  have hinj : Function.Injective fun y : ℤ ↦ y + m := fun y y' h ↦ by
    have h' : y + m = y' + m := h
    omega
  have h : {y : ℤ | s (y - m) ≠ t (y - m)} = (fun y : ℤ ↦ y + m) '' {y : ℤ | s y ≠ t y} := by
    refine Set.ext fun y ↦ ⟨fun h ↦ ⟨y - m, h, sub_add_cancel y m⟩, ?_⟩
    rintro ⟨z, hz, e⟩
    have e' : y - m = z := by
      have e'' : z + m = y := e
      omega
    change s (y - m) ≠ t (y - m)
    rw [e']
    exact hz
  change {y : ℤ | s (y - m) ≠ t (y - m)}.encard = {y : ℤ | s y ≠ t y}.encard
  rw [h]
  exact hinj.encard_image _

/-- Places at which two columns differ, sent to different places at which `s` changes. -/
theorem gap_le_cross {s u w : ℤ → ZMod 2} (m : ℤ)
    (h : ∀ y, u y ≠ w y → s (y - m) ≠ s (y - m + 1)) : gap u w ≤ cross s := by
  refine Set.encard_le_encard_of_injOn (f := fun y : ℤ ↦ y - m) (fun y hy ↦ h y hy) ?_
  intro y _ y' _ e
  have e' : y - m = y' - m := e
  omega

theorem gap_slid_up (s : ℤ → ZMod 2) (m z : ℤ) :
    gap (slid s m z) (fun y ↦ s (y - m)) ≤ cross s := by
  refine gap_le_cross m fun y hy h ↦ hy (?_ : slid s m z y = s (y - m))
  unfold slid
  by_cases hz : y < z
  · rw [ite_eq_left hz, h]
    exact congrArg s (by ring)
  · rw [ite_eq_right hz]

theorem gap_slid_down (s : ℤ → ZMod 2) (m z : ℤ) :
    gap (slid s m z) (fun y ↦ s (y - (m - 1))) ≤ cross s := by
  refine gap_le_cross m fun y hy h ↦ hy (?_ : slid s m z y = s (y - (m - 1)))
  unfold slid
  by_cases hz : y < z
  · rw [ite_eq_left hz]
    exact congrArg s (by ring)
  · rw [ite_eq_right hz, h]
    exact congrArg s (by ring)

theorem gap_step (s : ℤ → ZMod 2) (m : ℤ) :
    gap (fun y ↦ s (y - (m - 1))) (fun y ↦ s (y - m)) ≤ cross s := by
  refine gap_le_cross m fun y hy h ↦ hy (?_ : s (y - (m - 1)) = s (y - m))
  rw [h]
  exact congrArg s (by ring)

/-- A column that is lowered in part does not change more often than before. -/
theorem cross_slid_le (s : ℤ → ZMod 2) (m z : ℤ) : cross (slid s m z) ≤ cross s := by
  have hz : ∀ y, slid s m z y ≠ slid s m z (y + 1) → y + 1 ≠ z := by
    intro y hy e
    refine hy ?_
    unfold slid
    rw [ite_eq_left (by omega : y < z), ite_eq_right (by omega : ¬ y + 1 < z)]
  refine Set.encard_le_encard_of_injOn (f := fun y : ℤ ↦ if y < z then y + 1 - m else y - m)
    (fun y hy ↦ ?_) ?_
  · have h₁ : slid s m z y ≠ slid s m z (y + 1) := hy
    have h₂ := hz y h₁
    change s (if y < z then y + 1 - m else y - m) ≠ s ((if y < z then y + 1 - m else y - m) + 1)
    unfold slid at h₁
    by_cases h : y < z
    · have e : y + 1 - m + 1 = y + 1 + 1 - m := by ring
      rw [ite_eq_left h, ite_eq_left (by omega : y + 1 < z)] at h₁
      rw [ite_eq_left h, e]
      exact h₁
    · have e : y - m + 1 = y + 1 - m := by ring
      rw [ite_eq_right h, ite_eq_right (by omega : ¬ y + 1 < z)] at h₁
      rw [ite_eq_right h, e]
      exact h₁
  · intro y hy y' hy' e
    have h₂ := hz y hy
    have h₂' := hz y' hy'
    have e' : (if y < z then y + 1 - m else y - m) = if y' < z then y' + 1 - m else y' - m := e
    by_cases h : y < z
    · by_cases h' : y' < z
      · rw [ite_eq_left h, ite_eq_left h'] at e'
        omega
      · rw [ite_eq_left h, ite_eq_right h'] at e'
        omega
    · by_cases h' : y' < z
      · rw [ite_eq_right h, ite_eq_left h'] at e'
        omega
      · rw [ite_eq_right h, ite_eq_right h'] at e'
        omega

theorem cross_shift_le (s : ℤ → ZMod 2) (m : ℤ) : cross (fun y ↦ s (y - m)) ≤ cross s := by
  have h₀ : gap (fun y ↦ s (y - m)) (fun y ↦ s (y + 1 - m)) ≤ cross s := by
    refine gap_le_cross m fun y hy h ↦ hy (?_ : s (y - m) = s (y + 1 - m))
    rw [h]
    exact congrArg s (by ring)
  exact h₀

theorem cross_shift (s : ℤ → ZMod 2) (m : ℤ) : cross (fun y ↦ s (y - m)) = cross s := by
  refine le_antisymm (cross_shift_le s m) ?_
  have h : cross (fun y ↦ s (y - -m - m)) ≤ cross (fun y ↦ s (y - m)) :=
    cross_shift_le (fun y ↦ s (y - m)) (-m)
  have e : (fun y ↦ s (y - -m - m)) = s := by
    funext y
    exact congrArg s (by ring)
  exact (congrArg cross e).symm.le.trans h

theorem flat_shift (t m : ℤ) : (fun y ↦ flat t (y - m)) = flat (t + m) := by
  refine funext fun y ↦ (?_ : flat t (y - m) = flat (t + m) y)
  unfold flat
  by_cases h : y - m < t
  · rw [ite_eq_left h, ite_eq_left (by omega : y < t + m)]
  · rw [ite_eq_right h, ite_eq_right (by omega : ¬ y < t + m)]

/-- A regular column stays regular while it is lowered. -/
theorem slid_flat (t m z : ℤ) :
    ∃ p : ℤ, (p = m ∨ p = m - 1) ∧ slid (flat t) m z = flat (t + p) := by
  by_cases hz : z < t + m
  · refine ⟨m, Or.inl rfl, funext fun y ↦ ?_⟩
    unfold slid flat
    by_cases h : y < z
    · rw [ite_eq_left h, ite_eq_left (by omega : y + 1 - m < t), ite_eq_left (by omega : y < t + m)]
    · rw [ite_eq_right h]
      by_cases h' : y - m < t
      · rw [ite_eq_left h', ite_eq_left (by omega : y < t + m)]
      · rw [ite_eq_right h', ite_eq_right (by omega : ¬ y < t + m)]
  · refine ⟨m - 1, Or.inr rfl, funext fun y ↦ ?_⟩
    unfold slid flat
    by_cases h : y < z
    · rw [ite_eq_left h]
      by_cases h' : y + 1 - m < t
      · rw [ite_eq_left h', ite_eq_left (by omega : y < t + (m - 1))]
      · rw [ite_eq_right h', ite_eq_right (by omega : ¬ y < t + (m - 1))]
    · rw [ite_eq_right h, ite_eq_right (by omega : ¬ y - m < t), ite_eq_right (by omega : ¬ y < t + (m - 1))]

theorem gap_flat (p q : ℤ) : gap (flat p) (flat q) = ((max p q - min p q).toNat : ℕ) := by
  have h : {y : ℤ | flat p y ≠ flat q y} =
      ((Finset.Ico (min p q) (max p q) : Finset ℤ) : Set ℤ) := by
    refine Set.ext fun y ↦ ?_
    rw [Finset.mem_coe, Finset.mem_Ico]
    change flat p y ≠ flat q y ↔ _
    unfold flat
    by_cases h₁ : y < p
    · by_cases h₂ : y < q
      · rw [ite_eq_left h₁, ite_eq_left h₂]
        refine ⟨fun h ↦ absurd rfl h, fun h ↦ ?_⟩
        exfalso
        omega
      · rw [ite_eq_left h₁, ite_eq_right h₂]
        exact ⟨fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ one_ne⟩
    · by_cases h₂ : y < q
      · rw [ite_eq_right h₁, ite_eq_left h₂]
        exact ⟨fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ one_ne.symm⟩
      · rw [ite_eq_right h₁, ite_eq_right h₂]
        refine ⟨fun h ↦ absurd rfl h, fun h ↦ ?_⟩
        exfalso
        omega
  change {y : ℤ | flat p y ≠ flat q y}.encard = _
  rw [h, Set.encard_coe_eq_coe_finsetCard, Int.card_Ico]

theorem gap_flat_le {p q p' q' : ℤ} (h : |p - q| ≤ |p' - q'|) :
    gap (flat p) (flat q) ≤ gap (flat p') (flat q') := by
  rw [gap_flat, gap_flat]
  refine ENat.coe_le_coe.2 (Int.toNat_le_toNat ?_)
  have h₁ : |p - q| = max p q - min p q := by
    rcases le_total p q with h' | h'
    · rw [max_eq_right h', min_eq_left h', abs_of_nonpos (by omega : p - q ≤ 0)]
      ring
    · rw [max_eq_left h', min_eq_right h', abs_of_nonneg (by omega : 0 ≤ p - q)]
  have h₂ : |p' - q'| = max p' q' - min p' q' := by
    rcases le_total p' q' with h' | h'
    · rw [max_eq_right h', min_eq_left h', abs_of_nonpos (by omega : p' - q' ≤ 0)]
      ring
    · rw [max_eq_left h', min_eq_right h', abs_of_nonneg (by omega : 0 ≤ p' - q')]
  rwa [h₁, h₂] at h

end Column

/-! ## 2. The number of plaquettes in the middle of a sweep -/

section Area

/-- The surface in which the column `v` of `a` stands at the height `h v`. -/
def raised (a : Site D → ℤ → ZMod 2) (h : Site D → ℤ) (v : Site D) (y : ℤ) : ZMod 2 :=
  a v (y - h v)

/-- The number of plaquettes over the cells of `Q` and over their faces in the positive
directions. -/
noncomputable def area (Q : Finset (Site D)) (t : Site D → ℤ → ZMod 2) : ℕ∞ :=
  ∑ u ∈ Q, (cross (t u) + ∑ i : Fin D, gap (t u) (t (u + (Pi.single i 1 : Site D))))

theorem state_self (a : Site D → ℤ → ZMod 2) (h : Site D → ℤ) (x₀ : Site D) (z₀ : ℤ) :
    state a h x₀ z₀ x₀ = slid (a x₀) (h x₀) z₀ := by
  funext y
  unfold state slid
  by_cases hy : y < z₀
  · have h' : x₀ = x₀ ∧ y < z₀ := ⟨rfl, hy⟩
    rw [ite_eq_left hy, ite_eq_left h']
  · have h' : ¬ (x₀ = x₀ ∧ y < z₀) := fun h ↦ hy h.2
    rw [ite_eq_right hy, ite_eq_right h']

theorem state_other (a : Site D → ℤ → ZMod 2) (h : Site D → ℤ) {x₀ v : Site D} (z₀ : ℤ)
    (hv : v ≠ x₀) : state a h x₀ z₀ v = fun y ↦ a v (y - h v) := by
  funext y
  have h' : ¬ (v = x₀ ∧ y < z₀) := fun h ↦ hv h.1
  unfold state
  rw [ite_eq_right h']

theorem cross_state_le (a : Site D → ℤ → ZMod 2) (h : Site D → ℤ) (x₀ : Site D) (z₀ : ℤ)
    (v : Site D) : cross (state a h x₀ z₀ v) ≤ cross (a v) := by
  by_cases hv : v = x₀
  · rw [hv, state_self]
    exact cross_slid_le _ _ _
  · rw [state_other a h z₀ hv]
    exact cross_shift_le _ _

/-- The heights of a sweep: before it the columns stand at `γ`, and it lowers those in `R` by one.
Those in `R'` have come down, the column `x₀` is on its way, and the others wait.  The order is that
of the coordinate `c`, up to the order inside of a slice. -/
structure Sweep (R R' : Set (Site D)) (g γ h : Site D → ℤ) (x₀ : Site D) (c : Fin D) : Prop where
  same : ∀ v w, g v = g w → γ v = γ w ∧ (v ∈ R ↔ w ∈ R)
  jump : ∀ v w p q, g v ≠ g w → (p = γ v ∨ v ∈ R ∧ p = γ v - 1) → (q = γ w ∨ w ∈ R ∧ q = γ w - 1) →
    |p - q| ≤ |g v - g w|
  fallen : ∀ v ∈ R', v ∈ R ∧ v c ≤ x₀ c ∧ h v = γ v - 1
  waiting : ∀ v, v ∉ R' → h v = γ v ∧ (v ∈ R → x₀ c ≤ v c)
  mem : x₀ ∈ R
  notMem : x₀ ∉ R'

theorem Sweep.height {R R' : Set (Site D)} {g γ h : Site D → ℤ} {x₀ : Site D} {c : Fin D}
    (H : Sweep R R' g γ h x₀ c) (v : Site D) : h v = γ v ∨ v ∈ R ∧ h v = γ v - 1 := by
  by_cases hv : v ∈ R'
  · exact Or.inr ⟨(H.fallen v hv).1, (H.fallen v hv).2.2⟩
  · exact Or.inl (H.waiting v hv).1

open scoped Classical in
/-- What a column of the slice can add at one of its faces. -/
noncomputable def extra (a : Site D → ℤ → ZMod 2) (J : Finset (Site D)) (v : Site D) : ℕ∞ :=
  if v ∈ J then cross (a v) else 0

variable {R R' C : Set (Site D)} {g γ h : Site D → ℤ} {x₀ : Site D} {c : Fin D}
  {a : Site D → ℤ → ZMod 2} {J : Finset (Site D)}

/-- Next to the column that is on its way, if both columns belong to the same height of `g`. -/
theorem gap_state_self (H : Sweep R R' g γ h x₀ c) (hJ : ∀ v ∈ R, v c = x₀ c → v ∈ J) (z₀ : ℤ)
    {u : Site D} (hu : u ≠ x₀) (hg : g x₀ = g u) :
    gap (state a h x₀ z₀ x₀) (state a h x₀ z₀ u) ≤ gap (a x₀) (a u) + extra a J x₀ := by
  have h₁ := (H.waiting x₀ H.notMem).1
  have h₂ := (H.same x₀ u hg).1
  have hx : extra a J x₀ = cross (a x₀) := ite_eq_left (hJ x₀ H.mem rfl)
  rw [state_self, state_other a h z₀ hu, hx, add_comm]
  refine (gap_le _ (fun y ↦ a x₀ (y - h u)) _).trans
    (add_le_add ?_ (gap_shift (a x₀) (a u) (h u)).le)
  rcases H.height u with h₃ | ⟨_, h₃⟩
  · rw [h₃, ← h₂, ← h₁]
    exact gap_slid_up (a x₀) (h x₀) z₀
  · rw [h₃, ← h₂, ← h₁]
    exact gap_slid_down (a x₀) (h x₀) z₀

/-- **One face.**  In the middle of a sweep there are not many more plaquettes over a face than at
the beginning, where all columns stand at the heights `g`. -/
theorem gap_state_le (H : Sweep R R' g γ h x₀ c) (hJ : ∀ v ∈ R, v c = x₀ c → v ∈ J) (z₀ T : ℤ)
    (hC : ∀ v ∈ C, a v = flat T) {u u' : Site D} (hne : u ≠ u')
    (hstep : u c ≤ u' c ∧ u' c ≤ u c + 1) (hflat : g u ≠ g u' → u ∈ C ∧ u' ∈ C) :
    gap (state a h x₀ z₀ u) (state a h x₀ z₀ u') ≤
      gap (raised a g u) (raised a g u') + (extra a J u + extra a J u') := by
  by_cases hg : g u = g u'
  · have h₀ : gap (raised a g u) (raised a g u') = gap (a u) (a u') := by
      change gap (fun y ↦ a u (y - g u)) (fun y ↦ a u' (y - g u')) = _
      rw [← hg]
      exact gap_shift (a u) (a u') (g u)
    rw [h₀]
    by_cases hu : u = x₀
    · have h₁ : u' ≠ x₀ := fun e ↦ hne (hu.trans e.symm)
      have h₂ := gap_state_self (a := a) H hJ z₀ h₁ (by rw [← hu]; exact hg)
      rw [hu]
      exact h₂.trans (add_le_add le_rfl le_self_add)
    by_cases hu' : u' = x₀
    · have h₂ := gap_state_self (a := a) H hJ z₀ hu (by rw [← hu']; exact hg.symm)
      rw [hu', gap_comm, gap_comm (a u)]
      exact h₂.trans (add_le_add le_rfl le_add_self)
    -- both columns are at rest
    rw [state_other a h z₀ hu, state_other a h z₀ hu']
    have hγ := H.same u u' hg
    have hstep₁ : ∀ s : ℤ → ZMod 2, ∀ m : ℤ,
        gap (fun y ↦ s (y - m)) (fun y ↦ s (y - (m - 1))) ≤ cross s := fun s m ↦ by
      rw [gap_comm]
      exact gap_step s m
    by_cases h₁ : u ∈ R'
    · have h₁' := H.fallen u h₁
      by_cases h₂ : u' ∈ R'
      · rw [h₁'.2.2, (H.fallen u' h₂).2.2, hγ.1]
        exact (gap_shift (a u) (a u') (γ u' - 1)).le.trans le_self_add
      · have h₂' := H.waiting u' h₂
        have h₃ := h₂'.2 (hγ.2.1 h₁'.1)
        have h₄ := h₁'.2.1
        rw [h₁'.2.2, h₂'.1, ← hγ.1]
        by_cases h₅ : u c = x₀ c
        · have hx : extra a J u = cross (a u) := ite_eq_left (hJ u h₁'.1 h₅)
          rw [hx, add_comm]
          refine (gap_le _ (fun y ↦ a u (y - γ u)) _).trans
            (add_le_add ((gap_step (a u) (γ u)).trans le_self_add)
              (gap_shift (a u) (a u') (γ u)).le)
        · have hx : extra a J u' = cross (a u') :=
            ite_eq_left (hJ u' (hγ.2.1 h₁'.1) (by omega))
          rw [hx]
          refine (gap_le _ (fun y ↦ a u' (y - (γ u - 1))) _).trans
            (add_le_add (gap_shift (a u) (a u') (γ u - 1)).le
              ((gap_step (a u') (γ u)).trans le_add_self))
    · have h₁' := H.waiting u h₁
      by_cases h₂ : u' ∈ R'
      · have h₂' := H.fallen u' h₂
        have h₃ := h₁'.2 (hγ.2.2 h₂'.1)
        have h₄ := h₂'.2.1
        rw [h₁'.1, h₂'.2.2, ← hγ.1]
        by_cases h₅ : u c = x₀ c
        · have hx : extra a J u = cross (a u) := ite_eq_left (hJ u (hγ.2.2 h₂'.1) h₅)
          rw [hx, add_comm]
          refine (gap_le _ (fun y ↦ a u (y - (γ u - 1))) _).trans
            (add_le_add ((hstep₁ (a u) (γ u)).trans le_self_add)
              (gap_shift (a u) (a u') (γ u - 1)).le)
        · have hx : extra a J u' = cross (a u') := ite_eq_left (hJ u' h₂'.1 (by omega))
          rw [hx]
          refine (gap_le _ (fun y ↦ a u' (y - γ u)) _).trans
            (add_le_add (gap_shift (a u) (a u') (γ u)).le
              ((hstep₁ (a u') (γ u)).trans le_add_self))
      · rw [h₁'.1, (H.waiting u' h₂).1, hγ.1]
        exact (gap_shift (a u) (a u') (γ u')).le.trans le_self_add
  · -- both columns are regular
    obtain ⟨hu, hu'⟩ := hflat hg
    have hreg : ∀ v ∈ C, ∃ p : ℤ, (p = γ v ∨ v ∈ R ∧ p = γ v - 1) ∧
        state a h x₀ z₀ v = flat (T + p) := by
      intro v hv
      by_cases e : v = x₀
      · obtain ⟨p, hp, hp'⟩ := slid_flat T (h x₀) z₀
        rw [(H.waiting x₀ H.notMem).1] at hp
        refine ⟨p, ?_, ?_⟩
        · rw [e]
          exact hp.imp_right fun h' ↦ ⟨H.mem, h'⟩
        · rw [e, state_self, ← hp', hC x₀ (by rw [← e]; exact hv)]
      · refine ⟨h v, H.height v, ?_⟩
        rw [state_other a h z₀ e, hC v hv]
        exact flat_shift T (h v)
    have hraised : ∀ v ∈ C, raised a g v = flat (T + g v) := by
      intro v hv
      change (fun y ↦ a v (y - g v)) = _
      rw [hC v hv]
      exact flat_shift T (g v)
    obtain ⟨p, hp, hp'⟩ := hreg u hu
    obtain ⟨q, hq, hq'⟩ := hreg u' hu'
    rw [hp', hq', hraised u hu, hraised u' hu']
    refine (gap_flat_le ?_).trans le_self_add
    have h₁ := H.jump u u' p q hg hp hq
    have e₁ : T + p - (T + q) = p - q := by ring
    have e₂ : T + g u - (T + g u') = g u - g u' := by ring
    rw [e₁, e₂]
    exact h₁

theorem sum_extra_le (a : Site D → ℤ → ZMod 2) (J Q : Finset (Site D)) (e : Site D) :
    ∑ u ∈ Q, extra a J (u + e) ≤ ∑ v ∈ J, cross (a v) := by
  classical
  have h₁ : ∑ v ∈ Q.image (fun u ↦ u + e), extra a J v = ∑ u ∈ Q, extra a J (u + e) :=
    Finset.sum_image fun u _ u' _ h ↦ add_right_cancel h
  have h₂ : ∀ S : Finset (Site D), ∑ v ∈ S, extra a J v = ∑ v ∈ S.filter (· ∈ J), cross (a v) := by
    intro S
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    unfold extra
    by_cases hv : v ∈ J
    · exact (ite_eq_left hv).trans (ite_eq_left hv).symm
    · exact (ite_eq_right hv).trans (ite_eq_right hv).symm
  rw [← h₁, h₂]
  exact Finset.sum_le_sum_of_subset fun v hv ↦ (Finset.mem_filter.1 hv).2

/-- **The whole surface.**  In the middle of a sweep there are at most `2 * D * ∑ cross (a v)`
plaquettes more than at the beginning.  The sum is over the slice of the column that is on its
way. -/
theorem area_state_le (H : Sweep R R' g γ h x₀ c) (hJ : ∀ v ∈ R, v c = x₀ c → v ∈ J) (z₀ T : ℤ)
    (hC : ∀ v ∈ C, a v = flat T)
    (hflat : ∀ (u : Site D) (i : Fin D), g u ≠ g (u + (Pi.single i 1 : Site D)) →
      u ∈ C ∧ u + (Pi.single i 1 : Site D) ∈ C) (Q : Finset (Site D)) :
    area Q (state a h x₀ z₀) ≤ area Q (raised a g) + 2 * D * ∑ v ∈ J, cross (a v) := by
  have hface : ∀ (u : Site D) (i : Fin D), gap (state a h x₀ z₀ u)
      (state a h x₀ z₀ (u + (Pi.single i 1 : Site D))) ≤
        gap (raised a g u) (raised a g (u + (Pi.single i 1 : Site D))) +
          (extra a J u + extra a J (u + (Pi.single i 1 : Site D))) := by
    intro u i
    refine gap_state_le H hJ z₀ T hC (fun e ↦ ?_) ?_ (hflat u i)
    · have h₁ : u i = u i + (Pi.single i 1 : Site D) i := congrFun e i
      rw [Pi.single_eq_same] at h₁
      omega
    · have h₁ := step_le i c
      rw [Pi.add_apply]
      constructor <;> omega
  have h₁ : area Q (state a h x₀ z₀) ≤ ∑ u ∈ Q, ((cross (raised a g u) +
      ∑ i : Fin D, gap (raised a g u) (raised a g (u + (Pi.single i 1 : Site D)))) +
        ∑ i : Fin D, (extra a J u + extra a J (u + (Pi.single i 1 : Site D)))) := by
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [add_assoc, ← Finset.sum_add_distrib]
    refine add_le_add ?_ (Finset.sum_le_sum fun i _ ↦ hface u i)
    exact (cross_state_le a h x₀ z₀ u).trans (cross_shift (a u) (g u)).symm.le
  refine h₁.trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add le_rfl ?_
  rw [Finset.sum_comm]
  have h₂ : ∀ i ∈ (Finset.univ : Finset (Fin D)),
      ∑ u ∈ Q, (extra a J u + extra a J (u + (Pi.single i 1 : Site D))) ≤
        ∑ v ∈ J, cross (a v) + ∑ v ∈ J, cross (a v) := by
    intro i _
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ (sum_extra_le a J Q _)
    have h₃ := sum_extra_le a J Q 0
    have h₄ : ∑ u ∈ Q, extra a J (u + 0) = ∑ u ∈ Q, extra a J u :=
      Finset.sum_congr rfl fun u _ ↦ by rw [add_zero]
    rwa [h₄] at h₃
  refine (Finset.sum_le_card_nsmul _ _ _ h₂).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Area

section Move

/-- **The surfaces in the middle of a sweep arise from the interface by moving the sites inside
their columns.**  Around each vertex either all cells belong to `C`, or none belongs to `X` and the
height `g` of the group is constant.  Outside `X` the interface `s` consists of the columns of `a`
at the heights `g`.  The set `R` is swept in the order of the coordinate `c`: the columns in `R'`
have come down by one from the heights `γ`, the column `x₀` is on its way, and the others wait.
Then `K` can be the set of the cells next to the slice of `R` that contains `x₀`. -/
theorem moved_state {C X R R' : Set (Site D)} {s a : Site D → ℤ → ZMod 2} {g γ h : Site D → ℤ}
    {x₀ : Site D} (z₀ : ℤ) (c : Fin D)
    (hg : ∀ u, (∀ v, Around u v → v ∈ C) ∨ (∀ v, Around u v → v ∉ X) ∧
      ∀ v w, Around u v → Around u w → g v = g w)
    (hs : ∀ v, v ∉ X → ∀ z, s v z = a v (z - g v))
    (hγ : ∀ v w, g v = g w → γ v = γ w ∧ (v ∈ R ↔ w ∈ R))
    (hbound : ∃ M : ℤ, ∀ v, |γ v - g v| ≤ M)
    (hdone : ∀ v ∈ R', v ∈ R ∧ v c ≤ x₀ c ∧ h v = γ v - 1)
    (hwait : ∀ v, v ∉ R' → h v = γ v ∧ (v ∈ R → x₀ c ≤ v c)) (hx₀ : x₀ ∈ R) (hx₀' : x₀ ∉ R') :
    Moved C {v | ∃ w ∈ R, w c = x₀ c ∧ ∀ j, |v j - w j| ≤ 1} s (state a h x₀ z₀)
      fun v z ↦ if v = x₀ ∧ z - g v + h v < z₀ then z - g v + h v - 1 else z - g v + h v := by
  have hh : ∀ v, h v = γ v ∨ h v = γ v - 1 := by
    intro v
    by_cases hv : v ∈ R'
    · exact Or.inr (hdone v hv).2.2
    · exact Or.inl (hwait v hv).1
  refine ⟨?_, fun v y ↦ (?_ :
    (∃ z, (if v = x₀ ∧ z - g v + h v < z₀ then z - g v + h v - 1 else z - g v + h v) = y) ∨
      state a h x₀ z₀ v y = state a h x₀ z₀ v (y + 1) ∧
        ∃ z, (if v = x₀ ∧ z - g v + h v < z₀ then z - g v + h v - 1 else z - g v + h v) = y + 1),
    fun u ↦ ?_⟩
  · obtain ⟨M, hM⟩ := hbound
    refine ⟨M + 2, fun v z ↦ (?_ :
      |(if v = x₀ ∧ z - g v + h v < z₀ then z - g v + h v - 1 else z - g v + h v) - z| ≤ M + 2)⟩
    have h₁ := abs_le.1 (hM v)
    have h₂ := hh v
    rw [abs_le]
    split_ifs
    · constructor <;> omega
    · constructor <;> omega
  · by_cases h₁ : v = x₀ ∧ y < z₀
    · by_cases h₂ : y + 1 < z₀
      · refine Or.inl ⟨y + 1 + g v - h v, ?_⟩
        have h₃ : v = x₀ ∧ y + 1 + g v - h v - g v + h v < z₀ := ⟨h₁.1, by omega⟩
        rw [ite_eq_left h₃]
        omega
      · refine Or.inr ⟨?_, y + 1 + g v - h v, ?_⟩
        · have h₃ : ¬ (v = x₀ ∧ y + 1 < z₀) := fun h' ↦ h₂ h'.2
          unfold state
          rw [ite_eq_left h₁, ite_eq_right h₃]
        · have h₃ : ¬ (v = x₀ ∧ y + 1 + g v - h v - g v + h v < z₀) := by
            intro h'
            have h₄ := h'.2
            omega
          rw [ite_eq_right h₃]
          omega
    · refine Or.inl ⟨y + g v - h v, ?_⟩
      have h₃ : ¬ (v = x₀ ∧ y + g v - h v - g v + h v < z₀) := by
        intro h'
        have h₄ := h'.2
        exact h₁ ⟨h'.1, by omega⟩
      rw [ite_eq_right h₃]
      omega
  · rcases hg u with hC | ⟨hX, hconst⟩
    · exact Or.inl hC
    refine Or.inr ⟨fun v hv z ↦ (hs v (hX v hv) z).trans (?_ :
      a v (z - g v) = state a h x₀ z₀ v
        (if v = x₀ ∧ z - g v + h v < z₀ then z - g v + h v - 1 else z - g v + h v)), ?_⟩
    · -- the same spin
      by_cases h₁ : v = x₀ ∧ z - g v + h v < z₀
      · have h₀ := h₁.2
        have h₂ : v = x₀ ∧ z - g v + h v - 1 < z₀ := ⟨h₁.1, by omega⟩
        have e : z - g v + h v - 1 + 1 - h v = z - g v := by ring
        rw [ite_eq_left h₁]
        unfold state
        rw [ite_eq_left h₂, e]
      · have e : z - g v + h v - h v = z - g v := by ring
        rw [ite_eq_right h₁]
        unfold state
        rw [ite_eq_right h₁, e]
    · by_cases hslice : ∃ w, Around u w ∧ w ∈ R ∧ w c = x₀ c
      · -- next to the slice
        obtain ⟨w, hw, hwR, hwc⟩ := hslice
        refine ⟨γ w - g w, Or.inr ⟨fun v hv ↦ ⟨w, hwR, hwc, fun j ↦ ?_⟩, fun v hv z ↦ (?_ :
          z + (γ w - g w) - 1 ≤
              (if v = x₀ ∧ z - g v + h v < z₀ then z - g v + h v - 1 else z - g v + h v) ∧
            (if v = x₀ ∧ z - g v + h v < z₀ then z - g v + h v - 1 else z - g v + h v) ≤
              z + (γ w - g w) + 1)⟩⟩
        · have h₁ := hv j
          have h₂ := hw j
          rw [abs_le]
          constructor <;> omega
        · have h₁ := hconst v w hv hw
          have h₂ := (hγ v w h₁).1
          by_cases h₃ : v = x₀ ∧ z - g v + h v < z₀
          · have h₄ : v ∉ R' := by
              rw [h₃.1]
              exact hx₀'
            have h₅ := (hwait v h₄).1
            rw [ite_eq_left h₃]
            constructor <;> omega
          · have h₅ := hh v
            rw [ite_eq_right h₃]
            constructor <;> omega
      · -- away from the slice all columns around the vertex have come down, or none has
        have hself : Around u u := fun j ↦ ⟨le_rfl, by omega⟩
        have hall : ∀ v, Around u v → h v = h u := by
          intro v hv
          have h₁ := hγ v u (hconst v u hv hself)
          have hcv := hv c
          by_cases hvR : v ∈ R'
          · by_cases huR : u ∈ R'
            · rw [(hdone v hvR).2.2, (hdone u huR).2.2, h₁.1]
            · exfalso
              have h₂ := hdone v hvR
              have h₃ := (hwait u huR).2 (h₁.2.1 h₂.1)
              have h₄ := h₂.2.1
              exact hslice ⟨v, hv, h₂.1, by omega⟩
          · by_cases huR : u ∈ R'
            · exfalso
              have h₂ := hdone u huR
              have h₃ := (hwait v hvR).2 (h₁.2.2 h₂.1)
              have h₅ := h₂.2.1
              by_cases h₄ : u c = x₀ c
              · exact hslice ⟨u, hself, h₂.1, h₄⟩
              · exact hslice ⟨v, hv, h₁.2.2 h₂.1, by omega⟩
            · rw [(hwait v hvR).1, (hwait u huR).1, h₁.1]
        refine ⟨h u - g u, Or.inl fun v hv z ↦ (?_ :
          (if v = x₀ ∧ z - g v + h v < z₀ then z - g v + h v - 1 else z - g v + h v) =
            z + (h u - g u))⟩
        have h₁ : ¬ (v = x₀ ∧ z - g v + h v < z₀) := by
          intro h'
          refine hslice ⟨v, hv, ?_, ?_⟩
          · rw [h'.1]
            exact hx₀
          · rw [h'.1]
        rw [ite_eq_right h₁, hall v hv, hconst v u hv hself]
        ring

end Move

/-! ## 3. From the number of plaquettes over the base to the cost -/

section Cost

/-- The heights of the plaquettes in the direction `k` over the cell `u`. -/
def fibre (t : Site D → ℤ → ZMod 2) (p : Site D × Fin (D + 1)) : Set ℤ :=
  {z | bd (stack t) (up p.1 z, p.2) ≠ 0}

theorem area_eq (Q : Finset (Site D)) (t : Site D → ℤ → ZMod 2) :
    area Q t = ∑ p ∈ Q ×ˢ (Finset.univ : Finset (Fin (D + 1))), (fibre t p).encard := by
  unfold area
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have h₁ : cross (t u) = (fibre t (u, 0)).encard := by
    refine congrArg Set.encard (Set.ext fun z ↦ ?_)
    change t u z ≠ t u (z + 1) ↔
      stack t (up u z) + stack t (up u z + (Pi.single 0 1 : Site (D + 1))) ≠ 0
    rw [up_vert]
    exact (add_ne_iff _ _).symm
  have h₂ : ∀ i : Fin D,
      gap (t u) (t (u + (Pi.single i 1 : Site D))) = (fibre t (u, i.succ)).encard := by
    intro i
    refine congrArg Set.encard (Set.ext fun z ↦ ?_)
    change t u z ≠ t (u + (Pi.single i 1 : Site D)) z ↔
      stack t (up u z) + stack t (up u z + (Pi.single i.succ 1 : Site (D + 1))) ≠ 0
    rw [up_hor]
    exact (add_ne_iff _ _).symm
  rw [Fin.sum_univ_succ, h₁, Finset.sum_congr rfl fun i _ ↦ h₂ i]

/-- The part of a surface that touches `Λ`, sorted by the pieces of the base. -/
theorem card_touching_eq {Λ : Finset (Site (D + 1))} {Q : Finset (Site D)}
    (hQ : ∀ b ∈ touching Λ, Fin.tail b.1 ∈ Q) (t : Site D → ℤ → ZMod 2) :
    ((((touching Λ).filter fun b ↦ bd (stack t) b ≠ 0).card : ℕ) : ℕ∞) =
      ∑ p ∈ Q ×ˢ (Finset.univ : Finset (Fin (D + 1))),
        (fibre t p ∩ {z | (up p.1 z, p.2) ∈ touching Λ}).encard := by
  classical
  have hmaps : Set.MapsTo (fun b : Bond (D + 1) ↦ ((Fin.tail b.1, b.2) : Site D × Fin (D + 1)))
      (((touching Λ).filter fun b ↦ bd (stack t) b ≠ 0 : Finset (Bond (D + 1))) :
        Set (Bond (D + 1)))
      ((Q ×ˢ (Finset.univ : Finset (Fin (D + 1))) : Finset (Site D × Fin (D + 1))) :
        Set (Site D × Fin (D + 1))) := by
    intro b hb
    have hb' := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨hQ b hb'.1, Finset.mem_univ _⟩)
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hinj : Function.Injective fun z : ℤ ↦ ((up p.1 z, p.2) : Bond (D + 1)) := by
    intro z z' h
    have h₀ := congrArg Prod.fst h
    have h' : up p.1 z = up p.1 z' := h₀
    exact congrFun h' 0
  rw [← hinj.encard_image, ← Set.encard_coe_eq_coe_finsetCard]
  refine congrArg Set.encard (Set.ext fun b ↦ ?_)
  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    have e : ((up p.1 (b.1 0), p.2) : Bond (D + 1)) = b := by
      rw [← h₃]
      exact Prod.ext (up_tail b.1) rfl
    refine ⟨b.1 0, ⟨?_, ?_⟩, e⟩
    · change bd (stack t) (up p.1 (b.1 0), p.2) ≠ 0
      rw [e]
      exact h₂
    · change ((up p.1 (b.1 0), p.2) : Bond (D + 1)) ∈ touching Λ
      rw [e]
      exact h₁
  · rintro ⟨z, ⟨h₁, h₂⟩, e⟩
    rw [← e]
    exact ⟨⟨h₂, h₁⟩, rfl⟩

/-- **If two surfaces agree outside `Λ`, their costs differ as their areas do.** -/
theorem cost_le_of_area {η : Site (D + 1) → ZMod 2} {Λ W W₀ : Finset (Site (D + 1))}
    {t t₀ : Site D → ℤ → ZMod 2} (hW : W ⊆ Λ) (hW₀ : W₀ ⊆ Λ) (ht : spins η W = stack t)
    (ht₀ : spins η W₀ = stack t₀) {Q : Finset (Site D)}
    (hQ : ∀ b ∈ touching Λ, Fin.tail b.1 ∈ Q) (hfin : area Q t₀ ≠ ⊤) {n : ℕ∞}
    (h : area Q t ≤ area Q t₀ + n) : ((cost η Λ W : ℕ) : ℕ∞) ≤ (cost η Λ W₀ : ℕ) + n := by
  have hout : ∀ V ⊆ Λ, ∀ b ∉ touching Λ, bd (spins η V) b = bd η b := by
    intro V hV b hb
    have h₁ : b ∉ bdry V := fun h' ↦
      hb (mem_touching.2 ((mem_or_mem h').imp (fun h'' ↦ hV h'') fun h'' ↦ hV h''))
    rw [bd_spins, ind_of_notMem h₁, add_zero]
  obtain ⟨F, hF⟩ : ∃ F : Site D × Fin (D + 1) → Set ℤ,
      ∀ p, F p = {z | (up p.1 z, p.2) ∈ touching Λ} :=
    ⟨fun p ↦ {z | (up p.1 z, p.2) ∈ touching Λ}, fun _ ↦ rfl⟩
  have hsame : ∀ p, fibre t p \ F p = fibre t₀ p \ F p := by
    intro p
    refine Set.ext fun z ↦ ?_
    change (z ∈ fibre t p ∧ z ∉ F p) ↔ (z ∈ fibre t₀ p ∧ z ∉ F p)
    refine and_congr_left fun hz ↦ ?_
    have hz' : ((up p.1 z, p.2) : Bond (D + 1)) ∉ touching Λ := by
      rw [hF p] at hz
      exact hz
    change bd (stack t) (up p.1 z, p.2) ≠ 0 ↔ bd (stack t₀) (up p.1 z, p.2) ≠ 0
    rw [← ht, ← ht₀, hout W hW _ hz', hout W₀ hW₀ _ hz']
  -- the plaquettes that do not touch `Λ` are the same for both surfaces
  obtain ⟨r, hr⟩ : ∃ r : ℕ∞, r = ∑ p ∈ Q ×ˢ (Finset.univ : Finset (Fin (D + 1))),
      (fibre t₀ p \ F p).encard := ⟨_, rfl⟩
  have hsplit : ∀ (V : Finset (Site (D + 1))) (t' : Site D → ℤ → ZMod 2), spins η V = stack t' →
      (∀ p, fibre t' p \ F p = fibre t₀ p \ F p) → area Q t' = r + (cost η Λ V : ℕ) := by
    intro V t' e h'
    have hc : cost η Λ V = ((touching Λ).filter fun b ↦ bd (stack t') b ≠ 0).card := by
      unfold cost
      rw [e]
    rw [hc, area_eq, card_touching_eq hQ, hr, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← hF p, ← h' p]
    exact (Set.encard_sdiff_add_encard_inter _ _).symm
  have h₁ := hsplit W t ht hsame
  have h₂ := hsplit W₀ t₀ ht₀ fun _ ↦ rfl
  rw [h₁, h₂, add_assoc] at h
  rw [h₂] at hfin
  exact (ENat.add_le_add_iff_left fun e ↦ hfin (by rw [e, top_add])).1 h

/-- Columns that are regular far away have a finite area. -/
theorem area_ne_top {t : Site D → ℤ → ZMod 2} {B : ℤ}
    (h : ∀ v y, (y < -B → t v y = 1) ∧ (B ≤ y → t v y = 0)) (Q : Finset (Site D)) :
    area Q t ≠ ⊤ := by
  have hfin : ∀ s : Set ℤ, (∀ y ∈ s, -B - 1 ≤ y ∧ y ≤ B) → s.encard ≠ ⊤ := fun s hs ↦
    ((Set.finite_Icc (-B - 1) B).subset fun y hy ↦ hs y hy).encard_lt_top.ne
  intro e
  unfold area at e
  obtain ⟨u, _, hu⟩ := ENat.sum_eq_top.1 e
  have h₁ : cross (t u) ≠ ⊤ := by
    refine hfin _ fun y hy ↦ ?_
    have hy' : t u y ≠ t u (y + 1) := hy
    constructor
    · by_contra h'
      exact hy' (by rw [(h u y).1 (by omega), (h u (y + 1)).1 (by omega)])
    · by_contra h'
      exact hy' (by rw [(h u y).2 (by omega), (h u (y + 1)).2 (by omega)])
  have h₂ : ∀ v, gap (t u) (t v) ≠ ⊤ := by
    intro v
    refine hfin _ fun y hy ↦ ?_
    have hy' : t u y ≠ t v y := hy
    constructor
    · by_contra h'
      exact hy' (by rw [(h u y).1 (by omega), (h v y).1 (by omega)])
    · by_contra h'
      exact hy' (by rw [(h u y).2 (by omega), (h v y).2 (by omega)])
  rcases ENat.add_eq_top.1 hu with h' | h'
  · exact h₁ h'
  · obtain ⟨i, _, hi⟩ := ENat.sum_eq_top.1 h'
    exact h₂ _ hi

end Cost

/-! ## 4. Paths with labels -/

section Path

variable {ι S : Type*}

/-- The labels in the list lead from one point to another.  The step with the label `l` leads from
`st l false` to `st l true`. -/
def IsPath (st : ι → Bool → S) : S → List ι → S → Prop
  | s, [], s' => s = s'
  | s, l :: L, s' => st l false = s ∧ IsPath st (st l true) L s'

theorem IsPath.append {st : ι → Bool → S} {L L' : List ι} {s t u : S} (h : IsPath st s L t)
    (h' : IsPath st t L' u) : IsPath st s (L ++ L') u := by
  induction L generalizing s with
  | nil =>
    have e : s = t := h
    rw [e]
    exact h'
  | cons l L ih =>
    have h₀ : st l false = s ∧ IsPath st (st l true) L t := h
    rw [List.cons_append]
    exact ⟨h₀.1, ih h₀.2⟩

/-- The same path, run backwards. -/
theorem IsPath.reverse {st : ι → Bool → S} {L : List ι} {s t : S} (h : IsPath st s L t) :
    IsPath (fun l b ↦ st l (!b)) t L.reverse s := by
  induction L generalizing s with
  | nil =>
    have e : s = t := h
    rw [List.reverse_nil]
    exact e.symm
  | cons l L ih =>
    have h₀ : st l false = s ∧ IsPath st (st l true) L t := h
    rw [List.reverse_cons]
    exact (ih h₀.2).append ⟨rfl, h₀.1⟩

theorem IsPath.congr {st st' : ι → Bool → S} {L : List ι} {s t : S} (h : IsPath st s L t)
    (e : ∀ l ∈ L, ∀ b, st l b = st' l b) : IsPath st' s L t := by
  induction L generalizing s with
  | nil => exact h
  | cons l L ih =>
    have h₀ : st l false = s ∧ IsPath st (st l true) L t := h
    have e₀ := e l List.mem_cons_self
    refine ⟨(e₀ false).symm.trans h₀.1, ?_⟩
    rw [← e₀ true]
    exact ih h₀.2 fun l' hl' ↦ e l' (List.mem_cons_of_mem l hl')

theorem IsPath.map {κ : Type*} {st : ι → Bool → S} (f : κ → ι) {L : List κ} {s t : S}
    (h : IsPath (fun k ↦ st (f k)) s L t) : IsPath st s (L.map f) t := by
  induction L generalizing s with
  | nil =>
    have e : s = t := h
    rw [List.map_nil]
    exact e
  | cons l L ih =>
    have h₀ : st (f l) false = s ∧ IsPath (fun k ↦ st (f k)) (st (f l) true) L t := h
    rw [List.map_cons]
    exact ⟨h₀.1, ih h₀.2⟩

end Path

/-! ## 5. One sweep -/

section OneSweep

variable {m : ℕ}

theorem first_le {v w : Site (m + 1)} (h : toLex v < toLex w) : v 0 ≤ w 0 := by
  have h' : ∃ i : Fin (m + 1), (∀ j, j < i → v j = w j) ∧ v i < w i := h
  obtain ⟨i, h₁, h₂⟩ := h'
  by_cases hi : i = 0
  · rw [hi] at h₂
    exact h₂.le
  · exact (h₁ 0 (Fin.pos_iff_ne_zero.2 hi)).le

open scoped Classical in
/-- The heights when the column `x` is on its way: the columns in `R` before it have come down. -/
noncomputable def heights (γ : Site (m + 1) → ℤ) (R : Finset (Site (m + 1))) (x v : Site (m + 1)) :
    ℤ :=
  γ v - if v ∈ R ∧ toLex v < toLex x then 1 else 0

open scoped Classical in
/-- The heights at the end of the sweep. -/
noncomputable def lowered (γ : Site (m + 1) → ℤ) (R : Finset (Site (m + 1))) (v : Site (m + 1)) :
    ℤ :=
  γ v - if v ∈ R then 1 else 0

section Values

variable {γ : Site (m + 1) → ℤ} {R : Finset (Site (m + 1))} {x v : Site (m + 1)}

theorem heights_of (h : v ∈ R ∧ toLex v < toLex x) : heights γ R x v = γ v - 1 := by
  unfold heights
  rw [ite_eq_left h]

theorem heights_of_not (h : ¬ (v ∈ R ∧ toLex v < toLex x)) : heights γ R x v = γ v := by
  unfold heights
  rw [ite_eq_right h, sub_zero]

theorem heights_self : heights γ R x x = γ x :=
  heights_of_not fun h ↦ lt_irrefl _ h.2

theorem lowered_of (h : v ∈ R) : lowered γ R v = γ v - 1 := by
  unfold lowered
  rw [ite_eq_left h]

theorem lowered_of_not (h : v ∉ R) : lowered γ R v = γ v := by
  unfold lowered
  rw [ite_eq_right h, sub_zero]

/-- The heights depend only on what comes before. -/
theorem heights_eq {x' : Site (m + 1)} {R' : Finset (Site (m + 1))}
    (h : v ∈ R ∧ toLex v < toLex x ↔ v ∈ R' ∧ toLex v < toLex x') :
    heights γ R x v = heights γ R' x' v := by
  by_cases h' : v ∈ R ∧ toLex v < toLex x
  · rw [heights_of h', heights_of (h.1 h')]
  · rw [heights_of_not h', heights_of_not fun h'' ↦ h' (h.2 h'')]

/-- When the column `x` starts, those of `R` have come down. -/
theorem heights_eq_lowered {R' : Finset (Site (m + 1))}
    (h : v ∈ R ∧ toLex v < toLex x ↔ v ∈ R') : heights γ R x v = lowered γ R' v := by
  by_cases h' : v ∈ R'
  · rw [heights_of (h.2 h'), lowered_of h']
  · rw [heights_of_not fun h'' ↦ h' (h.1 h''), lowered_of_not h']

end Values

/-- The surface before and after the step at the site `(p.1, p.2)`. -/
noncomputable def mid (a : Site (m + 1) → ℤ → ZMod 2) (γ : Site (m + 1) → ℤ)
    (R : Finset (Site (m + 1))) (p : Site (m + 1) × ℤ) : Bool → Site (m + 1) → ℤ → ZMod 2
  | false => state a (heights γ R p.1) p.1 p.2
  | true => state a (heights γ R p.1) p.1 (p.2 + 1)

/-- One column comes down. -/
theorem isPath_column (a : Site (m + 1) → ℤ → ZMod 2) (γ : Site (m + 1) → ℤ)
    (R : Finset (Site (m + 1))) (x : Site (m + 1)) (lo : ℤ) (n : ℕ) :
    IsPath (mid a γ R) (state a (heights γ R x) x lo)
      ((List.range n).map fun i : ℕ ↦ (x, lo + (i : ℤ))) (state a (heights γ R x) x (lo + n)) := by
  induction n with
  | zero =>
    rw [List.range_zero, List.map_nil]
    change state a (heights γ R x) x lo = state a (heights γ R x) x (lo + ((0 : ℕ) : ℤ))
    rw [Nat.cast_zero, add_zero]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    refine ih.append ⟨rfl, ?_⟩
    change state a (heights γ R x) x (lo + (n : ℤ) + 1) =
      state a (heights γ R x) x (lo + ((n + 1 : ℕ) : ℤ))
    rw [cast_add_one, add_assoc]

/-- **One sweep**, from the heights `γ` to the heights that are lower by one in `R`. -/
theorem exists_sweep (γ : Site (m + 1) → ℤ) (lo : ℤ) (n : ℕ) (R : Finset (Site (m + 1))) :
    ∃ L : List (Site (m + 1) × ℤ), (∀ p ∈ L, p.1 ∈ R ∧ lo ≤ p.2 ∧ p.2 < lo + n) ∧
      L.length ≤ R.card * n ∧ ∀ a : Site (m + 1) → ℤ → ZMod 2,
        (∀ v ∈ R, (∀ y < lo, a v (y + 1 - γ v) = a v (y - γ v)) ∧
          ∀ y ≥ lo + n, a v (y - γ v) = a v (y + 1 - γ v)) →
        IsPath (mid a γ R) (raised a γ) L (raised a (lowered γ R)) := by
  classical
  refine Finset.induction_on_max_value (fun v : Site (m + 1) ↦ toLex v) R ?_ ?_
  · refine ⟨[], fun p hp ↦ absurd hp List.not_mem_nil, Nat.zero_le _, fun a _ ↦ ?_⟩
    change raised a γ = raised a (lowered γ ∅)
    have e : lowered γ (∅ : Finset (Site (m + 1))) = γ := by
      funext v
      exact lowered_of_not (Finset.notMem_empty v)
    rw [e]
  · intro x R hx hmax ih
    have hmax' : ∀ v ∈ R, toLex v ≤ toLex x := hmax
    obtain ⟨L, hL, hlen, hpath⟩ := ih
    refine ⟨L ++ (List.range n).map fun i : ℕ ↦ (x, lo + (i : ℤ)), fun p hp ↦ ?_, ?_, fun a ha ↦ ?_⟩
    · rcases List.mem_append.1 hp with hp | hp
      · exact ⟨Finset.mem_insert_of_mem (hL p hp).1, (hL p hp).2⟩
      · obtain ⟨i, hi, e⟩ := List.mem_map.1 hp
        have hi' := List.mem_range.1 hi
        rw [← e]
        refine ⟨Finset.mem_insert_self x R, ?_, ?_⟩
        · change lo ≤ lo + (i : ℤ)
          omega
        · change lo + (i : ℤ) < lo + (n : ℤ)
          omega
    · rw [List.length_append, List.length_map, List.length_range, Finset.card_insert_of_notMem hx,
        Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_right hlen n
    · have hlt : ∀ v ∈ R, toLex v < toLex x := fun v hv ↦
        lt_of_le_of_ne (hmax' v hv) fun e ↦ hx (by rw [← toLex_inj.1 e]; exact hv)
      -- the columns in `R` do not notice `x`
      have h₁ : IsPath (mid a γ (insert x R)) (raised a γ) L (raised a (lowered γ R)) := by
        refine (hpath a fun v hv ↦ ha v (Finset.mem_insert_of_mem hv)).congr fun p hp b ↦ ?_
        have e : heights γ R p.1 = heights γ (insert x R) p.1 := by
          funext v
          refine heights_eq ⟨fun h ↦ ⟨Finset.mem_insert_of_mem h.1, h.2⟩,
            fun h ↦ ⟨(Finset.mem_insert.1 h.1).resolve_left fun e ↦ ?_, h.2⟩⟩
          have h' := h.2
          rw [e] at h'
          exact lt_asymm h' (hlt p.1 (hL p hp).1)
        cases b
        · change state a (heights γ R p.1) p.1 p.2 = state a (heights γ (insert x R) p.1) p.1 p.2
          rw [e]
        · change state a (heights γ R p.1) p.1 (p.2 + 1) =
            state a (heights γ (insert x R) p.1) p.1 (p.2 + 1)
          rw [e]
      have hself : heights γ (insert x R) x x = γ x := heights_self
      obtain ⟨hlow, hhigh⟩ := ha x (Finset.mem_insert_self x R)
      -- the column `x` before and after
      have h₂ : state a (heights γ (insert x R) x) x lo = raised a (lowered γ R) := by
        funext v y
        by_cases hv : v = x
        · have e : lowered γ R x = γ x := lowered_of_not hx
          rw [hv, state_self, hself]
          unfold slid raised
          rw [e]
          by_cases hy : y < lo
          · rw [ite_eq_left hy]
            exact hlow y hy
          · rw [ite_eq_right hy]
        · have e : heights γ (insert x R) x v = lowered γ R v :=
            heights_eq_lowered ⟨fun h ↦ (Finset.mem_insert.1 h.1).resolve_left hv,
              fun h ↦ ⟨Finset.mem_insert_of_mem h, hlt v h⟩⟩
          rw [state_other a _ lo hv, e]
          rfl
      have h₃ : state a (heights γ (insert x R) x) x (lo + n) =
          raised a (lowered γ (insert x R)) := by
        funext v y
        by_cases hv : v = x
        · have e : lowered γ (insert x R) x = γ x - 1 :=
            lowered_of (Finset.mem_insert_self x R)
          have e' : y - (γ x - 1) = y + 1 - γ x := by ring
          rw [hv, state_self, hself]
          unfold slid raised
          rw [e, e']
          by_cases hy : y < lo + n
          · rw [ite_eq_left hy]
          · rw [ite_eq_right hy]
            exact hhigh y (not_lt.1 hy)
        · have e : heights γ (insert x R) x v = lowered γ (insert x R) v :=
            heights_eq_lowered ⟨fun h ↦ h.1, fun h ↦
              ⟨h, hlt v ((Finset.mem_insert.1 h).resolve_left hv)⟩⟩
          rw [state_other a _ (lo + n) hv, e]
          rfl
      have h₄ := isPath_column a γ (insert x R) x lo n
      rw [h₂, h₃] at h₄
      exact h₁.append h₄

end OneSweep

/-! ## 6. All sweeps -/

section Lowering

variable {m : ℕ}

/-- The label of a step.  If `back` is false, the step belongs to the sweep that lowers the columns
with `g ≥ level + 1`.  If `back` is true, it belongs to the one that lowers those with
`g ≤ -(level + 1)`, and is run backwards.  The step changes the site over `cell` at `height`. -/
structure Label (m : ℕ) where
  back : Bool
  level : ℕ
  cell : Site (m + 1)
  height : ℤ

/-- The heights before a sweep. -/
noncomputable def base (g : Site (m + 1) → ℤ) : Bool → ℕ → Site (m + 1) → ℤ
  | false, k, v => min (g v) (k + 1)
  | true, k, v => max (min (g v) 0) (-k)

/-- The columns that a sweep lowers.  All cells with `g ≠ 0` belong to `S`. -/
def swept (g : Site (m + 1) → ℤ) (S : Finset (Site (m + 1))) : Bool → ℕ → Finset (Site (m + 1))
  | false, k => S.filter fun v ↦ (k : ℤ) + 1 ≤ g v
  | true, k => S.filter fun v ↦ g v ≤ -((k : ℤ) + 1)

/-- The two ends of a step, in the order in which they are passed. -/
def turn : Bool → Bool → Bool
  | false, b => b
  | true, b => !b

theorem turn_turn : ∀ back b : Bool, turn back (turn back b) = b := by decide

/-- **The surface before the step with the label `l`** (`b = false`) **and after it**
(`b = true`). -/
noncomputable def conf (g : Site (m + 1) → ℤ) (S : Finset (Site (m + 1)))
    (a : Site (m + 1) → ℤ → ZMod 2) (l : Label m) (b : Bool) : Site (m + 1) → ℤ → ZMod 2 :=
  mid a (base g l.back l.level) (swept g S l.back l.level) (l.cell, l.height) (turn l.back b)

/-- The columns of `a` are regular outside the heights from `-B` to `B - 1`. -/
def Window (B : ℕ) (a : Site (m + 1) → ℤ → ZMod 2) : Prop :=
  ∀ v y, (y < -(B : ℤ) → a v y = 1) ∧ ((B : ℤ) ≤ y → a v y = 0)

/-- The labels that occur on the way. -/
structure Good (g : Site (m + 1) → ℤ) (S : Finset (Site (m + 1))) (K B : ℕ) (l : Label m) :
    Prop where
  level : l.level < K
  cell : l.cell ∈ swept g S l.back l.level
  low : -((B : ℤ) + K + 1) ≤ l.height
  high : l.height < (B : ℤ) + K + 1

variable {g : Site (m + 1) → ℤ} {S : Finset (Site (m + 1))}

theorem swept_subset (back : Bool) (k : ℕ) : swept g S back k ⊆ S := by
  cases back
  · exact Finset.filter_subset _ _
  · exact Finset.filter_subset _ _

theorem mem_swept_false (hS : ∀ v, g v ≠ 0 → v ∈ S) {k : ℕ} {v : Site (m + 1)} :
    v ∈ swept g S false k ↔ (k : ℤ) + 1 ≤ g v := by
  refine ⟨fun h ↦ (Finset.mem_filter.1 h).2, fun h ↦ Finset.mem_filter.2 ⟨hS v ?_, h⟩⟩
  omega

theorem mem_swept_true (hS : ∀ v, g v ≠ 0 → v ∈ S) {k : ℕ} {v : Site (m + 1)} :
    v ∈ swept g S true k ↔ g v ≤ -((k : ℤ) + 1) := by
  refine ⟨fun h ↦ (Finset.mem_filter.1 h).2, fun h ↦ Finset.mem_filter.2 ⟨hS v ?_, h⟩⟩
  omega

theorem lowered_base (hS : ∀ v, g v ≠ 0 → v ∈ S) (k : ℕ) :
    lowered (base g false k) (swept g S false k) = (fun v ↦ min (g v) (k : ℤ)) ∧
      lowered (base g true k) (swept g S true k) =
        fun v ↦ max (min (g v) 0) (-((k + 1 : ℕ) : ℤ)) := by
  constructor
  · funext v
    by_cases h : (k : ℤ) + 1 ≤ g v
    · rw [lowered_of ((mem_swept_false hS).2 h)]
      change min (g v) ((k : ℤ) + 1) - 1 = min (g v) (k : ℤ)
      omega
    · have h' : v ∉ swept g S false k := fun h'' ↦ h ((mem_swept_false hS).1 h'')
      rw [lowered_of_not h']
      change min (g v) ((k : ℤ) + 1) = min (g v) (k : ℤ)
      omega
  · funext v
    by_cases h : g v ≤ -((k : ℤ) + 1)
    · rw [lowered_of ((mem_swept_true hS).2 h)]
      change max (min (g v) 0) (-(k : ℤ)) - 1 = max (min (g v) 0) (-((k + 1 : ℕ) : ℤ))
      omega
    · have h' : v ∉ swept g S true k := fun h'' ↦ h ((mem_swept_true hS).1 h'')
      rw [lowered_of_not h']
      change max (min (g v) 0) (-(k : ℤ)) = max (min (g v) 0) (-((k + 1 : ℕ) : ℤ))
      omega

theorem base_bounds {K : ℕ} (hK : ∀ v, |g v| ≤ K) (back : Bool) (k : ℕ) (v : Site (m + 1)) :
    -(K : ℤ) ≤ base g back k v ∧ base g back k v ≤ K := by
  have h := abs_le.1 (hK v)
  have h₁ := h.1
  have h₂ := h.2
  cases back
  · change -(K : ℤ) ≤ min (g v) ((k : ℤ) + 1) ∧ min (g v) ((k : ℤ) + 1) ≤ K
    constructor <;> omega
  · change -(K : ℤ) ≤ max (min (g v) 0) (-(k : ℤ)) ∧ max (min (g v) 0) (-(k : ℤ)) ≤ K
    constructor <;> omega

/-- One sweep with labels: the label gives the direction, and the path leads down. -/
theorem exists_labels {K : ℕ} (hK : ∀ v, |g v| ≤ K) (B : ℕ) (back : Bool) {k : ℕ} (hk : k < K) :
    ∃ L : List (Label m), (∀ l ∈ L, Good g S K B l ∧ l.back = back) ∧
      L.length ≤ S.card * (2 * (B + K + 1)) ∧ ∀ a : Site (m + 1) → ℤ → ZMod 2, Window B a →
        IsPath (fun l b ↦ conf g S a l (turn back b)) (raised a (base g back k)) L
          (raised a (lowered (base g back k) (swept g S back k))) := by
  obtain ⟨L, hL, hlen, hpath⟩ := exists_sweep (base g back k) (-((B : ℤ) + K + 1))
    (2 * (B + K + 1)) (swept g S back k)
  have hcast : ((2 * (B + K + 1) : ℕ) : ℤ) = 2 * ((B : ℤ) + K + 1) := by omega
  rw [hcast] at hL hpath
  refine ⟨L.map fun p ↦ (⟨back, k, p.1, p.2⟩ : Label m), fun l hl ↦ ?_, ?_, fun a ha ↦ ?_⟩
  · obtain ⟨p, hp, e⟩ := List.mem_map.1 hl
    have hp' := hL p hp
    have h₁ : p.2 < (B : ℤ) + K + 1 := by
      have h := hp'.2.2
      omega
    rw [← e]
    exact ⟨⟨hk, hp'.1, hp'.2.1, h₁⟩, rfl⟩
  · rw [List.length_map]
    exact hlen.trans (Nat.mul_le_mul_right _ (Finset.card_le_card (swept_subset back k)))
  · refine IsPath.map (fun p : Site (m + 1) × ℤ ↦ (⟨back, k, p.1, p.2⟩ : Label m))
      ((hpath a fun v _ ↦ ?_).congr fun p _ b ↦ ?_)
    · have h := base_bounds hK back k v
      have h₁ := h.1
      have h₂ := h.2
      refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · rw [(ha v (y + 1 - base g back k v)).1 (by omega),
          (ha v (y - base g back k v)).1 (by omega)]
      · rw [(ha v (y - base g back k v)).2 (by omega),
          (ha v (y + 1 - base g back k v)).2 (by omega)]
    · exact congrArg (mid a (base g back k) (swept g S back k) p) (turn_turn back b).symm

/-- **The path from the heights `g` down to `0`.**  The list of the labels does not depend on the
surface `a`. -/
theorem exists_lowering (hS : ∀ v, g v ≠ 0 → v ∈ S) {K : ℕ} (hK : ∀ v, |g v| ≤ K) (B : ℕ) :
    ∃ L : List (Label m), (∀ l ∈ L, Good g S K B l) ∧
      L.length ≤ 2 * K * (S.card * (2 * (B + K + 1))) ∧
        ∀ a : Site (m + 1) → ℤ → ZMod 2, Window B a → IsPath (conf g S a) (raised a g) L a := by
  -- the positive part
  have hpos : ∀ j ≤ K, ∃ L : List (Label m), (∀ l ∈ L, Good g S K B l) ∧
      L.length ≤ j * (S.card * (2 * (B + K + 1))) ∧ ∀ a, Window B a →
        IsPath (conf g S a) (raised a fun v ↦ min (g v) (j : ℤ)) L
          (raised a fun v ↦ min (g v) 0) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨[], fun l hl ↦ absurd hl List.not_mem_nil, Nat.zero_le _, fun a _ ↦ ?_⟩
      change raised a (fun v ↦ min (g v) ((0 : ℕ) : ℤ)) = raised a fun v ↦ min (g v) 0
      rw [Nat.cast_zero]
    | succ j ih =>
      intro hj
      obtain ⟨L, hL, hlen, hpath⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨L', hL', hlen', hpath'⟩ := exists_labels (S := S) hK B false hj
      refine ⟨L' ++ L, fun l hl ↦ ?_, ?_, fun a ha ↦ ?_⟩
      · rcases List.mem_append.1 hl with h | h
        · exact (hL' l h).1
        · exact hL l h
      · rw [List.length_append, Nat.add_mul, Nat.one_mul, Nat.add_comm]
        exact Nat.add_le_add hlen hlen'
      · have h₁ := hpath' a ha
        rw [(lowered_base hS j).1] at h₁
        have e : (base g false j : Site (m + 1) → ℤ) = fun v ↦ min (g v) ((j + 1 : ℕ) : ℤ) := by
          funext v
          change min (g v) ((j : ℤ) + 1) = min (g v) ((j + 1 : ℕ) : ℤ)
          rw [cast_add_one]
        rw [e] at h₁
        exact (h₁.congr fun l _ b ↦ rfl).append (hpath a ha)
  -- the negative part, run backwards
  have hneg : ∀ j ≤ K, ∃ L : List (Label m), (∀ l ∈ L, Good g S K B l) ∧
      L.length ≤ j * (S.card * (2 * (B + K + 1))) ∧ ∀ a, Window B a →
        IsPath (conf g S a) (raised a fun v ↦ max (min (g v) 0) (-(j : ℤ))) L a := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨[], fun l hl ↦ absurd hl List.not_mem_nil, Nat.zero_le _, fun a _ ↦ ?_⟩
      change raised a (fun v ↦ max (min (g v) 0) (-((0 : ℕ) : ℤ))) = a
      funext v y
      have e : y - max (min (g v) 0) (-((0 : ℕ) : ℤ)) = y := by omega
      exact congrArg (a v) e
    | succ j ih =>
      intro hj
      obtain ⟨L, hL, hlen, hpath⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨L', hL', hlen', hpath'⟩ := exists_labels (S := S) hK B true hj
      refine ⟨L'.reverse ++ L, fun l hl ↦ ?_, ?_, fun a ha ↦ ?_⟩
      · rcases List.mem_append.1 hl with h | h
        · exact (hL' l (List.mem_reverse.1 h)).1
        · exact hL l h
      · rw [List.length_append, List.length_reverse, Nat.add_mul, Nat.one_mul, Nat.add_comm]
        exact Nat.add_le_add hlen hlen'
      · have h₁ := (hpath' a ha).reverse
        rw [(lowered_base hS j).2] at h₁
        refine (h₁.congr fun l _ b ↦ ?_).append (hpath a ha)
        cases b
        · rfl
        · rfl
  obtain ⟨L, hL, hlen, hpath⟩ := hpos K le_rfl
  obtain ⟨L', hL', hlen', hpath'⟩ := hneg K le_rfl
  refine ⟨L ++ L', fun l hl ↦ ?_, ?_, fun a ha ↦ ?_⟩
  · rcases List.mem_append.1 hl with h | h
    · exact hL l h
    · exact hL' l h
  · rw [List.length_append, Nat.mul_assoc, Nat.two_mul]
    exact Nat.add_le_add hlen hlen'
  · have h₁ := hpath a ha
    have h₂ := hpath' a ha
    have e₁ : (fun v ↦ min (g v) (K : ℤ)) = g := by
      funext v
      exact min_eq_left (abs_le.1 (hK v)).2
    have e₂ : (fun v ↦ max (min (g v) 0) (-(K : ℤ))) = fun v ↦ min (g v) 0 := by
      funext v
      exact max_eq_left (le_min (abs_le.1 (hK v)).1 (by omega))
    rw [e₁] at h₁
    rw [e₂] at h₂
    exact h₁.append h₂

/-! ## 7. What is known about each step -/

/-- The surface of a step is one in the middle of a sweep. -/
theorem conf_eq (g : Site (m + 1) → ℤ) (S : Finset (Site (m + 1))) (l : Label m) (b : Bool) :
    ∃ z₀ : ℤ, ∀ a, conf g S a l b = state a (heights (base g l.back l.level)
      (swept g S l.back l.level) l.cell) l.cell z₀ := by
  unfold conf
  cases turn l.back b
  · exact ⟨l.height, fun _ ↦ rfl⟩
  · exact ⟨l.height + 1, fun _ ↦ rfl⟩

/-- **A step changes at most the site named by its label.** -/
theorem conf_site (a : Site (m + 1) → ℤ → ZMod 2) (l : Label m) {v : Site (m + 1)} {y : ℤ}
    (hne : ¬ (v = l.cell ∧ y = l.height)) : conf g S a l true v y = conf g S a l false v y := by
  obtain ⟨back, k, x, z⟩ := l
  have h := state_succ a (heights (base g back k) (swept g S back k) x) x z hne
  cases back
  · exact h
  · exact h.symm

/-- **The surface `a` can be read off from a surface on the way and its label.** -/
theorem conf_injective (l : Label m) (b : Bool) :
    Function.Injective fun a : Site (m + 1) → ℤ → ZMod 2 ↦ conf g S a l b := by
  intro a a' haa'
  obtain ⟨z₀, hz⟩ := conf_eq g S l b
  have e : conf g S a l b = conf g S a' l b := haa'
  rw [hz a, hz a'] at e
  obtain ⟨h, hh⟩ : ∃ h, h = heights (base g l.back l.level) (swept g S l.back l.level) l.cell :=
    ⟨_, rfl⟩
  rw [← hh] at e
  funext v w
  by_cases hv : v = l.cell ∧ w + h v - 1 < z₀
  · have e₁ := congrFun (congrFun e v) (w + h v - 1)
    have e₂ : w + h v - 1 + 1 - h v = w := by ring
    unfold state at e₁
    rwa [ite_eq_left hv, ite_eq_left hv, e₂] at e₁
  · have e₁ := congrFun (congrFun e v) (w + h v)
    have e₂ : w + h v - h v = w := by ring
    have hv' : ¬ (v = l.cell ∧ w + h v < z₀) := fun h' ↦ hv ⟨h'.1, by have := h'.2; omega⟩
    unfold state at e₁
    rwa [ite_eq_right hv', ite_eq_right hv', e₂] at e₁

/-- The step belongs to a sweep. -/
theorem sweep_conf (hS : ∀ v, g v ≠ 0 → v ∈ S) (l : Label m)
    (hl : l.cell ∈ swept g S l.back l.level) :
    Sweep (swept g S l.back l.level : Set (Site (m + 1)))
      {v | v ∈ swept g S l.back l.level ∧ toLex v < toLex l.cell} g (base g l.back l.level)
      (heights (base g l.back l.level) (swept g S l.back l.level) l.cell) l.cell 0 := by
  obtain ⟨back, k, x, z⟩ := l
  change x ∈ swept g S back k at hl
  refine ⟨fun v w e ↦ ⟨?_, ?_⟩, fun v w p q e hp hq ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_, hl,
    fun h ↦ lt_irrefl _ h.2⟩
  · cases back
    · change min (g v) ((k : ℤ) + 1) = min (g w) ((k : ℤ) + 1)
      rw [e]
    · change max (min (g v) 0) (-(k : ℤ)) = max (min (g w) 0) (-(k : ℤ))
      rw [e]
  · change v ∈ swept g S back k ↔ w ∈ swept g S back k
    cases back
    · rw [mem_swept_false hS, mem_swept_false hS, e]
    · rw [mem_swept_true hS, mem_swept_true hS, e]
  · -- the heights of a sweep differ at most as those of `g`
    change p = base g back k v ∨ v ∈ swept g S back k ∧ p = base g back k v - 1 at hp
    change q = base g back k w ∨ w ∈ swept g S back k ∧ q = base g back k w - 1 at hq
    rw [abs_le]
    have h₁ := le_abs_self (g v - g w)
    have h₂ := neg_le_abs (g v - g w)
    cases back
    · rw [mem_swept_false hS] at hp hq
      change p = min (g v) ((k : ℤ) + 1) ∨ (k : ℤ) + 1 ≤ g v ∧ p = min (g v) ((k : ℤ) + 1) - 1 at hp
      change q = min (g w) ((k : ℤ) + 1) ∨ (k : ℤ) + 1 ≤ g w ∧ q = min (g w) ((k : ℤ) + 1) - 1 at hq
      constructor <;> omega
    · rw [mem_swept_true hS] at hp hq
      change p = max (min (g v) 0) (-(k : ℤ)) ∨
        g v ≤ -((k : ℤ) + 1) ∧ p = max (min (g v) 0) (-(k : ℤ)) - 1 at hp
      change q = max (min (g w) 0) (-(k : ℤ)) ∨
        g w ≤ -((k : ℤ) + 1) ∧ q = max (min (g w) 0) (-(k : ℤ)) - 1 at hq
      constructor <;> omega
  · exact ⟨hv.1, first_le hv.2, heights_of hv⟩
  · refine ⟨heights_of_not hv, fun h ↦ ?_⟩
    rcases lt_trichotomy (toLex v) (toLex x) with h' | h' | h'
    · exact (hv ⟨h, h'⟩).elim
    · exact (congrFun (toLex_inj.1 h') 0).symm.le
    · exact first_le h'

/-- The swept cells in the slice of the column that is on its way. -/
def slice (g : Site (m + 1) → ℤ) (S : Finset (Site (m + 1))) (l : Label m) :
    Finset (Site (m + 1)) :=
  (swept g S l.back l.level).filter fun v ↦ v 0 = l.cell 0

/-- **The number of plaquettes on the way.** -/
theorem area_conf_le (hS : ∀ v, g v ≠ 0 → v ∈ S) {a : Site (m + 1) → ℤ → ZMod 2}
    {C : Set (Site (m + 1))} {T : ℤ} (hC : ∀ v ∈ C, a v = flat T)
    (hflat : ∀ (u : Site (m + 1)) (i : Fin (m + 1)), g u ≠ g (u + (Pi.single i 1 : Site (m + 1))) →
      u ∈ C ∧ u + (Pi.single i 1 : Site (m + 1)) ∈ C) (Q : Finset (Site (m + 1))) {l : Label m}
    (hl : l.cell ∈ swept g S l.back l.level) (b : Bool) :
    area Q (conf g S a l b) ≤
      area Q (raised a g) + 2 * (m + 1 : ℕ) * ∑ v ∈ slice g S l, cross (a v) := by
  obtain ⟨z₀, hz⟩ := conf_eq g S l b
  rw [hz a]
  exact area_state_le (sweep_conf hS l hl)
    (fun v hv h ↦ Finset.mem_filter.2 ⟨hv, h⟩) z₀ T hC hflat Q

/-- **The surfaces on the way arise from the interface by moving the sites inside their columns**,
as it is needed in `Ising/Pieces`. -/
theorem moved_conf (hS : ∀ v, g v ≠ 0 → v ∈ S) {K : ℕ} (hK : ∀ v, |g v| ≤ K)
    {a s : Site (m + 1) → ℤ → ZMod 2} {C X : Set (Site (m + 1))}
    (hg : ∀ u, (∀ v, Around u v → v ∈ C) ∨ (∀ v, Around u v → v ∉ X) ∧
      ∀ v w, Around u v → Around u w → g v = g w)
    (hs : ∀ v, v ∉ X → ∀ z, s v z = a v (z - g v)) {l : Label m}
    (hl : l.cell ∈ swept g S l.back l.level) (b : Bool) :
    ∃ θ, Moved C {v | ∃ w ∈ slice g S l, ∀ j, |v j - w j| ≤ 1} s (conf g S a l b) θ := by
  obtain ⟨z₀, hz⟩ := conf_eq g S l b
  have H := sweep_conf hS l hl
  have h := moved_state (s := s) (a := a) z₀ 0 hg hs H.same
    ⟨2 * K, fun v ↦ by
      have h₁ := base_bounds hK l.back l.level v
      have h₂ := abs_le.1 (hK v)
      have h₃ := h₁.1
      have h₄ := h₁.2
      have h₅ := h₂.1
      have h₆ := h₂.2
      rw [abs_le]
      constructor <;> omega⟩ H.fallen H.waiting H.mem H.notMem
  have e : {v : Site (m + 1) | ∃ w ∈ (swept g S l.back l.level : Set (Site (m + 1))),
      w 0 = l.cell 0 ∧ ∀ j, |v j - w j| ≤ 1} = {v | ∃ w ∈ slice g S l, ∀ j, |v j - w j| ≤ 1} := by
    refine Set.ext fun v ↦ ⟨?_, ?_⟩
    · rintro ⟨w, hw, hw', h'⟩
      exact ⟨w, Finset.mem_filter.2 ⟨hw, hw'⟩, h'⟩
    · rintro ⟨w, hw, h'⟩
      exact ⟨w, (Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2, h'⟩
  rw [e] at h
  rw [hz a]
  exact ⟨_, h⟩

/-- Outside `S` nothing changes on the way, and far above and below neither. -/
theorem conf_outside (hS : ∀ v, g v ≠ 0 → v ∈ S) {K B : ℕ} (hK : ∀ v, |g v| ≤ K)
    {a : Site (m + 1) → ℤ → ZMod 2} (ha : Window B a) {l : Label m}
    (hl : l.cell ∈ swept g S l.back l.level) (b : Bool) :
    (∀ v ∉ S, conf g S a l b v = a v) ∧ Window (B + K + 1) (conf g S a l b) := by
  obtain ⟨z₀, hz⟩ := conf_eq g S l b
  have H := sweep_conf hS l hl
  rw [hz a]
  constructor
  · intro v hv
    have h₁ : g v = 0 := by
      by_contra h
      exact hv (hS v h)
    have h₂ : v ∉ swept g S l.back l.level := fun h ↦
      hv (swept_subset _ _ h)
    have h₃ : base g l.back l.level v = 0 := by
      cases l.back
      · change min (g v) ((l.level : ℤ) + 1) = 0
        omega
      · change max (min (g v) 0) (-(l.level : ℤ)) = 0
        omega
    have h₄ : heights (base g l.back l.level) (swept g S l.back l.level) l.cell v = 0 :=
      (heights_of_not fun h ↦ h₂ h.1).trans h₃
    have h₅ : v ≠ l.cell := fun e ↦ h₂ (by rw [e]; exact hl)
    rw [state_other a _ z₀ h₅, h₄]
    exact funext fun y ↦ congrArg (a v) (sub_zero y)
  · intro v y
    have h₁ := base_bounds hK l.back l.level v
    have h₂ := h₁.1
    have h₃ := h₁.2
    have h₄ : heights (base g l.back l.level) (swept g S l.back l.level) l.cell v =
        base g l.back l.level v ∨ heights (base g l.back l.level) (swept g S l.back l.level)
          l.cell v = base g l.back l.level v - 1 :=
      (H.height v).imp_right fun h ↦ h.2
    have hcast : ((B + K + 1 : ℕ) : ℤ) = B + K + 1 := by omega
    rw [hcast]
    unfold state
    -- in the column on its way the height is not lowered yet
    by_cases hv : v = l.cell ∧ y < z₀
    · have h₅ : heights (base g l.back l.level) (swept g S l.back l.level) l.cell v =
          base g l.back l.level v := by
        rw [hv.1]
        exact heights_self
      rw [ite_eq_left hv]
      exact ⟨fun hy ↦ (ha v _).1 (by omega), fun hy ↦ (ha v _).2 (by omega)⟩
    · rw [ite_eq_right hv]
      exact ⟨fun hy ↦ (ha v _).1 (by omega), fun hy ↦ (ha v _).2 (by omega)⟩

end Lowering

end ColdIsing.Slide
