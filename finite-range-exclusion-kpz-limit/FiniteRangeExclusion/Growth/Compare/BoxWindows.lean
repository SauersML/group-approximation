/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Compare.BoxMeasure

/-!
# Flips and moves in the windows of the box

* `Flip.valley`: a flip at an inner site is a local minimum that rises.
* `flipAt`: the flip that belongs to a local minimum.
* `connects_box`: at most `m ^ 2 + 4 * m` rings of the clocks at single sites of a window lead from
  one flip to any other flip in the window with the same surroundings.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Compare

variable {N m : ℕ}

/-- The sites that are not an end of the box. -/
noncomputable def innerSites (N : ℕ) : Finset (Site N) :=
  Finset.univ.filter fun v ↦ -(N : ℤ) < v.1 ∧ v.1 < N

theorem mem_innerSites {v : Site N} : v ∈ innerSites N ↔ -(N : ℤ) < v.1 ∧ v.1 < N := by
  rw [innerSites, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ v)

theorem wins_subset (hN : 0 < N) (x : Place N m) : wins N m x ⊆ innerSites N := by
  intro v hv
  have h1 := place_bounds hN x
  have h2 := mem_sites.1 hv
  exact mem_innerSites.2 (by omega)

theorem Inside.subset {B : Finset (Site N)} (h : Inside N B) : B ⊆ innerSites N := by
  obtain ⟨l, n, _, hl, hr, rfl⟩ := h
  intro v hv
  have h2 := mem_sites.1 hv
  exact mem_innerSites.2 (by omega)

/-! ### Flips -/

/-- A flip at an inner site is a local minimum that rises. -/
theorem Flip.valley (e : Flip (height (N := N))) (he : e.site ∈ innerSites N) :
    e.lo.1.Valley e.site.1 ∧ e.hi.1 = e.lo.1.up e.site.1 := by
  have hb := mem_innerSites.1 he
  have key : ∀ y : Site N, y.1 ≠ e.site.1 → e.hi.1 y.1 = e.lo.1 y.1 := fun y hy ↦
    e.hi_of_ne fun h ↦ hy (congrArg Subtype.val h)
  have h0 : e.hi.1 e.site.1 = e.lo.1 e.site.1 + 2 := e.hi_site
  have h1 : e.hi.1 (e.site.1 + 1) = e.lo.1 (e.site.1 + 1) :=
    key ⟨e.site.1 + 1, Finset.mem_Icc.2 (by omega)⟩ (show e.site.1 + 1 ≠ e.site.1 by omega)
  have h2 : e.hi.1 (e.site.1 - 1) = e.lo.1 (e.site.1 - 1) :=
    key ⟨e.site.1 - 1, Finset.mem_Icc.2 (by omega)⟩ (show e.site.1 - 1 ≠ e.site.1 by omega)
  have s1 := e.lo.1.step e.site.1
  have s2 := e.lo.1.step_left e.site.1
  have s3 := e.hi.1.step e.site.1
  have s4 := e.hi.1.step_left e.site.1
  have hv : e.lo.1.Valley e.site.1 := ⟨by omega, by omega⟩
  refine ⟨hv, e.hi.2.eq_of_box (e.lo.2.up hb) fun x h3 h4 ↦ ?_⟩
  rw [Front.up_apply]
  by_cases hx : x = e.site.1
  · have h5 : e.lo.1.Valley e.site.1 ∧ x = e.site.1 := ⟨hv, hx⟩
    rw [if_pos h5, hx]
    exact h0
  · have h5 : ¬ (e.lo.1.Valley e.site.1 ∧ x = e.site.1) := fun h6 ↦ hx h6.2
    rw [if_neg h5]
    exact key ⟨x, Finset.mem_Icc.2 ⟨h3, h4⟩⟩ hx

/-- The local minimum of `f` at `v` rises. -/
def flipAt (v : Site N) (hv : v ∈ innerSites N) (f : TidyFront N) (hf : f.1.Valley v.1) :
    Flip (height (N := N)) where
  site := v
  lo := f
  hi := ⟨f.1.up v.1, f.2.up (mem_innerSites.1 hv)⟩
  raise := by
    funext z
    by_cases hz : z = v
    · have h1 : f.1.Valley v.1 ∧ v.1 = v.1 := ⟨hf, rfl⟩
      rw [hz, Function.update_self]
      change f.1.up v.1 v.1 = f.1 v.1 + 2
      rw [Front.up_apply, if_pos h1]
    · have h1 : ¬ (f.1.Valley v.1 ∧ z.1 = v.1) := fun h2 ↦ hz (Subtype.ext h2.2)
      rw [Function.update_of_ne hz]
      change f.1.up v.1 z.1 = f.1 z.1
      rw [Front.up_apply, if_neg h1]

/-! ### Moves in a window -/

/-- Words of single moves in a window are lists of rings. -/
theorem run_word (hN : 0 < N) (a b k : ℝ) {p q δ c : ℝ} (hp : c ≤ δ * p) (hq : c ≤ δ * q)
    (x : Place N m) (w : List (ℤ × Bool)) (hw : ∀ r ∈ w, x.1 < r.1 ∧ r.1 ≤ x.1 + (m : ℤ)) :
    ∃ l : List (BoxClock N m), l.length = w.length ∧
      (∀ i ∈ l, support N m i ⊆ wins N m x ∧ c ≤ δ * (tidyRule N m hN a b p q k).rate i) ∧
      ∀ h : TidyFront N, ((tidyRule N m hN a b p q k).run h l).1 = Front.runMoves w h.1 := by
  have hx := place_bounds hN x
  induction w with
  | nil => exact ⟨[], rfl, fun i hi ↦ absurd hi List.not_mem_nil, fun _ ↦ rfl⟩
  | cons r w ih =>
    obtain ⟨l, h1, h2, h3⟩ := ih fun s hs ↦ hw s (List.mem_cons_of_mem r hs)
    have hr := hw r List.mem_cons_self
    obtain ⟨y, s⟩ := r
    have hr' : x.1 < y ∧ y ≤ x.1 + (m : ℤ) := hr
    have hy : y ∈ Finset.Ioo (-(N : ℤ)) N := Finset.mem_Ioo.2 (by omega)
    have hsub : sites N (y - 1) y ⊆ wins N m x := by
      intro v hv
      have h4 := mem_sites.1 hv
      exact mem_sites.2 (by omega)
    obtain ⟨i, h5, h6, h7⟩ : ∃ i : BoxClock N m, support N m i = sites N (y - 1) y ∧
        c ≤ δ * (tidyRule N m hN a b p q k).rate i ∧
          ∀ h : TidyFront N, ((tidyRule N m hN a b p q k).move i h).1 = Front.move (y, s) h.1 := by
      cases s
      · exact ⟨Sum.inl (Sum.inr ⟨y, hy⟩), rfl, hq, fun _ ↦ rfl⟩
      · exact ⟨Sum.inl (Sum.inl ⟨y, hy⟩), rfl, hp, fun _ ↦ rfl⟩
    refine ⟨i :: l, congrArg (· + 1) h1, fun j hj ↦ ?_, fun h ↦ ?_⟩
    · rcases List.mem_cons.1 hj with hj | hj
      · rw [hj, h5]
        exact ⟨hsub, h6⟩
      · exact h2 j hj
    · have h8 := h3 ((tidyRule N m hN a b p q k).move i h)
      rw [h7] at h8
      exact h8

/-- **Two flips in a window with the same surroundings are connected by few rings.** -/
theorem connects_box (hN : 0 < N) (a b k : ℝ) {p q δ c : ℝ} (hp : c ≤ δ * p) (hq : c ≤ δ * q)
    (x : Place N m) : Connects height (tidyRule N m hN a b p q k) (support N m) δ c
      (m ^ 2 + 4 * m) (wins N m x) := by
  intro e e' he he' h
  have hx := place_bounds hN x
  obtain ⟨v1, u1⟩ := e.valley (wins_subset hN x he)
  obtain ⟨v2, u2⟩ := e'.valley (wins_subset hN x he')
  obtain ⟨w, hw, hwm, h1, h2⟩ := Front.connection (mem_sites.1 he) (mem_sites.1 he') v1 v2
    fun z hz ↦ h.out (by omega) (by omega) z hz
  obtain ⟨l, h3, h4, h5⟩ := run_word hN a b k hp hq x w hwm
  refine ⟨l, h3.le.trans hw, h4, Subtype.ext ((h5 e.lo).trans h1), Subtype.ext ?_⟩
  rw [h5, u1, h2, u2]

end FiniteRangeExclusion.Growth.Compare
