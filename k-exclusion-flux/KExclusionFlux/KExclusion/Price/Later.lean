/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Apart.TwoWays
public import KExclusionFlux.KExclusion.Price.Cross
public import KExclusionFlux.KExclusion.Price.Flat
public import KExclusionFlux.KExclusion.Price.Units

/-!
# New clocks in a region, and later contacts

Let `ω` and `ω'` be readings that differ only in a region `H`.  Suppose that in `ω` no way between
two points of `H` costs much more than the typical price `τ` (`Calm`).

* `Route.exists_saves`: if a route is much cheaper in `ω'` than the best way with the same ends in
  `ω`, then a piece of it, between two points of `H`, is much cheaper than `τ` in `ω'`.
* `exists_saves_of_flat_lt`: so if the best way to the flat end is much cheaper in `ω'` than in `ω`,
  then there is one such piece.
* `exists_two_saves`: suppose that the best ways of both families are much cheaper in `ω'` than in
  `ω`, and that in `ω'` the two families have a contact after the time of `H`.  Then there are two
  such pieces, and they are never at the same place at the same moment.

*Why.*  At a contact a way of the first family and a way of the second family are both nearly best.
After `H` nothing has changed.  So both must have saved much in `H`, and by
`exists_apart_routes` they don't meet before the contact.

This is the step "After the end of `H` there is no contact" in Section 4 of the page
`k-exclusion-is-rough-at-every-density-proof` of this repository.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory

namespace KExclusionFlux.KExclusion.Price

variable {a b : ℝ} {τ : ℕ → ℤ → ℝ} {H : Set (ℤ × ℕ)} {g r : ℝ} {ω ω' : Blocks} {t L : ℕ}

/-- Between any two points of `H` a way costs at most `g` more than the typical price `τ` of the
whole units of time between them, with all rings in the two units at its ends. -/
def Calm (a b : ℝ) (τ : ℕ → ℤ → ℝ) (H : Set (ℤ × ℕ)) (g : ℝ) (ω : Blocks) : Prop :=
  ∀ (u z : ℤ) (k₁ k₂ : ℕ), (u, k₁) ∈ H → (z, k₂) ∈ H → k₁ ≤ k₂ →
    ((ω (u, k₁)).1 : ℝ) + price a b Set.univ ω (k₁ + 1) (k₂ - (k₁ + 1)) u z +
      ((ω (z, k₂)).1 : ℝ) ≤ τ (k₂ - (k₁ + 1)) (z - u) + g

/-- All spots of the piece lie in the time from `t` to `t + L`. -/
def Piece.Within (q : Piece) (t L : ℕ) : Prop :=
  ∀ s ∈ q.spots, t ≤ s.unit ∧ s.unit < t + L

/-- **A route that has become much cheaper has a cheap piece in the region.** -/
theorem Route.exists_saves (ha : 0 ≤ a) (hb : 0 ≤ b) (ρ : Route) (hω : ∀ e ∉ H, ω e = ω' e)
    (hH : ∀ e ∈ H, t ≤ e.2 ∧ e.2 < t + L) (hc : Calm a b τ H g ω) (hgr : 0 ≤ g + r)
    (h : ρ.price a b ω' + (g + r) < Price.price a b Set.univ ω ρ.m ρ.n ρ.x ρ.y) :
    ∃ q : Piece, q.spots ⊆ ρ.toPiece.spots ∧ q.Within t L ∧ q.Saves a b τ H r ω' := by
  by_cases hv : ∃ s ∈ ρ.toPiece.spots, s.block ∈ H
  · obtain ⟨v⟩ := ρ.nonempty_visit H hv
    obtain ⟨i1, i2, i3, i4⟩ := v.spans
    refine ⟨v.q, fun s hs ↦ ?_, fun s hs ↦ ?_, v.k₁, v.k₂, ⟨i1, i2, i3, i4⟩, ?_⟩
    · rw [v.spots_eq]
      exact List.mem_append_left _ (List.mem_append_right _ hs)
    · obtain ⟨j1, j2⟩ := v.unit_mem s hs
      exact ⟨(hH _ i1).1.trans j1, j2.trans_lt (hH _ i2).2⟩
    · have h1 := v.price_le a b ha hb ω
      have h2 := v.add_le a b ω'
      have h3 := hc v.q.x v.q.y v.k₁ v.k₂ i1 i2 i3
      have h4 : pathPrice a b ω ρ.x v.before v.q.x = pathPrice a b ω' ρ.x v.before v.q.x :=
        pathPrice_congr a b v.q.x _ (fun s hs ↦ hω _ (v.before_notMem s hs)) ρ.x
      have h5 : pathPrice a b ω v.q.y v.after ρ.y = pathPrice a b ω' v.q.y v.after ρ.y :=
        pathPrice_congr a b ρ.y _ (fun s hs ↦ hω _ (v.after_notMem s hs)) v.q.y
      rw [h4, h5] at h1
      linarith
  · have h1 := ρ.price_le_of_notMem ha hb (fun s hs hsH ↦ hv ⟨s, hs, hsH⟩)
      (ω := ω') (ω' := ω) fun e he ↦ (hω e he).symm
    linarith

variable {K p : ℝ}

/-- **If the best way to the flat end has become much cheaper, then there is a cheap piece.** -/
theorem exists_saves_of_flat_lt (hp : 0 < p) (hpK : p < K) (hω : ∀ e ∉ H, ω e = ω' e)
    (hH : ∀ e ∈ H, t ≤ e.2 ∧ e.2 < t + L) (hc : Calm (K - p) p τ H g ω) (hgr : 0 ≤ g + r)
    {N : ℕ} {x : ℤ}
    (h : flat K p ω' 0 N x + (g + r) < flat K p ω 0 N x) :
    ∃ q : Piece, q.Within t L ∧ q.Saves (K - p) p τ H r ω' := by
  have ha : 0 ≤ K - p := (sub_pos.2 hpK).le
  obtain ⟨y, hy⟩ := exists_flat hp hpK ω' 0 N x
  have h1 := flat_le_price (K := K) (p := p) ω 0 N x y
  obtain ⟨z, w, -, h2⟩ := (price_lt_iff ha hp.le mem_all ω' 0 N x y
    (price (K - p) p Set.univ ω 0 N x y - (g + r))).1 (by linarith)
  obtain ⟨q, -, h3⟩ := Route.exists_saves ha hp.le ⟨0, N, x, y, z, w⟩ hω hH hc hgr (by
    change Route.price (K - p) p ω' ⟨0, N, x, y, z, w⟩ + (g + r) <
      price (K - p) p Set.univ ω 0 N x y
    linarith)
  exact ⟨q, h3⟩

/-- **A later contact needs two cheap pieces that don't meet.** -/
theorem exists_two_saves (hp : 0 < p) (hpK : p < K) (hω : ∀ e ∉ H, ω e = ω' e)
    (hH : ∀ e ∈ H, t ≤ e.2 ∧ e.2 < t + L) (hc : Calm (K - p) p τ H g ω) (hgr : 0 ≤ g + r)
    {l : ℤ} {c j : ℝ} {N k : ℕ} (hkN : k ≤ N) (htk : t + L ≤ k) (hk : Contact K p ω' l c N j k)
    (h : min (flat K p ω' 0 N 0) (flat K p ω' 0 N l + c) + (j + K + (g + r)) <
      min (flat K p ω 0 N 0) (flat K p ω 0 N l + c)) :
    ∃ q q' : Piece, q.Within t L ∧ q'.Within t L ∧ q.Apart q' ∧ q.Saves (K - p) p τ H r ω' ∧
      q'.Saves (K - p) p τ H r ω' := by
  have ha : 0 ≤ K - p := (sub_pos.2 hpK).le
  obtain ⟨z, ⟨b1, b2⟩, hz⟩ := hk
  -- after the region nothing has changed
  have hF : ∀ y, flat K p ω' k (N - k) y = flat K p ω k (N - k) y := fun y ↦
    flat_congr K p (N - k) y fun e he ↦
      (hω e fun h1 ↦ absurd (hH e h1).2 (not_lt.2 (htk.trans he))).symm
  -- the ways over the border cost at least as much as the best ways
  have h1 : ∀ x y : ℤ, flat K p ω 0 N x ≤
      price (K - p) p Set.univ ω 0 k x y + flat K p ω k (N - k) y := by
    intro x y
    have h2 := flat_le_add hp hpK ω 0 k (N - k) x y
    rwa [Nat.zero_add, Nat.add_sub_cancel' hkN] at h2
  have h2 := h1 0 z
  have h3 := h1 l (z + 1)
  -- one step beyond the border
  have t1 : toll (K - p) p z (z + 1) = K - p := by
    have h := toll_right ha hp.le (z + 1)
    rwa [add_sub_cancel_right] at h
  have t2 := toll_left ha hp.le z
  have h4 := price_le_add_toll ha hp.le mem_all ω' 0 k 0 z (z + 1)
  have h5 : flat K p ω k (N - k) (z + 1) ≤ p + flat K p ω k (N - k) z := by
    obtain ⟨v, hv⟩ := exists_flat hp hpK ω k (N - k) z
    have h6 := flat_le_price (K := K) (p := p) ω k (N - k) (z + 1) v
    have h7 := price_le_toll_add ha hp.le mem_all ω k (N - k) (z + 1) z v
    rw [t2] at h7
    linarith
  rw [t1] at h4
  rw [hF] at hz
  have m1 := min_le_left (flat K p ω 0 N 0) (flat K p ω 0 N l + c)
  have m2 := min_le_right (flat K p ω 0 N 0) (flat K p ω 0 N l + c)
  -- two routes that don't meet
  obtain ⟨ρ, ρ', hρ, ⟨e1, e2, e3, e4⟩, ⟨e1', e2', e3', e4'⟩, p1, p2⟩ :=
    exists_apart_routes ha hp.le ω' (n := k) (x := 0) (x' := l) (y := z) (y' := z + 1)
      (s := price (K - p) p Set.univ ω 0 k 0 z - (g + r))
      (s' := price (K - p) p Set.univ ω 0 k l (z + 1) - (g + r)) (by linarith) (by linarith)
      (by linarith)
  obtain ⟨q, hq, hw, hs⟩ := ρ.exists_saves ha hp.le hω hH hc hgr (by
    rw [e1, e2, e3, e4]
    linarith)
  obtain ⟨q', hq', hw', hs'⟩ := ρ'.exists_saves ha hp.le hω hH hc hgr (by
    rw [e1', e2', e3', e4']
    linarith)
  exact ⟨q, q', hw, hw', hρ.toPiece.of_subset hq hq', hs, hs'⟩

/-! ### Which handicaps have a contact -/

/-- At a contact both families can reach the end at nearly the same price.  So the handicap is close
to the difference of the two least prices. -/
theorem Contact.mem_Icc (hp : 0 < p) (hpK : p < K) {l : ℤ} {c j : ℝ} {N k : ℕ} (hkN : k ≤ N)
    (h : Contact K p ω l c N j k) :
    c ∈ Set.Icc (flat K p ω 0 N 0 - flat K p ω 0 N l - j)
      (flat K p ω 0 N 0 - flat K p ω 0 N l + j + K) := by
  have ha : 0 ≤ K - p := (sub_pos.2 hpK).le
  obtain ⟨z, ⟨b1, b2⟩, hz⟩ := h
  have h1 : ∀ x y : ℤ, flat K p ω 0 N x ≤
      price (K - p) p Set.univ ω 0 k x y + flat K p ω k (N - k) y := by
    intro x y
    have h2 := flat_le_add hp hpK ω 0 k (N - k) x y
    rwa [Nat.zero_add, Nat.add_sub_cancel' hkN] at h2
  have h2 := h1 0 z
  have h3 := h1 l z
  have t1 : toll (K - p) p z (z + 1) = K - p := by
    have h := toll_right ha hp.le (z + 1)
    rwa [add_sub_cancel_right] at h
  have t2 := toll_left ha hp.le z
  have h4 := price_le_add_toll ha hp.le mem_all ω 0 k 0 z (z + 1)
  have h5 := price_le_add_toll ha hp.le mem_all ω 0 k l (z + 1) z
  rw [t1] at h4
  rw [t2] at h5
  have m1 := min_le_left (flat K p ω 0 N 0) (flat K p ω 0 N l + c)
  have m2 := min_le_right (flat K p ω 0 N 0) (flat K p ω 0 N l + c)
  exact ⟨by linarith, by linarith⟩

end KExclusionFlux.KExclusion.Price
