/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Apart.Renew
public import KExclusionFlux.KExclusion.Price.Excess
public import KExclusionFlux.KExclusion.Price.Later

/-!
# A cheap way through a region with new clocks makes a last contact

Two families of ways start at the time `0` at the places `0` and `l`, the second one with the
handicap `c`.  At the time `k` the way over their border costs at most `h` more than the best way.
Later this way goes from the place `u` at the time `t` to the place `u + d` at the time `t + T`.
A region `H` begins at `(u, t)` and lasts for the time `L`.  The slab from `t` to `t + T` is good
(`GoodSlab`): its prices are close to the typical ones, and with new clocks in `H` two savings are
unlikely.

`GoodSlab.exists_last_contact`: give `H` new clocks for which some way through `H` costs `M * h`
less than usual, but for which there are no two savings.  Then for some whole number
`j ≤ 2 * M * h` the time `k` is a contact with the allowance `j`, and after the end of `H` there is
no contact with this allowance.

So with the new clocks `k` is close to the last contact, and there are only few such times.

This is the step "Redraw the tube" in Section 4 of the page
`k-exclusion-is-rough-at-every-density-proof` of this repository.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

variable {a b : ℝ} {τ : ℕ → ℤ → ℝ} {H : Set (ℤ × ℕ)} {t T L : ℕ} {r r' g : ℝ} {ω ω' : Blocks}

/-! ### Two savings -/

/-- Two pieces of routes in the time from `t` to `t + L` are never at the same place at the same
moment and save `r` each between points of `H`, or one saves `r'`. -/
def TwoSavings (a b : ℝ) (τ : ℕ → ℤ → ℝ) (H : Set (ℤ × ℕ)) (t L : ℕ) (r r' : ℝ) : Set Blocks :=
  {ω | (∃ q q' : Piece, q.Within t L ∧ q'.Within t L ∧ q.Apart q' ∧ q.Saves a b τ H r ω ∧
    q'.Saves a b τ H r ω) ∨ ∃ q : Piece, q.Within t L ∧ q.Saves a b τ H r' ω}

/-- What a piece saves depends only on the clocks in its time. -/
theorem Piece.Saves.congr {q : Piece} (hq : q.Within t L)
    (h : ∀ e : ℤ × ℕ, t ≤ e.2 → e.2 < t + L → ω e = ω' e) (hs : q.Saves a b τ H r ω) :
    q.Saves a b τ H r ω' := by
  obtain ⟨k₁, k₂, h1, h2⟩ := hs
  refine ⟨k₁, k₂, h1, ?_⟩
  have h3 : q.price a b ω = q.price a b ω' :=
    pathPrice_congr a b q.y _ (fun s hs ↦ h s.block (hq s hs).1 (hq s hs).2) q.x
  rwa [← h3]

theorem TwoSavings.congr (h : ∀ e : ℤ × ℕ, t ≤ e.2 → e.2 < t + L → ω e = ω' e)
    (hω : ω ∈ TwoSavings a b τ H t L r r') : ω' ∈ TwoSavings a b τ H t L r r' := by
  rcases hω with ⟨q, q', h1, h2, h3, h4, h5⟩ | ⟨q, h1, h2⟩
  · exact Or.inl ⟨q, q', h1, h2, h3, h4.congr h1 h, h5.congr h2 h⟩
  · exact Or.inr ⟨q, h1, h2.congr h1 h⟩

/-! ### Good slabs -/

/-- The slab from `t` to `t + T` is good for a way that goes in it from `u` to `u + d`. -/
structure GoodSlab (a b : ℝ) (τ : ℕ → ℤ → ℝ) (H : Set (ℤ × ℕ)) (t T L : ℕ) (u Y d : ℤ)
    (g r r' : ℝ) (P : ℝ≥0∞) (ω : Blocks) : Prop where
  /-- The way is not much cheaper than usual. -/
  lower : τ T d - g ≤ price a b Set.univ ω t T u (u + d)
  /-- From the end of `H` the price to the same place is not much higher than usual. -/
  rest : price a b Set.univ ω (t + L) (T - L) (u + Y) (u + d) ≤ τ (T - L) (d - Y) + g
  /-- In `H` nothing costs much more than usual. -/
  calm : Calm a b τ H g ω
  /-- New clocks in `H` hardly ever give two savings. -/
  two : blockLaw {ω' | renewOn H ω ω' ∈ TwoSavings a b τ H t L r r'} ≤ P

/-- Whether a slab is good depends only on its clocks. -/
theorem GoodSlab.congr {u Y d : ℤ} {P : ℝ≥0∞} (hLT : L ≤ T)
    (hH : ∀ e ∈ H, t ≤ e.2 ∧ e.2 < t + L)
    (h : ∀ e : ℤ × ℕ, t ≤ e.2 → e.2 < t + T → ω e = ω' e)
    (hω : GoodSlab a b τ H t T L u Y d g r r' P ω) :
    GoodSlab a b τ H t T L u Y d g r r' P ω' := by
  refine ⟨?_, ?_, fun v z k₁ k₂ h1 h2 h3 ↦ ?_, ?_⟩
  · rw [← price_congr_time (A := Set.univ) (ω := ω) (m := t) (n := T)
      (fun i k _ h1 h2 ↦ h (i, k) h1 h2) u (u + d)]
    exact hω.lower
  · rw [← price_congr_time (A := Set.univ) (ω := ω) (m := t + L) (n := T - L) (fun i k _ h1 h2 ↦
      h (i, k) (show t ≤ k by omega) (show k < t + T by omega)) (u + Y) (u + d)]
    exact hω.rest
  · have h4 := hω.calm v z k₁ k₂ h1 h2 h3
    have h5 := hH _ h1
    have h6 := hH _ h2
    have h7 : t ≤ k₁ := h5.1
    have h8 : k₂ < t + L := h6.2
    rwa [h (v, k₁) h7 (show k₁ < t + T by omega), h (z, k₂) (show t ≤ k₂ by omega)
      (show k₂ < t + T by omega), price_congr_time (A := Set.univ) (ω := ω) (ω' := ω')
        (m := k₁ + 1) (n := k₂ - (k₁ + 1)) (fun i k _ h9 h10 ↦
          h (i, k) (show t ≤ k by omega) (show k < t + T by omega)) v z] at h4
  · refine (measure_mono fun ω'' hω'' ↦ ?_).trans hω.two
    refine TwoSavings.congr (fun e h1 h2 ↦ ?_) hω''
    by_cases he : e ∈ H
    · rw [renewOn_of_mem he, renewOn_of_mem he]
    · rw [renewOn_of_notMem he, renewOn_of_notMem he]
      exact (h e h1 (by omega)).symm

/-! ### The last contact -/

variable {K p : ℝ}

/-- The best way to the flat end costs at most as much as one that goes over `(y, t)`. -/
theorem flat_le_via (hp : 0 < p) (hpK : p < K) (ω : Blocks) {k t N : ℕ} (hkt : k ≤ t) (htN : t ≤ N)
    (x y : ℤ) : flat K p ω k (N - k) x ≤
      price (K - p) p Set.univ ω k (t - k) x y + flat K p ω t (N - t) y := by
  have h := flat_le_add hp hpK ω k (t - k) (N - t) x y
  have h1 : t - k + (N - t) = N - k := by omega
  rwa [h1, Nat.add_sub_cancel' hkt] at h

/-- **New clocks in a region of a good slab make a last contact.** -/
theorem GoodSlab.exists_last_contact (hp : 0 < p) (hpK : p < K) {A : Set (ℤ × ℕ)}
    {M h : ℝ} {P : ℝ≥0∞} {l z u Y d : ℤ} {c : ℝ} {N k : ℕ}
    (hω : GoodSlab (K - p) p τ H t T L u Y d (h / 4) ((M - 4) * h) (11 / 5 * (M * h)) P ω)
    (hM : 4 ≤ M) (hh : K + 2 ≤ 2 * h) (hLT : L ≤ T) (hkt : k ≤ t) (htN : t + T ≤ N)
    (hH : ∀ e ∈ H, t ≤ e.2 ∧ e.2 < t + L)
    (hA : ∀ e ∈ A, t ≤ e.2 → e.2 < t + L → e ∈ H) (hA' : ∀ i : ℕ, ∃ v : ℤ, (v, i) ∈ A)
    (hline : τ L Y + τ (T - L) (d - Y) ≤ τ T d + h / 4)
    (hz : IsBorder K p ω l c k z)
    (hzc : price (K - p) p Set.univ ω 0 k 0 z + flat K p ω k (N - k) z ≤
      min (flat K p ω 0 N 0) (flat K p ω 0 N l + c) + h)
    (hway : price (K - p) p Set.univ ω k (t - k) z u + (price (K - p) p Set.univ ω t T u (u + d) +
      flat K p ω (t + T) (N - (t + T)) (u + d)) ≤ flat K p ω k (N - k) z)
    (hcheap : price (K - p) p A ω' t L u (u + Y) < τ L Y - M * h)
    (htwo : renewOn H ω ω' ∉
      TwoSavings (K - p) p τ H t L ((M - 4) * h) (11 / 5 * (M * h))) :
    ∃ j : ℕ, (j : ℝ) ≤ 2 * (M * h) ∧ Contact K p (renewOn H ω ω') l c N j k ∧
      ∀ k', t + L ≤ k' → k' ≤ N → ¬ Contact K p (renewOn H ω ω') l c N j k' := by
  have hK : 0 < K := hp.trans hpK
  have hh0 : 0 < h := by linarith
  have hMh : 4 * h ≤ M * h := mul_le_mul_of_nonneg_right hM hh0.le
  obtain ⟨ω'', hω''⟩ : ∃ ω'', ω'' = renewOn H ω ω' := ⟨_, rfl⟩
  rw [← hω''] at htwo ⊢
  have hout : ∀ e ∉ H, ω e = ω'' e := fun e he ↦ by
    rw [hω'', renewOn_of_notMem he]
  have hin : ∀ e ∈ H, ω' e = ω'' e := fun e he ↦ by
    rw [hω'', renewOn_of_mem he]
  -- before the slab and after `H` nothing has changed
  have hearly : ∀ e : ℤ × ℕ, e.2 < t → ω e = ω'' e := fun e he ↦
    hout e fun h1 ↦ absurd (hH e h1).1 (not_le.2 he)
  have hlate : ∀ e : ℤ × ℕ, t + L ≤ e.2 → ω e = ω'' e := fun e he ↦
    hout e fun h1 ↦ absurd (hH e h1).2 (not_lt.2 he)
  have e1 : ∀ x y : ℤ, price (K - p) p Set.univ ω 0 k x y = price (K - p) p Set.univ ω'' 0 k x y :=
    fun x y ↦ price_congr_early (K - p) p x y fun e he ↦ hearly e (by omega)
  have e2 : price (K - p) p Set.univ ω k (t - k) z u =
      price (K - p) p Set.univ ω'' k (t - k) z u :=
    price_congr_early (K - p) p z u fun e he ↦ hearly e (by omega)
  have e3 : price (K - p) p Set.univ ω (t + L) (T - L) (u + Y) (u + d) =
      price (K - p) p Set.univ ω'' (t + L) (T - L) (u + Y) (u + d) :=
    price_congr_late (K - p) p _ _ hlate
  have e4 : flat K p ω (t + T) (N - (t + T)) (u + d) =
      flat K p ω'' (t + T) (N - (t + T)) (u + d) :=
    flat_congr K p _ _ fun e he ↦ hlate e (by omega)
  have e5 : price (K - p) p A ω' t L u (u + Y) = price (K - p) p A ω'' t L u (u + Y) :=
    price_congr_time (fun i k' h1 h2 h3 ↦ hin _ (hA _ h1 h2 h3)) _ _
  -- the way over the border has become cheaper
  obtain ⟨U, hU⟩ : ∃ U, U = min (flat K p ω 0 N 0) (flat K p ω 0 N l + c) := ⟨_, rfl⟩
  obtain ⟨U'', hU''⟩ : ∃ U'', U'' = min (flat K p ω'' 0 N 0) (flat K p ω'' 0 N l + c) := ⟨_, rfl⟩
  have h1 : price (K - p) p Set.univ ω'' 0 k 0 z + flat K p ω'' k (N - k) z ≤
      U - (M - 7 / 4) * h := by
    have g1 := flat_le_via hp hpK ω'' hkt (show t ≤ N by omega) z u
    have g2 := flat_le_via hp hpK ω'' (Nat.le_add_right t L) (show t + L ≤ N by omega) u (u + Y)
    have g3 := flat_le_via hp hpK ω'' (Nat.add_le_add_left hLT t) htN (u + Y) (u + d)
    rw [Nat.add_sub_cancel_left] at g2
    rw [Nat.add_sub_add_left] at g3
    have g4 := price_le_price (a := K - p) (b := p) hA' (Set.subset_univ A) ω'' t L u (u + Y)
    have g5 := hω.lower
    have g6 := hω.rest
    rw [e5] at hcheap
    rw [e2, e4] at hway
    rw [e3] at g6
    rw [e1, ← hU] at hzc
    linarith
  have h2 : U'' ≤ price (K - p) p Set.univ ω'' 0 k 0 z + flat K p ω'' k (N - k) z := by
    have g1 := flat_le_via hp hpK ω'' (Nat.zero_le k) (show k ≤ N by omega) 0 z
    rw [Nat.sub_zero, Nat.sub_zero] at g1
    rw [hU'']
    exact (min_le_left _ _).trans g1
  -- the best way has not become much cheaper than that
  have h3 : U ≤ U'' + (h / 4 + 11 / 5 * (M * h)) := by
    by_contra hcon
    have g0 : 0 ≤ h / 4 + 11 / 5 * (M * h) := by linarith
    have g1 : ∃ x : ℤ, flat K p ω'' 0 N x + (h / 4 + 11 / 5 * (M * h)) < flat K p ω 0 N x := by
      have m1 := min_le_left (flat K p ω 0 N 0) (flat K p ω 0 N l + c)
      have m2 := min_le_right (flat K p ω 0 N 0) (flat K p ω 0 N l + c)
      rw [← hU] at m1 m2
      rcases min_choice (flat K p ω'' 0 N 0) (flat K p ω'' 0 N l + c) with g2 | g2
      · rw [← hU''] at g2
        exact ⟨0, by linarith⟩
      · rw [← hU''] at g2
        exact ⟨l, by linarith⟩
    obtain ⟨x, hx⟩ := g1
    obtain ⟨q, hq, hqs⟩ := exists_saves_of_flat_lt hp hpK hout hH hω.calm g0 hx
    exact htwo (Or.inr ⟨q, hq, hqs⟩)
  obtain ⟨s, hs⟩ : ∃ s, s = U - (M - 7 / 4) * h - U'' := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by linarith
  have hj1 := Nat.le_ceil s
  have hj2 := Nat.ceil_lt_add_one hs0
  refine ⟨⌈s⌉₊, by linarith, ⟨z, ?_, ?_⟩, fun k' hk' hk'N hcon ↦ ?_⟩
  · unfold IsBorder at hz ⊢
    rwa [e1, e1, e1, e1] at hz
  · rw [← hU'']
    linarith
  · have g0 : 0 ≤ h / 4 + (M - 4) * h := by linarith
    obtain ⟨q, q', hq, hq', hqq, hs1, hs2⟩ := exists_two_saves hp hpK hout hH hω.calm g0 hk'N hk'
      hcon (by
        rw [← hU'', ← hU]
        linarith)
    exact htwo (Or.inl ⟨q, q', hq, hq', hqq, hs1, hs2⟩)

end KExclusionFlux.KExclusion.Price
