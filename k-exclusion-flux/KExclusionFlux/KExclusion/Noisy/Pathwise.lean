/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Noisy.Segments
public import KExclusionFlux.KExclusion.Price.Turning

/-!
# If two families of ways meet well, `m` fresh places make a flat end cheaper

Two families of ways start at the places `0` and `l`, and go to a flat end at the time `N`.  Their
best ways meet first in the unit of time number `k`, at a good place.  Suppose that the `m` fresh
clocks are silent in this unit and in the `Q` units before it.  Let the second family have the
handicap `c`, and let `D` be the difference of the prices of the two families.

`exists_gain`: in the new picture, where the second family starts at `l + m`, some end is cheaper
by one than the cheapest end in the old picture.  This is so for all handicaps `c` between `D - 1`
and `D`, or for all those between `D` and `D + 1`.

*Proof.*  After the meeting both families have a common best way.  It goes on to a place `w`, at
the time `k + 1 + Q`.  If `w` isn't to the right of the meeting place, then the best way of the
first family has come there slowly (`exists_slow`), and `FirstMeeting.gain_second` applies.  If `w`
isn't to the left, then the best way of the second family has come slowly, and
`FirstMeeting.gain_first` applies.

*Credits.*  The plan, to compare the two systems along the best ways around their meeting, is that
of S. Armstrong, hexagon:2612.02098.  See also `KExclusion/Noisy/Strip` and
`KExclusion/Noisy/Fresh`.
-/

@[expose] public section

set_option autoImplicit false

namespace KExclusionFlux.KExclusion.Noisy

open Finset (Icc)
open Growth Growth.Rings
open Price

/-! ### Fares of longer lists -/

section Lists

variable {a b : ℝ} {s : Finset ℤ} {m : ℕ}

/-- With more rings at the start a way is not cheaper. -/
theorem fare_le_append_left (hab : 0 ≤ a + b) (l w : List (↥s ⊕ Fin m)) (z y : ℤ) :
    fare a b w z y ≤ fare a b (l ++ w) z y := by
  have h1 : fare a b (l ++ w) z y = oldRun a b w (oldRun a b l (startAt a b z 0)) y :=
    congrFun (oldRun_append a b l w (startAt a b z 0)) y
  rw [h1]
  exact oldRun_mono a b w (le_oldRun (fair_startAt hab z 0) l) y

/-- With more rings at the end a way is not cheaper. -/
theorem fare_le_append_right (hab : 0 ≤ a + b) (w l : List (↥s ⊕ Fin m)) (z y : ℤ) :
    fare a b w z y ≤ fare a b (w ++ l) z y := by
  have h1 : fare a b (w ++ l) z y = oldRun a b l (fare a b w z) y :=
    congrFun (oldRun_append a b w l (startAt a b z 0)) y
  rw [h1]
  exact le_oldRun (fair_fare hab w z) l y

/-- A best way is somewhere between two lists of rings. -/
theorem exists_fare_append (hab : 0 ≤ a + b) (l₁ l₂ : List (↥s ⊕ Fin m)) (z y : ℤ) :
    ∃ q, fare a b l₁ z q + fare a b l₂ q y = fare a b (l₁ ++ l₂) z y := by
  obtain ⟨q, hq⟩ := exists_fare hab l₂ y (fair_fare hab l₁ z)
  exact ⟨q, hq.trans (congrFun (oldRun_append a b l₁ l₂ (startAt a b z 0)) y).symm⟩

/-- Numbers that begin at most at `n` and end above `n` pass `n` in one step. -/
theorem exists_step {f : ℕ → ℕ} {n : ℕ} (h0 : f 0 ≤ n) (N : ℕ) :
    n < f N → ∃ k < N, f k ≤ n ∧ n < f (k + 1) := by
  induction N with
  | zero => exact fun h ↦ absurd h (not_lt.2 h0)
  | succ N ih =>
    intro h
    rcases le_or_gt (f N) n with h1 | h1
    · exact ⟨N, Nat.lt_succ_self N, h1, h⟩
    · obtain ⟨k, hk, h2⟩ := ih h1
      exact ⟨k, hk.trans (Nat.lt_succ_self N), h2⟩

end Lists

/-! ### Prices and the list of the rings -/

section Cuts

variable {K p : ℝ} {lo hi : ℤ} {m N j k Q : ℕ} {η : Blocks} {W : ℕ → List (↥(Icc lo hi) ⊕ Fin m)}
  {l₁ l₂ r w : List (↥(Icc lo hi) ⊕ Fin m)} {x y y₀ z u : ℤ}

theorem Segmented.prefix (hW : Segmented (K - p) p η N W) (hj : j ≤ N) : W j <+: W N := by
  obtain ⟨w, hw, _⟩ := hW.split j N hj le_rfl
  exact ⟨w, hw.symm⟩

/-- The price of a way from the start is the price after the rings. -/
theorem Segmented.whole (hW : Segmented (K - p) p η N W) (hj : j ≤ N) (z y : ℤ) :
    fare (K - p) p (W j) z y = price (K - p) p Set.univ η 0 j z y := by
  obtain ⟨w, h1, h2⟩ := hW.split 0 j (Nat.zero_le j) hj
  rw [h1, hW.zero, List.nil_append, h2, Nat.sub_zero]

/-- A best way in terms of prices is a best way in terms of the rings. -/
theorem Segmented.best (hW : Segmented (K - p) p η N W) (hp : 0 < p) (hpK : p < K) (hj : j ≤ N)
    (h : price (K - p) p Set.univ η 0 j x y₀ + flat K p η j (N - j) y₀ = flat K p η 0 N x)
    (hy : price (K - p) p Set.univ η j (N - j) y₀ y = flat K p η j (N - j) y₀)
    (hw : W N = W j ++ w)
    (hw' : ∀ z y, fare (K - p) p w z y = price (K - p) p Set.univ η j (N - j) z y) :
    oldRun (K - p) p (W j) (startAt (K - p) p x 0) y₀ + fare (K - p) p w y₀ y =
        oldRun (K - p) p (W j ++ w) (startAt (K - p) p x 0) y ∧
      oldRun (K - p) p (W N) (startAt (K - p) p x 0) y = flat K p η 0 N x := by
  have hab : 0 ≤ K - p + p := by linarith
  have h1 : oldRun (K - p) p (W j) (startAt (K - p) p x 0) y₀ =
      price (K - p) p Set.univ η 0 j x y₀ := hW.whole hj x y₀
  have h2 : flat K p η 0 N x ≤ oldRun (K - p) p (W N) (startAt (K - p) p x 0) y :=
    (flat_le_price K p η 0 N x y).trans_eq (hW.whole le_rfl x y).symm
  have h3 := oldRun_le_fare hab (Fair.oldRun (fair_startAt hab x 0) (W j)) w y₀ y
  rw [← oldRun_append, ← hw] at h3
  have h4 := hw' y₀ y
  rw [← hw]
  exact ⟨le_antisymm (by linarith) h3, le_antisymm (by linarith) h2⟩

/-- A best way in terms of the rings is a best way in terms of prices. -/
theorem Segmented.meets_half (hW : Segmented (K - p) p η N W) (hp : 0 < p) (hpK : p < K)
    (hj : j ≤ N) (e : W N = l₁ ++ (r ++ w)) (e' : W j = l₁ ++ r)
    (hw : ∀ z y, fare (K - p) p w z y = price (K - p) p Set.univ η j (N - j) z y)
    (hu : fare (K - p) p r z u + fare (K - p) p w u y = fare (K - p) p (r ++ w) z y)
    (hm : oldRun (K - p) p l₁ (startAt (K - p) p x 0) z + fare (K - p) p (r ++ w) z y =
      oldRun (K - p) p (l₁ ++ (r ++ w)) (startAt (K - p) p x 0) y)
    (hy : oldRun (K - p) p (W N) (startAt (K - p) p x 0) y = flat K p η 0 N x) :
    price (K - p) p Set.univ η 0 j x u + flat K p η j (N - j) u = flat K p η 0 N x := by
  have hab : 0 ≤ K - p + p := by linarith
  have h1 := flat_le_add hp hpK η 0 j (N - j) x u
  rw [Nat.zero_add, Nat.add_sub_cancel' hj] at h1
  have h2 : price (K - p) p Set.univ η 0 j x u ≤
      oldRun (K - p) p l₁ (startAt (K - p) p x 0) z + fare (K - p) p r z u := by
    have h3 := oldRun_le_fare hab (Fair.oldRun (fair_startAt hab x 0) l₁) r z u
    rw [← oldRun_append, ← e'] at h3
    exact (hW.whole hj x u).symm.le.trans h3
  have h3 := (flat_le_price K p η j (N - j) u y).trans_eq (hw u y).symm
  rw [← e] at hm
  exact le_antisymm (by linarith) h1

/-- **If the families meet after the rings `l₁`, they meet at the next whole time.** -/
theorem Segmented.meetsAt (hW : Segmented (K - p) p η N W) (hp : 0 < p) (hpK : p < K)
    (hj : j ≤ N) (e : W N = l₁ ++ l₂) (hl : l₁.length ≤ (W j).length) {l : ℤ}
    (h1 : oldRun (K - p) p l₁ (startAt (K - p) p 0 0) z + fare (K - p) p l₂ z y =
      oldRun (K - p) p (l₁ ++ l₂) (startAt (K - p) p 0 0) y)
    (h2 : oldRun (K - p) p l₁ (startAt (K - p) p l 0) z + fare (K - p) p l₂ z y =
      oldRun (K - p) p (l₁ ++ l₂) (startAt (K - p) p l 0) y)
    (hy : oldRun (K - p) p (W N) (startAt (K - p) p 0 0) y = flat K p η 0 N 0)
    (hy' : oldRun (K - p) p (W N) (startAt (K - p) p l 0) y = flat K p η 0 N l) :
    MeetsAt K p η l N j := by
  have hab : 0 ≤ K - p + p := by linarith
  obtain ⟨w, e₁, f₁⟩ := hW.split j N hj le_rfl
  obtain ⟨r, hr⟩ : l₁ <+: W j :=
    List.prefix_of_prefix_length_le ⟨l₂, e.symm⟩ (hW.prefix hj) hl
  have g : l₂ = r ++ w := by
    refine List.append_cancel_left (as := l₁) ?_
    rw [← e, e₁, ← hr, List.append_assoc]
  subst g
  obtain ⟨u, hu⟩ := exists_fare_append hab r w z y
  exact ⟨u, hW.meets_half hp hpK hj e hr.symm f₁ hu h1 hy,
    hW.meets_half hp hpK hj e hr.symm f₁ hu h2 hy'⟩

/-- A best way that is at `z` after the rings `l₁`, which end in the unit `k`, passes `z`. -/
theorem Segmented.passes_half (hW : Segmented (K - p) p η N W) (hp : 0 < p) (hpK : p < K)
    (hk : k + 1 ≤ N) (e : W N = l₁ ++ l₂) (h1 : (W k).length ≤ l₁.length)
    (h2 : l₁.length ≤ (W (k + 1)).length)
    (hm : oldRun (K - p) p l₁ (startAt (K - p) p x 0) z + fare (K - p) p l₂ z y =
      oldRun (K - p) p (l₁ ++ l₂) (startAt (K - p) p x 0) y)
    (hy : oldRun (K - p) p (W N) (startAt (K - p) p x 0) y = flat K p η 0 N x) :
    price (K - p) p Set.univ η 0 k x z + flat K p η (k + 1) (N - (k + 1)) z ≤
      flat K p η 0 N x := by
  have hab : 0 ≤ K - p + p := by linarith
  have hk' : k ≤ N := (Nat.le_succ k).trans hk
  obtain ⟨w, e₁, f₁⟩ := hW.split (k + 1) N hk le_rfl
  obtain ⟨r, hr⟩ : W k <+: l₁ :=
    List.prefix_of_prefix_length_le (hW.prefix hk') ⟨l₂, e.symm⟩ h1
  obtain ⟨l', hl'⟩ : l₁ <+: W (k + 1) :=
    List.prefix_of_prefix_length_le ⟨l₂, e.symm⟩ (hW.prefix hk) h2
  have g : l₂ = l' ++ w := by
    refine List.append_cancel_left (as := l₁) ?_
    rw [← e, e₁, ← hl', List.append_assoc]
  have h3 : price (K - p) p Set.univ η 0 k x z ≤
      oldRun (K - p) p l₁ (startAt (K - p) p x 0) z := by
    have h4 := le_oldRun (Fair.oldRun (fair_startAt hab x 0) (W k)) r z
    rw [← oldRun_append, hr] at h4
    exact (hW.whole hk' x z).symm.le.trans h4
  have h4 := (flat_le_price K p η (k + 1) (N - (k + 1)) z y).trans_eq (f₁ z y).symm
  have h5 := fare_le_append_left hab l' w z y
  rw [← g] at h5
  rw [← e] at hm
  linarith

/-- A best way that is at `z` after the rings `l₁`, which end in the unit `k`, passes by `z` at the
end of this unit.  It may wait there. -/
theorem Segmented.passesBy (hW : Segmented (K - p) p η N W) (hp : 0 < p) (hpK : p < K)
    (hk : k + 1 ≤ N) (e : W N = l₁ ++ l₂) (h1 : (W k).length ≤ l₁.length)
    (h2 : l₁.length ≤ (W (k + 1)).length)
    (hm : oldRun (K - p) p l₁ (startAt (K - p) p x 0) z + fare (K - p) p l₂ z y =
      oldRun (K - p) p (l₁ ++ l₂) (startAt (K - p) p x 0) y)
    (hy : oldRun (K - p) p (W N) (startAt (K - p) p x 0) y = flat K p η 0 N x) :
    PassesBy K p η x N (k + 1) z := by
  have hab : 0 ≤ K - p + p := by linarith
  have ha : 0 ≤ K - p := (sub_pos.2 hpK).le
  have hk' : k ≤ N := (Nat.le_succ k).trans hk
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.1 hj
  have hjN : j ≤ N := hjk.trans hk'
  obtain ⟨w, e₁, f₁⟩ := hW.split (k + 1) N hk le_rfl
  obtain ⟨v, e₂, f₂⟩ := hW.split j (k + 1) hj.le hk
  obtain ⟨v', e₃, f₃⟩ := hW.split k (k + 1) (Nat.le_succ k) hk
  obtain ⟨u, e₄, f₄⟩ := hW.split j N hjN le_rfl
  obtain ⟨u', e₅, _⟩ := hW.split j k hjk hk'
  obtain ⟨r, hr⟩ : W k <+: l₁ :=
    List.prefix_of_prefix_length_le (hW.prefix hk') ⟨l₂, e.symm⟩ h1
  obtain ⟨l', hl'⟩ : l₁ <+: W (k + 1) :=
    List.prefix_of_prefix_length_le ⟨l₂, e.symm⟩ (hW.prefix hk) h2
  have g₀ : W j ++ (u' ++ r) = l₁ := by
    rw [← List.append_assoc, ← e₅, hr]
  have g₁ : v = u' ++ r ++ l' := by
    refine List.append_cancel_left (as := W j) ?_
    rw [← e₂, ← hl', ← List.append_assoc, g₀]
  have g₂ : v' = r ++ l' := by
    refine List.append_cancel_left (as := W k) ?_
    rw [← e₃, ← hl', ← hr, List.append_assoc]
  have g₃ : l₂ = l' ++ w := by
    refine List.append_cancel_left (as := l₁) ?_
    rw [← e, e₁, ← hl', List.append_assoc]
  have g₄ : u = u' ++ r ++ l₂ := by
    refine List.append_cancel_left (as := W j) ?_
    rw [← e₄, e, ← List.append_assoc, g₀]
  -- the best way is at `q` at the time `j`
  obtain ⟨q, hq⟩ := exists_fare hab (u' ++ r) z (Fair.oldRun (fair_startAt hab x 0) (W j))
  rw [← oldRun_append, g₀] at hq
  have a1 : oldRun (K - p) p (W j) (startAt (K - p) p x 0) q =
      price (K - p) p Set.univ η 0 j x q := hW.whole hjN x q
  have a2 : flat K p η j (N - j) q ≤ fare (K - p) p (u' ++ r) q z + fare (K - p) p l₂ z y := by
    have b1 := fare_append_le hab (u' ++ r) l₂ q z y
    rw [← g₄, f₄] at b1
    exact (flat_le_price K p η j (N - j) q y).trans b1
  have a3 := flat_le_add hp hpK η 0 j (N - j) x q
  rw [Nat.zero_add, Nat.add_sub_cancel' hjN] at a3
  -- waiting at `z` until the time `k + 1`
  have a4 : fare (K - p) p l' z z ≤ ((η (z, k)).1 : ℝ) := by
    have b1 := fare_le_append_left hab r l' z z
    rw [← g₂, f₃, Nat.add_sub_cancel_left] at b1
    have b2 := price_le_stay (A := Set.univ) (m := k) (n := 1) (z := z) ha hp.le
      (fun _ _ ↦ Set.mem_univ _) η z z
    rw [toll_self, zero_add, add_zero] at b2
    have b3 : heard η z k 1 = ((η (z, k)).1 : ℝ) := by
      unfold heard
      rw [Finset.sum_range_one, Nat.add_zero]
    exact b1.trans (b2.trans b3.le)
  have a5 : price (K - p) p Set.univ η j (k + 1 - j) q z ≤
      fare (K - p) p (u' ++ r) q z + fare (K - p) p l' z z := by
    have b1 := fare_append_le hab (u' ++ r) l' q z z
    rwa [← g₁, f₂] at b1
  have a6 : flat K p η (k + 1) (N - (k + 1)) z ≤ fare (K - p) p l₂ z y := by
    have b1 := fare_le_append_left hab l' w z y
    rw [← g₃, f₁] at b1
    exact (flat_le_price K p η (k + 1) (N - (k + 1)) z y).trans b1
  rw [← e, hy] at hm
  rw [Nat.add_sub_cancel]
  exact ⟨q, by linarith, by linarith⟩

/-- **The prices around the meeting place.**  Some best way is at `z` after the rings `r`, which
begin at the time `k - Q` and end in the unit `k`. -/
theorem Segmented.short (hW : Segmented (K - p) p η N W) (hp : 0 < p) (hpK : p < K)
    (hQ : Q ≤ k) (hk : k + 1 + Q ≤ N) (e : W N = W (k - Q) ++ r ++ l₂)
    (h1 : (W k).length ≤ (W (k - Q) ++ r).length)
    (h2 : (W (k - Q) ++ r).length ≤ (W (k + 1)).length) (z y : ℤ) :
    (∀ q, price (K - p) p Set.univ η (k - Q) Q q z ≤ fare (K - p) p r q z) ∧
      ∃ w, ∀ x q : ℤ,
        oldRun (K - p) p (W (k - Q)) (startAt (K - p) p x 0) q + fare (K - p) p r q z =
          oldRun (K - p) p (W (k - Q) ++ r) (startAt (K - p) p x 0) z →
        oldRun (K - p) p (W (k - Q) ++ r) (startAt (K - p) p x 0) z + fare (K - p) p l₂ z y =
          oldRun (K - p) p (W (k - Q) ++ r ++ l₂) (startAt (K - p) p x 0) y →
        fare (K - p) p r q z + price (K - p) p Set.univ η (k + 1) Q z w ≤
          price (K - p) p Set.univ η (k - Q) (2 * Q + 1) q w := by
  have hab : 0 ≤ K - p + p := by linarith
  obtain ⟨w₁, e₁, f₁⟩ := hW.split (k - Q) k (Nat.sub_le k Q) (by omega)
  obtain ⟨w₂, e₂, f₂⟩ := hW.split (k + 1) (k + 1 + Q) (Nat.le_add_right _ _) hk
  obtain ⟨w₃, e₃, _⟩ := hW.split (k + 1 + Q) N hk le_rfl
  obtain ⟨w₄, e₄, f₄⟩ := hW.split (k - Q) (k + 1 + Q) (by omega) hk
  obtain ⟨r', hr'⟩ : W k <+: W (k - Q) ++ r :=
    List.prefix_of_prefix_length_le (hW.prefix (by omega)) ⟨l₂, e.symm⟩ h1
  obtain ⟨l', hl'⟩ : W (k - Q) ++ r <+: W (k + 1) :=
    List.prefix_of_prefix_length_le ⟨l₂, e.symm⟩ (hW.prefix (by omega)) h2
  have g₁ : r = w₁ ++ r' := by
    refine List.append_cancel_left (as := W (k - Q)) ?_
    rw [← hr', e₁, List.append_assoc]
  have g₂ : l₂ = l' ++ w₂ ++ w₃ := by
    refine List.append_cancel_left (as := W (k - Q) ++ r) ?_
    rw [← e, e₃, e₂, ← hl']
    simp only [List.append_assoc]
  have g₃ : r ++ l₂ = w₄ ++ w₃ := by
    refine List.append_cancel_left (as := W (k - Q)) ?_
    rw [← List.append_assoc, ← e, e₃, e₄, List.append_assoc]
  refine ⟨fun q ↦ ?_, ?_⟩
  · have h3 := f₁ q z
    rw [Nat.sub_sub_self hQ] at h3
    rw [← h3, g₁]
    exact fare_le_append_right hab w₁ r' q z
  · obtain ⟨w, hw⟩ := exists_fare_append hab (l' ++ w₂) w₃ z y
    rw [← g₂] at hw
    refine ⟨w, fun x q hq hz ↦ ?_⟩
    have h3 := fare_le_append_left hab l' w₂ z w
    have h4 := f₂ z w
    have h5 := f₄ q w
    rw [(by omega : k + 1 + Q - (k + 1) = Q)] at h4
    rw [(by omega : k + 1 + Q - (k - Q) = 2 * Q + 1)] at h5
    have h6 := oldRun_le_fare hab (Fair.oldRun (fair_startAt hab x 0) (W (k - Q))) (r ++ l₂) q y
    rw [← oldRun_append, ← List.append_assoc] at h6
    have h7 := fare_append_le hab w₄ w₃ q w y
    rw [← g₃] at h7
    linarith

end Cuts

/-! ### The difference of the prices -/

/-- In no time a way pays only for its steps. -/
theorem price_no_time {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ω : Blocks) (m : ℕ) (x y : ℤ) :
    price a b Set.univ ω m 0 x y = toll a b x y := by
  unfold price
  rw [cost_zero, ENNReal.toReal_ofReal (toll_nonneg ha hb x y)]

/-- **If the families don't meet at the start, the difference of their prices is by one smaller than
its bounds.** -/
theorem sub_flat_mem {K : ℕ} {p : ℝ} (hp : 0 < p) (hpK : p < K) {η : Blocks} {l : ℤ} {N : ℕ}
    (hl : 0 < l) (hno : ¬ MeetsAt K p η l N 0)
    (hD : ∃ n : ℤ, flat K p η 0 N 0 - flat K p η 0 N l = -(p * (l : ℝ)) + (n : ℝ)) :
    -(p * (l : ℝ)) + 1 ≤ flat K p η 0 N 0 - flat K p η 0 N l ∧
      flat K p η 0 N 0 - flat K p η 0 N l + 1 ≤ (K - p) * (l : ℝ) := by
  have ha : 0 ≤ (K : ℝ) - p := (sub_pos.2 hpK).le
  obtain ⟨n, hn⟩ := hD
  have h1 := flat_le_toll_add hp hpK η 0 N l 0
  have h2 := flat_le_toll_add hp hpK η 0 N 0 l
  have t1 : toll ((K : ℝ) - p) p l 0 = p * (l : ℝ) := by
    rw [toll_of_ge ha hp.le hl.le, Int.cast_zero, sub_zero]
  have t2 : toll ((K : ℝ) - p) p 0 l = (K - p) * (l : ℝ) := by
    rw [toll_of_le ha hp.le hl.le, Int.cast_zero, sub_zero]
  have h3 : n ≠ 0 := fun h3 ↦ hno ⟨0, by
      rw [price_no_time ha hp.le, toll_self, zero_add, Nat.sub_zero], by
      rw [price_no_time ha hp.le, t1, Nat.sub_zero]
      rw [h3, Int.cast_zero] at hn
      linarith⟩
  have h4 : (K : ℤ) * l - n ≠ 0 := fun h4 ↦ hno ⟨l, by
      have h5 : (((K : ℤ) * l - n : ℤ) : ℝ) = 0 := by rw [h4, Int.cast_zero]
      push_cast at h5
      rw [price_no_time ha hp.le, t2, Nat.sub_zero]
      linarith, by
      rw [price_no_time ha hp.le, toll_self, zero_add, Nat.sub_zero]⟩
  rw [t1] at h1
  rw [t2] at h2
  have h5 : (0 : ℤ) ≤ n := by
    have h6 : (0 : ℝ) ≤ n := by linarith
    exact Int.cast_nonneg_iff.1 h6
  have h6 : (0 : ℤ) ≤ (K : ℤ) * l - n := by
    have h7 : (0 : ℝ) ≤ (((K : ℤ) * l - n : ℤ) : ℝ) := by
      push_cast
      linarith
    exact Int.cast_nonneg_iff.1 h7
  have h7 : ((1 : ℤ) : ℝ) ≤ n := Int.cast_le.2 (by omega)
  have h8 : ((1 : ℤ) : ℝ) ≤ (((K : ℤ) * l - n : ℤ) : ℝ) := Int.cast_le.2 (by omega)
  push_cast at h7 h8
  constructor <;> linarith

/-! ### The gain -/

/-- **The gain, for each choice of the rings.**  Two families of ways meet well, and they meet first
in the unit of time number `k`.  If the fresh clocks are silent in the units from `k - Q` to `k`,
then a flat end becomes cheaper by one in the new picture, for all handicaps of the second family in
one of two intervals of length one.  They lie between `-(p * l)` and `(K - p) * l`, and their ends
are whole numbers above `-(p * l)`. -/
theorem exists_gain (K : ℕ) {p : ℝ} (hp : 0 < p) (hpK : p < K) {m : ℕ} (hm : 1 ≤ m)
    (hm₁ : 1 ≤ ((K : ℝ) - p) * m - 3 * K) (hm₂ : 1 ≤ p * m - 3 * K) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → ∀ (lo hi l : ℤ) (N k : ℕ) (η : Blocks)
      (W : ℕ → List (↥(Icc lo hi) ⊕ Fin m)), Segmented (K - p) p η N W → lo ≤ 0 → 0 < l → l ≤ hi →
      k + 1 + Q ≤ N → MeetsWellIn K p δ η l N Q k → Quiet W (k - Q) (k + 1) →
        (∃ q : ℤ, flat K p η 0 N 0 - flat K p η 0 N l = -(p * (l : ℝ)) + (q : ℝ)) ∧
        -(p * (l : ℝ)) + 1 ≤ flat K p η 0 N 0 - flat K p η 0 N l ∧
        flat K p η 0 N 0 - flat K p η 0 N l + 1 ≤ (K - p) * (l : ℝ) ∧
        ((∀ c, flat K p η 0 N 0 - flat K p η 0 N l - 1 < c →
          c < flat K p η 0 N 0 - flat K p η 0 N l →
            ∃ y, ((fresh (K - p) p lo hi m).run (start (K - p) p l c m) (W N)).new y ≤
              flat K p η 0 N l + c - 1) ∨
        ∀ c, flat K p η 0 N 0 - flat K p η 0 N l < c →
          c < flat K p η 0 N 0 - flat K p η 0 N l + 1 →
            ∃ y, ((fresh (K - p) p lo hi m).run (start (K - p) p l c m) (W N)).new y ≤
              flat K p η 0 N 0 - 1) := by
  obtain ⟨δ, hδ, h0⟩ := exists_slow K hp hpK
  obtain ⟨Q₀, hslow⟩ := h0 ((K : ℝ) * m + 1)
  refine ⟨δ, hδ, Q₀, fun Q hQ lo hi l N k η W hW hlo hl hhi hkN hwell hquiet ↦ ?_⟩
  obtain ⟨⟨hmeet, hno'⟩, hQk, hwell⟩ := hwell
  have hno : ∀ j ≤ k, ¬ MeetsAt K p η l N j := fun j hj ↦ hno' j (Nat.lt_succ_of_le hj)
  have hab : 0 ≤ (K : ℝ) - p + p := by linarith
  have hK : (0 : ℝ) < K := hp.trans hpK
  have hl' : (0 : ℝ) < l := Int.cast_pos.2 hl
  have hF : Families ((K : ℝ) - p) p (startAt ((K : ℝ) - p) p 0 0) (startAt ((K : ℝ) - p) p l 0) :=
    families_startAt ⟨K, by rw [sub_add_cancel, Int.cast_natCast]⟩ hab hl.le
      (by rw [sub_add_cancel]; exact mul_pos hK hl')
  have hk1 : k + 1 ≤ N := by omega
  -- the end of the common best way
  obtain ⟨y₀, hy₁, hy₂⟩ := hmeet
  obtain ⟨y, hy⟩ := exists_flat hp hpK η (k + 1) (N - (k + 1)) y₀
  obtain ⟨w, ew, fw⟩ := hW.split (k + 1) N hk1 le_rfl
  have b₁ := hW.best hp hpK hk1 hy₁ hy ew fw
  have b₂ := hW.best hp hpK hk1 hy₂ hy ew fw
  rcases exists_firstMeeting ((K : ℝ) - p) p y (W N) (startAt ((K : ℝ) - p) p 0 0)
    (startAt ((K : ℝ) - p) p l 0) with ⟨z, hz⟩ | ⟨l₁, k₀, l₂, z, e, hz⟩
  · exact (hno 0 (Nat.zero_le k) (hW.meetsAt hp hpK (Nat.zero_le N) (l₁ := []) (l₂ := W N)
      (List.nil_append (W N)).symm (Nat.zero_le _) hz.1 hz.2 b₁.2 b₂.2)).elim
  have e' : W N = l₁ ++ [k₀] ++ l₂ := e.trans (append_ring l₁ k₀ l₂)
  have hlen : (l₁ ++ [k₀]).length = l₁.length + 1 := List.length_append
  have m₁ := hz.meets.1
  have m₂ := hz.meets.2
  rw [← oldRun_append] at m₁ m₂
  -- the first meeting is in the unit `k`
  have a0 : l₁.length < (W N).length := by
    rw [e, List.length_append, List.length_cons]
    omega
  obtain ⟨k', hk', a1, a2⟩ : ∃ k' < N, (W k').length ≤ l₁.length ∧
      l₁.length < (W (k' + 1)).length :=
    exists_step (f := fun j ↦ (W j).length)
      (le_of_eq_of_le (congrArg List.length hW.zero) (Nat.zero_le _)) N a0
  have hkk : k' = k := by
    refine le_antisymm (not_lt.1 fun h ↦ ?_) (not_lt.1 fun h ↦ ?_)
    · obtain ⟨w', ew', _⟩ := hW.split (k + 1) k' h hk'.le
      have h1 : (W (k + 1)).length ≤ l₁.length := by
        have h2 := congrArg List.length ew'
        rw [List.length_append] at h2
        omega
      obtain ⟨r, hr⟩ : W (k + 1) <+: l₁ :=
        List.prefix_of_prefix_length_le ⟨w, ew.symm⟩ ⟨k₀ :: l₂, e.symm⟩ h1
      have g : w = r ++ k₀ :: l₂ := by
        refine List.append_cancel_left (as := W (k + 1)) ?_
        rw [← ew, e, ← hr, List.append_assoc]
      refine hz.first (W (k + 1)) r hr.symm y₀ ⟨?_, ?_⟩
      · rw [← g, ← oldRun_append]
        exact b₁.1
      · rw [← g, ← oldRun_append]
        exact b₂.1
    · exact hno (k' + 1) h (hW.meetsAt hp hpK hk' e' (hlen.le.trans a2) m₁ m₂ b₁.2 b₂.2)
  rw [hkk] at a1 a2
  have a3 : (W k).length ≤ (l₁ ++ [k₀]).length := by omega
  have a4 : (l₁ ++ [k₀]).length ≤ (W (k + 1)).length := hlen.le.trans a2
  have hgood := hwell z ⟨hW.passes_half hp hpK hk1 e' a3 a4 m₁ b₁.2,
    hW.passes_half hp hpK hk1 e' a3 a4 m₂ b₂.2⟩ (hW.passesBy hp hpK hk1 e' a3 a4 m₁ b₁.2)
      (hW.passesBy hp hpK hk1 e' a3 a4 m₂ b₂.2)
  -- the rings from the time `k - Q` until the meeting
  obtain ⟨r, hr⟩ : W (k - Q) <+: l₁ := by
    obtain ⟨w', ew', _⟩ := hW.split (k - Q) k (Nat.sub_le k Q) (by omega)
    refine List.prefix_of_prefix_length_le (hW.prefix (by omega)) ⟨k₀ :: l₂, e.symm⟩ ?_
    have h2 := congrArg List.length ew'
    rw [List.length_append] at h2
    omega
  subst hr
  have hs : W (k - Q) ++ r ++ [k₀] = W (k - Q) ++ (r ++ [k₀]) := List.append_assoc _ _ _
  obtain ⟨q₁, hq₁⟩ := exists_fare hab (r ++ [k₀]) z (Fair.oldRun hF.fair₁ (W (k - Q)))
  obtain ⟨q₂, hq₂⟩ := exists_fare hab (r ++ [k₀]) z (Fair.oldRun hF.fair₂ (W (k - Q)))
  rw [oldRun_split] at hq₁ hq₂
  obtain ⟨s1, w', s2⟩ := hW.short hp hpK hQk (by omega) (e'.trans (congrArg (· ++ l₂) hs))
    (by rw [← hs]; exact a3) (by rw [← hs]; exact a4) z y
  have v₁ := hslow Q hQ η k z q₁ w' _ hgood (s1 q₁)
    (s2 0 q₁ (by rw [← hs]; exact hq₁) (by rw [← hs]; exact m₁))
  have v₂ := hslow Q hQ η k z q₂ w' _ hgood (s1 q₂)
    (s2 l q₂ (by rw [← hs]; exact hq₂) (by rw [← hs]; exact m₂))
  -- no fresh clock rings among them
  have hsilent : ∀ e ∈ r, ∃ i, e = Sum.inl i := by
    obtain ⟨l', hl'⟩ : W (k - Q) ++ r ++ [k₀] <+: W (k + 1) :=
      List.prefix_of_prefix_length_le ⟨l₂, e'.symm⟩ (hW.prefix hk1) a4
    refine fun e he ↦ hquiet (r ++ [k₀] ++ l') ?_ e
      (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl he))))
    rw [← hl']
    simp only [List.append_assoc]
  -- the bounds for the handicap
  have hwhole : ∃ q : ℤ, flat K p η 0 N 0 - flat K p η 0 N l = -(p * (l : ℝ)) + (q : ℝ) := by
    obtain ⟨n, hn⟩ := hF.sub_whole (W N) ([] : List (↥(Icc lo hi) ⊕ Fin m)) y 0
    refine ⟨n, ?_⟩
    have n0 : oldRun ((K : ℝ) - p) p ([] : List (↥(Icc lo hi) ⊕ Fin m))
        (startAt ((K : ℝ) - p) p 0 0) 0 = 0 := startAt_self _ _ 0 0
    have n1 : oldRun ((K : ℝ) - p) p ([] : List (↥(Icc lo hi) ⊕ Fin m))
        (startAt ((K : ℝ) - p) p l 0) 0 = p * (l : ℝ) :=
      (startAt_left hab hl.le 0).trans (by rw [Int.cast_zero]; ring)
    rw [b₁.2, b₂.2, n0, n1] at hn
    linarith
  have hD := sub_flat_mem hp hpK hl (hno 0 (Nat.zero_le k)) hwhole
  refine ⟨hwhole, hD.1, hD.2, ?_⟩
  rcases le_total w' z with hw | hw
  · refine Or.inl fun c hc hc' ↦ ⟨y + m, ?_⟩
    have h1 := hz.gain_second (c := c) (G := 1) (x := start ((K : ℝ) - p) p l c m) hF
      (good_start hab hl.le hlo hhi (by linarith) (by linarith) m) (noLoss_start _ _ l c m) rfl
      (startAt_add _ _ l c) hab hm hsilent (by linarith) hq₁ (by linarith [v₁.1 hw])
      (by rw [← e, b₁.2, b₂.2]; exact hc) (by rw [← e, b₁.2, b₂.2]; exact hc')
    rwa [← e, b₂.2] at h1
  · refine Or.inr fun c hc hc' ↦ ⟨y, ?_⟩
    have h1 := hz.gain_first (c := c) (G := 1) (x := start ((K : ℝ) - p) p l c m) hF
      (good_start hab hl.le hlo hhi (by linarith) (by linarith) m) (noLoss_start _ _ l c m) rfl
      (startAt_add _ _ l c) hab hm hsilent (by linarith) hq₂ (by linarith [v₂.2 hw])
      (by rw [← e, b₁.2, b₂.2]; exact hc) (by rw [← e, b₁.2, b₂.2]; exact hc')
    rwa [← e, b₁.2] at h1

end KExclusionFlux.KExclusion.Noisy
