/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NeverBoundedRetreatDepth.Tree

/-!
# The far points

A *level* is a finite set of pairs `i = (A, w)`: a finite set `A` of elements of the free group and
an element `w`. For a level `Y` and `i` in `Y` there is a far point

`pt Y i = w · c^{±1} · b^q · c · b^H · c · b^q`,  `q = gap Y i`,  `H = len Y - 2 q`.

* `norm_pt`: the length is `|w| + 3 + len Y`, the same for all `i` in `Y` up to `|w|`;
* `gp_pt`: `w` is a beginning of `pt Y i`;
* `gp_pt_pt_lt`: two points of the same level part early;
* `gp_inv_pt_le`: the ends of any two different points, of any levels, agree only for a short time.
  This holds since the numbers `gap Y i` are all different.
-/

@[expose] public section

set_option autoImplicit false

namespace NeverBoundedRetreatDepth

/-! ## Lists -/

section Lists

variable {α : Type*} [DecidableEq α]

lemma cpl_replicate_ne {x y : α} (hxy : x ≠ y) (L M : List α) : ∀ m n : ℕ, m ≠ n →
    cpl (List.replicate m x ++ y :: L) (List.replicate n x ++ y :: M) ≤ min m n
  | 0, 0, h => absurd rfl h
  | 0, n + 1, _ => by
    change cpl (y :: L) (x :: (List.replicate n x ++ y :: M)) ≤ _
    rw [cpl_cons_cons, if_neg hxy.symm]
    exact Nat.zero_le _
  | m + 1, 0, _ => by
    change cpl (x :: (List.replicate m x ++ y :: L)) (y :: M) ≤ _
    rw [cpl_cons_cons, if_neg hxy]
    exact Nat.zero_le _
  | m + 1, n + 1, h => by
    have h1 := cpl_replicate_ne hxy L M m n (by omega)
    change cpl (x :: (List.replicate m x ++ y :: L)) (x :: (List.replicate n x ++ y :: M)) ≤ _
    rw [cpl_cons_cons, if_pos rfl]
    omega

lemma cpl_append_le_of_length_eq (a b : List α) : ∀ l m : List α, l.length = m.length → l ≠ m →
    cpl (l ++ a) (m ++ b) ≤ m.length
  | [], [], _, h => absurd rfl h
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: l, y :: m, h, hne => by
    rw [List.cons_append, List.cons_append, cpl_cons_cons, List.length_cons]
    by_cases hxy : x = y
    · have hlen : l.length = m.length := by simpa using h
      have hlm : l ≠ m := by
        intro e
        exact hne (by rw [hxy, e])
      have h1 := cpl_append_le_of_length_eq a b l m hlen hlm
      rw [if_pos hxy]
      omega
    · rw [if_neg hxy]
      exact Nat.zero_le _

end Lists

/-! ## Reduced words -/

lemma isReduced_of_pos : ∀ L : List (Bool × Bool), (∀ x ∈ L, x.2 = true) → FreeGroup.IsReduced L
  | [], _ => FreeGroup.IsReduced.nil
  | [_], _ => FreeGroup.IsReduced.singleton
  | a :: b :: L, h => FreeGroup.isReduced_cons_cons.2
      ⟨fun _ => (h a (by simp)).trans (h b (by simp)).symm,
        isReduced_of_pos (b :: L) fun x hx => h x (List.mem_cons_of_mem a hx)⟩

/-- The letter `c`. -/
def lc : Bool × Bool := (false, true)

/-- The word `b^n`. -/
def bs (n : ℕ) : List (Bool × Bool) := List.replicate n (true, true)

lemma length_bs (n : ℕ) : (bs n).length = n := List.length_replicate

/-- The word `c^{±1} b^q c b^H c b^q`. -/
def tail (σ : Bool) (q H : ℕ) : List (Bool × Bool) :=
  (false, σ) :: (bs q ++ lc :: (bs H ++ lc :: bs q))

lemma length_tail (σ : Bool) (q H : ℕ) : (tail σ q H).length = 3 + 2 * q + H := by
  simp only [tail, List.length_cons, List.length_append, length_bs]
  omega

lemma isReduced_tail (σ : Bool) {q : ℕ} (hq : 0 < q) (H : ℕ) :
    FreeGroup.IsReduced (tail σ q H) := by
  have h : FreeGroup.IsReduced (bs q ++ lc :: (bs H ++ lc :: bs q)) := by
    refine isReduced_of_pos _ fun x hx => ?_
    simp only [bs, List.mem_append, List.mem_cons, List.mem_replicate] at hx
    rcases hx with ⟨-, rfl⟩ | rfl | ⟨-, rfl⟩ | rfl | ⟨-, rfl⟩ <;> rfl
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  change FreeGroup.IsReduced
    ((false, σ) :: (true, true) :: (bs n ++ lc :: (bs H ++ lc :: bs (n + 1))))
  exact FreeGroup.isReduced_cons_cons.2 ⟨fun h1 => by simp at h1, h⟩

/-- The sign of the last letter of `w`. -/
def lastSign (w : F) : Bool := (w.toWord.getLast?.getD (false, true)).2

lemma lastSign_spec {w : F} {x : Bool × Bool} (hx : x ∈ w.toWord.getLast?) :
    x.2 = lastSign w := by
  rw [lastSign, Option.mem_def.1 hx, Option.getD_some]

/-- The word of a far point. -/
def ptWord (w : F) (q H : ℕ) : List (Bool × Bool) := w.toWord ++ tail (lastSign w) q H

lemma isReduced_ptWord (w : F) {q : ℕ} (hq : 0 < q) (H : ℕ) :
    FreeGroup.IsReduced (ptWord w q H) := by
  refine List.IsChain.append FreeGroup.isReduced_toWord (isReduced_tail _ hq H) ?_
  intro x hx y hy _
  have hy' : (false, lastSign w) = y := by simpa [tail] using hy
  rw [← hy', lastSign_spec hx]

lemma length_ptWord (w : F) (q H : ℕ) : (ptWord w q H).length = w.norm + 3 + (2 * q + H) := by
  rw [ptWord, List.length_append, length_tail, norm_def]
  omega

lemma cpl_ptWord_same (w : F) {q q' : ℕ} (h : q ≠ q') (H H' : ℕ) :
    cpl (ptWord w q H) (ptWord w q' H') ≤ w.norm + 1 + min q q' := by
  have hbc : ((true, true) : Bool × Bool) ≠ lc := by decide
  have h1 := cpl_replicate_ne hbc (bs H ++ lc :: bs q) (bs H' ++ lc :: bs q') q q' h
  have h2 : cpl (tail (lastSign w) q H) (tail (lastSign w) q' H') ≤ 1 + min q q' := by
    rw [tail, tail, cpl_cons_cons, if_pos rfl]
    have h3 : cpl (bs q ++ lc :: (bs H ++ lc :: bs q)) (bs q' ++ lc :: (bs H' ++ lc :: bs q')) ≤
        min q q' := h1
    omega
  rw [ptWord, ptWord, cpl_append_append, norm_def]
  omega

lemma cpl_ptWord_ne {u v : F} (huv : u ≠ v) (h : u.norm ≤ v.norm) {q : ℕ} (hq : v.norm ≤ q)
    (H q' H' : ℕ) : cpl (ptWord u q H) (ptWord v q' H') ≤ v.norm := by
  rw [norm_def, norm_def] at h
  rw [norm_def] at hq ⊢
  by_cases h1 : u.toWord.length = v.toWord.length
  · exact cpl_append_le_of_length_eq _ _ _ _ h1 fun e => huv (FreeGroup.toWord_injective e)
  · refine cpl_le_of_getElem?_ne _ _ _ ?_
    have h2 : (ptWord v q' H')[v.toWord.length]? = some (false, lastSign v) := by
      rw [ptWord, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    obtain ⟨n, hn⟩ : ∃ n, v.toWord.length - u.toWord.length = n + 1 :=
      ⟨v.toWord.length - u.toWord.length - 1, by omega⟩
    have hnq : n < (bs q).length := by
      rw [length_bs]
      omega
    have h3 : (ptWord u q H)[v.toWord.length]? = some (true, true) := by
      rw [ptWord, List.getElem?_append_right h, hn]
      change (bs q ++ lc :: (bs H ++ lc :: bs q))[n]? = _
      rw [List.getElem?_append_left hnq, bs, List.getElem?_replicate]
      rw [length_bs] at hnq
      rw [if_pos hnq]
    rw [h2, h3]
    intro e
    simp at e

lemma invRev_ptWord (w : F) (q H : ℕ) : ∃ L, FreeGroup.invRev (ptWord w q H) =
    List.replicate q (true, false) ++ (false, false) :: L := by
  refine ⟨FreeGroup.invRev (w.toWord ++ (false, lastSign w) :: (bs q ++ lc :: bs H)), ?_⟩
  simp [ptWord, tail, FreeGroup.invRev, bs, lc]

/-! ## Levels -/

/-- A pair of a finite set and an element of the free group. -/
abbrev Idx := Finset F × F

/-- A finite set of such pairs. -/
abbrev Level := Finset Idx

/-- A number for each pair of a level and an index. -/
noncomputable def codeP : Level × Idx → ℕ := (Countable.exists_injective_nat (Level × Idx)).choose

lemma codeP_injective : Function.Injective codeP :=
  (Countable.exists_injective_nat (Level × Idx)).choose_spec

/-- A number for each level. -/
noncomputable def codeL : Level → ℕ := (Countable.exists_injective_nat Level).choose

lemma codeL_injective : Function.Injective codeL :=
  (Countable.exists_injective_nat Level).choose_spec

/-- A bound for the lengths of all elements that occur in the level. -/
def rad (Y : Level) : ℕ := Y.sup fun i => max i.2.norm (i.1.sup FreeGroup.norm)

lemma norm_le_rad {Y : Level} {i : Idx} (hi : i ∈ Y) : i.2.norm ≤ rad Y :=
  (le_max_left _ _).trans
    (Finset.le_sup (f := fun i : Idx => max i.2.norm (i.1.sup FreeGroup.norm)) hi)

lemma norm_le_rad_of_mem {Y : Level} {i : Idx} (hi : i ∈ Y) {x : F} (hx : x ∈ i.1) :
    x.norm ≤ rad Y :=
  ((Finset.le_sup (f := FreeGroup.norm) hx).trans (le_max_right _ _)).trans
    (Finset.le_sup (f := fun i : Idx => max i.2.norm (i.1.sup FreeGroup.norm)) hi)

/-- The length of the last block of the far point. All these numbers are different. -/
noncomputable def gap (Y : Level) (i : Idx) : ℕ := Nat.pair (codeP (Y, i)) (rad Y) + 1

lemma rad_lt_gap (Y : Level) (i : Idx) : rad Y < gap Y i :=
  Nat.lt_succ_of_le (Nat.right_le_pair _ _)

lemma gap_injective {Y Y' : Level} {i k : Idx} (h : gap Y i = gap Y' k) : (Y, i) = (Y', k) :=
  codeP_injective (Nat.pair_eq_pair.1 (Nat.succ_injective h)).1

/-- The scale of a level: everything that happens near the ends of its far points is shorter. -/
noncomputable def scale (Y : Level) : ℕ := 3 * Y.sup (gap Y) + 10

/-- The length of the long middle part of the far points of a level. -/
noncomputable def len (Y : Level) : ℕ := (codeL Y + 10) * scale Y

lemma gap_le {Y : Level} {i : Idx} (hi : i ∈ Y) : 3 * gap Y i + 10 ≤ scale Y := by
  have h : gap Y i ≤ Y.sup (gap Y) := Finset.le_sup hi
  rw [scale]
  omega

lemma ten_mul_scale_le (Y : Level) : 10 * scale Y ≤ len Y :=
  Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

lemma two_mul_gap_le {Y : Level} {i : Idx} (hi : i ∈ Y) : 2 * gap Y i ≤ len Y := by
  have h1 := gap_le hi
  have h2 := ten_mul_scale_le Y
  omega

/-- The far point. -/
noncomputable def pt (Y : Level) (i : Idx) : F :=
  FreeGroup.mk (ptWord i.2 (gap Y i) (len Y - 2 * gap Y i))

lemma toWord_pt (Y : Level) (i : Idx) :
    (pt Y i).toWord = ptWord i.2 (gap Y i) (len Y - 2 * gap Y i) :=
  toWord_mk_of_isReduced (isReduced_ptWord _ ((Nat.zero_le _).trans_lt (rad_lt_gap Y i)) _)

lemma norm_pt {Y : Level} {i : Idx} (hi : i ∈ Y) : (pt Y i).norm = i.2.norm + 3 + len Y := by
  have h := two_mul_gap_le hi
  rw [norm_def, toWord_pt, length_ptWord]
  omega

lemma gp_pt (Y : Level) (i : Idx) : gp i.2 (pt Y i) = i.2.norm := by
  rw [gp, toWord_pt, ptWord, cpl_append_self, norm_def]

lemma gp_pt_pt_lt {Y : Level} {i k : Idx} (hi : i ∈ Y) (hk : k ∈ Y) (hik : i ≠ k) :
    gp (pt Y i) (pt Y k) + rad Y < scale Y := by
  have h1 := gap_le hi
  have h2 := rad_lt_gap Y i
  have h3 := norm_le_rad hi
  have h4 := norm_le_rad hk
  have h5 := rad_lt_gap Y k
  by_cases hw : i.2 = k.2
  · have hq : gap Y i ≠ gap Y k := fun e => hik (Prod.ext_iff.1 (gap_injective e)).2
    have h6 := cpl_ptWord_same i.2 hq (len Y - 2 * gap Y i) (len Y - 2 * gap Y k)
    have h7 : gp (pt Y i) (pt Y k) ≤ i.2.norm + 1 + min (gap Y i) (gap Y k) := by
      rw [gp, toWord_pt, toWord_pt, ← hw]
      exact h6
    have h8 : min (gap Y i) (gap Y k) ≤ gap Y i := min_le_left _ _
    omega
  · rcases le_total i.2.norm k.2.norm with h | h
    · have h6 : gp (pt Y i) (pt Y k) ≤ k.2.norm := by
        rw [gp, toWord_pt, toWord_pt]
        exact cpl_ptWord_ne hw h (by omega) _ _ _
      omega
    · have h6 : gp (pt Y i) (pt Y k) ≤ i.2.norm := by
        rw [gp_comm, gp, toWord_pt, toWord_pt]
        exact cpl_ptWord_ne (Ne.symm hw) h (by omega) _ _ _
      omega

lemma gp_inv_pt_le {Y Y' : Level} {i k : Idx} (h : (Y, i) ≠ (Y', k)) :
    gp (pt Y i)⁻¹ (pt Y' k)⁻¹ ≤ min (gap Y i) (gap Y' k) := by
  obtain ⟨L, hL⟩ := invRev_ptWord i.2 (gap Y i) (len Y - 2 * gap Y i)
  obtain ⟨M, hM⟩ := invRev_ptWord k.2 (gap Y' k) (len Y' - 2 * gap Y' k)
  rw [gp, FreeGroup.toWord_inv, FreeGroup.toWord_inv, toWord_pt, toWord_pt, hL, hM]
  exact cpl_replicate_ne (by decide) L M _ _ fun e => h (gap_injective e)

end NeverBoundedRetreatDepth
