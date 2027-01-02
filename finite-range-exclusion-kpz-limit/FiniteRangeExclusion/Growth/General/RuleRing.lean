/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.General.Admissible

/-!
# The generator of `L + V` on a large ring

It is growth plus the sum of `V` over all windows, and every configuration is entered as fast as
it is left.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix

namespace FiniteRangeExclusion.Growth.General

open FiniteRangeExclusion (Pattern Config moveTypes moveSites generalRate flipSites window
  Admissible)
open FiniteRangeExclusion.Growth.Window

variable {N m n : ℕ}

/-! ### Particles on the ring -/

/-- There is a particle on step `z`. -/
def occ (h : RingHeight N) (z : ZMod N) : Bool := decide (Loops.Down h.1 z)

theorem stepsAt_eq_not_occ (x : ZMod N) (h : RingHeight N) (k : Fin (n + 1)) :
    stepsAt n x h k = !occ h (x + ((k : ℕ) : ZMod N)) := by
  unfold occ
  cases e : stepsAt n x h k
  · have := (Loops.steps_eq_false h.2 x k).1 e
    rw [decide_eq_true this, Bool.not_true]
  · have hu := (Loops.steps_eq_true x k).1 e
    have nd : ¬ Loops.Down h.1 (x + ((k : ℕ) : ZMod N)) := fun d => by
      unfold Loops.Down at d
      unfold Loops.Up at hu
      omega
    rw [decide_eq_false nd, Bool.not_false]

def pat (m : ℕ) (h : RingHeight N) (z : ZMod N) : Steps m := fun i =>
  occ h (z + ((i : ℕ) : ZMod N))

theorem stepsAt_eq_compl (z : ZMod N) (h : RingHeight N) :
    stepsAt m z h = compl (pat m h z) :=
  funext fun k => stepsAt_eq_not_occ z h k

/-- The configuration seen from the place `p`. -/
def seen (h : RingHeight N) (p : ZMod N) : Config := fun y => occ h (p + (y : ZMod N))

theorem ext_occ [NeZero N] {h g : RingHeight N} (e : ∀ z, occ h z = occ g z) {a : ZMod N}
    (ea : h.1 a = g.1 a) : h = g := by
  have step : ∀ z, h.1 (z + 1) - h.1 z = g.1 (z + 1) - g.1 z := by
    intro z
    have key : ∀ f : RingHeight N, f.1 (z + 1) - f.1 z = if occ f z then -1 else 1 := by
      intro f
      unfold occ
      by_cases d : Loops.Down f.1 z
      · rw [decide_eq_true d, if_pos rfl]
        unfold Loops.Down at d
        omega
      · rw [decide_eq_false d, if_neg Bool.false_ne_true]
        rcases f.2.2 z with u | u
        · omega
        · exact absurd u d
    rw [key h, key g, e z]
  have all : ∀ k : ℕ, h.1 (a + (k : ZMod N)) = g.1 (a + (k : ZMod N)) := by
    intro k
    induction k with
    | zero => simpa using ea
    | succ k ih =>
      have := step (a + (k : ZMod N))
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
      omega
  refine Subtype.ext (funext fun z => ?_)
  have := all (z - a).val
  rwa [Loops.add_val_sub] at this

/-! ### Insertion -/

theorem occ_insert [NeZero N] (hn : n + 1 < N) {x : ZMod N} {t : Steps n} {h : RingHeight N}
    (e : SameEnds (stepsAt n x h) t) (z : ZMod N) :
    occ (insertPath x t h) z =
      if hk : (z - x).val < n + 1 then !t ⟨(z - x).val, hk⟩ else occ h z := by
  split_ifs with hk
  · have h1 := congrFun (stepsAt_insertPath hn e) ⟨(z - x).val, hk⟩
    rw [stepsAt_eq_not_occ] at h1
    have e1 : x + (((z - x).val : ℕ) : ZMod N) = z := Loops.add_val_sub x z
    simp only [e1] at h1
    rw [← h1, Bool.not_not]
  · have a : (insertPath x t h).1 z = h.1 z := by
      rw [insertPath_val hn e]
      exact Loops.put_of_ge _ _ (not_lt.1 hk)
    have b : (insertPath x t h).1 (z + 1) = h.1 (z + 1) := by
      rw [insertPath_val hn e]
      exact Loops.put_outside _ _ (not_lt.1 hk)
    unfold occ Loops.Down
    rw [a, b]

theorem height_insert [NeZero N] (hn : n + 1 < N) {x : ZMod N} {t : Steps n} {h : RingHeight N}
    (e : SameEnds (stepsAt n x h) t) {a : ZMod N} (ha : n + 1 ≤ (a - x).val) :
    (insertPath x t h).1 a = h.1 a := by
  rw [insertPath_val hn e]
  exact Loops.put_of_ge _ _ ha

/-! ### Moves -/

/-- The move of type `w` at the place `p`. -/
noncomputable def moveH (p : ZMod N) (w : Lex (Pattern m)) (h : RingHeight N) : RingHeight N :=
  insertPath (p - (m : ZMod N)) (flipAt w (stepsAt (2 * m) (p - (m : ZMod N)) h)) h

theorem val_sub_sub [NeZero N] (p : ZMod N) {a b : ℕ} (hab : a + b < N) :
    (p + (a : ZMod N) - (p - (b : ZMod N))).val = a + b := by
  have e : p + (a : ZMod N) - (p - (b : ZMod N)) = ((a + b : ℕ) : ZMod N) := by
    push_cast
    ring
  rw [e, ZMod.val_natCast_of_lt hab]

theorem cfg_stepsAt (p : ZMod N) (h : RingHeight N) {y : ℤ} (hy : -(m : ℤ) ≤ y ∧ y ≤ m) :
    cfg (stepsAt (2 * m) (p - (m : ZMod N)) h) y = seen h p y := by
  have hi : 0 ≤ y + m ∧ (y + m).toNat < 2 * m + 1 := by omega
  unfold cfg
  rw [dif_pos hi, stepsAt_eq_not_occ, Bool.not_not]
  unfold seen
  have e : (((y + m).toNat : ℕ) : ZMod N) = (y : ZMod N) + (m : ZMod N) := by
    rw [← Int.cast_natCast (y + m).toNat, Int.toNat_of_nonneg hi.1, Int.cast_add,
      Int.cast_natCast]
  simp only [e]
  congr 1
  ring

theorem moveBal_congr {w : Lex (Pattern m)} {c c' : Config}
    (e : ∀ y : ℤ, -(m : ℤ) ≤ y → y ≤ m → c y = c' y) : moveBal w c = moveBal w c' := by
  unfold moveBal
  refine sum_congr rfl fun i _ => ?_
  have := i.isLt
  rw [e _ (by omega) (by omega)]

theorem sameEnds_of_moveBal {w : Lex (Pattern m)} (s : Steps (2 * m))
    (h : moveBal w (cfg s) = 0) : SameEnds s (flipAt w s) := by
  rw [sameEnds_iff]
  have e : flipAt w s = xorP s (fun i => decide (((i : ℕ) : ℤ) - m ∈ moveSites m w)) := rfl
  have b := count_xorP s fun i => decide (((i : ℕ) : ℤ) - m ∈ moveSites m w)
  rw [← e] at b
  have key : bal (compl s) (fun i => decide (((i : ℕ) : ℤ) - m ∈ moveSites m w)) =
      moveBal w (cfg s) := by
    refine bal_window w (cfg s) _ _ (m : ℤ) (fun i => ?_) (fun i => rfl) (fun j _ => ?_)
    · have hi : 0 ≤ ((i : ℕ) : ℤ) - m + m ∧ (((i : ℕ) : ℤ) - m + m).toNat < 2 * m + 1 := by
        have := i.isLt; omega
      unfold cfg
      rw [dif_pos hi]
      change (!s i) = !s _
      exact congrArg (fun z => !s z) (Fin.ext (by simp))
    · have := j.isLt; omega
  have flip : ∀ u M : Steps (2 * m), bal (compl u) M = -bal u M := by
    intro u M
    unfold bal compl
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by cases u i <;> cases M i <;> simp
  rw [flip, h] at key
  omega

theorem shiftP_eq_decide (w : Lex (Pattern m)) (j : Fin (m + 1)) :
    shiftP j w = fun i : Fin (m + 1) =>
      decide (-((j : ℕ) : ℤ) + ((i : ℕ) : ℤ) ∈ moveSites m w) := by
  funext i
  unfold shiftP
  have := i.isLt
  by_cases h : (j : ℕ) ≤ i
  · rw [dif_pos h, Bool.eq_iff_iff, decide_eq_true_iff, mem_moveSites]
    constructor
    · intro a
      exact ⟨_, a, by simp only; omega⟩
    · rintro ⟨k, hk, ek⟩
      have : k = ⟨i - j, by omega⟩ := Fin.ext (by simp only; omega)
      rw [← this]; exact hk
  · rw [dif_neg h]
    refine (decide_eq_false fun a => ?_).symm
    obtain ⟨k, _, ek⟩ := (mem_moveSites w _).1 a
    omega

theorem window_seen (h : RingHeight N) (p : ZMod N) (y : ℤ) :
    window m y (seen h p) = pat m h (p + (y : ZMod N)) := by
  funext i
  unfold window seen pat
  rw [Int.cast_add, Int.cast_natCast, add_assoc]

/-- If the number of particles in a window around the move is kept, the move is balanced. -/
theorem moveBal_of_count {w : Lex (Pattern m)} {j : Fin (m + 1)} (hf : Fits w j) (c : Config)
    (hc : count (window m (-((j : ℕ) : ℤ)) c) =
      count (xorP (window m (-((j : ℕ) : ℤ)) c) (shiftP j w))) : moveBal w c = 0 := by
  have b := count_xorP (window m (-((j : ℕ) : ℤ)) c) (shiftP j w)
  have b0 : bal (window m (-((j : ℕ) : ℤ)) c) (shiftP j w) = 0 := by omega
  rw [← b0]
  symm
  refine bal_window w c _ _ ((j : ℕ) : ℤ) (fun i => ?_) (fun i => ?_) (fun k hk => ?_)
  · unfold window
    rw [neg_add_eq_sub]
  · rw [shiftP_eq_decide]
    simp only [neg_add_eq_sub]
  · have := hf k hk
    omega

variable {V : Pattern m → Pattern m → ℝ}

theorem occ_flip [NeZero N] (hN : 4 * m + 4 < N) (p : ZMod N) (w : Lex (Pattern m))
    (h : RingHeight N) (z : ZMod N) :
    (if hk : (z - (p - (m : ZMod N))).val < 2 * m + 1 then
        !(flipAt w (stepsAt (2 * m) (p - (m : ZMod N)) h)
          ⟨(z - (p - (m : ZMod N))).val, hk⟩) else occ h z) =
      xor (occ h z) (decide (∃ i : Fin (m + 1), ofLex w i = true ∧
        z = p + ((i : ℕ) : ZMod N))) := by
  have key : ∀ (k : ℕ) (x : ZMod N), (z - x).val = k → z = x + (k : ZMod N) := by
    intro k x e
    rw [← e, Loops.add_val_sub]
  split_ifs with hk
  · obtain ⟨k, hk'⟩ : ∃ k, k = (z - (p - (m : ZMod N))).val := ⟨_, rfl⟩
    have ez := key k _ hk'.symm
    unfold flipAt
    have es : stepsAt (2 * m) (p - (m : ZMod N)) h
        ⟨(z - (p - (m : ZMod N))).val, hk⟩ = !occ h z := by
      rw [stepsAt_eq_not_occ]
      simp only [Loops.add_val_sub]
    rw [es]
    have nx : ∀ a b : Bool, (!(xor (!a) b)) = xor a b := by decide
    rw [nx]
    congr 1
    rw [decide_eq_decide, mem_moveSites]
    simp only [← hk']
    constructor
    · rintro ⟨i, hi, ei⟩
      refine ⟨i, hi, ?_⟩
      have : k = (i : ℕ) + m := by omega
      rw [ez, this]
      push_cast
      ring
    · rintro ⟨i, hi, ei⟩
      refine ⟨i, hi, ?_⟩
      have : (z - (p - (m : ZMod N))).val = (i : ℕ) + m := by
        rw [ei, val_sub_sub p (by have := i.isLt; omega)]
      omega
  · rw [decide_eq_false, Bool.xor_false]
    rintro ⟨i, hi, ei⟩
    have := i.isLt
    refine hk ?_
    rw [ei, val_sub_sub p (by omega)]
    omega

/-- A nonzero entry of `V` at a shifted move type makes both insertions the same move. -/
theorem move_eq [NeZero N] (hV : Admissible m V) (hN : 4 * m + 4 < N) {p : ZMod N}
    {w : Lex (Pattern m)} {j : Fin (m + 1)} (hf : Fits w j) {h : RingHeight N}
    (hc : count (pat m h (p - ((j : ℕ) : ZMod N))) =
      count (xorP (pat m h (p - ((j : ℕ) : ZMod N))) (shiftP j w))) :
    insertPath (p - ((j : ℕ) : ZMod N))
      (compl (xorP (pat m h (p - ((j : ℕ) : ZMod N))) (shiftP j w))) h = moveH p w h := by
  have hj := j.isLt
  have hm := hV.one_le
  have e1 : SameEnds (stepsAt m (p - ((j : ℕ) : ZMod N)) h)
      (compl (xorP (pat m h (p - ((j : ℕ) : ZMod N))) (shiftP j w))) := by
    rw [sameEnds_iff, stepsAt_eq_compl]
    have a := count_compl (pat m h (p - ((j : ℕ) : ZMod N)))
    have b := count_compl (xorP (pat m h (p - ((j : ℕ) : ZMod N))) (shiftP j w))
    omega
  have bal0 : moveBal w (cfg (stepsAt (2 * m) (p - (m : ZMod N)) h)) = 0 := by
    rw [moveBal_congr (c' := seen h p) fun y a b => cfg_stepsAt p h ⟨a, b⟩]
    refine moveBal_of_count hf _ ?_
    rw [window_seen, Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg]
    exact hc
  have e2 := sameEnds_of_moveBal _ bal0
  have n1 : m + 1 < N := by omega
  have n2 : 2 * m + 1 < N := by omega
  have far1 : m + 1 ≤ (p + ((m + 1 : ℕ) : ZMod N) - (p - ((j : ℕ) : ZMod N))).val := by
    rw [val_sub_sub p (by omega)]
    omega
  have far2 : 2 * m + 1 ≤ (p + ((m + 1 : ℕ) : ZMod N) - (p - (m : ZMod N))).val := by
    rw [val_sub_sub p (by omega)]
    omega
  refine ext_occ (fun z => ?_) (a := p + ((m + 1 : ℕ) : ZMod N))
    ((height_insert n1 e1 far1).trans (height_insert n2 e2 far2).symm)
  unfold moveH
  rw [occ_insert n1 e1, occ_insert n2 e2]
  -- both flip the sites `p + i` of the move
  have key : ∀ (k : ℕ) (x : ZMod N), (z - x).val = k → z = x + (k : ZMod N) := by
    intro k x e
    rw [← e, Loops.add_val_sub]
  have L : (if hk : (z - (p - ((j : ℕ) : ZMod N))).val < m + 1 then
        !(compl (xorP (pat m h (p - ((j : ℕ) : ZMod N))) (shiftP j w))
          ⟨(z - (p - ((j : ℕ) : ZMod N))).val, hk⟩) else occ h z) =
      xor (occ h z) (decide (∃ i : Fin (m + 1), ofLex w i = true ∧
        z = p + ((i : ℕ) : ZMod N))) := by
    split_ifs with hk
    · obtain ⟨k, hk'⟩ : ∃ k, k = (z - (p - ((j : ℕ) : ZMod N))).val := ⟨_, rfl⟩
      have ez := key k _ hk'.symm
      simp only [compl, Bool.not_not, xorP]
      have ep : pat m h (p - ((j : ℕ) : ZMod N))
          ⟨(z - (p - ((j : ℕ) : ZMod N))).val, hk⟩ = occ h z := by
        unfold pat
        simp only [Loops.add_val_sub]
      rw [ep]
      congr 1
      rw [shiftP_eq_decide, decide_eq_decide, mem_moveSites]
      simp only [← hk']
      constructor
      · rintro ⟨i, hi, ei⟩
        refine ⟨i, hi, ?_⟩
        have : k = (i : ℕ) + j := by omega
        rw [ez, this]
        push_cast
        ring
      · rintro ⟨i, hi, ei⟩
        refine ⟨i, hi, ?_⟩
        have : (z - (p - ((j : ℕ) : ZMod N))).val = (i : ℕ) + j := by
          rw [ei, val_sub_sub p (by have := i.isLt; omega)]
        omega
    · rw [decide_eq_false, Bool.xor_false]
      rintro ⟨i, hi, ei⟩
      have := hf i hi
      refine hk ?_
      rw [ei, val_sub_sub p (by omega)]
      omega
  exact L.trans (occ_flip hN p w h z).symm

/-! ### The sum over all moves is the sum over all windows -/

theorem sum_moves [NeZero N] (h : RingHeight N) (U : Steps m → Steps m → ℝ)
    (Φ : ZMod N → Lex (Pattern m) → ℝ) (Ψ : ZMod N → Steps m → ℝ)
    (e : ∀ (p : ZMod N), ∀ w ∈ moveTypes m, ∀ j : Fin (m + 1), Fits w j →
      U (pat m h (p - ((j : ℕ) : ZMod N)))
        (xorP (pat m h (p - ((j : ℕ) : ZMod N))) (shiftP j w)) ≠ 0 →
      Φ p w = Ψ (p - ((j : ℕ) : ZMod N)) (shiftP j w)) :
    ∑ p, ∑ w ∈ moveTypes m, (∑ j : Fin (m + 1), if Fits w j then
        U (pat m h (p - ((j : ℕ) : ZMod N)))
          (xorP (pat m h (p - ((j : ℕ) : ZMod N))) (shiftP j w)) else 0) * Φ p w =
      ∑ z, ((∑ D, U (pat m h z) (xorP (pat m h z) D) * Ψ z D) -
        U (pat m h z) (pat m h z) * Ψ z (zeroP m)) := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Fin (m + 1) → ZMod N → Lex (Pattern m) → ℝ,
      T = fun j z w => if Fits w j then
        U (pat m h z) (xorP (pat m h z) (shiftP j w)) * Ψ z (shiftP j w) else 0 := ⟨_, rfl⟩
  have left : ∀ p, ∀ w ∈ moveTypes m, (∑ j : Fin (m + 1), if Fits w j then
        U (pat m h (p - ((j : ℕ) : ZMod N)))
          (xorP (pat m h (p - ((j : ℕ) : ZMod N))) (shiftP j w)) else 0) * Φ p w =
      ∑ j : Fin (m + 1), T j (p - ((j : ℕ) : ZMod N)) w := by
    intro p w hw
    rw [sum_mul, hT]
    refine sum_congr rfl fun j _ => ?_
    simp only
    split_ifs with hf
    · by_cases h0 : U (pat m h (p - ((j : ℕ) : ZMod N)))
          (xorP (pat m h (p - ((j : ℕ) : ZMod N))) (shiftP j w)) = 0
      · rw [h0, zero_mul, zero_mul]
      · rw [e p w hw j hf h0]
    · rw [zero_mul]
  have right : ∀ z, (∑ D, U (pat m h z) (xorP (pat m h z) D) * Ψ z D) -
        U (pat m h z) (pat m h z) * Ψ z (zeroP m) =
      ∑ j : Fin (m + 1), ∑ w ∈ moveTypes m, T j z w := by
    intro z
    rw [sum_shift fun D => U (pat m h z) (xorP (pat m h z) D) * Ψ z D, xorP_zero,
      add_sub_cancel_left, hT]
  rw [sum_congr rfl fun p _ => sum_congr rfl (left p), sum_congr rfl fun z _ => right z]
  rw [sum_congr rfl fun p (_ : p ∈ univ) => sum_comm (s := moveTypes m) (t := univ)
    (f := fun w j => T j (p - ((j : ℕ) : ZMod N)) w), sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  exact Equiv.sum_comp (Equiv.subRight ((j : ℕ) : ZMod N)) fun z => ∑ w ∈ moveTypes m, T j z w

/-! ### The rate as a sum over windows -/

def isL (w : Lex (Pattern m)) (c : Config) : Prop :=
  moveSites m w = {0, 1} ∧ c 0 = true ∧ c 1 = false

instance (w : Lex (Pattern m)) (c : Config) : Decidable (isL w c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem generalRate_eq (w : Lex (Pattern m)) (c : Config) :
    generalRate m V w c = (if isL w c then 1 else 0) +
      ∑ j : Fin (m + 1), if Fits w j then
        V (window m (-((j : ℕ) : ℤ)) c) (xorP (window m (-((j : ℕ) : ℤ)) c) (shiftP j w))
      else 0 := by
  classical
  unfold generalRate isL
  congr 1
  symm
  refine sum_bij (fun j _ => -((j : ℕ) : ℤ)) (fun j _ => ?_) (fun a _ b _ e => ?_)
    (fun y hy => ?_) (fun j _ => ?_)
  · have := j.isLt
    exact mem_Icc.2 (by omega)
  · exact Fin.ext (by omega)
  · have := mem_Icc.1 hy
    refine ⟨⟨(-y).toNat, by omega⟩, mem_univ _, ?_⟩
    simp only
    omega
  · have hj := j.isLt
    have iff : Fits w j ↔ ∀ d ∈ moveSites m w,
        d ∈ Icc (-((j : ℕ) : ℤ)) (-((j : ℕ) : ℤ) + m) := by
      constructor
      · intro hf d hd
        obtain ⟨i, hi, ei⟩ := (mem_moveSites w d).1 hd
        have := hf i hi
        exact mem_Icc.2 (by omega)
      · intro hf i hi
        have := mem_Icc.1 (hf _ ((mem_moveSites w _).2 ⟨i, hi, rfl⟩))
        omega
    refine if_congr iff ?_ rfl
    rw [window_flipSites, shiftP_eq_decide]

theorem generalRate_congr (hm : 1 ≤ m) {w : Lex (Pattern m)} {c c' : Config}
    (e : ∀ y : ℤ, -(m : ℤ) ≤ y → y ≤ m → c y = c' y) :
    generalRate m V w c = generalRate m V w c' := by
  have eL : isL w c ↔ isL w c' := by
    unfold isL
    rw [e 0 (by omega) (by omega), e 1 (by omega) (by omega)]
  have eW : ∀ j : Fin (m + 1),
      window m (-((j : ℕ) : ℤ)) c = window m (-((j : ℕ) : ℤ)) c' := by
    intro j
    funext i
    have := i.isLt
    have := j.isLt
    exact e _ (by omega) (by omega)
  rw [generalRate_eq, generalRate_eq]
  congr 1
  · exact if_congr eL rfl rfl
  · exact sum_congr rfl fun j _ => by rw [eW j]

/-! ### Growth -/

def wJump (m : ℕ) : Lex (Pattern m) := toLex fun i => decide ((i : ℕ) ≤ 1)

theorem wJump_mem : wJump m ∈ moveTypes m :=
  (mem_moveTypes _).2 (decide_eq_true (Nat.zero_le _))

theorem moveSites_jump (hm : 1 ≤ m) {w : Lex (Pattern m)} :
    moveSites m w = {0, 1} ↔ w = wJump m := by
  have base : moveSites m (wJump m) = {0, 1} := by
    ext d
    rw [mem_moveSites, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have : (i : ℕ) ≤ 1 := of_decide_eq_true hi
      omega
    · rintro (rfl | rfl)
      · exact ⟨0, decide_eq_true (Nat.zero_le _), by simp⟩
      · exact ⟨⟨1, by omega⟩, decide_eq_true (Nat.le_refl 1), rfl⟩
  refine ⟨fun h => ?_, fun h => h ▸ base⟩
  have : ofLex w = ofLex (wJump m) := by
    funext i
    have key : ∀ u : Lex (Pattern m), ofLex u i = true ↔ ((i : ℕ) : ℤ) ∈ moveSites m u := by
      intro u
      rw [mem_moveSites]
      refine ⟨fun a => ⟨i, a, rfl⟩, fun ⟨k, hk, ek⟩ => ?_⟩
      have : k = i := Fin.ext (by exact_mod_cast ek)
      rw [← this]; exact hk
    rw [Bool.eq_iff_iff, key, key, h, base]
  exact ofLex.injective this

theorem grow_apply [NeZero N] (hN : 2 < N) (G : RingHeight N → ℝ) (h : RingHeight N) :
    grow N G h = ∑ p : ZMod N,
      if occ h p = true ∧ occ h (p + 1) = false then G (jumpPath p 1 h) - G h else 0 := by
  rw [grow_eq hN]
  refine sum_congr rfl fun p _ => ?_
  have e : (Finsupp.single (1 : ℤ) (1 : ℝ)).sum
      (fun v r => r • Loops.jump p v (extend G) h.1) = Loops.jump p 1 (extend G) h.1 := by
    rw [Finsupp.sum_single_index]
    · exact one_smul ℝ _
    · exact zero_smul ℝ _
  rw [e]
  unfold Loops.jump
  have c : (occ h p = true ∧ occ h (p + 1) = false) ↔ Allowed p 1 h := by
    unfold occ Allowed
    rw [Int.cast_one, decide_eq_true_iff, decide_eq_false_iff_not]
    refine and_congr Iff.rfl ?_
    constructor
    · intro nd
      rcases h.2.2 (p + 1) with u | u
      · exact u
      · exact absurd u nd
    · intro u d
      unfold Loops.Down at d
      unfold Loops.Up at u
      omega
  by_cases a : Allowed p 1 h
  · rw [if_pos (c.2 a), if_pos a,
      ← jumpPath_val (r := 1) (by omega) (by simp) a, extend_val, extend_val]
  · rw [if_neg (fun x => a (c.1 x)), if_neg a]

/-! ### The generator -/

theorem occ_moveH [NeZero N] (hN : 4 * m + 4 < N) {p : ZMod N} {w : Lex (Pattern m)}
    {h : RingHeight N} (b : moveBal w (seen h p) = 0) :
    (∀ z, occ (moveH p w h) z = xor (occ h z) (decide (∃ i : Fin (m + 1),
        ofLex w i = true ∧ z = p + ((i : ℕ) : ZMod N)))) ∧
      (moveH p w h).1 (p + ((m + 1 : ℕ) : ZMod N)) = h.1 (p + ((m + 1 : ℕ) : ZMod N)) := by
  have b' : moveBal w (cfg (stepsAt (2 * m) (p - (m : ZMod N)) h)) = 0 := by
    rw [moveBal_congr (c' := seen h p) fun y a c => cfg_stepsAt p h ⟨a, c⟩]
    exact b
  have e := sameEnds_of_moveBal _ b'
  have n1 : 2 * m + 1 < N := by omega
  have far : 2 * m + 1 ≤ (p + ((m + 1 : ℕ) : ZMod N) - (p - (m : ZMod N))).val := by
    rw [val_sub_sub p (by omega)]
    omega
  refine ⟨fun z => ?_, height_insert n1 e far⟩
  unfold moveH
  rw [occ_insert n1 e]
  exact occ_flip hN p w h z

theorem moveH_jump [NeZero N] (hm : 1 ≤ m) (hN : 4 * m + 4 < N) {p : ZMod N}
    {h : RingHeight N} (h0 : occ h p = true) (h1 : occ h (p + 1) = false) :
    moveH p (wJump m) h = jumpPath p 1 h := by
  have a : Allowed p 1 h := by
    refine ⟨of_decide_eq_true h0, ?_⟩
    rw [Int.cast_one]
    rcases h.2.2 (p + 1) with u | u
    · exact u
    · exact absurd u (of_decide_eq_false h1)
  have bz : moveBal (wJump m) (seen h p) = 0 := by
    refine moveBal_jump hm ((moveSites_jump hm).2 rfl) ?_ ?_
    · unfold seen; rw [Int.cast_zero, add_zero]; exact h0
    · unfold seen; rw [Int.cast_one]; exact h1
  obtain ⟨o, ha⟩ := occ_moveH hN bz
  have val : ∀ z, (jumpPath p 1 h).1 z = h.1 z + if z = p + 1 then 2 else 0 := by
    intro z
    rw [jumpPath_val (r := 1) (by omega) (by simp) a, Loops.hop_apply]
    have e1 : (∃ k ∈ range (1 : ℤ).toNat, z = p + 1 + (k : ZMod N)) ↔ z = p + 1 := by
      simp
    have e2 : ¬ ∃ k ∈ range (-(1 : ℤ)).toNat, z = p - (k : ZMod N) := by
      simp
    rw [if_neg e2, sub_zero, if_congr e1 rfl rfl]
  have two : (1 : ZMod N) + 1 ≠ 0 := by
    have e : (1 : ZMod N) + 1 = ((2 : ℕ) : ZMod N) := by push_cast; ring
    intro c
    rw [e] at c
    have := congrArg ZMod.val c
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this
    omega
  have one : (1 : ZMod N) ≠ 0 := by
    intro c
    have e : (1 : ZMod N) = ((1 : ℕ) : ZMod N) := by simp
    rw [e] at c
    have := congrArg ZMod.val c
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this
    omega
  have far : p + ((m + 1 : ℕ) : ZMod N) ≠ p + 1 := by
    intro c
    have c' : ((m + 1 : ℕ) : ZMod N) = ((1 : ℕ) : ZMod N) := by
      rw [Nat.cast_one]; exact add_left_cancel c
    have := congrArg ZMod.val c'
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
    omega
  refine ext_occ (fun z => ?_) (a := p + ((m + 1 : ℕ) : ZMod N)) ?_
  swap
  · rw [ha, val, if_neg far, add_zero]
  rw [o z]
  have d : decide (∃ i : Fin (m + 1), ofLex (wJump m) i = true ∧
      z = p + ((i : ℕ) : ZMod N)) = decide (z = p ∨ z = p + 1) := by
    rw [decide_eq_decide]
    constructor
    · rintro ⟨i, hi, e⟩
      have : (i : ℕ) ≤ 1 := of_decide_eq_true hi
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with k | k
      · left; rw [e, k, Nat.cast_zero, add_zero]
      · right; rw [e, k, Nat.cast_one]
    · rintro (e | e)
      · exact ⟨0, decide_eq_true (Nat.zero_le _), by simpa using e⟩
      · exact ⟨⟨1, by omega⟩, decide_eq_true (Nat.le_refl 1), by simpa using e⟩
  rw [d]
  have u1 : h.1 (p + 1) = h.1 p - 1 := a.1
  have u2 : h.1 (p + 1 + 1) = h.1 (p + 1) + 1 := by
    have := a.2
    rwa [Int.cast_one] at this
  have n1 : p + 1 ≠ p := fun c => one (by simpa using c)
  have n2 : p + 1 + 1 ≠ p + 1 := fun c => one (by simpa using c)
  have n3 : p ≠ p + 1 := Ne.symm n1
  by_cases z0 : z = p
  · subst z0
    rw [h0, decide_eq_true (Or.inl rfl), Bool.xor_true, Bool.not_true]
    unfold occ
    refine (decide_eq_false fun c => ?_).symm
    unfold Loops.Down at c
    rw [val, val, if_pos rfl, if_neg n3] at c
    omega
  by_cases z1 : z = p + 1
  · subst z1
    rw [h1, decide_eq_true (Or.inr rfl), Bool.false_xor]
    unfold occ
    refine (decide_eq_true ?_).symm
    unfold Loops.Down
    rw [val, val, if_pos rfl, if_neg n2]
    omega
  · rw [decide_eq_false (not_or.2 ⟨z0, z1⟩), Bool.xor_false]
    have z2 : z + 1 ≠ p + 1 := fun c => z0 (add_right_cancel c)
    unfold occ Loops.Down
    rw [val, val, if_neg z1, if_neg z2, add_zero, add_zero]

theorem window_gen_eq [NeZero N] (hV : Admissible m V) (hN : 4 * m + 4 < N)
    (G : RingHeight N → ℝ) (h : RingHeight N) :
    (windowRings N (ruleK V)).gen G h = ∑ p : ZMod N, ∑ w ∈ moveTypes m,
      generalRate m V w (seen h p) * (G (moveH p w h) - G h) := by
  have n2 : 2 * m + 1 < N := by omega
  rw [Rings.gen_apply, Fintype.sum_prod_type]
  rw [← Equiv.sum_comp (Equiv.subRight (m : ZMod N))]
  refine sum_congr rfl fun p _ => ?_
  change _ = ∑ w ∈ moveTypes m, _
  rw [Fintype.sum_prod_type]
  refine (sum_eq_single (stepsAt (2 * m) (p - (m : ZMod N)) h) (fun s _ hs => ?_)
    fun a => absurd (mem_univ _) a).trans ?_
  · refine sum_eq_zero fun t _ => ?_
    have e : (windowRings N (ruleK V)).move (p - (m : ZMod N), s, t) h = h :=
      if_neg (Ne.symm hs)
    change _ * (G ((windowRings N (ruleK V)).move (p - (m : ZMod N), s, t) h) - G h) = 0
    rw [e, sub_self, mul_zero]
  · obtain ⟨u, hu⟩ : ∃ u, u = stepsAt (2 * m) (p - (m : ZMod N)) h := ⟨_, rfl⟩
    have e : ∀ t, (windowRings N (ruleK V)).rate (p - (m : ZMod N), u, t) *
        (G ((windowRings N (ruleK V)).move (p - (m : ZMod N), u, t) h) - G h) =
          ruleK V u t * (G (insertPath (p - (m : ZMod N)) t h) - G h) := by
      intro t
      have e1 : (windowRings N (ruleK V)).move (p - (m : ZMod N), u, t) h =
          insertPath (p - (m : ZMod N)) t h := if_pos hu.symm
      have e2 : (windowRings N (ruleK V)).rate (p - (m : ZMod N), u, t) = ruleK V u t := by
        change (if u = t then 0 else ruleK V u t) = ruleK V u t
        split_ifs with c
        · rw [← c, ruleK_diag]
        · rfl
      rw [e1, e2]
    rw [← hu]
    change ∑ t, (windowRings N (ruleK V)).rate (p - (m : ZMod N), u, t) *
      (G ((windowRings N (ruleK V)).move (p - (m : ZMod N), u, t) h) - G h) = _
    rw [sum_congr rfl fun t _ => e t, sum_ruleK]
    refine sum_congr rfl fun w _ => ?_
    have c : generalRate m V w (cfg u) = generalRate m V w (seen h p) :=
      generalRate_congr hV.one_le fun y a b => by rw [hu]; exact cfg_stepsAt p h ⟨a, b⟩
    rw [c]
    unfold moveH
    rw [← hu]

theorem sum_rate_split [NeZero N] (hm : 1 ≤ m) (c : Lex (Pattern m) → Config)
    (Φ : Lex (Pattern m) → ℝ) :
    ∑ w ∈ moveTypes m, (if isL w (c w) then (1 : ℝ) else 0) * Φ w =
      if c (wJump m) 0 = true ∧ c (wJump m) 1 = false then Φ (wJump m) else 0 := by
  rw [sum_eq_single (wJump m) (fun w _ ne => ?_) fun a => absurd wJump_mem a]
  · have e : isL (wJump m) (c (wJump m)) ↔
        (c (wJump m) 0 = true ∧ c (wJump m) 1 = false) :=
      and_iff_right ((moveSites_jump hm).2 rfl)
    rw [if_congr e rfl rfl, ite_mul, one_mul, zero_mul]
  · rw [if_neg fun a => ne ((moveSites_jump hm).1 a.1), zero_mul]

/-- **The generator of `L + V` is growth plus `V` in all windows.** -/
theorem gen_ruleK [NeZero N] (hV : Admissible m V) (hN : 4 * m + 4 < N) :
    (windowRings N (ruleK V)).gen = grow N + total N (pathMat V) := by
  have hm := hV.one_le
  refine LinearMap.ext fun G => funext fun h => ?_
  change _ = grow N G h + total N (pathMat V) G h
  rw [window_gen_eq hV hN]
  have split : ∀ p, ∑ w ∈ moveTypes m,
      generalRate m V w (seen h p) * (G (moveH p w h) - G h) =
      (∑ w ∈ moveTypes m, (if isL w (seen h p) then (1 : ℝ) else 0) * (G (moveH p w h) - G h)) +
        ∑ w ∈ moveTypes m, (∑ j : Fin (m + 1), if Fits w j then
          V (pat m h (p - ((j : ℕ) : ZMod N)))
            (xorP (pat m h (p - ((j : ℕ) : ZMod N))) (shiftP j w)) else 0) *
              (G (moveH p w h) - G h) := by
    intro p
    rw [← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    rw [generalRate_eq, add_mul]
    congr 2
    refine sum_congr rfl fun j _ => ?_
    rw [window_seen, Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg]
  rw [sum_congr rfl fun p _ => split p, sum_add_distrib]
  congr 1
  · rw [grow_apply (N := N) (by omega)]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_rate_split hm (fun _ => seen h p)]
    have e0 : seen h p 0 = occ h p := by unfold seen; rw [Int.cast_zero, add_zero]
    have e1 : seen h p 1 = occ h (p + 1) := by unfold seen; rw [Int.cast_one]
    rw [e0, e1]
    split_ifs with c
    · rw [moveH_jump hm hN c.1 c.2]
    · rfl
  · rw [sum_moves h V (fun p w => G (moveH p w h) - G h)
      (fun z D => G (insertPath z (compl (xorP (pat m h z) D)) h) - G h)
      (fun p w _ j hf ne => by
        rw [move_eq hV hN hf]
        by_contra c
        exact ne (hV.sameClass _ _ c))]
    rw [total_apply]
    refine sum_congr rfl fun z _ => ?_
    have e0 : insertPath z (compl (xorP (pat m h z) (zeroP m))) h = h := by
      rw [xorP_zero, ← stepsAt_eq_compl, insertPath_self (by omega)]
    simp only [e0, sub_self, mul_zero, sub_zero]
    have rows : ∑ D, V (pat m h z) (xorP (pat m h z) D) = 0 := by
      rw [← hV.rows (pat m h z)]
      exact Equiv.sum_comp (xorEquiv (pat m h z)) fun v => V (pat m h z) v
    simp only [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, rows, zero_mul, sub_zero]
    change _ = ∑ s, pathMat V (stepsAt m z h) s * G (insertPath z s h)
    rw [stepsAt_eq_compl]
    symm
    rw [← Equiv.sum_comp ((xorEquiv (pat m h z)).trans (complEquiv m))]
    refine sum_congr rfl fun D _ => ?_
    change V (compl (compl (pat m h z))) (compl (compl (xorP (pat m h z) D))) * _ = _
    rw [compl_compl, compl_compl]
    rfl

/-! ### Balance -/

theorem sum_rate_total [NeZero N] (hV : Admissible m V) (h : RingHeight N)
    (U : Steps m → Steps m → ℝ) (row : ∀ u, ∑ v, U u v = 0) :
    ∑ p : ZMod N, ∑ w ∈ moveTypes m, (∑ j : Fin (m + 1), if Fits w j then
        U (pat m h (p - ((j : ℕ) : ZMod N)))
          (xorP (pat m h (p - ((j : ℕ) : ZMod N))) (shiftP j w)) else 0) =
      -∑ z : ZMod N, U (pat m h z) (pat m h z) := by
  have e := sum_moves h U (fun _ _ => 1) (fun _ _ => 1) (fun _ _ _ _ _ _ => rfl)
  simp only [mul_one] at e
  rw [e, ← sum_neg_distrib]
  refine sum_congr rfl fun z _ => ?_
  have r : ∑ D, U (pat m h z) (xorP (pat m h z) D) = 0 := by
    rw [← row (pat m h z)]
    exact Equiv.sum_comp (xorEquiv (pat m h z)) fun v => U (pat m h z) v
  rw [r, zero_sub]

/-- The rates out of a closed path and into it have the same sum. -/
theorem balance_rates [NeZero N] (hV : Admissible m V) (h : RingHeight N) :
    ∑ p : ZMod N, ∑ w ∈ moveTypes m, generalRate m V w (seen h p) =
      ∑ p : ZMod N, ∑ w ∈ moveTypes m,
        generalRate m V w (flipSites (seen h p) (moveSites m w)) := by
  have hm := hV.one_le
  have splitO : ∀ p : ZMod N, ∑ w ∈ moveTypes m, generalRate m V w (seen h p) =
      (if occ h p = true ∧ occ h (p + 1) = false then 1 else 0) +
        ∑ w ∈ moveTypes m, ∑ j : Fin (m + 1), (if Fits w j then
          V (pat m h (p - ((j : ℕ) : ZMod N)))
            (xorP (pat m h (p - ((j : ℕ) : ZMod N))) (shiftP j w)) else 0) := by
    intro p
    have e0 : seen h p 0 = occ h p := by unfold seen; rw [Int.cast_zero, add_zero]
    have e1 : seen h p 1 = occ h (p + 1) := by unfold seen; rw [Int.cast_one]
    have l := sum_rate_split (N := N) hm (fun _ => seen h p) (fun _ => 1)
    simp only [mul_one] at l
    rw [← e0, ← e1, ← l, ← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    rw [generalRate_eq]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [window_seen, Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg]
  have splitI : ∀ p : ZMod N,
      ∑ w ∈ moveTypes m, generalRate m V w (flipSites (seen h p) (moveSites m w)) =
      (if occ h p = false ∧ occ h (p + 1) = true then 1 else 0) +
        ∑ w ∈ moveTypes m, ∑ j : Fin (m + 1), (if Fits w j then
          (fun u v => V v u) (pat m h (p - ((j : ℕ) : ZMod N)))
            (xorP (pat m h (p - ((j : ℕ) : ZMod N))) (shiftP j w)) else 0) := by
    intro p
    have e0 : seen h p 0 = occ h p := by unfold seen; rw [Int.cast_zero, add_zero]
    have e1 : seen h p 1 = occ h (p + 1) := by unfold seen; rw [Int.cast_one]
    have l := sum_rate_split (N := N) hm
      (fun w => flipSites (seen h p) (moveSites m w)) (fun _ => 1)
    simp only [mul_one] at l
    have s : moveSites m (wJump m) = {0, 1} := (moveSites_jump hm).2 rfl
    have f0 : flipSites (seen h p) (moveSites m (wJump m)) 0 = !occ h p := by
      unfold flipSites; rw [s, if_pos (by simp), e0]
    have f1 : flipSites (seen h p) (moveSites m (wJump m)) 1 = !occ h (p + 1) := by
      unfold flipSites; rw [s, if_pos (by simp), e1]
    rw [f0, f1] at l
    have c : ((!occ h p) = true ∧ (!occ h (p + 1)) = false) ↔
        (occ h p = false ∧ occ h (p + 1) = true) := by
      cases occ h p <;> cases occ h (p + 1) <;> decide
    rw [if_congr c rfl rfl] at l
    rw [← l, ← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    rw [generalRate_eq]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    have ff : flipSites (flipSites (seen h p) (moveSites m w)) (moveSites m w) = seen h p := by
      funext y
      unfold flipSites
      split_ifs <;> simp
    have a : xorP (window m (-((j : ℕ) : ℤ)) (flipSites (seen h p) (moveSites m w)))
        (shiftP j w) = window m (-((j : ℕ) : ℤ)) (seen h p) := by
      rw [shiftP_eq_decide, ← window_flipSites, ff]
    have b : window m (-((j : ℕ) : ℤ)) (flipSites (seen h p) (moveSites m w)) =
        xorP (window m (-((j : ℕ) : ℤ)) (seen h p)) (shiftP j w) := by
      rw [shiftP_eq_decide, ← window_flipSites]
    rw [a, b, window_seen, Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg]
  rw [sum_congr rfl fun p _ => splitO p, sum_congr rfl fun p _ => splitI p, sum_add_distrib,
    sum_add_distrib, sum_rate_total hV h V hV.rows,
    sum_rate_total hV h (fun u v => V v u) hV.columns]
  congr 1
  have one : ∀ p : ZMod N,
      ((if occ h p = true ∧ occ h (p + 1) = false then (1 : ℝ) else 0) -
        if occ h p = false ∧ occ h (p + 1) = true then 1 else 0) =
      (if occ h p then 1 else 0) - (if occ h (p + 1) then 1 else 0) := by
    intro p
    cases occ h p <;> cases occ h (p + 1) <;> simp
  have z : ∑ p : ZMod N, ((if occ h p then (1 : ℝ) else 0) -
      (if occ h (p + 1) then 1 else 0)) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    exact (Equiv.sum_comp (Equiv.addRight (1 : ZMod N))
      fun p => if occ h p then (1 : ℝ) else 0).symm
  rw [← sum_congr rfl fun p _ => one p, sum_sub_distrib, sub_eq_zero] at z
  exact z

theorem balance_ruleK [NeZero N] (hV : Admissible m V) (hN : 4 * m + 4 < N) (h : RingHeight N) :
    ∑ x : ZMod N, ∑ t, ruleK V (stepsAt (2 * m) x h) t =
      ∑ x : ZMod N, ∑ t, ruleK V t (stepsAt (2 * m) x h) := by
  have hm := hV.one_le
  rw [← Equiv.sum_comp (Equiv.subRight (m : ZMod N)),
    ← Equiv.sum_comp (Equiv.subRight (m : ZMod N))
      (fun x => ∑ t, ruleK V t (stepsAt (2 * m) x h))]
  change ∑ p : ZMod N, ∑ t, ruleK V (stepsAt (2 * m) (p - (m : ZMod N)) h) t =
    ∑ p : ZMod N, ∑ t, ruleK V t (stepsAt (2 * m) (p - (m : ZMod N)) h)
  have out : ∀ p : ZMod N, ∑ t, ruleK V (stepsAt (2 * m) (p - (m : ZMod N)) h) t =
      ∑ w ∈ moveTypes m, generalRate m V w (seen h p) := by
    intro p
    have e := sum_ruleK (V := V) (stepsAt (2 * m) (p - (m : ZMod N)) h) (fun _ => 1)
    simp only [mul_one] at e
    rw [e]
    exact sum_congr rfl fun w _ =>
      generalRate_congr hm fun y a b => cfg_stepsAt p h ⟨a, b⟩
  have inn : ∀ p : ZMod N, ∑ t, ruleK V t (stepsAt (2 * m) (p - (m : ZMod N)) h) =
      ∑ w ∈ moveTypes m, generalRate m V w (flipSites (seen h p) (moveSites m w)) := by
    intro p
    rw [sum_ruleK_col]
    refine sum_congr rfl fun w _ => generalRate_congr hm fun y a b => ?_
    have hi : 0 ≤ y + m ∧ (y + m).toNat < 2 * m + 1 := by omega
    have c := cfg_stepsAt p h (m := m) (y := y) ⟨a, b⟩
    unfold cfg at c ⊢
    rw [dif_pos hi] at c ⊢
    unfold flipAt flipSites
    have ey : (((y + m).toNat : ℕ) : ℤ) - m = y := by omega
    simp only [ey]
    rw [← c]
    by_cases d : y ∈ moveSites m w
    · rw [decide_eq_true d, if_pos d, Bool.xor_true]
    · rw [decide_eq_false d, if_neg d, Bool.xor_false]
  rw [sum_congr rfl fun p _ => out p, sum_congr rfl fun p _ => inn p]
  exact balance_rates hV h

/-- The rule `L + V` on large rings, given the lower bound for its energy. -/
noncomputable def windowRule (hV : Admissible m V)
    (energy : ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ∀ (N : ℕ) [NeZero N], n < N →
      ∀ G : RingHeight N → ℂ, (Summable fun h => ‖G h‖ ^ 2) →
        ε * raiseEnergy N G ≤ 1 / 2 * ∑' e : RingHeight N × RingHeight N,
          (windowRings N (ruleK V)).kernel e.1 e.2 * ‖G e.2 - G e.1‖ ^ 2) :
    WindowRule (2 * m) m where
  K := ruleK V
  V := pathMat V
  nonneg := ruleK_nonneg hV
  diag := ruleK_diag
  sameEnds := ruleK_sameEnds hV
  balanced := balanced_pathMat hV
  N₀ := 4 * m + 4
  large := by omega
  gen N _ hN := gen_ruleK hV hN
  balance N _ hN h := balance_ruleK hV hN h
  energy := energy

end FiniteRangeExclusion.Growth.General
