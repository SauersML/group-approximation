/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Challenge
public import FiniteRangeExclusion.Growth.General.Rule

/-!
# The rules `L + V` as window rules

For an admissible `V` the rule `L + V` of the Challenge, on a large ring, is a window rule: each
move is assigned to the window with `2 m` inner sites around its leftmost changed site, and the
generator is growth plus the sum of the matrix `V` over all windows.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix

namespace FiniteRangeExclusion.Growth.General

open FiniteRangeExclusion (Pattern Config moveTypes moveSites generalRate flipSites window
  Admissible)
open FiniteRangeExclusion.Growth.Window

variable {N m n : ℕ}

/-! ### Patterns and paths -/

/-- The complement: a particle is a step down. -/
def compl (s : Steps n) : Steps n := fun i => !s i

theorem compl_compl (s : Steps n) : compl (compl s) = s := by
  funext i; simp [compl]

def complEquiv (n : ℕ) : Steps n ≃ Steps n :=
  ⟨compl, compl, compl_compl, compl_compl⟩

/-- The number of `true`. -/
def count (s : Steps n) : ℕ := (univ.filter fun i => s i = true).card

theorem height_full (s : Steps n) : height s (n + 1) = 2 * (count s : ℤ) - (n + 1 : ℕ) := by
  have e : height s (n + 1) = ∑ i : Fin (n + 1), ((if s i then (2 : ℤ) else 0) - 1) := by
    unfold height
    refine sum_congr rfl fun i _ => ?_
    rw [if_pos i.isLt]
    cases s i <;> simp
  rw [e, sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, Fintype.card_fin]
  unfold count
  simp only [nsmul_eq_mul, mul_one]
  ring

theorem sameEnds_iff (s t : Steps n) : SameEnds s t ↔ count s = count t := by
  unfold SameEnds
  rw [height_full, height_full]
  omega

theorem count_compl (s : Steps n) : count (compl s) + count s = n + 1 := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (n + 1))))
    (fun i => s i = true)
  rw [card_univ, Fintype.card_fin] at h
  have e : (univ.filter fun i => compl s i = true) = univ.filter fun i => ¬ s i = true :=
    filter_congr fun i _ => by simp [compl]
  unfold count
  rw [e]
  omega

def xorP (u D : Steps n) : Steps n := fun i => xor (u i) (D i)

theorem xorP_xorP (u D : Steps n) : xorP u (xorP u D) = D := by
  funext i; simp [xorP]

theorem xorP_self_right (u D : Steps n) : xorP (xorP u D) D = u := by
  funext i; simp [xorP]

def xorEquiv (u : Steps n) : Steps n ≃ Steps n := ⟨xorP u, xorP u, xorP_xorP u, xorP_xorP u⟩

def zeroP (n : ℕ) : Steps n := fun _ => false

theorem xorP_zero (u : Steps n) : xorP u (zeroP n) = u := by
  funext i; simp [xorP, zeroP]

/-- The change of the number of particles if the sites `M` of `u` are flipped. -/
def bal (u M : Steps n) : ℤ := ∑ i, if M i then (if u i then -1 else 1) else 0

theorem count_xorP (u M : Steps n) : (count (xorP u M) : ℤ) = count u + bal u M := by
  have e : ∀ s : Steps n, (count s : ℤ) = ∑ i, if s i then (1 : ℤ) else 0 := fun s => by
    unfold count
    rw [card_filter]
    push_cast
    rfl
  rw [e, e, bal, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold xorP
  cases u i <;> cases M i <;> simp

/-! ### Moves as shifted patterns -/

/-- The move type `w` shifted by `j`, in the window `0, …, m`. -/
def shiftP (j : Fin (m + 1)) (w : Lex (Pattern m)) : Steps m := fun i =>
  if h : (j : ℕ) ≤ i then ofLex w ⟨i - j, by omega⟩ else false

/-- The shifted move type stays in the window. -/
def Fits (w : Lex (Pattern m)) (j : Fin (m + 1)) : Prop :=
  ∀ i, ofLex w i = true → (i : ℕ) + j ≤ m

instance (w : Lex (Pattern m)) (j : Fin (m + 1)) : Decidable (Fits w j) :=
  inferInstanceAs (Decidable (∀ i, ofLex w i = true → (i : ℕ) + j ≤ m))

theorem mem_moveTypes (w : Lex (Pattern m)) : w ∈ moveTypes m ↔ ofLex w 0 = true := by
  unfold moveTypes
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

theorem mem_moveSites (w : Lex (Pattern m)) (d : ℤ) :
    d ∈ moveSites m w ↔ ∃ i : Fin (m + 1), ofLex w i = true ∧ ((i : ℕ) : ℤ) = d := by
  unfold moveSites
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, e⟩
    exact ⟨a, (Finset.mem_filter.1 ha).2, e⟩
  · rintro ⟨a, ha, e⟩
    exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, e⟩

theorem shiftP_add {w : Lex (Pattern m)} {j : Fin (m + 1)} (hf : Fits w j) (i : Fin (m + 1))
    (hi : ofLex w i = true) :
    shiftP j w ⟨i + j, by have := hf i hi; omega⟩ = true := by
  unfold shiftP
  rw [dif_pos (Nat.le_add_left _ _)]
  have e : (⟨(i : ℕ) + j - j, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by simp)
  rw [e]; exact hi

theorem shiftP_true {w : Lex (Pattern m)} {j : Fin (m + 1)} {i : Fin (m + 1)}
    (h : shiftP j w i = true) :
    ∃ h' : (j : ℕ) ≤ i, ofLex w ⟨i - j, by omega⟩ = true := by
  unfold shiftP at h
  split_ifs at h with h'
  exact ⟨h', h⟩

/-- **Every nonempty set of sites in the window is a move type shifted in exactly one way.** -/
theorem sum_shift (F : Steps m → ℝ) :
    ∑ D, F D = F (zeroP m) +
      ∑ j : Fin (m + 1), ∑ w ∈ moveTypes m, if Fits w j then F (shiftP j w) else 0 := by
  classical
  rw [← add_sum_erase univ F (mem_univ (zeroP m))]
  congr 1
  rw [← sum_product', ← sum_filter]
  symm
  refine sum_bij (fun x _ => shiftP x.1 x.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨j, w⟩ hx
    obtain ⟨hx, hf⟩ := mem_filter.1 hx
    have hw := (mem_moveTypes w).1 (mem_product.1 hx).2
    refine mem_erase.2 ⟨fun e => ?_, mem_univ _⟩
    have h1 := shiftP_add hf 0 hw
    rw [e] at h1
    exact Bool.false_ne_true h1
  · rintro ⟨j, w⟩ hx ⟨j', w'⟩ hx' e
    obtain ⟨hx, hf⟩ := mem_filter.1 hx
    obtain ⟨hx', hf'⟩ := mem_filter.1 hx'
    have hw := (mem_moveTypes w).1 (mem_product.1 hx).2
    have hw' := (mem_moveTypes w').1 (mem_product.1 hx').2
    have e : shiftP j w = shiftP j' w' := e
    have jj : j = j' := by
      have a := shiftP_add hf 0 hw
      rw [e] at a
      obtain ⟨a', -⟩ := shiftP_true a
      have b := shiftP_add hf' 0 hw'
      rw [← e] at b
      obtain ⟨b', -⟩ := shiftP_true b
      simp only [Fin.val_zero, zero_add] at a' b'
      exact Fin.ext (le_antisymm b' a')
    subst jj
    have ww : w = w' := by
      have : ofLex w = ofLex w' := by
        funext i
        have key : ∀ (u v : Lex (Pattern m)), Fits u j → shiftP j u = shiftP j v →
            ofLex u i = true → ofLex v i = true := by
          intro u v hu euv hi
          have a := shiftP_add hu i hi
          rw [euv] at a
          obtain ⟨_, a⟩ := shiftP_true a
          have ei : (⟨(i : ℕ) + j - j, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by simp)
          rw [ei] at a; exact a
        exact Bool.eq_iff_iff.2 ⟨key w w' hf e, key w' w hf' e.symm⟩
      exact ofLex.injective this
    rw [ww]
  · intro D hD
    have ne : (univ.filter fun i => D i = true).Nonempty := by
      by_contra h
      refine (mem_erase.1 hD).1 (funext fun i => ?_)
      have : ¬ D i = true := fun hi => h ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
      simpa [zeroP] using this
    obtain ⟨j, hj⟩ : ∃ j, j = (univ.filter fun i => D i = true).min' ne := ⟨_, rfl⟩
    have hjD : D j = true := by
      rw [hj]; exact (mem_filter.1 (min'_mem _ ne)).2
    have hmin : ∀ i, D i = true → j ≤ i := fun i hi => by
      rw [hj]
      exact min'_le (univ.filter fun i => D i = true) i (mem_filter.2 ⟨mem_univ _, hi⟩)
    obtain ⟨w, hw⟩ : ∃ w : Lex (Pattern m), ∀ i : Fin (m + 1),
        ofLex w i = if h : (i : ℕ) + j < m + 1 then D ⟨i + j, h⟩ else false :=
      ⟨toLex fun i => if h : (i : ℕ) + j < m + 1 then D ⟨i + j, h⟩ else false, fun i => rfl⟩
    have hf : Fits w j := fun i hi => by
      rw [hw] at hi
      split_ifs at hi with h
      omega
    have hw0 : ofLex w 0 = true := by
      have h0 : ((0 : Fin (m + 1)) : ℕ) + j < m + 1 := by
        have := j.isLt
        simp only [Fin.val_zero]
        omega
      rw [hw, dif_pos h0]
      have e : (⟨((0 : Fin (m + 1)) : ℕ) + j, h0⟩ : Fin (m + 1)) = j := Fin.ext (by simp)
      rw [e]; exact hjD
    refine ⟨(j, w), mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, (mem_moveTypes w).2 hw0⟩, hf⟩, ?_⟩
    funext i
    change shiftP j w i = D i
    unfold shiftP
    by_cases h : (j : ℕ) ≤ i
    · have h' : (i : ℕ) - j + j < m + 1 := by omega
      rw [dif_pos h, hw, dif_pos h']
      exact congrArg D (Fin.ext (Nat.sub_add_cancel h))
    · rw [dif_neg h]
      exact (Bool.eq_false_iff.2 fun hi => h (hmin i hi)).symm

/-! ### The matrix of the perturbation -/

variable {V : Pattern m → Pattern m → ℝ}

/-- `V` on paths. -/
def pathMat (V : Pattern m → Pattern m → ℝ) : Matrix (Steps m) (Steps m) ℝ :=
  Matrix.of fun s t => V (compl s) (compl t)

theorem balanced_pathMat (hV : Admissible m V) : Balanced (pathMat V) where
  sameEnds s t h := by
    rw [sameEnds_iff]
    by_contra h1
    refine h (hV.sameClass _ _ fun h2 => h1 ?_)
    change count (compl s) = count (compl t) at h2
    have a := count_compl s
    have b := count_compl t
    omega
  row_sum s := by
    change ∑ t, V (compl s) (compl t) = 0
    rw [← hV.rows (compl s)]
    exact Equiv.sum_comp (complEquiv m) fun v => V (compl s) v
  col_sum t := by
    change ∑ s, V (compl s) (compl t) = 0
    rw [← hV.columns (compl t)]
    exact Equiv.sum_comp (complEquiv m) fun u => V u (compl t)

/-! ### The window rule -/

/-- The sites flipped, in the window with `2 m` inner sites. -/
def flipAt (w : Lex (Pattern m)) (s : Steps (2 * m)) : Steps (2 * m) := fun i =>
  xor (s i) (decide (((i : ℕ) : ℤ) - m ∈ moveSites m w))

/-- The configuration seen from the middle of the window. -/
def cfg (s : Steps (2 * m)) : Config := fun y =>
  if h : 0 ≤ y + m ∧ (y + m).toNat < 2 * m + 1 then !s ⟨(y + m).toNat, h.2⟩ else false

theorem flipAt_flipAt (w : Lex (Pattern m)) (s : Steps (2 * m)) : flipAt w (flipAt w s) = s := by
  funext i; simp [flipAt]

theorem flipAt_ne {w : Lex (Pattern m)} (hw : w ∈ moveTypes m) (s : Steps (2 * m)) :
    flipAt w s ≠ s := by
  intro e
  have h := congrFun e ⟨m, by omega⟩
  have hm : ((m : ℕ) : ℤ) - m ∈ moveSites m w :=
    (mem_moveSites w _).2 ⟨0, (mem_moveTypes w).1 hw, by simp⟩
  unfold flipAt at h
  rw [decide_eq_true hm] at h
  revert h
  cases s ⟨m, by omega⟩ <;> simp

/-- The rate at which the path `s` becomes `t`. -/
noncomputable def ruleK (V : Pattern m → Pattern m → ℝ) :
    Matrix (Steps (2 * m)) (Steps (2 * m)) ℝ :=
  Matrix.of fun s t => ∑ w ∈ moveTypes m, if t = flipAt w s then generalRate m V w (cfg s) else 0

/-- The change of the number of particles in the move `w`. -/
def moveBal (w : Lex (Pattern m)) (c : Config) : ℤ :=
  ∑ i : Fin (m + 1), if ofLex w i then (if c (i : ℕ) then -1 else 1) else 0

theorem window_flipSites (w : Lex (Pattern m)) (c : Config) (y : ℤ) :
    window m y (flipSites c (moveSites m w)) =
      xorP (window m y c) (fun i => decide (y + (i : ℕ) ∈ moveSites m w)) := by
  funext i
  change (if y + (i : ℕ) ∈ moveSites m w then !c (y + (i : ℕ)) else c (y + (i : ℕ))) =
    xor (c (y + (i : ℕ))) (decide (y + (i : ℕ) ∈ moveSites m w))
  by_cases h : y + (i : ℕ) ∈ moveSites m w
  · rw [if_pos h, decide_eq_true h, Bool.xor_true]
  · rw [if_neg h, decide_eq_false h, Bool.xor_false]

/-- A window that contains all changed sites sees the whole change of the number of particles. -/
theorem bal_window {k : ℕ} (w : Lex (Pattern m)) (c : Config) (u M : Steps k) (e : ℤ)
    (hu : ∀ i : Fin (k + 1), u i = c ((i : ℕ) - e))
    (hM : ∀ i : Fin (k + 1), M i = decide (((i : ℕ) : ℤ) - e ∈ moveSites m w))
    (hfit : ∀ j : Fin (m + 1), ofLex w j = true → 0 ≤ (j : ℕ) + e ∧ (j : ℕ) + e < k + 1) :
    bal u M = moveBal w c := by
  classical
  unfold bal moveBal
  rw [← sum_filter, ← sum_filter]
  symm
  refine sum_bij (fun j hj => (⟨((j : ℕ) + e).toNat, by
      have := hfit j (mem_filter.1 hj).2; omega⟩ : Fin (k + 1))) ?_ ?_ ?_ ?_
  · intro j hj
    have h := (mem_filter.1 hj).2
    have hf := hfit j h
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [hM]
    refine decide_eq_true ((mem_moveSites w _).2 ⟨j, h, ?_⟩)
    change ((j : ℕ) : ℤ) = ((((j : ℕ) : ℤ) + e).toNat : ℤ) - e
    omega
  · intro a ha b hb hab
    have fa := hfit a (mem_filter.1 ha).2
    have fb := hfit b (mem_filter.1 hb).2
    have : (((a : ℕ) : ℤ) + e).toNat = (((b : ℕ) : ℤ) + e).toNat := congrArg Fin.val hab
    exact Fin.ext (by omega)
  · intro i hi
    have h := (mem_filter.1 hi).2
    rw [hM] at h
    obtain ⟨j, hj, ej⟩ := (mem_moveSites w _).1 (of_decide_eq_true h)
    refine ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩, Fin.ext ?_⟩
    change (((j : ℕ) : ℤ) + e).toNat = (i : ℕ)
    omega
  · intro j hj
    have hf := hfit j (mem_filter.1 hj).2
    change _ = (if u ⟨(((j : ℕ) : ℤ) + e).toNat, by have := hfit j (mem_filter.1 hj).2; omega⟩
      then (-1 : ℤ) else 1)
    rw [hu]
    change _ = (if c (((((j : ℕ) : ℤ) + e).toNat : ℤ) - e) then (-1 : ℤ) else 1)
    have e1 : ((((j : ℕ) + e).toNat : ℕ) : ℤ) - e = (j : ℕ) := by omega
    rw [e1]

theorem moveBal_jump (hm : 1 ≤ m) {w : Lex (Pattern m)} {c : Config}
    (h01 : moveSites m w = {0, 1}) (hc0 : c 0 = true) (hc1 : c 1 = false) : moveBal w c = 0 := by
  classical
  have key : ∀ j : Fin (m + 1), ofLex w j = true ↔ (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by
    intro j
    have a : ofLex w j = true ↔ ((j : ℕ) : ℤ) ∈ moveSites m w := by
      rw [mem_moveSites]
      refine ⟨fun h => ⟨j, h, rfl⟩, fun ⟨i, hi, e⟩ => ?_⟩
      have : i = j := Fin.ext (by exact_mod_cast e)
      rw [← this]; exact hi
    rw [a, h01, mem_insert, mem_singleton]
    omega
  unfold moveBal
  have e : ∀ j : Fin (m + 1), (if ofLex w j then (if c (j : ℕ) then (-1 : ℤ) else 1) else 0) =
      (if j = ⟨0, by omega⟩ then (-1 : ℤ) else 0) +
        (if j = ⟨1, by omega⟩ then 1 else 0) := by
    intro j
    by_cases h0 : (j : ℕ) = 0
    · have e0 : j = ⟨0, by omega⟩ := Fin.ext h0
      have t := (key j).2 (Or.inl h0)
      have c0 : c ((j : ℕ) : ℤ) = true := by rw [h0]; exact hc0
      rw [if_pos t, if_pos c0, if_pos e0, if_neg (by rw [e0]; simp [Fin.ext_iff]), add_zero]
    · have n0 : j ≠ ⟨0, by omega⟩ := fun e => h0 (by rw [e])
      by_cases h1 : (j : ℕ) = 1
      · have e1 : j = ⟨1, by omega⟩ := Fin.ext h1
        have t := (key j).2 (Or.inr h1)
        have c1 : ¬ c ((j : ℕ) : ℤ) = true := by
          rw [h1]
          have : c 1 = false := hc1
          simp [this]
        rw [if_pos t, if_neg c1, if_neg n0, if_pos e1, zero_add]
      · have t : ¬ ofLex w j = true := fun t => by
          rcases (key j).1 t with a | a
          · exact h0 a
          · exact h1 a
        rw [if_neg t, if_neg n0, if_neg (fun e => h1 (by rw [e])), add_zero]
  rw [sum_congr rfl fun j _ => e j, sum_add_distrib, sum_ite_eq' univ, sum_ite_eq' univ,
    if_pos (mem_univ _), if_pos (mem_univ _)]
  rfl

/-- A move with a nonzero rate keeps the number of particles. -/
theorem moveBal_eq_zero (hV : Admissible m V) {w : Lex (Pattern m)} (hw : w ∈ moveTypes m)
    {c : Config} (h : generalRate m V w c ≠ 0) : moveBal w c = 0 := by
  classical
  unfold generalRate at h
  by_cases hL : moveSites m w = {0, 1} ∧ c 0 = true ∧ c 1 = false
  · exact moveBal_jump hV.one_le hL.1 hL.2.1 hL.2.2
  · rw [if_neg hL, zero_add] at h
    obtain ⟨y, hy, h1⟩ := exists_ne_zero_of_sum_ne_zero h
    split_ifs at h1 with h2
    · have hy' := mem_Icc.1 hy
      have hc : count (window m y c) = count (window m y (flipSites c (moveSites m w))) := by
        by_contra hc
        exact h1 (hV.sameClass _ _ hc)
      rw [window_flipSites] at hc
      have b := count_xorP (window m y c) fun i => decide (y + (i : ℕ) ∈ moveSites m w)
      rw [← hc] at b
      have b0 : bal (window m y c) (fun i => decide (y + (i : ℕ) ∈ moveSites m w)) = 0 := by
        omega
      rw [← b0]
      symm
      refine bal_window w c _ _ (-y) (fun i => ?_) (fun i => ?_) (fun j hj => ?_)
      · unfold window
        rw [sub_neg_eq_add, add_comm]
      · rw [sub_neg_eq_add, add_comm]
      · have := mem_Icc.1 (h2 _ ((mem_moveSites w _).2 ⟨j, hj, rfl⟩))
        omega
    · exact absurd rfl h1

theorem count_flipAt (hV : Admissible m V) {w : Lex (Pattern m)} (hw : w ∈ moveTypes m)
    (s : Steps (2 * m)) (h : generalRate m V w (cfg s) ≠ 0) : SameEnds s (flipAt w s) := by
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
  rw [flip, moveBal_eq_zero hV hw h] at key
  omega

theorem ruleK_apply (s t : Steps (2 * m)) : ruleK V s t =
    ∑ w ∈ moveTypes m, if t = flipAt w s then generalRate m V w (cfg s) else 0 := rfl

theorem ruleK_nonneg (hV : Admissible m V) (s t : Steps (2 * m)) : 0 ≤ ruleK V s t := by
  rw [ruleK_apply]
  refine sum_nonneg fun w hw => ?_
  split_ifs
  · exact hV.nonneg w hw _
  · exact le_rfl

theorem ruleK_diag (s : Steps (2 * m)) : ruleK V s s = 0 := by
  rw [ruleK_apply]
  exact sum_eq_zero fun w hw => if_neg fun e => flipAt_ne hw s e.symm

theorem ruleK_sameEnds (hV : Admissible m V) (s t : Steps (2 * m)) (h : ruleK V s t ≠ 0) :
    SameEnds s t := by
  rw [ruleK_apply] at h
  obtain ⟨w, hw, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  split_ifs at h1 with e
  · rw [e]; exact count_flipAt hV hw s h1
  · exact absurd rfl h1

/-- A sum over the row `s` of the matrix is a sum over the move types. -/
theorem sum_ruleK (s : Steps (2 * m)) (f : Steps (2 * m) → ℝ) :
    ∑ t, ruleK V s t * f t =
      ∑ w ∈ moveTypes m, generalRate m V w (cfg s) * f (flipAt w s) := by
  simp only [ruleK_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq' univ, if_pos (mem_univ _)]

theorem sum_ruleK_col (t : Steps (2 * m)) :
    ∑ s, ruleK V s t = ∑ w ∈ moveTypes m, generalRate m V w (cfg (flipAt w t)) := by
  simp only [ruleK_apply]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  have e : ∀ s, (t = flipAt w s) = (s = flipAt w t) := fun s =>
    propext ⟨fun h => by rw [h, flipAt_flipAt], fun h => by rw [h, flipAt_flipAt]⟩
  simp only [e]
  rw [sum_ite_eq' univ, if_pos (mem_univ _)]

end FiniteRangeExclusion.Growth.General
