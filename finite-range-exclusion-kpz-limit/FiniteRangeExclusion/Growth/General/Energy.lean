/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.General.RuleRing
public import FiniteRangeExclusion.Growth.Analytic.Chains

/-!
# The energy of `L + V`, from condition (V3)

The chains of moves of (V3), on the line, are chains of moves on large rings.  So the Dirichlet
form of the rule bounds the sum over all local minima.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix

namespace FiniteRangeExclusion.Growth.General

open FiniteRangeExclusion (Pattern Config moveTypes moveSites generalRate flipSites window
  moveRate Admissible)
open FiniteRangeExclusion.Growth.Window

variable {N m : ℕ} {V : Pattern m → Pattern m → ℝ}

def shifted (q : ℤ) (w : Lex (Pattern m)) : Finset ℤ := (moveSites m w).image fun d => q + d

theorem mem_shifted (q : ℤ) (w : Lex (Pattern m)) (y : ℤ) :
    y ∈ shifted q w ↔ ∃ i : Fin (m + 1), ofLex w i = true ∧ q + ((i : ℕ) : ℤ) = y := by
  unfold shifted
  rw [mem_image]
  constructor
  · rintro ⟨d, hd, e⟩
    obtain ⟨i, hi, ei⟩ := (mem_moveSites w d).1 hd
    exact ⟨i, hi, by rw [ei]; exact e⟩
  · rintro ⟨i, hi, e⟩
    exact ⟨_, (mem_moveSites w _).2 ⟨i, hi, rfl⟩, e⟩

theorem flip_ne (η : Config) {s : Finset ℤ} {y : ℤ} (h : flipSites η s y ≠ η y) : y ∈ s := by
  by_contra c
  exact h (if_neg c)

theorem flip_at (η : Config) {s : Finset ℤ} {y : ℤ} (h : y ∈ s) : flipSites η s y ≠ η y := by
  unfold flipSites
  rw [if_pos h]
  cases η y <;> simp

/-- The move from one configuration to another is unique. -/
theorem move_unique {η : Config} {q q' : ℤ} {w w' : Lex (Pattern m)} (hw : w ∈ moveTypes m)
    (hw' : w' ∈ moveTypes m)
    (e : flipSites η (shifted q w) = flipSites η (shifted q' w')) : q = q' ∧ w = w' := by
  have sets : shifted q w = shifted q' w' := by
    ext y
    have key : ∀ (s t : Finset ℤ), flipSites η s = flipSites η t → y ∈ s → y ∈ t := by
      intro s t est hs
      exact flip_ne η (s := t) (by rw [← est]; exact flip_at η hs)
    exact ⟨key _ _ e, key _ _ e.symm⟩
  have low : ∀ (p r : ℤ) (u v : Lex (Pattern m)), u ∈ moveTypes m → shifted p u = shifted r v →
      r ≤ p := by
    intro p r u v hu h
    have : p ∈ shifted r v := by
      rw [← h]
      exact (mem_shifted p u p).2 ⟨0, (mem_moveTypes u).1 hu, by simp⟩
    obtain ⟨i, _, ei⟩ := (mem_shifted r v p).1 this
    omega
  have qq : q = q' := le_antisymm (low q' q w' w hw' sets.symm) (low q q' w w' hw sets)
  subst qq
  refine ⟨rfl, ofLex.injective (funext fun i => ?_)⟩
  have key : ∀ u : Lex (Pattern m), ofLex u i = true ↔ q + ((i : ℕ) : ℤ) ∈ shifted q u := by
    intro u
    rw [mem_shifted]
    refine ⟨fun a => ⟨i, a, rfl⟩, fun ⟨k, hk, ek⟩ => ?_⟩
    have : k = i := Fin.ext (by omega)
    rw [← this]; exact hk
  rw [Bool.eq_iff_iff, key, key, sets]

/-- A positive rate of `L + V` comes from one move. -/
theorem exists_move {η ζ : Config} (h : moveRate m V η ζ ≠ 0) :
    ∃ q : ℤ, ∃ w ∈ moveTypes m, ζ = flipSites η (shifted q w) ∧
      moveRate m V η ζ = generalRate m V w (fun y => η (q + y)) ∧
      generalRate m V w (fun y => η (q + y)) ≠ 0 := by
  classical
  have ex : ∃ a : ℤ × Lex (Pattern m),
      (if a.2 ∈ moveTypes m ∧ ζ = flipSites η (shifted a.1 a.2) then
        generalRate m V a.2 (fun y => η (a.1 + y)) else 0) ≠ 0 := by
    by_contra c
    refine h ?_
    unfold moveRate
    exact finsum_eq_zero_of_forall_eq_zero fun a => not_not.1 fun d => c ⟨a, d⟩
  obtain ⟨⟨q, w⟩, ha⟩ := ex
  split_ifs at ha with c
  · have single : moveRate m V η ζ = generalRate m V w (fun y => η (q + y)) := by
      unfold moveRate
      rw [finsum_eq_single _ (q, w) fun a ne => ?_]
      · exact if_pos c
      · refine if_neg fun d => ne ?_
        obtain ⟨e1, e2⟩ := move_unique d.1 c.1 (d.2.symm.trans c.2)
        exact Prod.ext e1 e2
    exact ⟨q, w, c.1, c.2, single, ha⟩
  · exact absurd rfl ha

theorem moveRate_nonneg (hV : Admissible m V) (η ζ : Config) : 0 ≤ moveRate m V η ζ := by
  by_cases h : moveRate m V η ζ = 0
  · rw [h]
  obtain ⟨q, w, hw, _, e, _⟩ := exists_move h
  rw [e]
  exact hV.nonneg w hw _

/-- The particles of `c` in `[-R, R]`. -/
def boxPat (R : ℕ) (c : Config) : Steps (2 * R) := fun a => c (((a : ℕ) : ℤ) - R)

/-- A move inside a box keeps the number of particles in the box. -/
theorem count_box (hV : Admissible m V) {R : ℕ} {q : ℤ} {w : Lex (Pattern m)}
    (hw : w ∈ moveTypes m) (η : Config) (r : generalRate m V w (fun y => η (q + y)) ≠ 0)
    (inside : ∀ y ∈ shifted q w, -(R : ℤ) ≤ y ∧ y ≤ R) :
    count (boxPat R (flipSites η (shifted q w))) = count (boxPat R η) := by
  classical
  have e : boxPat R (flipSites η (shifted q w)) = xorP (boxPat R η)
      (fun a => decide (((a : ℕ) : ℤ) - (R + q) ∈ moveSites m w)) := by
    funext a
    have mem : ((a : ℕ) : ℤ) - R ∈ shifted q w ↔ ((a : ℕ) : ℤ) - (R + q) ∈ moveSites m w := by
      rw [mem_shifted, mem_moveSites]
      exact ⟨fun ⟨i, hi, e⟩ => ⟨i, hi, by omega⟩, fun ⟨i, hi, e⟩ => ⟨i, hi, by omega⟩⟩
    unfold boxPat xorP flipSites
    dsimp only
    by_cases c : ((a : ℕ) : ℤ) - (R + q) ∈ moveSites m w
    · rw [if_pos (mem.2 c), decide_eq_true c, Bool.xor_true]
    · rw [if_neg fun d => c (mem.1 d), decide_eq_false c, Bool.xor_false]
  have b := count_xorP (boxPat R η)
    (fun a => decide (((a : ℕ) : ℤ) - (R + q) ∈ moveSites m w))
  have z : bal (boxPat R η)
      (fun a => decide (((a : ℕ) : ℤ) - (R + q) ∈ moveSites m w)) = 0 := by
    rw [← moveBal_eq_zero hV hw r]
    refine bal_window w (fun y => η (q + y)) _ _ ((R : ℤ) + q) (fun i => ?_) (fun i => rfl)
      (fun j hj => ?_)
    · unfold boxPat
      exact congrArg η (by ring)
    · have := inside _ ((mem_shifted q w _).2 ⟨j, hj, rfl⟩)
      omega
  rw [e]
  omega

/-- The ring heights with the particles of `c` in the box of radius `R` around `i`. -/
noncomputable def putBox (R : ℕ) (i : ZMod N) (c : Config) (h : RingHeight N) : RingHeight N :=
  insertPath (i - (R : ZMod N)) (compl (boxPat R c)) h

section

variable [NeZero N] {R : ℕ} {i : ZMod N} {c : Config} {h : RingHeight N}

theorem sameEnds_box (e : count (boxPat R c) = count (boxPat R (seen h i))) :
    SameEnds (stepsAt (2 * R) (i - (R : ZMod N)) h) (compl (boxPat R c)) := by
  have s : stepsAt (2 * R) (i - (R : ZMod N)) h = compl (boxPat R (seen h i)) := by
    rw [stepsAt_eq_compl]
    refine congrArg compl (funext fun a => ?_)
    unfold pat boxPat seen
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact congrArg (occ h) (by ring)
  rw [s, sameEnds_iff]
  have a := count_compl (boxPat R c)
  have b := count_compl (boxPat R (seen h i))
  omega

theorem occ_putBox (hN : 4 * R + 4 < N)
    (e : count (boxPat R c) = count (boxPat R (seen h i))) (y : ℤ) (hy : -(R : ℤ) ≤ y ∧ y ≤ R) :
    occ (putBox R i c h) (i + (y : ZMod N)) = c y := by
  unfold putBox
  rw [occ_insert (by omega) (sameEnds_box e)]
  have v : (i + (y : ZMod N) - (i - (R : ZMod N))).val = (y + R).toNat := by
    have a : i + (y : ZMod N) - (i - (R : ZMod N)) = (((y + R).toNat : ℕ) : ZMod N) := by
      rw [← Int.cast_natCast (y + R).toNat, Int.toNat_of_nonneg (by omega), Int.cast_add,
        Int.cast_natCast]
      ring
    rw [a, ZMod.val_natCast_of_lt (by omega)]
  rw [dif_pos (by rw [v]; omega)]
  simp only [compl, boxPat, Bool.not_not, v]
  exact congrArg c (by omega)

theorem occ_putBox_out (hN : 4 * R + 4 < N)
    (e : count (boxPat R c) = count (boxPat R (seen h i))) (z : ZMod N)
    (hz : 2 * R + 1 ≤ (z - (i - (R : ZMod N))).val) : occ (putBox R i c h) z = occ h z := by
  unfold putBox
  rw [occ_insert (by omega) (sameEnds_box e), dif_neg (by omega)]

theorem height_putBox (hN : 4 * R + 4 < N)
    (e : count (boxPat R c) = count (boxPat R (seen h i))) :
    (putBox R i c h).1 (i + ((R + 1 : ℕ) : ZMod N)) = h.1 (i + ((R + 1 : ℕ) : ZMod N)) := by
  unfold putBox
  refine height_insert (by omega) (sameEnds_box e) ?_
  rw [val_sub_sub i (by omega)]
  omega

theorem putBox_seen (hN : 4 * R + 4 < N) : putBox R i (seen h i) h = h := by
  have s : compl (boxPat R (seen h i)) = stepsAt (2 * R) (i - (R : ZMod N)) h := by
    rw [stepsAt_eq_compl]
    refine congrArg compl (funext fun a => ?_)
    unfold pat boxPat seen
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact congrArg (occ h) (by ring)
  unfold putBox
  rw [s, insertPath_self (by omega)]

end

/-- A move of `L + V` on the line, inside a box, is a move of the rule on the ring. -/
theorem moveRate_le_kernel [NeZero N] (hV : Admissible m V) {R n₂ : ℕ} (hR : n₂ + m + 1 ≤ R)
    (hN : 4 * R + 4 < N) {i : ZMod N} {h : RingHeight N} {ζ ζ' : Config}
    (e : count (boxPat R ζ) = count (boxPat R (seen h i)))
    (e' : count (boxPat R ζ') = count (boxPat R (seen h i)))
    (near : ∀ y, ζ' y ≠ ζ y → -(n₂ : ℤ) ≤ y ∧ y ≤ n₂)
    (ne : putBox R i ζ h ≠ putBox R i ζ' h) :
    moveRate m V ζ ζ' ≤
      (windowRings N (ruleK V)).kernel (putBox R i ζ h) (putBox R i ζ' h) := by
  classical
  have nn : (windowRings N (ruleK V)).Nonneg := windowRings_nonneg_of (ruleK_nonneg hV)
  rw [Rings.kernel_of_ne _ ne]
  by_cases h0 : moveRate m V ζ ζ' = 0
  · rw [h0]; exact Rings.jump_nonneg nn _ _
  obtain ⟨q, w, hw, ez, er, r0⟩ := exists_move h0
  have inside : ∀ y ∈ shifted q w, -(n₂ : ℤ) ≤ y ∧ y ≤ n₂ := fun y hy =>
    near y (by rw [ez]; exact flip_at ζ hy)
  have q0 : -(n₂ : ℤ) ≤ q ∧ q ≤ n₂ :=
    inside q ((mem_shifted q w q).2 ⟨0, (mem_moveTypes w).1 hw, by simp⟩)
  obtain ⟨a, ha⟩ : ∃ a, a = putBox R i ζ h := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ZMod N, p = i + (q : ZMod N) := ⟨_, rfl⟩
  have seen_a : ∀ y : ℤ, -(R : ℤ) ≤ q + y → q + y ≤ R → seen a p y = ζ (q + y) := by
    intro y y1 y2
    unfold seen
    rw [ha, hp, add_assoc, ← Int.cast_add]
    exact occ_putBox hN e _ ⟨y1, y2⟩
  have local_ : ∀ y : ℤ, -(m : ℤ) ≤ y → y ≤ m → seen a p y = ζ (q + y) := fun y y1 y2 =>
    seen_a y (by omega) (by omega)
  have bz : moveBal w (seen a p) = 0 := by
    rw [moveBal_congr local_]
    exact moveBal_eq_zero hV hw r0
  have n4 : 4 * m + 4 < N := by omega
  obtain ⟨o, -⟩ := occ_moveH n4 bz
  have bz' : moveBal w (cfg (stepsAt (2 * m) (p - (m : ZMod N)) a)) = 0 := by
    rw [moveBal_congr (c' := seen a p) fun y y1 y2 => cfg_stepsAt p a ⟨y1, y2⟩]
    exact bz
  have se := sameEnds_of_moveBal _ bz'
  have far : 2 * m + 1 ≤ (i + ((R + 1 : ℕ) : ZMod N) - (p - (m : ZMod N))).val := by
    have v : i + ((R + 1 : ℕ) : ZMod N) - (p - (m : ZMod N)) =
        ((((R + 1 + m : ℕ) : ℤ) - q).toNat : ZMod N) := by
      rw [← Int.cast_natCast (((R + 1 + m : ℕ) : ℤ) - q).toNat,
        Int.toNat_of_nonneg (by omega), Int.cast_sub, Int.cast_natCast, hp]
      push_cast
      ring
    rw [v, ZMod.val_natCast_of_lt (by omega)]
    omega
  have moved : moveH p w a = putBox R i ζ' h := by
    refine ext_occ (fun z => ?_) (a := i + ((R + 1 : ℕ) : ZMod N)) ?_
    swap
    · rw [height_putBox hN e']
      unfold moveH
      rw [height_insert (by omega) se far, ha, height_putBox hN e]
    rw [o z]
    obtain ⟨k, hk⟩ : ∃ k, k = (z - (i - (R : ZMod N))).val := ⟨_, rfl⟩
    have zk : z = i + ((((k : ℤ) - R : ℤ)) : ZMod N) := by
      have := Loops.add_val_sub (i - (R : ZMod N)) z
      rw [← hk] at this
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ← this]
      ring
    have kN : k < N := by rw [hk]; exact ZMod.val_lt _
    have hit : ∀ i' : Fin (m + 1), ofLex w i' = true → z = p + ((i' : ℕ) : ZMod N) →
        q + ((i' : ℕ) : ℤ) = (k : ℤ) - R := by
      intro i' hi' ez'
      have inb := inside _ ((mem_shifted q w _).2 ⟨i', hi', rfl⟩)
      have v : (z - (i - (R : ZMod N))).val = (q + ((i' : ℕ) : ℤ) + R).toNat := by
        have a' : z - (i - (R : ZMod N)) =
            (((q + ((i' : ℕ) : ℤ) + R).toNat : ℕ) : ZMod N) := by
          rw [← Int.cast_natCast (q + ((i' : ℕ) : ℤ) + R).toNat,
            Int.toNat_of_nonneg (by omega), ez', hp, Int.cast_add, Int.cast_add,
            Int.cast_natCast, Int.cast_natCast]
          ring
        rw [a', ZMod.val_natCast_of_lt (by omega)]
      omega
    by_cases hkR : k < 2 * R + 1
    · have yb : -(R : ℤ) ≤ (k : ℤ) - R ∧ (k : ℤ) - R ≤ R := by omega
      have l : occ a z = ζ ((k : ℤ) - R) := by rw [ha, zk]; exact occ_putBox hN e _ yb
      have r : occ (putBox R i ζ' h) z = ζ' ((k : ℤ) - R) := by
        rw [zk]; exact occ_putBox hN e' _ yb
      rw [l, r, ez]
      have d : decide (∃ i' : Fin (m + 1), ofLex w i' = true ∧ z = p + ((i' : ℕ) : ZMod N)) =
          decide ((k : ℤ) - R ∈ shifted q w) := by
        rw [decide_eq_decide, mem_shifted]
        constructor
        · rintro ⟨i', hi', ez'⟩
          exact ⟨i', hi', hit i' hi' ez'⟩
        · rintro ⟨i', hi', ev⟩
          refine ⟨i', hi', ?_⟩
          rw [zk, ← ev, hp, Int.cast_add, Int.cast_natCast]
          ring
      rw [d]
      unfold flipSites
      by_cases c : (k : ℤ) - R ∈ shifted q w
      · rw [if_pos c, decide_eq_true c, Bool.xor_true]
      · rw [if_neg c, decide_eq_false c, Bool.xor_false]
    · have out : 2 * R + 1 ≤ (z - (i - (R : ZMod N))).val := by omega
      rw [ha, occ_putBox_out hN e z out, occ_putBox_out hN e' z out, decide_eq_false,
        Bool.xor_false]
      rintro ⟨i', hi', ez'⟩
      have := hit i' hi' ez'
      have := inside _ ((mem_shifted q w _).2 ⟨i', hi', rfl⟩)
      omega
  -- one clock of the rule makes this move
  obtain ⟨s, hs⟩ : ∃ s, s = stepsAt (2 * m) (p - (m : ZMod N)) a := ⟨_, rfl⟩
  have rate : moveRate m V ζ ζ' ≤ ruleK V s (flipAt w s) := by
    have c : generalRate m V w (cfg s) = generalRate m V w (fun y => ζ (q + y)) :=
      generalRate_congr hV.one_le fun y y1 y2 => by
        rw [hs, cfg_stepsAt p a ⟨y1, y2⟩]
        exact local_ y y1 y2
    rw [er, ← c, ruleK_apply]
    refine le_trans (le_of_eq (if_pos rfl).symm) (single_le_sum
      (f := fun w' => if flipAt w s = flipAt w' s then generalRate m V w' (cfg s) else 0)
      (fun w' hw' => ?_) hw)
    split_ifs
    · exact hV.nonneg w' hw' _
    · exact le_rfl
  rw [← ha]
  unfold Rings.jump
  refine le_trans ?_ (single_le_sum (fun x _ => ?_)
    (mem_univ ((p - (m : ZMod N), s, flipAt w s) : ZMod N × Steps (2 * m) × Steps (2 * m))))
  · have mv : (windowRings N (ruleK V)).move (p - (m : ZMod N), s, flipAt w s) a =
        putBox R i ζ' h := by
      refine (if_pos hs.symm).trans ?_
      rw [← moved]
      unfold moveH
      rw [← hs]
    have rt : (windowRings N (ruleK V)).rate (p - (m : ZMod N), s, flipAt w s) =
        ruleK V s (flipAt w s) := if_neg (Ne.symm (flipAt_ne hw s))
    rw [if_pos mv, rt]
    exact rate
  · split_ifs
    · exact nn x
    · exact le_rfl

theorem isAdjoint_ruleK [NeZero N] (hV : Admissible m V) (hN : 4 * m + 4 < N) :
    Rings.IsAdjoint (fun _ => 1) (windowRings N (ruleK V)) (windowRings N (ruleK V)ᵀ) 0 where
  jump_eq h g hne := by
    have hμ : 2 * m + 1 < N := by omega
    rw [one_mul, one_mul]
    refine Rings.jump_eq_of_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)) ?_ ?_
    · rintro ⟨x, s, t⟩
      change (if s = t then 0 else ruleK V s t) = if t = s then 0 else ruleK V s t
      by_cases h1 : s = t
      · rw [if_pos h1, if_pos h1.symm]
      · rw [if_neg h1, if_neg (Ne.symm h1)]
    · rintro ⟨x, s, t⟩ h1
      have h2 : ¬ s = t := fun h3 => h1 (if_pos h3)
      have h3 : (windowRings N (ruleK V)).rate (x, s, t) = ruleK V s t := if_neg h2
      rw [h3] at h1
      have e := ruleK_sameEnds hV s t h1
      exact ⟨fun h4 => window_move_back hμ e hne h4,
        fun h4 => window_move_back hμ e.symm hne.symm h4⟩
  leave_eq h := by
    have hμ : 2 * m + 1 < N := by omega
    have hs : ∀ s t, (ruleK V)ᵀ s t ≠ 0 → SameEnds s t := fun s t h1 =>
      (ruleK_sameEnds hV t s h1).symm
    rw [one_mul, one_mul, add_zero, leave_rule hμ ruleK_diag (ruleK_sameEnds hV),
      leave_rule (K := (ruleK V)ᵀ) hμ (fun s => ruleK_diag s) hs, balance_ruleK hV hN h]
    rfl

/-- **The energy of `L + V` is at least a constant times the sum over all local minima.** -/
theorem energy_ruleK (hV : Admissible m V) :
    ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ∀ (N : ℕ) [NeZero N], n < N → ∀ G : RingHeight N → ℂ,
      (Summable fun h => ‖G h‖ ^ 2) →
        ε * raiseEnergy N G ≤ 1 / 2 * ∑' e : RingHeight N × RingHeight N,
          (windowRings N (ruleK V)).kernel e.1 e.2 * ‖G e.2 - G e.1‖ ^ 2 := by
  classical
  obtain ⟨n₂, ε, hε, hchain⟩ := hV.irreducible
  obtain ⟨R, hRd⟩ : ∃ R, R = n₂ + m + 1 := ⟨_, rfl⟩
  obtain ⟨M, hMd⟩ : ∃ M : ℕ, M = (2 * R + 1) * 2 ^ (2 * R + 1) := ⟨_, rfl⟩
  have hM : 0 < M := by rw [hMd]; positivity
  have hm := hV.one_le
  have hn₂ : 0 < (n₂ : ℝ) ^ 2 * M + 1 := by positivity
  refine ⟨4 * R + 4, ε / (2 * ((n₂ : ℝ) ^ 2 * M + 1)), by positivity, ?_⟩
  intro N _ hN G hG
  have n4 : 4 * m + 4 < N := by omega
  have hadj : Rings.IsAdjoint (fun _ => 1) (windowRings N (ruleK V))
      (windowRings N (ruleK V)ᵀ) 0 := isAdjoint_ruleK hV n4
  have hS := ((Rings.balanced_kernel hadj).energy hG).1
  -- the chains, on the ring
  have ex : ∀ e : ZMod N × RingHeight N, ∃ γ : ℕ → RingHeight N,
      (Allowed e.1 1 e.2 → γ 0 = e.2 ∧ γ n₂ = jumpPath e.1 1 e.2) ∧
      (∀ k < n₂, γ k = γ (k + 1) ∨
        ε ≤ ((windowRings N (ruleK V)).kernel (γ k) (γ (k + 1)) +
          (windowRings N (ruleK V)).kernel (γ (k + 1)) (γ k)) / 2) ∧
      (∀ k z, occ (γ k) z ≠ occ e.2 z → (z - (e.1 - (R : ZMod N))).val < 2 * R + 1) ∧
      (∀ k, (γ k).1 (e.1 + ((R + 1 : ℕ) : ZMod N)) = e.2.1 (e.1 + ((R + 1 : ℕ) : ZMod N))) := by
    rintro ⟨i, h⟩
    by_cases al : Allowed i 1 h
    swap
    · exact ⟨fun _ => h, fun a => absurd a al, fun _ _ => Or.inl rfl, fun _ _ c => absurd rfl c,
        fun _ => rfl⟩
    have h0 : occ h i = true := decide_eq_true al.1
    have h1 : occ h (i + 1) = false := by
      refine decide_eq_false fun d => ?_
      have u := al.2
      rw [Int.cast_one] at u
      unfold Loops.Up at u
      unfold Loops.Down at d
      omega
    have e0 : seen h i 0 = true := by unfold seen; rw [Int.cast_zero, add_zero]; exact h0
    have e1 : seen h i (0 + 1) = false := by
      unfold seen
      rw [zero_add, Int.cast_one]
      exact h1
    obtain ⟨l, hl, ζ, z0, zl, zs⟩ := hchain (seen h i) 0 (by rw [e0, e1]; simp)
    rw [zero_add] at zl
    have near : ∀ k < l, ∀ y, ζ (k + 1) y ≠ ζ k y → -(n₂ : ℤ) ≤ y ∧ y ≤ n₂ := by
      intro k hk y c
      have := mem_Icc.1 ((zs k hk).1 y c)
      omega
    have cnt : ∀ k ≤ l, count (boxPat R (ζ k)) = count (boxPat R (seen h i)) := by
      intro k
      induction k with
      | zero => intro _; rw [z0]
      | succ k ih =>
        intro hk
        rw [← ih (by omega)]
        have pos := (zs k (by omega)).2
        have some : moveRate m V (ζ k) (ζ (k + 1)) ≠ 0 ∨
            moveRate m V (ζ (k + 1)) (ζ k) ≠ 0 := by
          by_contra c
          rw [not_or, not_not, not_not] at c
          rw [c.1, c.2] at pos
          linarith
        have inbox : ∀ (q : ℤ) (w : Lex (Pattern m)) (η η' : Config),
            η' = flipSites η (shifted q w) → (∀ y, η' y ≠ η y → -(n₂ : ℤ) ≤ y ∧ y ≤ n₂) →
            ∀ y ∈ shifted q w, -(R : ℤ) ≤ y ∧ y ≤ R := by
          intro q w η η' ez nr y hy
          have := nr y (by rw [ez]; exact flip_at η hy)
          omega
        rcases some with s | s
        · obtain ⟨q, w, hw, ez, -, r0⟩ := exists_move s
          have := count_box hV hw (ζ k) r0 (inbox q w _ _ ez (near k (by omega)))
          rwa [← ez] at this
        · obtain ⟨q, w, hw, ez, -, r0⟩ := exists_move s
          have := count_box hV hw (ζ (k + 1)) r0
            (inbox q w _ _ ez fun y c => near k (by omega) y (Ne.symm c))
          rw [← ez] at this
          exact this.symm
    have cm : ∀ k, count (boxPat R (ζ (min k l))) = count (boxPat R (seen h i)) := fun k =>
      cnt _ (min_le_right _ _)
    refine ⟨fun k => putBox R i (ζ (min k l)) h, fun _ => ⟨?_, ?_⟩, fun k hk => ?_,
      fun k z c => ?_, fun k => height_putBox (by omega) (cm k)⟩
    · change putBox R i (ζ (min 0 l)) h = h
      rw [Nat.zero_min, z0, putBox_seen (by omega)]
    · change putBox R i (ζ (min n₂ l)) h = jumpPath i 1 h
      rw [min_eq_right hl, ← moveH_jump hm n4 h0 h1]
      have bz : moveBal (wJump m) (seen h i) = 0 :=
        moveBal_jump hm ((moveSites_jump hm).2 rfl) e0 (by rw [zero_add] at e1; exact e1)
      obtain ⟨o, ha⟩ := occ_moveH n4 bz
      have cl := cnt l le_rfl
      refine ext_occ (fun z => ?_) (a := i + ((R + 1 : ℕ) : ZMod N)) ?_
      swap
      · rw [height_putBox (by omega) cl, moveH_jump hm n4 h0 h1,
          jumpPath_val (r := 1) (by omega) (by simp) al, Loops.hop_apply]
        have far : i + ((R + 1 : ℕ) : ZMod N) ≠ i + 1 := by
          intro c
          have c' : ((R + 1 : ℕ) : ZMod N) = ((1 : ℕ) : ZMod N) := by
            rw [Nat.cast_one]; exact add_left_cancel c
          have := congrArg ZMod.val c'
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
          omega
        have a1 : ¬ ∃ k ∈ range (1 : ℤ).toNat,
            i + ((R + 1 : ℕ) : ZMod N) = i + 1 + (k : ZMod N) := by
          rintro ⟨k, hk, c⟩
          have : k = 0 := by simpa using hk
          rw [this, Nat.cast_zero, add_zero] at c
          exact far c
        have a2 : ¬ ∃ k ∈ range (-(1 : ℤ)).toNat,
            i + ((R + 1 : ℕ) : ZMod N) = i - (k : ZMod N) := by simp
        rw [if_neg a1, if_neg a2, add_zero, sub_zero]
      rw [o z]
      obtain ⟨k, hk⟩ : ∃ k, k = (z - (i - (R : ZMod N))).val := ⟨_, rfl⟩
      have zk : z = i + ((((k : ℤ) - R : ℤ)) : ZMod N) := by
        have := Loops.add_val_sub (i - (R : ZMod N)) z
        rw [← hk] at this
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ← this]
        ring
      have kN : k < N := by rw [hk]; exact ZMod.val_lt _
      have hit : ∀ i' : Fin (m + 1), ofLex (wJump m) i' = true →
          z = i + ((i' : ℕ) : ZMod N) → (k : ℤ) - R = (i' : ℕ) := by
        intro i' _ ez'
        have := i'.isLt
        have v : (z - (i - (R : ZMod N))).val = (i' : ℕ) + R := by
          rw [ez', val_sub_sub i (by omega)]
        omega
      have S : moveSites m (wJump m) = {0, 1} := (moveSites_jump hm).2 rfl
      by_cases hkR : k < 2 * R + 1
      · have yb : -(R : ℤ) ≤ (k : ℤ) - R ∧ (k : ℤ) - R ≤ R := by omega
        have r : occ (putBox R i (ζ l) h) z = ζ l ((k : ℤ) - R) := by
          rw [zk]; exact occ_putBox (by omega) cl _ yb
        have l' : occ h z = seen h i ((k : ℤ) - R) := by
          unfold seen; rw [← zk]
        rw [r, l', zl]
        have d : decide (∃ i' : Fin (m + 1), ofLex (wJump m) i' = true ∧
            z = i + ((i' : ℕ) : ZMod N)) = decide ((k : ℤ) - R ∈ ({0, 1} : Finset ℤ)) := by
          rw [decide_eq_decide, ← S, mem_moveSites]
          constructor
          · rintro ⟨i', hi', ez'⟩
            exact ⟨i', hi', (hit i' hi' ez').symm⟩
          · rintro ⟨i', hi', ev⟩
            refine ⟨i', hi', ?_⟩
            rw [zk, ← ev, Int.cast_natCast]
        rw [d]
        unfold flipSites
        by_cases c : (k : ℤ) - R ∈ ({0, 1} : Finset ℤ)
        · rw [if_pos c, decide_eq_true c, Bool.xor_true]
        · rw [if_neg c, decide_eq_false c, Bool.xor_false]
      · have out : 2 * R + 1 ≤ (z - (i - (R : ZMod N))).val := by omega
        rw [occ_putBox_out (by omega) cl z out, decide_eq_false, Bool.xor_false]
        rintro ⟨i', hi', ez'⟩
        have := hit i' hi' ez'
        have := i'.isLt
        omega
    · by_cases kl : k < l
      swap
      · left
        change putBox R i (ζ (min k l)) h = putBox R i (ζ (min (k + 1) l)) h
        rw [min_eq_right (by omega), min_eq_right (by omega)]
      change putBox R i (ζ (min k l)) h = putBox R i (ζ (min (k + 1) l)) h ∨ _
      rw [min_eq_left kl.le, min_eq_left kl]
      by_cases ne : putBox R i (ζ k) h = putBox R i (ζ (k + 1)) h
      · exact Or.inl ne
      right
      change ε ≤ ((windowRings N (ruleK V)).kernel (putBox R i (ζ (min k l)) h)
        (putBox R i (ζ (min (k + 1) l)) h) +
        (windowRings N (ruleK V)).kernel (putBox R i (ζ (min (k + 1) l)) h)
          (putBox R i (ζ (min k l)) h)) / 2
      rw [min_eq_left kl.le, min_eq_left kl]
      refine (zs k kl).2.trans ?_
      have a := moveRate_le_kernel hV (R := R) (n₂ := n₂) (by omega) (by omega) (i := i) (h := h)
        (cnt k (by omega)) (cnt (k + 1) (by omega)) (near k kl) ne
      have b := moveRate_le_kernel hV (R := R) (n₂ := n₂) (by omega) (by omega) (i := i) (h := h)
        (cnt (k + 1) (by omega)) (cnt k (by omega))
        (fun y c => near k kl y (Ne.symm c)) (Ne.symm ne)
      linarith
    · by_contra out
      exact c (occ_putBox_out (by omega) (cm k) z
        (by change 2 * R + 1 ≤ (z - (i - (R : ZMod N))).val; omega))
  choose γ hends hstep hnear hheight using ex
  have hk0 : ∀ a b : RingHeight N, a ≠ b → 0 ≤ (windowRings N (ruleK V)).kernel a b := by
    intro a b hab
    rw [Rings.kernel_of_ne _ hab]
    exact Rings.jump_nonneg (windowRings_nonneg_of (ruleK_nonneg hV)) a b
  have hcount : ∀ k < n₂, ∀ a b : RingHeight N, a ≠ b → ∀ S : Finset (ZMod N × RingHeight N),
      (∀ e ∈ S, γ e k = a ∧ γ e (k + 1) = b) → S.card ≤ M := by
    intro k _ a b hab S hS'
    rcases S.eq_empty_or_nonempty with se | ⟨e1, he1⟩
    · rw [se, card_empty]; exact Nat.zero_le _
    obtain ⟨z0, dz⟩ : ∃ z0, occ a z0 ≠ occ b z0 := by
      by_contra c
      have c' : ∀ z, occ a z = occ b z := fun z => not_not.1 fun d => c ⟨z, d⟩
      obtain ⟨x, y⟩ := hS' e1 he1
      exact hab (ext_occ c' (a := e1.1 + ((R + 1 : ℕ) : ZMod N))
        (by rw [← x, ← y, hheight, hheight]))
    -- the place is near the change, and the start differs from `a` only near the place
    have place : ∀ e ∈ S, (z0 - (e.1 - (R : ZMod N))).val < 2 * R + 1 := by
      intro e he
      obtain ⟨x, y⟩ := hS' e he
      by_contra out
      have p : ∀ k', occ (γ e k') z0 = occ e.2 z0 := fun k' => by
        by_contra c
        exact out (hnear e k' z0 c)
      exact dz (by rw [← x, ← y, p, p])
    obtain ⟨code, hcode⟩ : ∃ code : ZMod N × RingHeight N → Fin (2 * R + 1) × Steps (2 * R),
        ∀ e ∈ S, ((code e).1 : ℕ) = (z0 - (e.1 - (R : ZMod N))).val ∧
          (code e).2 = pat (2 * R) e.2 (e.1 - (R : ZMod N)) := by
      refine ⟨fun e => if c : (z0 - (e.1 - (R : ZMod N))).val < 2 * R + 1 then
        (⟨_, c⟩, pat (2 * R) e.2 (e.1 - (R : ZMod N))) else (0, fun _ => false), fun e he => ?_⟩
      simp only [dif_pos (place e he), and_self]
    have inj : Set.InjOn code S := by
      intro e he e' he' ec
      obtain ⟨c1, c2⟩ := hcode e he
      obtain ⟨c1', c2'⟩ := hcode e' he'
      have ei : e.1 = e'.1 := by
        have v : (z0 - (e.1 - (R : ZMod N))).val = (z0 - (e'.1 - (R : ZMod N))).val := by
          rw [← c1, ← c1', ec]
        have := ZMod.val_injective N v
        have := sub_right_injective this
        exact sub_left_injective this
      refine Prod.ext ei (ext_occ (fun z => ?_) (a := e.1 + ((R + 1 : ℕ) : ZMod N)) ?_)
      swap
      · rw [← hheight e k, (hS' e he).1, ← (hS' e' he').1, ei, hheight e' k]
      by_cases hz : (z - (e.1 - (R : ZMod N))).val < 2 * R + 1
      · have p := congrFun (show pat (2 * R) e.2 (e.1 - (R : ZMod N)) =
            pat (2 * R) e'.2 (e'.1 - (R : ZMod N)) by rw [← c2, ← c2', ec]) ⟨_, hz⟩
        unfold pat at p
        rw [← ei] at p
        simpa only [Loops.add_val_sub] using p
      · have o : ∀ f ∈ S, f.1 = e.1 → occ f.2 z = occ a z := by
          intro f hf fe
          rw [← (hS' f hf).1]
          by_contra c
          exact hz (fe ▸ hnear f k z (Ne.symm c))
        rw [o e he rfl, o e' he' ei.symm]
    refine (card_le_card_of_injOn code (fun _ _ => mem_coe.2 (mem_univ _)) inj).trans_eq ?_
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, hMd]
  obtain ⟨h4, h5⟩ := Analytic.chain_comparison hk0 hε hstep hcount hS
  have h6 : raiseEnergy N G ≤ ∑' e, ‖G (γ e n₂) - G (γ e 0)‖ ^ 2 := by
    rw [h4.tsum_prod, tsum_fintype]
    refine Finset.sum_le_sum fun i _ => ?_
    have hr1 : (1 : ℤ).natAbs ≤ 1 := le_rfl
    refine Summable.tsum_le_tsum (fun h => ?_) (summable_jump (r := 1) (by omega) i hr1 hG)
      (h4.prod_factor i)
    by_cases al : Allowed i 1 h
    · obtain ⟨a, b⟩ := hends (i, h) al
      rw [a, b]
    · rw [jumpPath_neg al, sub_self, norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
  have h7 : 0 ≤ ∑' e : RingHeight N × RingHeight N,
      (windowRings N (ruleK V)).kernel e.1 e.2 * ‖G e.2 - G e.1‖ ^ 2 := by
    refine tsum_nonneg fun e => ?_
    by_cases h8 : e.1 = e.2
    · refine ge_of_eq ?_
      rw [h8, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
    · exact mul_nonneg (hk0 _ _ h8) (sq_nonneg _)
  have h8 := mul_le_mul_of_nonneg_left h6 hε.le
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have key : ε * raiseEnergy N G ≤ ((n₂ : ℝ) ^ 2 * M) * ∑' e : RingHeight N × RingHeight N,
      (windowRings N (ruleK V)).kernel e.1 e.2 * ‖G e.2 - G e.1‖ ^ 2 := h8.trans h5
  nlinarith [key, h7]

/-- **The rule `L + V` on large rings.** -/
noncomputable def admissibleRule (hV : Admissible m V) : WindowRule (2 * m) m :=
  windowRule hV (energy_ruleK hV)

end FiniteRangeExclusion.Growth.General
