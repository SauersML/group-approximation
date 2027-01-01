/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Line.Chain
public import FiniteRangeExclusion.Growth.Sign.Rule
public import FiniteRangeExclusion.Growth.Window.LineJump
public import FiniteRangeExclusion.Growth.Window.RuleEnergy

/-!
# The rule on a ring, seen from the line

A rule for closed paths moves the periodic fronts (`onFronts`), and leaves all other fronts alone.  So
what is known for rules on fronts holds for rings as well.

* `chain_pull`: the correlations of the ring are those of the rule on periodic fronts.
* `gen_agree`, `gen_pow_agree`: on a function of the heights in `[-L, L]` the generator of the exclusion
  process on a large ring, and its first `n` powers, are those of the process on the line in which only
  finitely many particles move.
* `abs_gen_pow_le`: so these powers have a bound that does not depend on the ring.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped Nat

namespace FiniteRangeExclusion.Growth.Window

open Line (Sees)

variable {N : ℕ}

theorem unroll_injective : Function.Injective (unroll (N := N)) := by
  intro h g e
  refine Subtype.ext (funext fun j ↦ ?_)
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective j
  exact congrArg (fun f : Front ↦ f x) e

/-! ### Rules on periodic fronts -/

section Lift

variable {I : Type*}

open Classical in
/-- A rule for closed paths moves the periodic fronts and leaves all others alone. -/
noncomputable def onFronts (R : Rings (RingHeight N) I) : Rings Front I where
  rate := R.rate
  move i f := if e : ∃ h : RingHeight N, unroll h = f then unroll (R.move i e.choose) else f

theorem onFronts_move (R : Rings (RingHeight N) I) (i : I) (h : RingHeight N) :
    (onFronts R).move i (unroll h) = unroll (R.move i h) := by
  have e : ∃ g : RingHeight N, unroll g = unroll h := ⟨h, rfl⟩
  have h1 : (onFronts R).move i (unroll h) = unroll (R.move i e.choose) := dif_pos e
  rw [h1, unroll_injective e.choose_spec]

theorem onFronts_run (R : Rings (RingHeight N) I) (l : List I) (h : RingHeight N) :
    (onFronts R).run (unroll h) l = unroll (R.run h l) := by
  induction l generalizing h with
  | nil => rfl
  | cons i l ih =>
    change (onFronts R).run ((onFronts R).move i (unroll h)) l = unroll (R.run (R.move i h) l)
    rw [onFronts_move]
    exact ih _

variable [Fintype I]

theorem onFronts_semi (R : Rings (RingHeight N) I) (t : ℝ) (G : Front → ℝ) (h : RingHeight N) :
    (onFronts R).semi t G (unroll h) = R.semi t (fun h ↦ G (unroll h)) h :=
  tsum_congr fun l ↦ congrArg (fun f ↦ R.weight t l * G f) (onFronts_run R l h)

theorem onFronts_gen (R : Rings (RingHeight N) I) (F : Front → ℝ) (h : RingHeight N) :
    (onFronts R).gen F (unroll h) = R.gen (fun h ↦ F (unroll h)) h := by
  rw [Rings.gen_apply, Rings.gen_apply]
  exact sum_congr rfl fun i _ ↦
    congrArg (fun f ↦ R.rate i * (F f - F (unroll h))) (onFronts_move R i h)

theorem onFronts_gen_congr (R : Rings (RingHeight N) I) {F G : Front → ℝ}
    (e : ∀ h : RingHeight N, F (unroll h) = G (unroll h)) (h : RingHeight N) :
    (onFronts R).gen F (unroll h) = (onFronts R).gen G (unroll h) := by
  rw [onFronts_gen, onFronts_gen]
  exact congrArg (fun E ↦ R.gen E h) (funext e)

theorem onFronts_gen_of_not (R : Rings (RingHeight N) I) {f : Front}
    (he : ¬ ∃ h : RingHeight N, unroll h = f) (F : Front → ℝ) : (onFronts R).gen F f = 0 := by
  rw [Rings.gen_apply]
  refine sum_eq_zero fun i _ ↦ ?_
  have h1 : (onFronts R).move i f = f := dif_neg he
  rw [h1, sub_self, mul_zero]

/-- **The correlations on the ring are those of the rule on periodic fronts.** -/
theorem chain_pull {R : Rings (RingHeight N) I} (hR : R.Nonneg) {B C : ℝ} {G : Front → ℝ}
    (hG : ∀ f, |G f| ≤ C) (l : List ((Front → ℝ) × ℝ))
    (hl : ∀ g ∈ l, (∀ f, |g.1 f| ≤ B) ∧ 0 ≤ g.2) (h : RingHeight N) :
    Sign.chain R.gen (pull N l) (fun h ↦ G (unroll h)) h = chain (onFronts R) l G (unroll h) := by
  have hR' : (onFronts R).Nonneg := hR
  induction l generalizing h with
  | nil => rfl
  | cons g l ih =>
    obtain ⟨F, t⟩ := g
    have hl' : ∀ g ∈ l, (∀ f, |g.1 f| ≤ B) ∧ 0 ≤ g.2 := fun g hg ↦ hl g (List.mem_cons_of_mem _ hg)
    have h1 : Sign.chain R.gen (pull N l) (fun h ↦ G (unroll h)) =
        fun h ↦ chain (onFronts R) l G (unroll h) := funext (ih hl')
    have h2 := Line.abs_chain_le hR' l hl' hG
    change F (unroll h) * Sign.flow R.gen t (Sign.chain R.gen (pull N l) fun h ↦ G (unroll h)) h =
      F (unroll h) * (onFronts R).semi t (chain (onFronts R) l G) (unroll h)
    rw [h1, Sign.flow_gen (Rings.tame_of_bounded fun x ↦ h2 (unroll x)), onFronts_semi]

end Lift

/-! ### Jumps on a large ring -/

theorem cast_inj_of_lt {a b : ℤ} (h : |a - b| < N) : (a : ZMod N) = b ↔ a = b := by
  constructor
  · intro e
    have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub b a N).1 e.symm
    have h2 := Int.eq_zero_of_abs_lt_dvd h1 h
    omega
  · intro e
    rw [e]

variable [NeZero N]

/-- On a large ring a jump near `0` moves the heights near `0` as on the line. -/
theorem jump_unroll {r L K : ℕ} (hN : K + L + r + 1 < N) {i v x : ℤ} (hv : v.natAbs ≤ r)
    (hi : -(K : ℤ) ≤ i ∧ i ≤ K) (hx : -(L : ℤ) ≤ x ∧ x ≤ L) (h : RingHeight N) :
    lineJump i v (unroll h) x = unroll (jumpPath (i : ZMod N) v h) x := by
  obtain ⟨hi1, hi2⟩ := hi
  obtain ⟨hx1, hx2⟩ := hx
  -- the condition for the jump
  have a1 : ((i + 1 : ℤ) : ZMod N) = (i : ZMod N) + 1 := by rw [Int.cast_add, Int.cast_one]
  have a2 : ((i + v : ℤ) : ZMod N) = (i : ZMod N) + (v : ZMod N) := Int.cast_add i v
  have a3 : ((i + v + 1 : ℤ) : ZMod N) = (i : ZMod N) + (v : ZMod N) + 1 := by
    rw [Int.cast_add, Int.cast_add, Int.cast_one]
  have c1 : (h.1 ((i + 1 : ℤ) : ZMod N) = h.1 (i : ZMod N) - 1) = Loops.Down h.1 (i : ZMod N) :=
    congrArg (fun j ↦ h.1 j = h.1 (i : ZMod N) - 1) a1
  have c2 : (h.1 ((i + v + 1 : ℤ) : ZMod N) = h.1 ((i + v : ℤ) : ZMod N) + 1) =
      Loops.Up h.1 ((i : ZMod N) + (v : ZMod N)) :=
    congrArg₂ (fun j k ↦ h.1 j = h.1 k + 1) a3 a2
  have e1 : LineAllowed i v (unroll h) ↔ Allowed (i : ZMod N) v h :=
    and_congr (iff_of_eq c1) (iff_of_eq c2)
  -- the sites that move
  have u1 : (i < x ∧ x ≤ i + v) ↔
      ∃ k ∈ range v.toNat, (x : ZMod N) = (i : ZMod N) + 1 + (k : ZMod N) := by
    constructor
    · rintro ⟨b1, b2⟩
      obtain ⟨k, hk⟩ : ∃ k : ℕ, x = i + 1 + k := ⟨(x - i - 1).toNat, by omega⟩
      refine ⟨k, mem_range.2 (by omega), ?_⟩
      rw [hk, Int.cast_add, Int.cast_add, Int.cast_one, Int.cast_natCast]
    · rintro ⟨k, hk, e⟩
      have hk' := mem_range.1 hk
      have e' : (x : ZMod N) = ((i + 1 + k : ℤ) : ZMod N) := by
        rw [e, Int.cast_add, Int.cast_add, Int.cast_one, Int.cast_natCast]
      have b := (cast_inj_of_lt (abs_lt.2 ⟨by omega, by omega⟩)).1 e'
      omega
  have u2 : (i + v < x ∧ x ≤ i) ↔
      ∃ k ∈ range (-v).toNat, (x : ZMod N) = (i : ZMod N) - (k : ZMod N) := by
    constructor
    · rintro ⟨b1, b2⟩
      obtain ⟨k, hk⟩ : ∃ k : ℕ, x = i - k := ⟨(i - x).toNat, by omega⟩
      refine ⟨k, mem_range.2 (by omega), ?_⟩
      rw [hk, Int.cast_sub, Int.cast_natCast]
    · rintro ⟨k, hk, e⟩
      have hk' := mem_range.1 hk
      have e' : (x : ZMod N) = ((i - k : ℤ) : ZMod N) := by
        rw [e, Int.cast_sub, Int.cast_natCast]
      have b := (cast_inj_of_lt (abs_lt.2 ⟨by omega, by omega⟩)).1 e'
      omega
  have t1 : (if i < x ∧ x ≤ i + v then (2 : ℤ) else 0) =
      if ∃ k ∈ range v.toNat, (x : ZMod N) = (i : ZMod N) + 1 + (k : ZMod N) then 2 else 0 :=
    if_congr u1 rfl rfl
  have t2 : (if i + v < x ∧ x ≤ i then (2 : ℤ) else 0) =
      if ∃ k ∈ range (-v).toNat, (x : ZMod N) = (i : ZMod N) - (k : ZMod N) then 2 else 0 :=
    if_congr u2 rfl rfl
  have e2 : lineHop i v (unroll h).1 x = Loops.hop (i : ZMod N) v h.1 (x : ZMod N) :=
    congrArg₂ (fun a b ↦ h.1 (x : ZMod N) + a - b) t1 t2
  rw [lineJump_apply]
  change _ = (jumpPath (i : ZMod N) v h).1 (x : ZMod N)
  by_cases e : LineAllowed i v (unroll h)
  · rw [if_pos e, jumpPath_val (r := r) (by omega) hv (e1.1 e)]
    exact e2
  · rw [if_neg e, jumpPath_neg fun a ↦ e (e1.2 a)]
    exact unroll_apply h x

omit [NeZero N] in
/-- A jump that starts far from `0` does not change the heights near `0`. -/
theorem jumpPath_unseen {r L K : ℕ} (hK : L + r ≤ K) {j : ZMod N}
    (hj : ∀ i : ℤ, -(K : ℤ) ≤ i → i ≤ K → (i : ZMod N) ≠ j) {v x : ℤ} (hv : v.natAbs ≤ r)
    (hx : -(L : ℤ) ≤ x ∧ x ≤ L) (h : RingHeight N) :
    unroll (jumpPath j v h) x = unroll h x := by
  obtain ⟨hx1, hx2⟩ := hx
  change (jumpPath j v h).1 (x : ZMod N) = h.1 (x : ZMod N)
  by_cases e : Allowed j v h ∧ Loops.IsHeight (Loops.hop j v h.1)
  · have n1 : ¬ ∃ k ∈ range v.toNat, (x : ZMod N) = j + 1 + (k : ZMod N) := by
      rintro ⟨k, hk, b⟩
      have hk' := mem_range.1 hk
      refine hj (x - 1 - k) (by omega) (by omega) ?_
      rw [Int.cast_sub, Int.cast_sub, Int.cast_one, Int.cast_natCast, b]
      ring
    have n2 : ¬ ∃ k ∈ range (-v).toNat, (x : ZMod N) = j - (k : ZMod N) := by
      rintro ⟨k, hk, b⟩
      have hk' := mem_range.1 hk
      refine hj (x + k) (by omega) (by omega) ?_
      rw [Int.cast_add, Int.cast_natCast, b]
      ring
    rw [jumpPath_pos e]
    change Loops.hop j v h.1 (x : ZMod N) = h.1 (x : ZMod N)
    rw [Loops.hop_apply, if_neg n1, if_neg n2, add_zero, sub_zero]
  · have h1 : jumpPath j v h = h := dif_neg e
    rw [h1]

/-! ### The generators -/

variable {q : ℤ →₀ ℝ} {r : ℕ}

/-- **The generator on a large ring is a generator on the line**, on functions of the heights in
`[-L, L]`. -/
theorem gen_agree (hr : ∀ v, q v ≠ 0 → v.natAbs ≤ r) {L K : ℕ} (hK : L + r ≤ K)
    (hN : 2 * K + r + 1 < N) {F : Front → ℝ} (hF : Sees (Icc (-(L : ℤ)) L) F) (h : RingHeight N) :
    (onFronts (exclusionRings N q)).gen F (unroll h) = (lineRings q K).gen F (unroll h) := by
  symm
  rw [Rings.gen_apply, Rings.gen_apply]
  refine sum_of_injOn (fun e ↦ ((e.1.1 : ZMod N), e.2)) ?_ (fun _ _ ↦ mem_coe.2 (mem_univ _)) ?_ ?_
  · intro e _ e' _ h1
    have h2 : (e.1.1 : ZMod N) = (e'.1.1 : ZMod N) := congrArg Prod.fst h1
    have h3 := mem_Icc.1 e.1.2
    have h4 := mem_Icc.1 e'.1.2
    exact Prod.ext (Subtype.ext ((cast_inj_of_lt (abs_lt.2 ⟨by omega, by omega⟩)).1 h2))
      (Prod.mk.inj h1).2
  · intro e _ he
    have h1 : F ((onFronts (exclusionRings N q)).move e (unroll h)) = F (unroll h) := by
      rw [onFronts_move]
      exact hF _ _ fun x hx ↦ jumpPath_unseen hK
        (fun i h2 h3 h4 ↦ he ⟨(⟨i, mem_Icc.2 ⟨h2, h3⟩⟩, e.2), mem_coe.2 (mem_univ _),
          Prod.ext h4 rfl⟩) (natAbs_le_of_mem hr e.2) (mem_Icc.1 hx) h
    rw [h1, sub_self, mul_zero]
  · intro e _
    have h1 : F ((lineRings q K).move e (unroll h)) = F (unroll (jumpPath (e.1.1 : ZMod N) e.2.1 h)) :=
      hF _ _ fun x hx ↦ jump_unroll (by omega) (natAbs_le_of_mem hr e.2) (mem_Icc.1 e.1.2)
        (mem_Icc.1 hx) h
    rw [onFronts_move]
    exact congrArg (fun z ↦ q e.2.1 * (z - F (unroll h))) h1

/-- The same for the first `n` powers. -/
theorem gen_pow_agree (hr : ∀ v, q v ≠ 0 → v.natAbs ≤ r) {L K : ℕ} (hN : 2 * K + r + 1 < N)
    {F : Front → ℝ} (hF : Sees (Icc (-(L : ℤ)) L) F) (n : ℕ) (hK : L + n * (2 * r + 2) + r ≤ K) :
    ∀ h : RingHeight N, ((onFronts (exclusionRings N q)).gen ^ n) F (unroll h) =
      ((lineRings q K).gen ^ n) F (unroll h) := by
  induction n with
  | zero =>
    intro h
    rw [pow_zero, pow_zero, Module.End.one_apply]
  | succ n ih =>
    intro h
    have h1 : (n + 1) * (2 * r + 2) = n * (2 * r + 2) + (2 * r + 2) := by ring
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      onFronts_gen_congr _ (ih (by omega)) h]
    exact gen_agree hr (by omega) hN (sees_gen_pow hr K hF n) h

/-- The number that bounds the growth of the powers of the generator. -/
noncomputable def growth (q : ℤ →₀ ℝ) (r L : ℕ) : ℝ :=
  (((2 * r + 1) * #q.support : ℕ) : ℝ) * (2 * ∑ v ∈ q.support, q v) *
    ((#(Icc (-(L : ℤ)) L) : ℝ) + ((4 : ℕ) : ℝ))

theorem growth_nonneg (hq : ∀ v, 0 ≤ q v) (r L : ℕ) : 0 ≤ growth q r L := by
  have h1 : 0 ≤ ∑ v ∈ q.support, q v := sum_nonneg fun v _ ↦ hq v
  unfold growth
  positivity

/-- **The first `n` powers of the generator on large rings have a bound that does not depend on the
ring.** -/
theorem abs_gen_pow_le (hq : ∀ v, 0 ≤ q v) (hr : ∀ v, q v ≠ 0 → v.natAbs ≤ r) {L K : ℕ}
    (hN : 2 * K + r + 1 < N) {F : Front → ℝ} (hF : Sees (Icc (-(L : ℤ)) L) F) {B : ℝ}
    (hB : ∀ f, |F f| ≤ B) (n : ℕ) (hK : L + n * (2 * r + 2) + r ≤ K) (f : Front) :
    |((onFronts (exclusionRings N q)).gen ^ n) F f| ≤ B * (growth q r L ^ n * (n ! : ℝ)) := by
  by_cases he : ∃ h : RingHeight N, unroll h = f
  · obtain ⟨h, rfl⟩ := he
    rw [gen_pow_agree hr hN hF n hK h]
    exact (lineRings_short hq hr K).gen_pow_le hF hB n (unroll h)
  · cases n with
    | zero =>
      rw [pow_zero, pow_zero, Module.End.one_apply, Nat.factorial_zero, Nat.cast_one, mul_one, mul_one]
      exact hB f
    | succ n =>
      have h1 : 0 ≤ B := (abs_nonneg _).trans (hB f)
      have h2 := growth_nonneg hq r L
      rw [pow_succ', Module.End.mul_apply, onFronts_gen_of_not _ he, abs_zero]
      positivity

end FiniteRangeExclusion.Growth.Window
