/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Compare.Box
public import FiniteRangeExclusion.Growth.Rings.BoxAdjoint

/-!
# The clocks outside a block let the measure of the box grow at most at the rate `2`

A single clock of the box moves some fronts, and a front is reached from at most one other front.
So the integral of `φ` after one move is the integral of `φ` with a new density `into`
(`move_inflow`); for the clocks of a window this holds for the sum over all permutations
(`window_inflow`).  Summed over all sites on one side of a block, the changes of the density
telescope: only the first and the last step remain (`sum_into_le`).
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped ENNReal

namespace FiniteRangeExclusion.Growth.Compare

variable {N m : ℕ}

/-- The weight of a front of the box, as a nonnegative number. -/
noncomputable def mass (a b : ℝ) (h : TidyFront N) : ℝ≥0∞ :=
  ENNReal.ofReal (boxWeight N a b h.1)

/-! ### Moves that are undone by another move -/

/-- The move takes `h` to `E h` if `A h` holds and does nothing otherwise.  It changes the integral
of `φ` as a new density does. -/
theorem flip_inflow {Ω : Type*} (ν : Ω → ℝ≥0∞) (E : Ω ≃ Ω) (A A' : Ω → Prop) [DecidablePred A]
    [DecidablePred A'] (c c' : ℝ≥0∞) (hA : ∀ h, A' (E h) ↔ A h)
    (hc : ∀ h, A h → ν h * c = ν (E h) * c') (f : Ω → Ω)
    (hf : ∀ h, f h = if A h then E h else h) (φ : Ω → ℝ≥0∞) :
    ∑' h, ν h * (c * φ (f h)) =
      ∑' g, ν g * (((if A' g then c' else 0) + if A g then 0 else c) * φ g) := by
  have h1 : ∀ h, ν h * (c * φ (f h)) =
      ν (E h) * ((if A' (E h) then c' else 0) * φ (E h)) +
        ν h * ((if A h then 0 else c) * φ h) := by
    intro h
    rw [hf h]
    by_cases hh : A h
    · rw [if_pos hh, if_pos hh, if_pos ((hA h).2 hh), zero_mul, mul_zero, add_zero, ← mul_assoc,
        hc h hh, mul_assoc]
    · have h2 : ¬ A' (E h) := fun h3 ↦ hh ((hA h).1 h3)
      rw [if_neg hh, if_neg hh, if_neg h2, zero_mul, mul_zero, zero_add]
  rw [tsum_congr h1, ENNReal.tsum_add,
    E.tsum_eq fun g ↦ ν g * ((if A' g then c' else 0) * φ g), ← ENNReal.tsum_add]
  refine tsum_congr fun g ↦ ?_
  rw [add_mul, mul_add]

/-- The flip at an inner site. -/
def innerFlip (y : Inner N) : TidyFront N ≃ TidyFront N :=
  Function.Involutive.toPerm (fun h ↦ ⟨h.1.flip y.1, h.2.congr_outside fun x hx ↦ by
    have hy := Finset.mem_Ioo.1 y.2
    exact Front.flip_of_ne (by omega) h.1⟩) fun h ↦ by
      refine Subtype.ext (Front.ext_iff'.2 fun z ↦ ?_)
      change (h.1.flip y.1).flip y.1 z = h.1 z
      by_cases hz : z = y.1
      · have h1 : y.1 + 1 ≠ y.1 := by omega
        have h2 : y.1 - 1 ≠ y.1 := by omega
        rw [hz, Front.flip_self, Front.flip_of_ne h1, Front.flip_of_ne h2, Front.flip_self]
        ring
      · rw [Front.flip_of_ne hz, Front.flip_of_ne hz]

theorem innerFlip_apply (y : Inner N) (h : TidyFront N) : (innerFlip y h).1 = h.1.flip y.1 :=
  rfl

theorem peak_innerFlip (y : Inner N) (h : TidyFront N) :
    (innerFlip y h).1.Peak y.1 ↔ h.1.Valley y.1 := by
  have h1 : y.1 + 1 ≠ y.1 := by omega
  have h2 : y.1 - 1 ≠ y.1 := by omega
  have s1 := h.1.step y.1
  have s2 := h.1.step_left y.1
  rw [innerFlip_apply, Front.Peak, Front.Valley, Front.flip_self, Front.flip_of_ne h1,
    Front.flip_of_ne h2]
  omega

theorem valley_innerFlip (y : Inner N) (h : TidyFront N) :
    (innerFlip y h).1.Valley y.1 ↔ h.1.Peak y.1 := by
  have h1 : y.1 + 1 ≠ y.1 := by omega
  have h2 : y.1 - 1 ≠ y.1 := by omega
  have s1 := h.1.step y.1
  have s2 := h.1.step_left y.1
  rw [innerFlip_apply, Front.Peak, Front.Valley, Front.flip_self, Front.flip_of_ne h1,
    Front.flip_of_ne h2]
  omega

theorem mass_innerFlip (a b : ℝ) (y : Inner N) (h : TidyFront N) :
    mass a b (innerFlip y h) = mass a b h := by
  have hy := Finset.mem_Ioo.1 y.2
  rw [mass, mass, innerFlip_apply]
  congr 1
  exact Front.boxWeight_congr (fun x hx ↦ Front.flip_of_ne (by omega) h.1)
    fun x hx ↦ Front.flip_of_ne (by omega) h.1

/-! ### The ends -/

/-- `1` or `-1`. -/
def sgn (s : Bool) : ℤ :=
  if s then 1 else -1

theorem sgn_not (s : Bool) : sgn (!s) = -sgn s := by
  cases s <;> rfl

theorem sgn_ne_zero (s : Bool) : sgn s ≠ 0 := by
  cases s <;> decide

/-- The last step seen from the right end, as a sign. -/
def lastSign (h : TidyFront N) : Bool :=
  decide (h.1 ((N : ℤ) - 1) = h.1 (N : ℤ) + 1)

theorem lastSign_iff (h : TidyFront N) (s : Bool) :
    lastSign h = s ↔ h.1 ((N : ℤ) - 1) = h.1 (N : ℤ) + sgn s := by
  have h1 := h.1.step_left (N : ℤ)
  unfold lastSign sgn
  cases s
  · rw [decide_eq_false_iff_not, if_neg Bool.false_ne_true]
    omega
  · rw [decide_eq_true_iff, if_pos rfl]

/-- The first step seen from the left end, as a sign. -/
def firstSign (h : TidyFront N) : Bool :=
  decide (h.1 (-(N : ℤ) + 1) = h.1 (-(N : ℤ)) + 1)

theorem firstSign_iff (h : TidyFront N) (s : Bool) :
    firstSign h = s ↔ h.1 (-(N : ℤ) + 1) = h.1 (-(N : ℤ)) + sgn s := by
  have h1 := h.1.step (-(N : ℤ))
  unfold firstSign sgn
  cases s
  · rw [decide_eq_false_iff_not, if_neg Bool.false_ne_true]
    omega
  · rw [decide_eq_true_iff, if_pos rfl]

/-- The move of the right end that is possible. -/
def rightMove (hN : 0 < N) (h : TidyFront N) : TidyFront N :=
  ⟨Front.liftRight (N : ℤ) (sgn (lastSign h)) h.1, h.2.liftRight hN _⟩

/-- The move of the left end that is possible. -/
def leftMove (hN : 0 < N) (h : TidyFront N) : TidyFront N :=
  ⟨Front.liftLeft (-(N : ℤ)) (sgn (firstSign h)) h.1, h.2.liftLeft hN _⟩

theorem rightMove_spec (hN : 0 < N) (h : TidyFront N) :
    lastSign (rightMove hN h) = !lastSign h ∧ (rightMove hN h).1 ≠ h.1 ∧
      Front.liftRight (N : ℤ) (-sgn (lastSign h)) (rightMove hN h).1 = h.1 := by
  have h1 := (lastSign_iff h _).1 rfl
  have h2 : (rightMove hN h).1 (N : ℤ) = h.1 (N : ℤ) + 2 * sgn (lastSign h) := by
    change Front.liftRight (N : ℤ) (sgn (lastSign h)) h.1 (N : ℤ) = _
    rw [Front.liftRight_apply, if_pos le_rfl, if_pos h1, sub_self, add_zero]
  have h3 := sgn_ne_zero (lastSign h)
  have h4 : h.1 ≠ (rightMove hN h).1 := by
    intro e
    rw [← e] at h2
    omega
  obtain ⟨-, -, -, -, h5⟩ := Front.liftRight_of_tidy (s := sgn (lastSign h))
    (g := (rightMove hN h).1) hN h.2 rfl h4
  refine ⟨(lastSign_iff _ _).2 ?_, h4.symm, h5⟩
  have h6 : ¬ (N : ℤ) ≤ (N : ℤ) - 1 := by omega
  have h7 : (rightMove hN h).1 ((N : ℤ) - 1) = h.1 ((N : ℤ) - 1) := by
    change Front.liftRight (N : ℤ) (sgn (lastSign h)) h.1 ((N : ℤ) - 1) = _
    rw [Front.liftRight_apply, if_neg h6]
  rw [h7, h2, h1, sgn_not]
  ring

theorem leftMove_spec (hN : 0 < N) (h : TidyFront N) :
    firstSign (leftMove hN h) = !firstSign h ∧ (leftMove hN h).1 ≠ h.1 ∧
      Front.liftLeft (-(N : ℤ)) (-sgn (firstSign h)) (leftMove hN h).1 = h.1 := by
  have h1 := (firstSign_iff h _).1 rfl
  have h2 : (leftMove hN h).1 (-(N : ℤ)) = h.1 (-(N : ℤ)) + 2 * sgn (firstSign h) := by
    change Front.liftLeft (-(N : ℤ)) (sgn (firstSign h)) h.1 (-(N : ℤ)) = _
    rw [Front.liftLeft_apply, if_pos le_rfl, if_pos h1, sub_self, add_zero]
  have h3 := sgn_ne_zero (firstSign h)
  have h4 : h.1 ≠ (leftMove hN h).1 := by
    intro e
    rw [← e] at h2
    omega
  obtain ⟨-, -, -, -, h5⟩ := Front.liftLeft_of_tidy (s := sgn (firstSign h))
    (g := (leftMove hN h).1) hN h.2 rfl h4
  refine ⟨(firstSign_iff _ _).2 ?_, h4.symm, h5⟩
  have h6 : ¬ -(N : ℤ) + 1 ≤ -(N : ℤ) := by omega
  have h7 : (leftMove hN h).1 (-(N : ℤ) + 1) = h.1 (-(N : ℤ) + 1) := by
    change Front.liftLeft (-(N : ℤ)) (sgn (firstSign h)) h.1 (-(N : ℤ) + 1) = _
    rw [Front.liftLeft_apply, if_neg h6]
  rw [h7, h2, h1, sgn_not]
  ring

/-- The move of the right end, as a permutation. -/
def rightFlip (hN : 0 < N) : TidyFront N ≃ TidyFront N :=
  Function.Involutive.toPerm (rightMove hN) fun h ↦ by
    obtain ⟨h1, -, h2⟩ := rightMove_spec hN h
    refine Subtype.ext ?_
    change Front.liftRight (N : ℤ) (sgn (lastSign (rightMove hN h))) (rightMove hN h).1 = h.1
    rw [h1, sgn_not]
    exact h2

/-- The move of the left end, as a permutation. -/
def leftFlip (hN : 0 < N) : TidyFront N ≃ TidyFront N :=
  Function.Involutive.toPerm (leftMove hN) fun h ↦ by
    obtain ⟨h1, -, h2⟩ := leftMove_spec hN h
    refine Subtype.ext ?_
    change Front.liftLeft (-(N : ℤ)) (sgn (firstSign (leftMove hN h))) (leftMove hN h).1 = h.1
    rw [h1, sgn_not]
    exact h2

/-- The rate of the move by `2 * sgn s` of an end beyond which the slope is `tanh c`. -/
noncomputable def endRate (p q c : ℝ) (s : Bool) : ℝ :=
  if s then p * stepUp c else q * stepUp (-c)

/-- The rate that belongs to the opposite step beyond the end. -/
noncomputable def endBack (p q c : ℝ) (s : Bool) : ℝ :=
  if s then p * stepUp (-c) else q * stepUp c

theorem endRate_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (c : ℝ) (s : Bool) :
    0 ≤ endRate p q c s := by
  cases s
  · exact mul_nonneg hq (stepUp_nonneg _)
  · exact mul_nonneg hp (stepUp_nonneg _)

theorem endBack_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (c : ℝ) (s : Bool) :
    0 ≤ endBack p q c s := by
  cases s
  · exact mul_nonneg hq (stepUp_nonneg _)
  · exact mul_nonneg hp (stepUp_nonneg _)

theorem mass_rightFlip (hN : 0 < N) (p q a b : ℝ)
    (h : TidyFront N) (s : Bool) (hs : lastSign h = s) :
    mass a b h * ENNReal.ofReal (endRate p q b s) =
      mass a b (rightFlip hN h) * ENNReal.ofReal (endBack p q b s) := by
  obtain ⟨-, h2, h3⟩ := rightMove_spec hN h
  have h4 : (rightFlip hN h).1 = Front.liftRight (N : ℤ) (sgn (lastSign h)) h.1 := rfl
  have h5 : (rightFlip hN h).1 = (rightMove hN h).1 := rfl
  rw [hs] at h3 h4
  rw [mass, mass, ← ENNReal.ofReal_mul (Front.boxWeight_nonneg N a b _),
    ← ENNReal.ofReal_mul (Front.boxWeight_nonneg N a b _)]
  congr 1
  rw [h5]
  rw [h5] at h4
  cases s
  · have e : -sgn false = 1 := by decide
    have h7 : Front.liftRight (N : ℤ) 1 (rightMove hN h).1 = h.1 := by rwa [e] at h3
    have h8 : Front.liftRight (N : ℤ) (-1) h.1 = (rightMove hN h).1 := h4.symm
    have h6 := Front.right_balance hN a b q h2
    rw [if_pos h7, if_pos h8] at h6
    exact h6.symm
  · have h7 : Front.liftRight (N : ℤ) (-1) (rightMove hN h).1 = h.1 := h3
    have h8 : Front.liftRight (N : ℤ) 1 h.1 = (rightMove hN h).1 := h4.symm
    have h6 := Front.right_balance hN a b p h2.symm
    rw [if_pos h8, if_pos h7] at h6
    exact h6

theorem mass_leftFlip (hN : 0 < N) (p q a b : ℝ)
    (h : TidyFront N) (s : Bool) (hs : firstSign h = s) :
    mass a b h * ENNReal.ofReal (endRate p q (-a) s) =
      mass a b (leftFlip hN h) * ENNReal.ofReal (endBack p q (-a) s) := by
  obtain ⟨-, h2, h3⟩ := leftMove_spec hN h
  have h4 : (leftFlip hN h).1 = Front.liftLeft (-(N : ℤ)) (sgn (firstSign h)) h.1 := rfl
  have h5 : (leftFlip hN h).1 = (leftMove hN h).1 := rfl
  rw [hs] at h3 h4
  rw [mass, mass, ← ENNReal.ofReal_mul (Front.boxWeight_nonneg N a b _),
    ← ENNReal.ofReal_mul (Front.boxWeight_nonneg N a b _)]
  congr 1
  rw [h5]
  rw [h5] at h4
  cases s
  · have e : -sgn false = 1 := by decide
    have h7 : Front.liftLeft (-(N : ℤ)) 1 (leftMove hN h).1 = h.1 := by rwa [e] at h3
    have h8 : Front.liftLeft (-(N : ℤ)) (-1) h.1 = (leftMove hN h).1 := h4.symm
    have h6 := Front.left_balance hN a b q h2
    rw [if_pos h7, if_pos h8] at h6
    change _ * (q * stepUp (- -a)) = _ * (q * stepUp (-a))
    rw [neg_neg]
    exact h6.symm
  · have h7 : Front.liftLeft (-(N : ℤ)) (-1) (leftMove hN h).1 = h.1 := h3
    have h8 : Front.liftLeft (-(N : ℤ)) 1 h.1 = (leftMove hN h).1 := h4.symm
    have h6 := Front.left_balance hN a b p h2.symm
    rw [if_pos h8, if_pos h7] at h6
    change _ * (p * stepUp (-a)) = _ * (p * stepUp (- -a))
    rw [neg_neg]
    exact h6

/-! ### The new density -/

/-- The factor by which the clock `i` changes the density, times its rate. -/
noncomputable def into (a b p q k : ℝ) : BoxClock N m → TidyFront N → ℝ :=
  Sum.elim
    (Sum.elim
      (fun y g ↦ (if g.1.Peak y.1 then p else 0) + if g.1.Valley y.1 then 0 else p)
      fun y g ↦ (if g.1.Valley y.1 then q else 0) + if g.1.Peak y.1 then 0 else q)
    (Sum.elim
      (Sum.elim
        (fun s g ↦ (if firstSign g = !s then endBack p q (-a) s else 0) +
          if firstSign g = s then 0 else endRate p q (-a) s)
        fun s g ↦ (if lastSign g = !s then endBack p q b s else 0) +
          if lastSign g = s then 0 else endRate p q b s)
      fun _ _ ↦ k / ((m + 1).factorial : ℝ))

theorem ofReal_add_ite {P Q : Prop} [Decidable P] [Decidable Q] {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) : ENNReal.ofReal ((if P then x else 0) + if Q then 0 else y) =
      (if P then ENNReal.ofReal x else 0) + if Q then 0 else ENNReal.ofReal y := by
  have h1 : (0 : ℝ) ≤ if P then x else 0 := by
    split_ifs
    · exact hx
    · exact le_rfl
  have h2 : (0 : ℝ) ≤ if Q then 0 else y := by
    split_ifs
    · exact le_rfl
    · exact hy
  rw [ENNReal.ofReal_add h1 h2]
  congr 1
  · split_ifs
    · rfl
    · exact ENNReal.ofReal_zero
  · split_ifs
    · exact ENNReal.ofReal_zero
    · rfl

theorem into_nonneg {a b p q k : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k) (i : BoxClock N m)
    (g : TidyFront N) : 0 ≤ into a b p q k i g := by
  have key : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (x y : ℝ), 0 ≤ x → 0 ≤ y →
      0 ≤ (if P then x else 0) + if Q then 0 else y := by
    intro P Q _ _ x y hx hy
    split_ifs <;> linarith
  rcases i with ((y | y) | (s | s) | w)
  · exact key _ _ _ _ hp hp
  · exact key _ _ _ _ hq hq
  · exact key _ _ _ _ (endBack_nonneg hp hq _ _) (endRate_nonneg hp hq _ _)
  · exact key _ _ _ _ (endBack_nonneg hp hq _ _) (endRate_nonneg hp hq _ _)
  · change 0 ≤ k / ((m + 1).factorial : ℝ)
    positivity

/-- The clocks that do not belong to a window. -/
def single : (Inner N ⊕ Inner N) ⊕ (Bool ⊕ Bool) → BoxClock N m :=
  Sum.elim Sum.inl fun s ↦ Sum.inr (Sum.inl s)

/-- **One clock**, not of a window. -/
theorem move_inflow (hN : 0 < N) (a b : ℝ) {p q : ℝ} (k : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (i : (Inner N ⊕ Inner N) ⊕ (Bool ⊕ Bool)) (φ : TidyFront N → ℝ≥0∞) :
    ∑' h, mass a b h * (ENNReal.ofReal ((tidyRule N m hN a b p q k).rate (single i)) *
        φ ((tidyRule N m hN a b p q k).move (single i) h)) =
      ∑' g, mass a b g * (ENNReal.ofReal (into (m := m) a b p q k (single i) g) * φ g) := by
  rcases i with (y | y) | (s | s)
  · have h1 := flip_inflow (mass a b) (innerFlip y) (fun h ↦ h.1.Valley y.1)
      (fun h ↦ h.1.Peak y.1) (ENNReal.ofReal p) (ENNReal.ofReal p) (peak_innerFlip y)
      (fun h _ ↦ by rw [mass_innerFlip])
      ((tidyRule N m hN a b p q k).move (single (Sum.inl (Sum.inl y))))
      (fun h ↦ by
        by_cases hv : h.1.Valley y.1
        · rw [if_pos hv]
          exact Subtype.ext (if_pos hv)
        · rw [if_neg hv]
          exact Subtype.ext (if_neg hv)) φ
    exact h1.trans (tsum_congr fun g ↦ congrArg (mass a b g * ·) (congrArg (· * φ g)
      (ofReal_add_ite (P := g.1.Peak y.1) (Q := g.1.Valley y.1) hp hp).symm))
  · have h1 := flip_inflow (mass a b) (innerFlip y) (fun h ↦ h.1.Peak y.1)
      (fun h ↦ h.1.Valley y.1) (ENNReal.ofReal q) (ENNReal.ofReal q) (valley_innerFlip y)
      (fun h _ ↦ by rw [mass_innerFlip])
      ((tidyRule N m hN a b p q k).move (single (Sum.inl (Sum.inr y))))
      (fun h ↦ by
        by_cases hv : h.1.Peak y.1
        · rw [if_pos hv]
          exact Subtype.ext (if_pos hv)
        · rw [if_neg hv]
          exact Subtype.ext (if_neg hv)) φ
    exact h1.trans (tsum_congr fun g ↦ congrArg (mass a b g * ·) (congrArg (· * φ g)
      (ofReal_add_ite (P := g.1.Valley y.1) (Q := g.1.Peak y.1) hq hq).symm))
  · have h1 := flip_inflow (mass a b) (leftFlip hN) (fun h ↦ firstSign h = s)
      (fun h ↦ firstSign h = !s) (ENNReal.ofReal (endRate p q (-a) s))
      (ENNReal.ofReal (endBack p q (-a) s))
      (fun h ↦ by
        have h2 : firstSign (leftFlip hN h) = !firstSign h := (leftMove_spec hN h).1
        rw [h2]
        generalize firstSign h = t
        cases t <;> cases s <;> decide)
      (fun h hs ↦ mass_leftFlip hN p q a b h s hs)
      ((tidyRule N m hN a b p q k).move (single (Sum.inr (Sum.inl s))))
      (fun h ↦ by
        refine Subtype.ext ?_
        change Front.liftLeft (-(N : ℤ)) (sgn s) h.1 = _
        by_cases hv : firstSign h = s
        · rw [if_pos hv]
          change _ = Front.liftLeft (-(N : ℤ)) (sgn (firstSign h)) h.1
          rw [hv]
        · rw [if_neg hv]
          by_contra h2
          exact hv ((firstSign_iff h s).2
            (Front.liftLeft_of_tidy hN h.2 rfl fun h3 ↦ h2 h3.symm).2.1)) φ
    have h3 : (tidyRule N m hN a b p q k).rate (single (Sum.inr (Sum.inl s))) =
        endRate p q (-a) s := by
      change (if s then p * stepUp (-a) else q * stepUp a) =
        if s then p * stepUp (-a) else q * stepUp (- -a)
      rw [neg_neg]
    rw [h3]
    exact h1.trans (tsum_congr fun g ↦ congrArg (mass a b g * ·) (congrArg (· * φ g)
      (ofReal_add_ite (P := firstSign g = !s) (Q := firstSign g = s) (endBack_nonneg hp hq _ _)
        (endRate_nonneg hp hq _ _)).symm))
  · have h1 := flip_inflow (mass a b) (rightFlip hN) (fun h ↦ lastSign h = s)
      (fun h ↦ lastSign h = !s) (ENNReal.ofReal (endRate p q b s))
      (ENNReal.ofReal (endBack p q b s))
      (fun h ↦ by
        have h2 : lastSign (rightFlip hN h) = !lastSign h := (rightMove_spec hN h).1
        rw [h2]
        generalize lastSign h = t
        cases t <;> cases s <;> decide)
      (fun h hs ↦ mass_rightFlip hN p q a b h s hs)
      ((tidyRule N m hN a b p q k).move (single (Sum.inr (Sum.inr s))))
      (fun h ↦ by
        refine Subtype.ext ?_
        change Front.liftRight (N : ℤ) (sgn s) h.1 = _
        by_cases hv : lastSign h = s
        · rw [if_pos hv]
          change _ = Front.liftRight (N : ℤ) (sgn (lastSign h)) h.1
          rw [hv]
        · rw [if_neg hv]
          by_contra h2
          exact hv ((lastSign_iff h s).2
            (Front.liftRight_of_tidy hN h.2 rfl fun h3 ↦ h2 h3.symm).2.1)) φ
    exact h1.trans (tsum_congr fun g ↦ congrArg (mass a b g * ·) (congrArg (· * φ g)
      (ofReal_add_ite (P := lastSign g = !s) (Q := lastSign g = s) (endBack_nonneg hp hq _ _)
        (endRate_nonneg hp hq _ _)).symm))

/-! ### The windows -/

/-- The window is drawn anew. -/
def drawn (hN : 0 < N) (x : Place N m) (σ : Equiv.Perm (Fin (m + 1))) (h : TidyFront N) :
    TidyFront N :=
  ⟨h.1.redraw x.1 σ, by
    have h1 := place_bounds hN x
    exact h.2.congr_outside fun z hz ↦ Front.redraw_outside x.1 σ h.1 (by omega)⟩

theorem tsum_ite_mul {Ω : Type*} [DecidableEq Ω] (z : Ω) (φ : Ω → ℝ≥0∞) :
    ∑' g, (if z = g then (1 : ℝ≥0∞) else 0) * φ g = φ z := by
  rw [tsum_eq_single z]
  · rw [if_pos rfl, one_mul]
  · intro g hg
    rw [if_neg (Ne.symm hg), zero_mul]

open Classical in
/-- The number of permutations that lead from `h` to `g`. -/
noncomputable def ways (hN : 0 < N) (x : Place N m) (h g : TidyFront N) : ℝ≥0∞ :=
  ∑ σ, if drawn hN x σ h = g then 1 else 0

theorem ways_symm (hN : 0 < N) (x : Place N m) (h g : TidyFront N) :
    ways hN x h g = ways hN x g h := by
  classical
  have h1 : ∀ h g : TidyFront N, ways hN x h g =
      ENNReal.ofReal (∑ σ : Equiv.Perm (Fin (m + 1)), if h.1.redraw x.1 σ = g.1 then 1 else 0) := by
    intro h g
    rw [ENNReal.ofReal_sum_of_nonneg, ways]
    · refine Finset.sum_congr rfl fun σ _ ↦ ?_
      by_cases h2 : drawn hN x σ h = g
      · have h3 : h.1.redraw x.1 σ = g.1 := congrArg Subtype.val h2
        rw [if_pos h2, if_pos h3, ENNReal.ofReal_one]
      · have h3 : ¬ h.1.redraw x.1 σ = g.1 := fun h4 ↦ h2 (Subtype.ext h4)
        rw [if_neg h2, if_neg h3, ENNReal.ofReal_zero]
    · intro σ _
      split_ifs
      · exact zero_le_one
      · exact le_rfl
  rw [h1, h1]
  congr 1
  convert Front.sum_redraw_symm m x.1 h.1 g.1 1

theorem mass_mul_ways (hN : 0 < N) (a b : ℝ) (x : Place N m) (h g : TidyFront N) :
    mass a b h * ways hN x h g = mass a b g * ways hN x g h := by
  classical
  rw [ways_symm hN x g h]
  by_cases h1 : Front.SameOutside m x.1 h.1 g.1
  · rw [mass, mass, Front.boxWeight_of_sameOutside x a b h1]
  · have h2 : ways hN x h g = 0 := by
      rw [ways]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      have h3 : ¬ drawn hN x σ h = g := by
        rintro rfl
        exact h1 (Front.sameOutside_redraw x.1 σ h.1)
      rw [if_neg h3]
    rw [h2, mul_zero, mul_zero]

theorem sum_drawn (hN : 0 < N) (x : Place N m) (φ : TidyFront N → ℝ≥0∞) (h : TidyFront N) :
    ∑ σ, φ (drawn hN x σ h) = ∑' g, ways hN x h g * φ g := by
  classical
  calc ∑ σ, φ (drawn hN x σ h)
      = ∑ σ, ∑' g, (if drawn hN x σ h = g then (1 : ℝ≥0∞) else 0) * φ g :=
        Finset.sum_congr rfl fun σ _ ↦ (tsum_ite_mul _ φ).symm
    _ = ∑' g, ∑ σ, (if drawn hN x σ h = g then (1 : ℝ≥0∞) else 0) * φ g :=
        (Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable).symm
    _ = ∑' g, ways hN x h g * φ g := tsum_congr fun g ↦ by rw [ways, Finset.sum_mul]

/-- **The clocks of one window** keep the measure. -/
theorem window_inflow (hN : 0 < N) (a b : ℝ) (x : Place N m) (φ : TidyFront N → ℝ≥0∞) :
    ∑ σ, ∑' h, mass a b h * φ (drawn hN x σ h) =
      ∑ _σ : Equiv.Perm (Fin (m + 1)), ∑' g, mass a b g * φ g := by
  have h2 : ∀ g, ∑' h, ways hN x g h = ∑ _σ : Equiv.Perm (Fin (m + 1)), 1 := fun g ↦
    (tsum_congr fun h ↦ (mul_one _).symm).trans (sum_drawn hN x (fun _ ↦ 1) g).symm
  calc ∑ σ, ∑' h, mass a b h * φ (drawn hN x σ h)
      = ∑' h, ∑ σ, mass a b h * φ (drawn hN x σ h) :=
        (Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable).symm
    _ = ∑' h, ∑' g, mass a b h * ways hN x h g * φ g := by
        refine tsum_congr fun h ↦ ?_
        rw [← Finset.mul_sum, sum_drawn hN x φ h, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun g ↦ (mul_assoc _ _ _).symm
    _ = ∑' g, ∑' h, mass a b g * φ g * ways hN x g h := by
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun g ↦ tsum_congr fun h ↦ ?_
        rw [mass_mul_ways]
        ring
    _ = ∑' g, ∑ _σ : Equiv.Perm (Fin (m + 1)), mass a b g * φ g := by
        refine tsum_congr fun g ↦ ?_
        rw [ENNReal.tsum_mul_left, h2 g, Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ ↦ mul_one _
    _ = _ := Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable

/-! ### All clocks with a property that does not see the permutation -/

theorem sum_clocks {M : Type*} [AddCommMonoid M] (f : BoxClock N m → M) : ∑ i, f i =
    ∑ i, f (single i) +
      ∑ x : Place N m, ∑ σ : Equiv.Perm (Fin (m + 1)), f (Sum.inr (Sum.inr (x, σ))) := by
  have e1 := Fintype.sum_sum_type f
  have e2 := Fintype.sum_sum_type fun i ↦ f (Sum.inr i)
  have e3 := Fintype.sum_sum_type fun i ↦ f (single i)
  have e4 := Fintype.sum_prod_type fun w ↦ f (Sum.inr (Sum.inr w))
  rw [e1, e2, e3, e4, ← add_assoc]
  rfl

theorem inflow (hN : 0 < N) (a b : ℝ) {p q : ℝ} (k : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (P : BoxClock N m → Prop) [DecidablePred P]
    (hP : ∀ x σ τ, P (Sum.inr (Sum.inr (x, σ))) → P (Sum.inr (Sum.inr (x, τ))))
    (φ : TidyFront N → ℝ≥0∞) :
    ∑' h, mass a b h * ∑ i, (if P i then ENNReal.ofReal ((tidyRule N m hN a b p q k).rate i) *
        φ ((tidyRule N m hN a b p q k).move i h) else 0) =
      ∑' g, mass a b g * ((∑ i, if P i then ENNReal.ofReal (into a b p q k i g) else 0) * φ g) := by
  have h2 : ∀ i : BoxClock N m, ∑' h, mass a b h * (if P i then
      ENNReal.ofReal ((tidyRule N m hN a b p q k).rate i) *
        φ ((tidyRule N m hN a b p q k).move i h) else 0) = if P i then ∑' h, mass a b h *
      (ENNReal.ofReal ((tidyRule N m hN a b p q k).rate i) *
        φ ((tidyRule N m hN a b p q k).move i h)) else 0 := by
    intro i
    by_cases hi : P i
    · simp only [if_pos hi]
    · simp only [if_neg hi, mul_zero, tsum_zero]
  have h3 : ∀ i : BoxClock N m, ∑' g, mass a b g *
      ((if P i then ENNReal.ofReal (into a b p q k i g) else 0) * φ g) =
      if P i then ∑' g, mass a b g * (ENNReal.ofReal (into a b p q k i g) * φ g) else 0 := by
    intro i
    by_cases hi : P i
    · simp only [if_pos hi]
    · simp only [if_neg hi, zero_mul, mul_zero, tsum_zero]
  calc _ = ∑ i, if P i then ∑' h, mass a b h *
        (ENNReal.ofReal ((tidyRule N m hN a b p q k).rate i) *
          φ ((tidyRule N m hN a b p q k).move i h)) else 0 :=
        (tsum_congr fun h ↦ Finset.mul_sum _ _ _).trans
          ((Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable).trans
            (Finset.sum_congr rfl fun i _ ↦ h2 i))
    _ = ∑ i, if P i then ∑' g, mass a b g *
          (ENNReal.ofReal (into a b p q k i g) * φ g) else 0 := by
        rw [sum_clocks, sum_clocks]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
          (Finset.sum_congr rfl fun x _ ↦ ?_)
        · rw [move_inflow hN a b k hp hq i φ]
        · by_cases hx : ∃ σ, P (Sum.inr (Sum.inr (x, σ)))
          · obtain ⟨σ₀, hσ₀⟩ := hx
            have h4 : ∀ σ, P (Sum.inr (Sum.inr (x, σ))) := fun σ ↦ hP x σ₀ σ hσ₀
            refine (Finset.sum_congr rfl fun σ _ ↦ if_pos (h4 σ)).trans (Eq.trans ?_
              (Finset.sum_congr rfl fun σ _ ↦ if_pos (h4 σ)).symm)
            exact window_inflow hN a b x fun g ↦ ENNReal.ofReal (k / ((m + 1).factorial : ℝ)) * φ g
          · have h4 : ∀ σ, ¬ P (Sum.inr (Sum.inr (x, σ))) := fun σ h ↦ hx ⟨σ, h⟩
            exact (Finset.sum_eq_zero fun σ _ ↦ if_neg (h4 σ)).trans
              (Finset.sum_eq_zero fun σ _ ↦ if_neg (h4 σ)).symm
    _ = _ := by
        refine ((Finset.sum_congr rfl fun i _ ↦ (h3 i).symm).trans
          (Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable).symm).trans
            (tsum_congr fun g ↦ ?_)
        rw [Finset.sum_mul, Finset.mul_sum]

/-! ### The sites on both sides of a block -/

theorem sum_telescope (u : ℤ → ℝ) (l : ℤ) (n : ℕ) :
    ∑ y ∈ Finset.Ioo l (l + n + 1), (u (y - 1) - u y) = u l - u (l + n) := by
  induction n with
  | zero =>
    have e : Finset.Ioo l (l + ((0 : ℕ) : ℤ) + 1) = ∅ := by
      ext y
      simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
      omega
    rw [e, Finset.sum_empty, Nat.cast_zero, add_zero, sub_self]
  | succ n ih =>
    have e : Finset.Ioo l (l + ((n + 1 : ℕ) : ℤ) + 1) =
        insert (l + n + 1) (Finset.Ioo l (l + n + 1)) := by
      ext y
      simp only [Finset.mem_Ioo, Finset.mem_insert]
      omega
    have h : l + n + 1 ∉ Finset.Ioo l (l + n + 1) := by
      simp only [Finset.mem_Ioo]
      omega
    have e1 : l + (n : ℤ) + 1 - 1 = l + n := by ring
    have e2 : l + ((n + 1 : ℕ) : ℤ) = l + n + 1 := by
      push_cast
      ring
    rw [e, Finset.sum_insert h, ih, e1, e2]
    ring

/-- The sum over the inner sites between `l` and `r`. -/
theorem sum_between (u : ℤ → ℝ) {l r : ℤ} (hl : -(N : ℤ) ≤ l) (hr : r ≤ N) (hlr : l < r) :
    ∑ y : Inner N, (if l < y.1 ∧ y.1 < r then u (y.1 - 1) - u y.1 else 0) = u l - u (r - 1) := by
  rw [Finset.sum_coe_sort (Finset.Ioo (-(N : ℤ)) N)
    fun y ↦ if l < y ∧ y < r then u (y - 1) - u y else 0, ← Finset.sum_filter]
  have h1 : (Finset.Ioo (-(N : ℤ)) N).filter (fun y ↦ l < y ∧ y < r) = Finset.Ioo l r := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, r = l + n + 1 := ⟨(r - l - 1).toNat, by omega⟩
  have e : l + (n : ℤ) + 1 - 1 = l + n := by ring
  rw [h1, hn, sum_telescope, e]

open Classical in
/-- **The change of the density, summed over all clocks that act on the left of `l` or on the right
of `r`**, is at most `2`, if the two rates differ by at most `1`. -/
theorem sum_into_le {a b p q k : ℝ} (hpq : |p - q| ≤ 1) {l r : ℤ} (hl : -(N : ℤ) ≤ l)
    (hr : r ≤ N) (P : BoxClock N m → Prop)
    (hu : ∀ y, P (Sum.inl (Sum.inl y)) ↔ y.1 < l ∨ r < y.1)
    (hd : ∀ y, P (Sum.inl (Sum.inr y)) ↔ y.1 < l ∨ r < y.1)
    (h1 : ∀ s, P (Sum.inr (Sum.inl (Sum.inl s))) ↔ -(N : ℤ) < l)
    (h2 : ∀ s, P (Sum.inr (Sum.inl (Sum.inr s))) ↔ r < N) (hlr : l ≤ r) (g : TidyFront N) :
    ∑ i, (if P i then into a b p q k i g else 0) ≤
      ∑ i, (if P i then (boxRule N m a b p q k).rate i else 0) + 2 := by
  obtain ⟨u, hu'⟩ : ∃ u : ℤ → ℝ, ∀ y, u y = if g.1 (y + 1) = g.1 y + 1 then 1 else 0 :=
    ⟨_, fun _ ↦ rfl⟩
  have hu01 : ∀ y, 0 ≤ u y ∧ u y ≤ 1 := by
    intro y
    rw [hu']
    split_ifs <;> norm_num
  have hs : ∀ c : ℝ, 0 ≤ stepUp c ∧ stepUp c ≤ 1 := by
    intro c
    have h3 := stepUp_nonneg (-c)
    rw [stepUp_neg] at h3
    exact ⟨stepUp_nonneg c, by linarith⟩
  have t1 : ¬ (true = !true) := by decide
  have t2 : true = !false := by decide
  have t3 : ¬ (true = false) := by decide
  have t4 : false = !true := by decide
  have t5 : ¬ (false = true) := by decide
  have t6 : ¬ (false = !false) := by decide
  -- the difference of the two sums, clock by clock
  have key : ∑ i, (if P i then into a b p q k i g else 0) -
      ∑ i, (if P i then (boxRule N m a b p q k).rate i else 0) =
      (p - q) * (∑ y : Inner N, (if -(N : ℤ) < y.1 ∧ y.1 < l then u (y.1 - 1) - u y.1 else 0)) +
      (p - q) * (∑ y : Inner N, (if r < y.1 ∧ y.1 < N then u (y.1 - 1) - u y.1 else 0)) +
      (if -(N : ℤ) < l then (p - q) * (stepUp a - u (-(N : ℤ))) else 0) +
      if r < N then (p - q) * (u ((N : ℤ) - 1) - stepUp b) else 0 := by
    have k1 : ∀ y : Inner N,
        ((if P (Sum.inl (Sum.inl y)) then into (m := m) a b p q k (Sum.inl (Sum.inl y)) g else 0) -
          if P (Sum.inl (Sum.inl y)) then (boxRule N m a b p q k).rate (Sum.inl (Sum.inl y))
            else 0) +
        ((if P (Sum.inl (Sum.inr y)) then into (m := m) a b p q k (Sum.inl (Sum.inr y)) g else 0) -
          if P (Sum.inl (Sum.inr y)) then (boxRule N m a b p q k).rate (Sum.inl (Sum.inr y))
            else 0) =
        (p - q) * (if -(N : ℤ) < y.1 ∧ y.1 < l then u (y.1 - 1) - u y.1 else 0) +
          (p - q) * if r < y.1 ∧ y.1 < N then u (y.1 - 1) - u y.1 else 0 := by
      intro y
      have hy := Finset.mem_Ioo.1 y.2
      have d : (if g.1.Peak y.1 then p else 0) + (if g.1.Valley y.1 then 0 else p) - p +
          ((if g.1.Valley y.1 then q else 0) + (if g.1.Peak y.1 then 0 else q) - q) =
          (p - q) * (u (y.1 - 1) - u y.1) := by
        have s1 := g.1.step y.1
        have s2 := g.1.step_left y.1
        rw [hu', hu', sub_add_cancel]
        by_cases e1 : g.1 (y.1 + 1) = g.1 y.1 + 1
        · by_cases e2 : g.1 y.1 = g.1 (y.1 - 1) + 1
          · have e3 : ¬ g.1.Peak y.1 := fun h ↦ by
              have := h.1
              omega
            have e4 : ¬ g.1.Valley y.1 := fun h ↦ by
              have := h.2
              omega
            rw [if_neg e3, if_neg e4, if_neg e4, if_neg e3, if_pos e1, if_pos e2]
            ring
          · have e3 : ¬ g.1.Peak y.1 := fun h ↦ by
              have := h.1
              omega
            have e4 : g.1.Valley y.1 := ⟨e1, by omega⟩
            rw [if_neg e3, if_pos e4, if_pos e4, if_neg e3, if_pos e1, if_neg e2]
            ring
        · by_cases e2 : g.1 y.1 = g.1 (y.1 - 1) + 1
          · have e3 : g.1.Peak y.1 := ⟨by omega, by omega⟩
            have e4 : ¬ g.1.Valley y.1 := fun h ↦ e1 h.1
            rw [if_pos e3, if_neg e4, if_neg e4, if_pos e3, if_neg e1, if_pos e2]
            ring
          · have e3 : ¬ g.1.Peak y.1 := fun h ↦ by
              have := h.2
              omega
            have e4 : ¬ g.1.Valley y.1 := fun h ↦ e1 h.1
            rw [if_neg e3, if_neg e4, if_neg e4, if_neg e3, if_neg e1, if_neg e2]
            ring
      by_cases c1 : y.1 < l
      · have c2 : ¬ (r < y.1 ∧ y.1 < N) := fun h ↦ by omega
        have c3 : -(N : ℤ) < y.1 ∧ y.1 < l := ⟨hy.1, c1⟩
        rw [if_pos ((hu y).2 (Or.inl c1)), if_pos ((hu y).2 (Or.inl c1)),
          if_pos ((hd y).2 (Or.inl c1)), if_pos ((hd y).2 (Or.inl c1)), if_pos c3,
          if_neg c2, mul_zero, add_zero]
        exact d
      · have c2 : ¬ (-(N : ℤ) < y.1 ∧ y.1 < l) := fun h ↦ c1 h.2
        by_cases c3 : r < y.1
        · have c4 : r < y.1 ∧ y.1 < N := ⟨c3, hy.2⟩
          rw [if_pos ((hu y).2 (Or.inr c3)), if_pos ((hu y).2 (Or.inr c3)),
            if_pos ((hd y).2 (Or.inr c3)), if_pos ((hd y).2 (Or.inr c3)), if_pos c4,
            if_neg c2, mul_zero, zero_add]
          exact d
        · have c4 : ¬ (r < y.1 ∧ y.1 < N) := fun h ↦ c3 h.1
          have c5 : ¬ P (Sum.inl (Sum.inl y)) := fun h ↦ ((hu y).1 h).elim c1 c3
          have c6 : ¬ P (Sum.inl (Sum.inr y)) := fun h ↦ ((hd y).1 h).elim c1 c3
          rw [if_neg c5, if_neg c5, if_neg c6, if_neg c6, if_neg c2, if_neg c4]
          ring
    have k2 : (if P (Sum.inr (Sum.inl (Sum.inl true))) then
          into (m := m) a b p q k (Sum.inr (Sum.inl (Sum.inl true))) g else 0) +
        (if P (Sum.inr (Sum.inl (Sum.inl false))) then
          into (m := m) a b p q k (Sum.inr (Sum.inl (Sum.inl false))) g else 0) -
        ((if P (Sum.inr (Sum.inl (Sum.inl true))) then
          (boxRule N m a b p q k).rate (Sum.inr (Sum.inl (Sum.inl true))) else 0) +
        if P (Sum.inr (Sum.inl (Sum.inl false))) then
          (boxRule N m a b p q k).rate (Sum.inr (Sum.inl (Sum.inl false))) else 0) =
        if -(N : ℤ) < l then (p - q) * (stepUp a - u (-(N : ℤ))) else 0 := by
      by_cases c : -(N : ℤ) < l
      · rw [if_pos ((h1 true).2 c), if_pos ((h1 false).2 c), if_pos ((h1 true).2 c),
          if_pos ((h1 false).2 c), if_pos c]
        change (if firstSign g = !true then p * stepUp (- -a) else 0) +
            (if firstSign g = true then 0 else p * stepUp (-a)) +
          ((if firstSign g = !false then q * stepUp (-a) else 0) +
            if firstSign g = false then 0 else q * stepUp (- -a)) -
          (p * stepUp (-a) + q * stepUp a) = _
        have s := stepUp_neg a
        by_cases e : firstSign g = true
        · have e1 := (firstSign_iff g true).1 e
          have e2 : u (-(N : ℤ)) = 1 := by
            rw [hu']
            exact if_pos e1
          rw [e, if_neg t1, if_pos (rfl : true = true), if_pos t2, if_neg t3, e2, neg_neg, s]
          ring
        · have e0 : firstSign g = false := Bool.eq_false_iff.2 e
          have e1 : ¬ g.1 (-(N : ℤ) + 1) = g.1 (-(N : ℤ)) + 1 :=
            fun h ↦ e ((firstSign_iff g true).2 h)
          have e2 : u (-(N : ℤ)) = 0 := by
            rw [hu']
            exact if_neg e1
          rw [e0, if_pos t4, if_neg t5, if_neg t6, if_pos (rfl : false = false), e2, neg_neg, s]
          ring
      · have n1 : ¬ P (Sum.inr (Sum.inl (Sum.inl true))) := fun h ↦ c ((h1 true).1 h)
        have n2 : ¬ P (Sum.inr (Sum.inl (Sum.inl false))) := fun h ↦ c ((h1 false).1 h)
        rw [if_neg n1, if_neg n2, if_neg n1, if_neg n2, if_neg c, add_zero, sub_zero]
    have k3 : (if P (Sum.inr (Sum.inl (Sum.inr true))) then
          into (m := m) a b p q k (Sum.inr (Sum.inl (Sum.inr true))) g else 0) +
        (if P (Sum.inr (Sum.inl (Sum.inr false))) then
          into (m := m) a b p q k (Sum.inr (Sum.inl (Sum.inr false))) g else 0) -
        ((if P (Sum.inr (Sum.inl (Sum.inr true))) then
          (boxRule N m a b p q k).rate (Sum.inr (Sum.inl (Sum.inr true))) else 0) +
        if P (Sum.inr (Sum.inl (Sum.inr false))) then
          (boxRule N m a b p q k).rate (Sum.inr (Sum.inl (Sum.inr false))) else 0) =
        if r < N then (p - q) * (u ((N : ℤ) - 1) - stepUp b) else 0 := by
      by_cases c : r < N
      · rw [if_pos ((h2 true).2 c), if_pos ((h2 false).2 c), if_pos ((h2 true).2 c),
          if_pos ((h2 false).2 c), if_pos c]
        change (if lastSign g = !true then p * stepUp (-b) else 0) +
            (if lastSign g = true then 0 else p * stepUp b) +
          ((if lastSign g = !false then q * stepUp b else 0) +
            if lastSign g = false then 0 else q * stepUp (-b)) -
          (p * stepUp b + q * stepUp (-b)) = _
        have s := stepUp_neg b
        have s1 := g.1.step_left (N : ℤ)
        by_cases e : lastSign g = true
        · have e1 := (lastSign_iff g true).1 e
          have e3 : g.1 ((N : ℤ) - 1) = g.1 (N : ℤ) + 1 := e1
          have e2 : u ((N : ℤ) - 1) = 0 := by
            rw [hu', sub_add_cancel]
            exact if_neg (by omega)
          rw [e, if_neg t1, if_pos (rfl : true = true), if_pos t2, if_neg t3, e2, s]
          ring
        · have e0 : lastSign g = false := Bool.eq_false_iff.2 e
          have e1 : ¬ g.1 ((N : ℤ) - 1) = g.1 (N : ℤ) + 1 :=
            fun h ↦ e ((lastSign_iff g true).2 h)
          have e2 : u ((N : ℤ) - 1) = 1 := by
            rw [hu', sub_add_cancel]
            exact if_pos (by omega)
          rw [e0, if_pos t4, if_neg t5, if_neg t6, if_pos (rfl : false = false), e2, s]
          ring
      · have n1 : ¬ P (Sum.inr (Sum.inl (Sum.inr true))) := fun h ↦ c ((h2 true).1 h)
        have n2 : ¬ P (Sum.inr (Sum.inl (Sum.inr false))) := fun h ↦ c ((h2 false).1 h)
        rw [if_neg n1, if_neg n2, if_neg n1, if_neg n2, if_neg c, add_zero, sub_zero]
    rw [sum_boxClock, sum_boxClock]
    have k4 := Finset.sum_congr rfl fun (y : Inner N) (_ : y ∈ Finset.univ) ↦ k1 y
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at k4
    have k5 : ∑ w : Place N m × Equiv.Perm (Fin (m + 1)),
        (if P (Sum.inr (Sum.inr w)) then
          into (m := m) a b p q k (Sum.inr (Sum.inr w)) g else 0) =
        ∑ w : Place N m × Equiv.Perm (Fin (m + 1)), if P (Sum.inr (Sum.inr w)) then
          (boxRule N m a b p q k).rate (Sum.inr (Sum.inr w)) else 0 := rfl
    linarith [k2, k3, k4, k5]
  -- the sums telescope
  have abs1 : ∀ x : ℝ, |x| ≤ 1 → (p - q) * x ≤ 1 := by
    intro x hx
    calc (p - q) * x ≤ |(p - q) * x| := le_abs_self _
      _ = |p - q| * |x| := abs_mul _ _
      _ ≤ 1 * 1 := mul_le_mul hpq hx (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have left : (p - q) *
      (∑ y : Inner N, (if -(N : ℤ) < y.1 ∧ y.1 < l then u (y.1 - 1) - u y.1 else 0)) +
      (if -(N : ℤ) < l then (p - q) * (stepUp a - u (-(N : ℤ))) else 0) ≤ 1 := by
    by_cases c : -(N : ℤ) < l
    · rw [if_pos c, sum_between u le_rfl (hlr.trans hr) c]
      have h3 : (p - q) * (u (-(N : ℤ)) - u (l - 1)) + (p - q) * (stepUp a - u (-(N : ℤ))) =
          (p - q) * (stepUp a - u (l - 1)) := by ring
      rw [h3]
      refine abs1 _ (abs_le.2 ⟨?_, ?_⟩)
      · linarith [(hs a).1, (hu01 (l - 1)).2]
      · linarith [(hs a).2, (hu01 (l - 1)).1]
    · have h0 : ∀ y : Inner N, ¬ (-(N : ℤ) < y.1 ∧ y.1 < l) := fun y h ↦ c (h.1.trans h.2)
      have z : ∑ y : Inner N, (if -(N : ℤ) < y.1 ∧ y.1 < l then u (y.1 - 1) - u y.1 else 0) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ if_neg (h0 y)
      rw [if_neg c, z, mul_zero, add_zero]
      exact zero_le_one
  have right : (p - q) *
      (∑ y : Inner N, (if r < y.1 ∧ y.1 < N then u (y.1 - 1) - u y.1 else 0)) +
      (if r < N then (p - q) * (u ((N : ℤ) - 1) - stepUp b) else 0) ≤ 1 := by
    by_cases c : r < N
    · rw [if_pos c, sum_between u (hl.trans hlr) le_rfl c]
      have h3 : (p - q) * (u r - u ((N : ℤ) - 1)) + (p - q) * (u ((N : ℤ) - 1) - stepUp b) =
          (p - q) * (u r - stepUp b) := by ring
      rw [h3]
      refine abs1 _ (abs_le.2 ⟨?_, ?_⟩)
      · linarith [(hs b).2, (hu01 r).1]
      · linarith [(hs b).1, (hu01 r).2]
    · have h0 : ∀ y : Inner N, ¬ (r < y.1 ∧ y.1 < N) := fun y h ↦ c (h.1.trans h.2)
      have z : ∑ y : Inner N, (if r < y.1 ∧ y.1 < N then u (y.1 - 1) - u y.1 else 0) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ if_neg (h0 y)
      rw [if_neg c, z, mul_zero, add_zero]
      exact zero_le_one
  linarith

end FiniteRangeExclusion.Growth.Compare
