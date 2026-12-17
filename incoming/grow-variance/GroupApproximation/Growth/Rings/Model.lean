import Mathlib
import GroupApproximation.Growth.Rings.Defs

/-!
# Growth on a ring of `N` sites

A height function on the ring `ZMod N` changes by one at every step and is even at the site `0`.
(Such functions exist only for even `N`.)  Heights are ordered site by site.

Three kinds of clocks act on them:

* at each site, at rate `p`: a local minimum rises by two (`up`);
* at each site, at rate `q`: a local maximum falls by two (`down`);
* for each window `{x + 1, ..., x + m}`, at rate `k`: the heights in the window are drawn anew,
  uniformly among all that fit to the heights outside (`redraw`).

The third kind uses a uniform permutation `σ` of the `m + 1` steps from `x` to `x + m + 1`: if `b` of
these steps go up, then afterwards step `i` goes up exactly if `σ i < b`.  With the same `σ` for all
height functions, their order is kept: of two of them one has the larger `b`, so all its steps are at
least those of the other, and one compares the two from the left end or from the right end.

The rule with the generator `L + c S + k S'` is `rule hm (1 + c) c k`; its adjoint is
`rule hm c (1 + c) k`.
-/

set_option autoImplicit false

open Finset
open scoped Nat

namespace GroupApproximation.Growth

/-- Height functions on the ring of `N` sites. -/
def Height (N : ℕ) : Type :=
  {h : ZMod N → ℤ // Even (h 0) ∧ ∀ x, h (x + 1) = h x + 1 ∨ h (x + 1) = h x - 1}

namespace Height

variable {N : ℕ}

instance : CoeFun (Height N) fun _ ↦ ZMod N → ℤ :=
  ⟨Subtype.val⟩

instance : PartialOrder (Height N) :=
  Subtype.partialOrder _

theorem step (h : Height N) (x : ZMod N) : h (x + 1) = h x + 1 ∨ h (x + 1) = h x - 1 :=
  h.2.2 x

theorem step_left (h : Height N) (x : ZMod N) : h (x - 1) = h x + 1 ∨ h (x - 1) = h x - 1 := by
  have e := h.step (x - 1)
  rw [sub_add_cancel] at e
  omega

theorem add_one_ne (h : Height N) (x : ZMod N) : x + 1 ≠ x := by
  intro e
  have e' := h.step x
  rw [e] at e'
  omega

/-- All heights are raised by `2 * u`. -/
def shift (u : ℤ) (h : Height N) : Height N :=
  ⟨fun x ↦ h x + 2 * u, h.2.1.add (even_two_mul u), fun x ↦ by
    have e := h.step x
    omega⟩

/-- `y` is a local minimum. -/
def Valley (h : Height N) (y : ZMod N) : Prop :=
  h (y + 1) = h y + 1 ∧ h (y - 1) = h y + 1

/-- `y` is a local maximum. -/
def Peak (h : Height N) (y : ZMod N) : Prop :=
  h (y + 1) = h y - 1 ∧ h (y - 1) = h y - 1

instance (h : Height N) (y : ZMod N) : Decidable (h.Valley y) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (h : Height N) (y : ZMod N) : Decidable (h.Peak y) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The other height at `y` that fits to the neighbours: a local minimum rises by two, a local
maximum falls by two, and any other height stays. -/
def flip (y : ZMod N) (h : Height N) : Height N :=
  ⟨Function.update h.1 y (h (y + 1) + h (y - 1) - h y), by
    have ev : ∀ a : ℤ, Even a ↔ a % 2 = 0 := fun a ↦ Int.even_iff
    constructor
    · by_cases h0 : (0 : ZMod N) = y
      · subst h0
        rw [Function.update_self, ev]
        have h1 := h.step 0
        have h2 := h.step_left 0
        have h3 := (ev _).1 h.2.1
        omega
      · rw [Function.update_of_ne h0]
        exact h.2.1
    · intro x
      by_cases h1 : x = y
      · subst h1
        rw [Function.update_self, Function.update_of_ne (h.add_one_ne x)]
        have h2 := h.step_left x
        omega
      · by_cases h2 : x + 1 = y
        · subst h2
          rw [Function.update_self, Function.update_of_ne h1, add_sub_cancel_right]
          have h3 := h.step (x + 1)
          omega
        · rw [Function.update_of_ne h1, Function.update_of_ne h2]
          exact h.step x⟩

/-- A local minimum at `y` rises by two; any other height function stays. -/
def up (y : ZMod N) (h : Height N) : Height N :=
  if h.Valley y then h.flip y else h

/-- A local maximum at `y` falls by two; any other height function stays. -/
def down (y : ZMod N) (h : Height N) : Height N :=
  if h.Peak y then h.flip y else h

/-- The height functions that agree with `h` outside the window `{x + 1, ..., x + m}`. -/
def SameOutside (m : ℕ) (x : ZMod N) (h g : Height N) : Prop :=
  ∀ z : ZMod N, (z - x).val = 0 ∨ m < (z - x).val → g z = h z

/-! ### Drawing the heights in a window anew -/

/-- How many of the `m + 1` steps from `x` to `x + m + 1` go up. -/
def ups (m : ℕ) (x : ZMod N) (h : Height N) : ℕ :=
  #{i ∈ range (m + 1) | h (x + (i : ℕ) + 1) = h (x + (i : ℕ)) + 1}

/-- Step `i` of the new path: it goes up if `σ i < b`. -/
def newStep {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (b i : ℕ) : ℤ :=
  if (σ (Fin.ofNat (m + 1) i) : ℕ) < b then 1 else -1

/-- The heights after the window has been drawn anew with the permutation `σ`. -/
def redrawn {m : ℕ} (x : ZMod N) (σ : Equiv.Perm (Fin (m + 1))) (h : Height N) (z : ZMod N) : ℤ :=
  if (z - x).val ≤ m then h x + ∑ i ∈ range (z - x).val, newStep σ (h.ups m x) i else h z

theorem newStep_eq {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (b i : ℕ) :
    newStep σ b i = 1 ∨ newStep σ b i = -1 := by
  unfold newStep
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A height is the height at `x` plus the steps in between. -/
theorem eq_add_sum (h : Height N) (x : ZMod N) (r : ℕ) :
    h (x + (r : ℕ)) = h x + ∑ i ∈ range r, (h (x + (i : ℕ) + 1) - h (x + (i : ℕ))) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ← add_assoc, ← ih, Nat.cast_succ, ← add_assoc]
    ring

theorem sum_sign {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P] :
    ∑ i ∈ s, (if P i then (1 : ℤ) else -1) = 2 * (#{i ∈ s | P i} : ℕ) - (#s : ℕ) := by
  have e : ∀ i, (if P i then (1 : ℤ) else -1) = 2 * (if P i then 1 else 0) - 1 := fun i ↦ by
    split_ifs <;> norm_num
  rw [sum_congr rfl fun i _ ↦ e i, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_one]

/-- The `m + 1` old steps add up to twice the number of steps up, minus `m + 1`. -/
theorem sum_step (m : ℕ) (x : ZMod N) (h : Height N) :
    ∑ i ∈ range (m + 1), (h (x + (i : ℕ) + 1) - h (x + (i : ℕ))) =
      2 * (h.ups m x : ℕ) - ((m + 1 : ℕ) : ℤ) := by
  have e : ∀ i : ℕ, h (x + (i : ℕ) + 1) - h (x + (i : ℕ)) =
      if h (x + (i : ℕ) + 1) = h (x + (i : ℕ)) + 1 then 1 else -1 := by
    intro i
    have e' := h.step (x + (i : ℕ))
    split_ifs <;> omega
  rw [sum_congr rfl fun i _ ↦ e i, sum_sign, card_range]
  rfl

theorem ups_le (m : ℕ) (x : ZMod N) (h : Height N) : h.ups m x ≤ m + 1 :=
  (card_filter_le _ _).trans (card_range _).le

/-- The `m + 1` new steps have the same sum. -/
theorem sum_newStep {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) {b : ℕ} (hb : b ≤ m + 1) :
    ∑ i ∈ range (m + 1), newStep σ b i = 2 * (b : ℤ) - ((m + 1 : ℕ) : ℤ) := by
  have h1 : ∑ i ∈ range (m + 1), newStep σ b i =
      ∑ j : Fin (m + 1), if ((σ j : Fin (m + 1)) : ℕ) < b then (1 : ℤ) else -1 := by
    rw [sum_range]
    refine sum_congr rfl fun j _ ↦ ?_
    have e : Fin.ofNat (m + 1) (j : ℕ) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    rw [newStep, e]
  have h2 : ∑ j : Fin (m + 1), (if ((σ j : Fin (m + 1)) : ℕ) < b then (1 : ℤ) else -1) =
      ∑ j : Fin (m + 1), if (j : ℕ) < b then (1 : ℤ) else -1 :=
    Equiv.sum_comp σ fun j : Fin (m + 1) ↦ if (j : ℕ) < b then (1 : ℤ) else -1
  have h3 : ∑ j : Fin (m + 1), (if (j : ℕ) < b then (1 : ℤ) else -1) =
      ∑ i ∈ range (m + 1), if i < b then (1 : ℤ) else -1 :=
    (sum_range fun i : ℕ ↦ if i < b then (1 : ℤ) else -1).symm
  have h4 : {i ∈ range (m + 1) | i < b} = range b := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [h1, h2, h3, sum_sign, h4, card_range, card_range]

/-- The new path ends where the old one ends. -/
theorem add_sum_newStep {m : ℕ} (x : ZMod N) (σ : Equiv.Perm (Fin (m + 1))) (h : Height N) :
    h x + ∑ i ∈ range (m + 1), newStep σ (h.ups m x) i = h (x + ((m + 1 : ℕ) : ZMod N)) := by
  rw [eq_add_sum h x (m + 1), sum_step, sum_newStep σ (h.ups_le m x)]

/-- One step further from `x`, on the ring. -/
theorem val_add_one_sub [NeZero N] (x z : ZMod N) :
    (z + 1 - x).val = if (z - x).val + 1 = N then 0 else (z - x).val + 1 := by
  have e : z + 1 - x = (z - x) + 1 := by ring
  have h1 : (z - x).val < N := ZMod.val_lt _
  rw [e, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  split_ifs with h2
  · rw [h2, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- Outside the window nothing changes. -/
theorem redrawn_of_outside [NeZero N] {m : ℕ} (x : ZMod N) (σ : Equiv.Perm (Fin (m + 1)))
    (h : Height N) {z : ZMod N} (hz : (z - x).val = 0 ∨ m < (z - x).val) :
    redrawn x σ h z = h z := by
  unfold redrawn
  rcases hz with hz | hz
  · have e : z = x := sub_eq_zero.1 ((ZMod.val_eq_zero _).1 hz)
    rw [hz, if_pos (Nat.zero_le m), range_zero, sum_empty, add_zero, e]
  · rw [if_neg (not_le.2 hz)]

theorem add_val_sub [NeZero N] (x z : ZMod N) : x + (((z - x).val : ℕ) : ZMod N) = z := by
  rw [ZMod.natCast_zmod_val]
  ring

theorem redrawn_step [NeZero N] {m : ℕ} (hm : m < N) (x : ZMod N) (σ : Equiv.Perm (Fin (m + 1)))
    (h : Height N) (z : ZMod N) :
    redrawn x σ h (z + 1) = redrawn x σ h z + 1 ∨ redrawn x σ h (z + 1) = redrawn x σ h z - 1 := by
  have hv := val_add_one_sub x z
  have hN : (z - x).val < N := ZMod.val_lt _
  rcases lt_trichotomy (z - x).val m with hr | hr | hr
  · have h1 : (z + 1 - x).val = (z - x).val + 1 := by
      rw [hv, if_neg (by omega)]
    have h2 := newStep_eq σ (h.ups m x) (z - x).val
    unfold redrawn
    rw [h1, if_pos (by omega), if_pos (by omega), sum_range_succ]
    omega
  · have h1 : redrawn x σ h (z + 1) = h (z + 1) := by
      refine redrawn_of_outside x σ h ?_
      rw [hv]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (by omega)
    have h2 : z + 1 = x + ((m + 1 : ℕ) : ZMod N) := by
      rw [Nat.cast_succ, ← add_assoc, ← hr, add_val_sub]
    have h3 : redrawn x σ h z = h x + ∑ i ∈ range m, newStep σ (h.ups m x) i := by
      unfold redrawn
      rw [hr, if_pos le_rfl]
    have h4 := newStep_eq σ (h.ups m x) m
    rw [h1, h2, ← add_sum_newStep x σ h, sum_range_succ, h3]
    omega
  · have h1 : redrawn x σ h (z + 1) = h (z + 1) := by
      refine redrawn_of_outside x σ h ?_
      rw [hv]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (by omega)
    rw [h1, redrawn_of_outside x σ h (Or.inr hr)]
    exact h.step z

theorem even_redrawn_sub [NeZero N] {m : ℕ} (x : ZMod N) (σ : Equiv.Perm (Fin (m + 1)))
    (h : Height N) (z : ZMod N) : (2 : ℤ) ∣ redrawn x σ h z - h z := by
  unfold redrawn
  split_ifs with hz
  · have h1 := eq_add_sum h x (z - x).val
    rw [add_val_sub] at h1
    rw [h1, add_sub_add_left_eq_sub, ← sum_sub_distrib]
    refine dvd_sum fun i _ ↦ ?_
    have h2 := newStep_eq σ (h.ups m x) i
    have h3 := h.step (x + (i : ℕ))
    omega
  · rw [sub_self]
    exact dvd_zero 2

/-- The heights in the window `{x + 1, ..., x + m}` are drawn anew, with the permutation `σ`. -/
def redraw [NeZero N] {m : ℕ} (hm : m < N) (x : ZMod N) (σ : Equiv.Perm (Fin (m + 1)))
    (h : Height N) : Height N :=
  ⟨redrawn x σ h, by
    have h1 := even_redrawn_sub x σ h 0
    have h2 := Int.even_iff.1 h.2.1
    exact Int.even_iff.2 (by omega), redrawn_step hm x σ h⟩

/-- The height functions with height `0` at the site `0`: the shapes. -/
def Shape (N : ℕ) : Type :=
  {h : Height N // h 0 = 0}

/-- The mean of `f` over all shapes, each with the same weight. -/
noncomputable def shapeMean (f : Height N → ℝ) : ℝ :=
  (∑ᶠ s : Shape N, f s.1) / Nat.card (Shape N)

/-- The mean of `f` over all height functions that agree with `h` outside `{x + 1, ..., x + m}`. -/
noncomputable def windowMean (m : ℕ) (x : ZMod N) (f : Height N → ℝ) (h : Height N) : ℝ :=
  (∑ᶠ g : {g // SameOutside m x h g}, f g.1) / Nat.card {g // SameOutside m x h g}

end Height

/-- The clocks: one for `up` and one for `down` at each site, and for each window one clock for each
permutation. -/
abbrev Clock (N m : ℕ) : Type :=
  ZMod N ⊕ ZMod N ⊕ ZMod N × Equiv.Perm (Fin (m + 1))

/-- The growth rule: minima rise at rate `p`, maxima fall at rate `q`, and each window of `m` sites is
drawn anew at rate `k`. -/
noncomputable def rule {N m : ℕ} [NeZero N] (hm : m < N) (p q k : ℝ) :
    Rings (Height N) (Clock N m) where
  rate := Sum.elim (fun _ ↦ p) (Sum.elim (fun _ ↦ q) fun _ ↦ k / ((m + 1)! : ℝ))
  move := Sum.elim Height.up (Sum.elim Height.down fun a ↦ Height.redraw hm a.1 a.2)

end GroupApproximation.Growth
