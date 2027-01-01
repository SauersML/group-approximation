/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import FiniteRangeExclusion.Growth.Frame.Defs

/-!
# The countably many fronts of a box

The measure `boxWeight N a b` lives on the fronts whose steps outside the box alternate.  Such a
front is given by its heights in the box (`Tidy.ext`), so there are only countably many of them,
and no clock of the box leads out of this set (`Tidy.move`).

* `TidyFront N`: these fronts as a type of their own, which is countable.
* `tidyRule`: the rule of the box on them.  It has the same semigroup (`semi_tidyRule`), and the
  adjoint of a rule is the adjoint here as well (`isAdjoint_tidyRule`).
* `tsum_tidy`, `summable_tidy`: a sum over all fronts whose terms are zero off this set is a sum
  over `TidyFront N`. -/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth

theorem Front.zigzag_succ (x : ℤ) :
    Front.zigzag (x + 1) = Front.zigzag x + if Even x then 1 else -1 := by
  rw [Front.zigzag_eq, Front.zigzag_eq]
  by_cases h : Even x
  · rw [if_pos h]
    rw [Int.even_iff] at h
    omega
  · rw [if_neg h]
    rw [Int.even_iff] at h
    omega

variable {N m : ℕ} {h g : Front}

/-! ### No clock leaves the set -/

theorem Tidy.of_eq (ht : Tidy N h) (e : ∀ x : ℤ, x ≤ -N ∨ (N : ℤ) ≤ x → g x = h x) : Tidy N g := by
  intro x hx
  rw [e (x + 1) (by omega), e x (by omega)]
  exact ht x hx

theorem Tidy.flip (ht : Tidy N h) {y : ℤ} (h1 : -(N : ℤ) < y) (h2 : y < N) :
    Tidy N (h.flip y) :=
  ht.of_eq fun x hx ↦ Function.update_of_ne (by omega) _ _

theorem Tidy.liftLeft (hN : 0 < N) (ht : Tidy N h) (s : ℤ) : Tidy N (h.liftLeft (-N) s) := by
  intro x hx
  have e : ∀ z : ℤ, h.liftLeft (-N) s z = if z ≤ -(N : ℤ) then
      h (-N) + (if h (-N + 1) = h (-N) + s then 2 * s else 0) + (Front.zigzag z - Front.zigzag (-N))
      else h z := fun _ ↦ rfl
  rcases hx with hx | hx
  · have h1 : x + 1 ≤ -(N : ℤ) := by omega
    have h2 : x ≤ -(N : ℤ) := by omega
    rw [e (x + 1), e x, if_pos h1, if_pos h2, Front.zigzag_succ]
    ring
  · have h1 : ¬ x + 1 ≤ -(N : ℤ) := by omega
    have h2 : ¬ x ≤ -(N : ℤ) := by omega
    rw [e (x + 1), e x, if_neg h1, if_neg h2]
    exact ht x (Or.inr hx)

theorem Tidy.liftRight (hN : 0 < N) (ht : Tidy N h) (s : ℤ) : Tidy N (h.liftRight N s) := by
  intro x hx
  have e : ∀ z : ℤ, h.liftRight N s z = if (N : ℤ) ≤ z then
      h N + (if h (N - 1) = h N + s then 2 * s else 0) + (Front.zigzag z - Front.zigzag N)
      else h z := fun _ ↦ rfl
  rcases hx with hx | hx
  · have h1 : ¬ (N : ℤ) ≤ x + 1 := by omega
    have h2 : ¬ (N : ℤ) ≤ x := by omega
    rw [e (x + 1), e x, if_neg h1, if_neg h2]
    exact ht x (Or.inl hx)
  · have h1 : (N : ℤ) ≤ x + 1 := by omega
    rw [e (x + 1), e x, if_pos h1, if_pos hx, Front.zigzag_succ]
    ring

/-- **No clock of the box leaves the fronts whose steps outside the box alternate.** -/
theorem Tidy.move (hN : 0 < N) (ht : Tidy N h) (a b p q k : ℝ) (i : BoxClock N m) :
    Tidy N ((boxRule N m a b p q k).move i h) := by
  rcases i with ((y | y) | (s | s) | w)
  · have hy := Finset.mem_Ioo.1 y.2
    change Tidy N (if h.Valley y then h.flip y else h)
    split_ifs
    · exact ht.flip hy.1 hy.2
    · exact ht
  · have hy := Finset.mem_Ioo.1 y.2
    change Tidy N (if h.Peak y then h.flip y else h)
    split_ifs
    · exact ht.flip hy.1 hy.2
    · exact ht
  · exact ht.liftLeft hN _
  · exact ht.liftRight hN _
  · have hw := Finset.mem_Icc.1 w.1.2
    refine ht.of_eq fun z hz ↦ ?_
    change Front.redrawn (w.1 : ℤ) w.2 h z = h z
    exact if_neg (by omega)

/-! ### A front of the box is given by its heights in the box -/

theorem Tidy.left (ht : Tidy N h) (r : ℕ) :
    h (-N - r) = h (-N) + (Front.zigzag (-N - r) - Front.zigzag (-N)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have e1 := ht (-N - ((r + 1 : ℕ) : ℤ)) (Or.inl (by omega))
    have e2 := Front.zigzag_succ (-N - ((r + 1 : ℕ) : ℤ))
    have e3 : -(N : ℤ) - ((r + 1 : ℕ) : ℤ) + 1 = -N - r := by
      push_cast
      ring
    rw [e3] at e1 e2
    linarith

theorem Tidy.right (ht : Tidy N h) (r : ℕ) :
    h (N + r) = h N + (Front.zigzag (N + r) - Front.zigzag N) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have e1 := ht (N + r) (Or.inr (by omega))
    have e2 := Front.zigzag_succ (N + r)
    have e3 : (N : ℤ) + ((r + 1 : ℕ) : ℤ) = N + r + 1 := by
      push_cast
      ring
    rw [e3]
    linarith

theorem Tidy.ext (hh : Tidy N h) (hg : Tidy N g)
    (e : ∀ x : ℤ, -(N : ℤ) ≤ x → x ≤ N → h x = g x) : h = g := by
  refine Subtype.ext (funext fun x ↦ ?_)
  by_cases h1 : x < -(N : ℤ)
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, x = -(N : ℤ) - r := ⟨(-(N : ℤ) - x).toNat, by omega⟩
    rw [hh.left r, hg.left r, e (-N) le_rfl (by omega)]
  · by_cases h2 : x ≤ N
    · exact e x (by omega) h2
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, x = (N : ℤ) + r := ⟨(x - (N : ℤ)).toNat, by omega⟩
      rw [hh.right r, hg.right r, e N (by omega) le_rfl]

/-- The fronts whose steps outside the box alternate. -/
abbrev TidyFront (N : ℕ) : Type :=
  {h : Front // Tidy N h}

instance TidyFront.countable (N : ℕ) : Countable (TidyFront N) := by
  have h1 : Function.Injective fun (h : TidyFront N) (x : Finset.Icc (-(N : ℤ)) N) ↦ h.1 x := by
    intro h g e
    refine Subtype.ext (h.2.ext g.2 fun x h1 h2 ↦ ?_)
    exact congrFun e ⟨x, Finset.mem_Icc.2 ⟨h1, h2⟩⟩
  exact h1.countable

/-! ### The rule on these fronts -/

/-- The rule of the box, on the fronts whose steps outside the box alternate. -/
noncomputable def tidyRule (N m : ℕ) (hN : 0 < N) (a b p q k : ℝ) :
    Rings (TidyFront N) (BoxClock N m) where
  rate := (boxRule N m a b p q k).rate
  move i h := ⟨(boxRule N m a b p q k).move i h.1, h.2.move hN a b p q k i⟩

variable {a b p q k : ℝ}

theorem coe_run_tidyRule (hN : 0 < N) (h : TidyFront N) (l : List (BoxClock N m)) :
    ((tidyRule N m hN a b p q k).run h l).1 = (boxRule N m a b p q k).run h.1 l := by
  induction l generalizing h with
  | nil => rfl
  | cons i l ih => exact ih ((tidyRule N m hN a b p q k).move i h)

/-- The semigroup is the same. -/
theorem semi_tidyRule (hN : 0 < N) (t : ℝ) (G : Front → ℝ) (h : TidyFront N) :
    (tidyRule N m hN a b p q k).semi t (fun g ↦ G g.1) h = (boxRule N m a b p q k).semi t G h.1 :=
  tsum_congr fun l ↦ congrArg (fun g ↦ (boxRule N m a b p q k).weight t l * G g)
    (coe_run_tidyRule hN h l)

theorem jump_tidyRule (hN : 0 < N) (h g : TidyFront N) :
    (tidyRule N m hN a b p q k).jump h g = (boxRule N m a b p q k).jump h.1 g.1 := by
  unfold Rings.jump
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases e : (tidyRule N m hN a b p q k).move i h = g
  · exact (if_pos e).trans (if_pos (congrArg Subtype.val e)).symm
  · have e' : ¬((tidyRule N m hN a b p q k).move i h).1 = g.1 := fun i ↦ e (Subtype.ext i)
    exact (if_neg e).trans (if_neg e').symm

theorem leave_tidyRule (hN : 0 < N) (h : TidyFront N) :
    (tidyRule N m hN a b p q k).leave h = (boxRule N m a b p q k).leave h.1 := by
  unfold Rings.leave
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases e : (tidyRule N m hN a b p q k).move i h = h
  · exact (if_pos e).trans (if_pos (congrArg Subtype.val e)).symm
  · have e' : ¬((tidyRule N m hN a b p q k).move i h).1 = h.1 := fun i ↦ e (Subtype.ext i)
    exact (if_neg e).trans (if_neg e').symm

/-- The adjoint on all fronts is the adjoint on these fronts. -/
theorem isAdjoint_tidyRule (hN : 0 < N) {μ : Front → ℝ} {p' q' k' c : ℝ}
    (H : Rings.IsAdjoint μ (boxRule N m a b p q k) (boxRule N m a b p' q' k') c) :
    Rings.IsAdjoint (fun h : TidyFront N ↦ μ h.1) (tidyRule N m hN a b p q k)
      (tidyRule N m hN a b p' q' k') c where
  jump_eq h g hhg := by
    rw [jump_tidyRule, jump_tidyRule]
    exact H.jump_eq h.1 g.1 fun e ↦ hhg (Subtype.ext e)
  leave_eq h := by
    rw [leave_tidyRule, leave_tidyRule]
    exact H.leave_eq h.1

/-! ### Sums -/

theorem boxWeight_of_not_tidy (a b : ℝ) (ht : ¬ Tidy N h) : boxWeight N a b h = 0 :=
  if_neg ht

section Sums

variable {α : Type*} [AddCommMonoid α] [TopologicalSpace α]

/-- A sum over all fronts whose terms vanish off the box is a sum over the fronts of the box. -/
theorem tsum_tidy {u : Front → α} (hu : ∀ h, ¬ Tidy N h → u h = 0) :
    ∑' h : TidyFront N, u h.1 = ∑' h, u h :=
  Subtype.val_injective.tsum_eq fun h hh ↦
    ⟨⟨h, by_contra fun ht ↦ Function.mem_support.1 hh (hu h ht)⟩, rfl⟩

theorem summable_tidy {u : Front → α} (hu : ∀ h, ¬ Tidy N h → u h = 0) :
    (Summable fun h : TidyFront N ↦ u h.1) ↔ Summable u :=
  Subtype.val_injective.summable_iff fun h hh ↦ hu h fun ht ↦ hh ⟨⟨h, ht⟩, rfl⟩

end Sums

/-- The case of an integral with the weights of the box. -/
theorem tsum_boxWeight (a b : ℝ) (f : Front → ℝ) :
    ∑' h : TidyFront N, boxWeight N a b h.1 * f h.1 = ∑' h, boxWeight N a b h * f h :=
  tsum_tidy (u := fun h ↦ boxWeight N a b h * f h) fun h ht ↦ by
    change boxWeight N a b h * f h = 0
    rw [boxWeight_of_not_tidy a b ht, zero_mul]

end FiniteRangeExclusion.Growth
