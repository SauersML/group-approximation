/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Frame.Defs

/-!
# What happens in the box depends on the start in the box only

Two fronts that agree on `[-N, N]` still agree there after any ring of the box of size `N`
(`sameIn_move`).  So the mean of functions of the heights in the box at finitely many times is the
same for both (`chain_sameIn`).  A front that lies above another one inside the box is therefore as
good as one that lies above it everywhere.
-/

@[expose] public section


set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth

namespace Rings

variable {Ω I : Type*} (R : Rings Ω I)

/-- A relation between two states that every ring keeps is kept by any list of rings. -/
theorem run_rel {r : Ω → Ω → Prop} (h : ∀ i x y, r x y → r (R.move i x) (R.move i y)) (l : List I) :
    ∀ x y, r x y → r (R.run x l) (R.run y l) := by
  induction l with
  | nil => exact fun x y hxy ↦ hxy
  | cons i l ih => exact fun x y hxy ↦ ih _ _ (h i x y hxy)

/-- If `F` does not distinguish related states, then neither does its mean at time `t`. -/
theorem semi_congr_rel [Fintype I] {r : Ω → Ω → Prop}
    (h : ∀ i x y, r x y → r (R.move i x) (R.move i y)) {F : Ω → ℝ}
    (hF : ∀ x y, r x y → F x = F y) (t : ℝ) {x y : Ω} (hxy : r x y) :
    R.semi t F x = R.semi t F y :=
  tsum_congr fun l ↦ by rw [hF _ _ (R.run_rel h l x y hxy)]

end Rings

/-- The two fronts agree on `[-N, N]`. -/
def SameIn (N : ℕ) (h g : Front) : Prop :=
  ∀ x : ℤ, -(N : ℤ) ≤ x → x ≤ N → h x = g x

variable {N : ℕ} {h g : Front}

theorem SameIn.flip (H : SameIn N h g) {y : ℤ} (hy : -(N : ℤ) < y) (hy' : y < N) :
    SameIn N (h.flip y) (g.flip y) := by
  intro x h1 h2
  change Function.update h.1 y (h (y + 1) + h (y - 1) - h y) x =
    Function.update g.1 y (g (y + 1) + g (y - 1) - g y) x
  rw [H (y + 1) (by omega) (by omega), H (y - 1) (by omega) (by omega),
    H y (by omega) (by omega)]
  by_cases hx : x = y
  · subst hx
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hx, Function.update_of_ne hx]
    exact H x h1 h2

theorem SameIn.up (H : SameIn N h g) {y : ℤ} (hy : -(N : ℤ) < y) (hy' : y < N) :
    SameIn N (h.up y) (g.up y) := by
  have hV : h.Valley y ↔ g.Valley y := by
    unfold Front.Valley
    rw [H (y + 1) (by omega) (by omega), H (y - 1) (by omega) (by omega),
      H y (by omega) (by omega)]
  unfold Front.up
  by_cases h1 : g.Valley y
  · rw [if_pos (hV.2 h1), if_pos h1]
    exact H.flip hy hy'
  · rw [if_neg (mt hV.1 h1), if_neg h1]
    exact H

theorem SameIn.down (H : SameIn N h g) {y : ℤ} (hy : -(N : ℤ) < y) (hy' : y < N) :
    SameIn N (h.down y) (g.down y) := by
  have hV : h.Peak y ↔ g.Peak y := by
    unfold Front.Peak
    rw [H (y + 1) (by omega) (by omega), H (y - 1) (by omega) (by omega),
      H y (by omega) (by omega)]
  unfold Front.down
  by_cases h1 : g.Peak y
  · rw [if_pos (hV.2 h1), if_pos h1]
    exact H.flip hy hy'
  · rw [if_neg (mt hV.1 h1), if_neg h1]
    exact H

theorem SameIn.liftLeft (hN : 0 < N) (H : SameIn N h g) (s : ℤ) :
    SameIn N (Front.liftLeft (-N) s h) (Front.liftLeft (-N) s g) := by
  intro x h1 h2
  have e1 := H (-(N : ℤ)) (by omega) (by omega)
  have e2 := H (-(N : ℤ) + 1) (by omega) (by omega)
  have e3 := H x h1 h2
  unfold Front.liftLeft
  dsimp only
  rw [e1, e2, e3]

theorem SameIn.liftRight (hN : 0 < N) (H : SameIn N h g) (s : ℤ) :
    SameIn N (Front.liftRight N s h) (Front.liftRight N s g) := by
  intro x h1 h2
  have e1 := H (N : ℤ) (by omega) (by omega)
  have e2 := H ((N : ℤ) - 1) (by omega) (by omega)
  have e3 := H x h1 h2
  unfold Front.liftRight
  dsimp only
  rw [e1, e2, e3]

theorem SameIn.redraw (H : SameIn N h g) {m : ℕ} {x : ℤ} (hx : -(N : ℤ) ≤ x)
    (hx' : x + m + 1 ≤ N) (σ : Equiv.Perm (Fin (m + 1))) :
    SameIn N (Front.redraw x σ h) (Front.redraw x σ g) := by
  have hu : h.ups m x = g.ups m x := by
    unfold Front.ups
    congr 1
    refine filter_congr fun i hi ↦ ?_
    rw [mem_range] at hi
    rw [H (x + (i : ℕ) + 1) (by omega) (by omega), H (x + (i : ℕ)) (by omega) (by omega)]
  intro z h1 h2
  change Front.redrawn x σ h z = Front.redrawn x σ g z
  unfold Front.redrawn
  rw [hu, H x hx (by omega), H z h1 h2]

/-- Every ring of the box keeps the agreement in the box. -/
theorem sameIn_move (hN : 0 < N) (m : ℕ) (a b p q k : ℝ) (i : BoxClock N m) (h g : Front)
    (H : SameIn N h g) :
    SameIn N ((boxRule N m a b p q k).move i h) ((boxRule N m a b p q k).move i g) := by
  rcases i with (y | y) | (s | s) | w
  · have hy := mem_Ioo.1 y.2
    exact H.up hy.1 hy.2
  · have hy := mem_Ioo.1 y.2
    exact H.down hy.1 hy.2
  · exact H.liftLeft hN _
  · exact H.liftRight hN _
  · have hw := mem_Icc.1 w.1.2
    exact H.redraw (by omega) (by omega) w.2

/-- **Only the start in the box counts.**  If the functions in the list and the last function do not
distinguish fronts that agree on `[-N, N]`, then neither does `chain` for the rule in the box of size
`N`. -/
theorem chain_sameIn (hN : 0 < N) (m : ℕ) (a b p q k : ℝ) (l : List ((Front → ℝ) × ℝ))
    (G : Front → ℝ)
    (hl : ∀ F ∈ G :: l.map Prod.fst, ∀ h g : Front, SameIn N h g → F h = F g) :
    ∀ h g : Front, SameIn N h g →
      chain (boxRule N m a b p q k) l G h = chain (boxRule N m a b p q k) l G g := by
  induction l with
  | nil => exact hl G List.mem_cons_self
  | cons Ft l ih =>
    obtain ⟨F, t⟩ := Ft
    intro h g H
    have hF : F h = F g := hl F (by simp) h g H
    have ih' := ih fun F' hF' ↦ hl F' (by
      rcases List.mem_cons.1 hF' with h1 | h1
      · rw [h1]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1))
    change F h * (boxRule N m a b p q k).semi t (chain (boxRule N m a b p q k) l G) h =
      F g * (boxRule N m a b p q k).semi t (chain (boxRule N m a b p q k) l G) g
    rw [hF, (boxRule N m a b p q k).semi_congr_rel (sameIn_move hN m a b p q k) ih' t H]

end FiniteRangeExclusion.Growth
