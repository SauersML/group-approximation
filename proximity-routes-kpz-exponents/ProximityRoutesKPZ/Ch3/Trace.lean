/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch3.Near

/-!
# Points on the way

A walk of the cut map passes through the points of its segments. Through any of them it can be
cut at no extra cost, so a nearly shortest walk is nearly shortest up to and from such a point.
These are the inequalities along the prefixes and the tails of Lemma 1.1.
-/

@[expose] public section

set_option autoImplicit false

open Set Metric

namespace ProximityRoutesKPZ
namespace Ch3

open Cut

variable {M : Map}

/-- The points which a walk passes through. -/
noncomputable def Trace : List ℂ → Set ℂ
  | [] => ∅
  | [a] => {a}
  | a :: b :: r => segment ℝ a b ∪ Trace (b :: r)

lemma step_parts (h : Valid M) {a b z : ℂ} (hz : z ∈ segment ℝ a b) :
    stepCost M a z + stepCost M z b ≤ stepCost M a b := by
  have sum := dist_add_dist_of_mem_segment hz
  by_cases e : OnEdge M a b
  · obtain ⟨e1, e2⟩ := e.sub hz
    have c : stepCost M a b = dist a b / M.μ := if_pos e
    have c1 : stepCost M a z = dist a z / M.μ := if_pos e1
    have c2 : stepCost M z b = dist z b / M.μ := if_pos e2
    rw [c, c1, c2, ← add_div, sum]
  · have c : stepCost M a b = M.K * dist a b := if_neg e
    refine (add_le_add (stepCost_le h a z) (stepCost_le h z b)).trans (le_of_eq ?_)
    rw [c, ← mul_add, sum]

/-- A walk can be cut at any point which it passes through. -/
lemma walk_through (h : Valid M) : ∀ (l : List ℂ) (x y : ℂ), Walk M x y l → ∀ z ∈ Trace l,
    ∃ l1 l2, Walk M x z l1 ∧ Walk M z y l2 ∧ cost M l1 + cost M l2 ≤ cost M l
  | [], _, _, _, z, hz => hz.elim
  | [a], x, y, w, z, hz => by
    have hx := w.head
    have hy := w.last
    simp only [List.head?_cons, Option.some.injEq] at hx
    simp only [List.getLast?_singleton, Option.some.injEq] at hy
    have e : z = a := hz
    subst e hx hy
    exact ⟨[z], [z], w, w, by simp [cost]⟩
  | a :: b :: r, x, y, w, z, hz => by
    have hx := w.head
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    have c := List.isChain_cons_cons.1 w.chain
    have wr : Walk M b y (b :: r) := ⟨c.2, rfl, by simpa using w.last⟩
    have total : cost M (a :: b :: r) = stepCost M a b + cost M (b :: r) := rfl
    rcases hz with hz | hz
    · obtain ⟨s1, s2, -⟩ := Step.cut h c.1 hz
      refine ⟨[a, z], z :: b :: r, walk_step s1,
        ⟨List.isChain_cons_cons.2 ⟨s2, c.2⟩, rfl, by simpa using w.last⟩, ?_⟩
      have e1 : cost M [a, z] = stepCost M a z := by simp [cost]
      have e2 : cost M (z :: b :: r) = stepCost M z b + cost M (b :: r) := rfl
      have := step_parts h hz
      rw [e1, e2, total]
      linarith
    · obtain ⟨l1, l2, h1, h2, le⟩ := walk_through h (b :: r) b y wr z hz
      obtain ⟨u, rfl⟩ : ∃ u, l1 = b :: u := by
        rcases l1 with _ | ⟨d', u⟩
        · exact absurd h1.head (by simp)
        · have := h1.head
          simp only [List.head?_cons, Option.some.injEq] at this
          exact ⟨u, by rw [this]⟩
      refine ⟨a :: b :: u, l2,
        ⟨List.isChain_cons_cons.2 ⟨c.1, h1.chain⟩, rfl, by simpa using h1.last⟩, h2, ?_⟩
      have e : cost M (a :: b :: u) = stepCost M a b + cost M (b :: u) := rfl
      rw [e, total]
      linarith

/-- On a nearly shortest walk from `x` to `y`. -/
lemma on_prefix (h : Valid M) {x y z : ℂ} {l : List ℂ} (w : Walk M x y l) {ε : ℝ}
    (near : cost M l ≤ d M x y + ε) (hz : z ∈ Trace l) :
    d M x z + d M z y ≤ d M x y + ε ∧ Joined M x z ∧ Joined M z y := by
  obtain ⟨l1, l2, w1, w2, le⟩ := walk_through h l x y w z hz
  have a := d_le_cost h w1
  have b := d_le_cost h w2
  exact ⟨by linarith, ⟨l1, w1⟩, ⟨l2, w2⟩⟩

/-- On a nearly cheapest walk from `x` to the right face. -/
lemma on_tail (h : Valid M) {x y z : ℂ} {l : List ℂ} (w : Walk M x y l) (ys : y ∈ strip M)
    (ye : y.re = M.n) {ε : ℝ} (near : cost M l ≤ toRight M x + ε) (hz : z ∈ Trace l) :
    d M x z + toRight M z ≤ toRight M x + ε ∧ Joined M x z ∧ OnMap M z := by
  obtain ⟨l1, l2, w1, w2, le⟩ := walk_through h l x y w z hz
  have a := d_le_cost h w1
  have b := (toRight_le h z ys ye).trans (d_le_cost h w2)
  have my : OnMap M y := ⟨ys, Or.inr (Or.inr ye)⟩
  exact ⟨by linarith, ⟨l1, w1⟩, onMap_of_walk w2 my⟩

/-- No point of the map beats the best way from the sources. -/
lemma best_le (h : Valid M) (conn : ∀ u v, OnMap M u → OnMap M v → Joined M u v) {S : Sources}
    (s1 : S.o₁.re = 0) (s2 : S.o₂.re = 0) {z : ℂ} (hz : OnMap M z) :
    best M S ≤ pot M S z + toRight M z := by
  have t1 := toRight_le_add h conn (onMap_source h s1) hz
  have t2 := toRight_le_add h conn (onMap_source h s2) hz
  have b1 : best M S ≤ toRight M S.o₁ + S.c₁ := min_le_left _ _
  have b2 : best M S ≤ toRight M S.o₂ + S.c₂ := min_le_right _ _
  unfold pot
  rcases le_total (d M S.o₁ z + S.c₁) (d M S.o₂ z + S.c₂) with e | e
  · rw [min_eq_left e]
    linarith
  · rw [min_eq_right e]
    linarith

/-- **A prefix of one contact and the tail of another have no common point** unless the contact
points are close: on the prefix the value is at most that of its end, minus the way to the end;
on the tail it is at least that of its start, plus the way from the start. -/
lemma meet_close (h : Valid M) (conn : ∀ u v, OnMap M u → OnMap M v → Joined M u v) {S : Sources}
    (s1 : S.o₁.re = 0) (s2 : S.o₂.re = 0) {g ε η : ℝ} {x x' y' e z : ℂ} {o : ℂ} {c : ℝ}
    (pot_o : ∀ w, pot M S w ≤ d M o w + c) (hoy : d M o y' + c ≤ pot M S x' + η)
    {pre tail : List ℂ} (wp : Walk M o y' pre) (np : cost M pre ≤ d M o y' + ε)
    (wt : Walk M x e tail) (es : e ∈ strip M) (ee : e.re = M.n)
    (nt : cost M tail ≤ toRight M x + ε) (low : pot M S x + toRight M x < best M S + g)
    (zp : z ∈ Trace pre) (zt : z ∈ Trace tail) :
    d M x z + d M z y' ≤ pot M S x' - pot M S x + g + η + 2 * ε := by
  obtain ⟨p1, -, -⟩ := on_prefix h wp np zp
  obtain ⟨t1, -, mz⟩ := on_tail h wt es ee nt zt
  have b := best_le h conn s1 s2 mz
  have := pot_o z
  linarith

end Ch3
end ProximityRoutesKPZ
