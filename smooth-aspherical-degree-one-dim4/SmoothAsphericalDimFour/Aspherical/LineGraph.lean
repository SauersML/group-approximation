/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Aspherical.Necklace

/-!
# The wall of a cut is the complex of a line graph

Let `H` be cut between the sets `R` and `R'` of vertices.  Take the edges from `R` to `R'` as the
vertices of a new graph `C`, and join two of them if they have a common end: the *line graph*.
Assume that two edges with a common end lie in a triangle, and that no two edges without a common
end lie in a clique (`IsLine`).

`IsLine.wall`: **the wall is the complex of cliques of `C`.**  Both maps are formulas.

* A point `x` of the wall has the coordinate `4 * x u * x u'` at the edge from `u` to `u'`.  The sum
  is one, because `x` has the weight one half on each side.
* A point of the complex of `C` goes to the same combination of the middles of the edges.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace SmoothAsphericalDimFour.Aspherical

open Topology Set
open scoped unitInterval

noncomputable section

open IsCut (seamSet)

/-- The edges from `R` to `R'`, listed by their ends `a k` and `b k`, form a line graph `C`. -/
structure IsLine {U E : Type} (H : SimpleGraph U) (R R' : Set U) (C : SimpleGraph E)
    (a b : E → U) : Prop where
  left : ∀ k, a k ∈ R
  right : ∀ k, b k ∈ R'
  adj : ∀ k, H.Adj (a k) (b k)
  onto : ∀ u ∈ R, ∀ u' ∈ R', H.Adj u u' → ∃ k, a k = u ∧ b k = u'
  inj : ∀ j k, a j = a k → b j = b k → j = k
  /-- Two edges are joined if they have a common end and their ends are joined. -/
  share : ∀ j k, Close C j k ↔ (a j = a k ∨ b j = b k) ∧ Close H (a j) (a k) ∧ Close H (b j) (b k)
  /-- Two edges in a clique have a common end. -/
  thin : ∀ j k, H.Adj (a j) (b k) → H.Adj (a k) (b j) → a j = a k ∨ b j = b k

namespace IsLine

variable {U E : Type} [Fintype U] [Fintype E] {H K : SimpleGraph U} {R R' : Set U}
  {C : SimpleGraph E} {a b : E → U}

omit [Fintype U] [Fintype E] in
theorem close_ab (l : IsLine H R R' C a b) {j k : E} (e : Close C j k) : Close H (a j) (b k) := by
  rcases ((l.share j k).1 e).1 with e | e
  · rw [e]
    exact Or.inr (l.adj k)
  · rw [← e]
    exact Or.inr (l.adj j)

omit [Fintype U] [Fintype E] in
theorem close_aa (l : IsLine H R R' C a b) : IsSimplicial C H a := fun j k e ↦
  ((l.share j k).1 e).2.1

omit [Fintype U] [Fintype E] in
theorem close_bb (l : IsLine H R R' C a b) : IsSimplicial C H b := fun j k e ↦
  ((l.share j k).1 e).2.2

/-! ### From the wall to the line graph -/

/-- The coordinate of a point at an edge. -/
def pairUp (a b : E → U) (x : U → ℝ) (k : E) : ℝ := 4 * (x (a k) * x (b k))

/-- Vertices of the support on different sides are joined. -/
theorem cross (h : IsCut H K R R') (x : seamSet H R R') {u u' : U} (hu : u ∈ R) (hu' : u' ∈ R')
    (h0 : x.1.1 u ≠ 0) (h0' : x.1.1 u' ≠ 0) : H.Adj u u' :=
  (close_of_ne_zero x.1.2.1 h0 h0').resolve_left fun e ↦ absurd hu' (e ▸ h.disjoint u hu)

variable (h : IsCut H K R R') (l : IsLine H R R' C a b)

include h l in
/-- A sum over the edges is a double sum over the two sides. -/
theorem sum_pair (x : seamSet H R R') (F : U → U → ℝ) :
    ∑ k, F (a k) (b k) * pairUp a b x.1.1 k =
      ∑ u, ∑ u', F u u' * (4 * (R.indicator x.1.1 u * R'.indicator x.1.1 u')) := by
  refine Eq.trans ?_ (Fintype.sum_prod_type' fun u u' ↦
    F u u' * (4 * (R.indicator x.1.1 u * R'.indicator x.1.1 u')))
  refine Fintype.sum_of_injective (fun k ↦ (a k, b k)) (fun j k e ↦
    l.inj j k (congrArg Prod.fst e) (congrArg Prod.snd e)) _ _ ?_ fun k ↦ ?_
  · rintro ⟨u, u'⟩ hn
    by_contra k
    have k' := right_ne_zero_of_mul (right_ne_zero_of_mul k)
    have k₁ := left_ne_zero_of_mul k'
    have k₂ := right_ne_zero_of_mul k'
    have hu := Set.mem_of_indicator_ne_zero k₁
    have hu' := Set.mem_of_indicator_ne_zero k₂
    rw [Set.indicator_of_mem hu] at k₁
    rw [Set.indicator_of_mem hu'] at k₂
    obtain ⟨j, e, e'⟩ := l.onto u hu u' hu' (cross h x hu hu' k₁ k₂)
    exact hn ⟨j, Prod.ext e e'⟩
  · exact congrArg (fun z ↦ F (a k) (b k) * (4 * z)) (congrArg₂ (· * ·)
      (Set.indicator_of_mem (l.left k) x.1.1).symm (Set.indicator_of_mem (l.right k) x.1.1).symm)

include h l in
theorem sum_left (x : seamSet H R R') (φ : U → ℝ) :
    ∑ k, φ (a k) * pairUp a b x.1.1 k = 2 * ∑ u, φ u * R.indicator x.1.1 u := by
  refine (sum_pair h l x fun u _ ↦ φ u).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  calc ∑ u', φ u * (4 * (R.indicator x.1.1 u * R'.indicator x.1.1 u'))
      = ∑ u', φ u * 4 * R.indicator x.1.1 u * R'.indicator x.1.1 u' :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = φ u * 4 * R.indicator x.1.1 u * mass R' x.1.1 := (Finset.mul_sum _ _ _).symm
    _ = 2 * (φ u * R.indicator x.1.1 u) := by
        rw [x.2.2]
        ring

include h l in
theorem sum_right (x : seamSet H R R') (φ : U → ℝ) :
    ∑ k, φ (b k) * pairUp a b x.1.1 k = 2 * ∑ u, φ u * R'.indicator x.1.1 u := by
  refine (sum_pair h l x fun _ u' ↦ φ u').trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u' _ ↦ ?_
  calc ∑ u, φ u' * (4 * (R.indicator x.1.1 u * R'.indicator x.1.1 u'))
      = ∑ u, φ u' * 4 * R'.indicator x.1.1 u' * R.indicator x.1.1 u :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = φ u' * 4 * R'.indicator x.1.1 u' * mass R x.1.1 := (Finset.mul_sum _ _ _).symm
    _ = 2 * (φ u' * R'.indicator x.1.1 u') := by
        rw [x.2.1]
        ring

include h l in
theorem pairUp_mem (x : seamSet H R R') : pairUp a b x.1.1 ∈ Realization C := by
  refine ⟨⟨fun k ↦ mul_nonneg (by norm_num) (mul_nonneg (x.1.2.1.1 _) (x.1.2.1.1 _)),
    fun j k hne hadj ↦ ?_⟩, Set.toFinite _, (finsum_eq_sum_of_fintype _).trans ?_⟩
  · by_contra e
    rw [not_or] at e
    have ej : x.1.1 (a j) * x.1.1 (b j) ≠ 0 := right_ne_zero_of_mul e.1
    have ek : x.1.1 (a k) * x.1.1 (b k) ≠ 0 := right_ne_zero_of_mul e.2
    have c := l.thin j k
      (cross h x (l.left j) (l.right k) (left_ne_zero_of_mul ej) (right_ne_zero_of_mul ek))
      (cross h x (l.left k) (l.right j) (left_ne_zero_of_mul ek) (right_ne_zero_of_mul ej))
    refine ((l.share j k).2 ⟨c, ?_, ?_⟩).elim hne hadj
    · exact close_of_ne_zero x.1.2.1 (left_ne_zero_of_mul ej) (left_ne_zero_of_mul ek)
    · exact close_of_ne_zero x.1.2.1 (right_ne_zero_of_mul ej) (right_ne_zero_of_mul ek)
  · have e := sum_left h l x fun _ ↦ 1
    simp only [one_mul] at e
    refine e.trans ?_
    change 2 * mass R x.1.1 = 1
    rw [x.2.1]
    norm_num

/-- **From the wall to the complex of the line graph.** -/
def collect : C(seamSet H R R', Realization C) where
  toFun x := ⟨pairUp a b x.1.1, pairUp_mem h l x⟩
  continuous_toFun := by
    have hx : ∀ u, Continuous fun x : seamSet H R R' ↦ x.1.1 u := fun u ↦
      (continuous_apply u).comp (continuous_subtypeVal.comp continuous_subtypeVal)
    exact Continuous.subtype_mk
      (continuous_pi fun k ↦ continuous_const.mul ((hx (a k)).mul (hx (b k)))) _

/-! ### From the line graph to the wall -/

/-- If the support lies in a set, then all of the weight does. -/
theorem mass_all {A : Set U} {x : U → ℝ} (hA : ∀ u, x u ≠ 0 → u ∈ A) : mass A x = ∑ u, x u := by
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u ∈ A
  · exact Set.indicator_of_mem hu x
  · rw [Set.indicator_of_notMem hu]
    by_contra k
    exact hu (hA u (Ne.symm k))

variable [DecidableEq U]

/-- The combination of the middles of the edges. -/
def mid (a b : E → U) (y : E → ℝ) (u : U) : ℝ :=
  (1 - (1 / 2 : ℝ)) * pushFun a y u + 1 / 2 * pushFun b y u

include l in
theorem near_ab (y : Realization C) : Near (pushMap a l.close_aa y) (pushMap b l.close_bb y) := by
  intro v w hv hw
  have hv' : pushFun a y.1 v ≠ 0 := hv
  have hw' : pushFun b y.1 w ≠ 0 := hw
  obtain ⟨j, rfl, hj⟩ := exists_of_pushFun_ne_zero hv'
  obtain ⟨k, rfl, hk⟩ := exists_of_pushFun_ne_zero hw'
  exact l.close_ab (close_of_ne_zero y.2.1 hj hk)

omit [Fintype U] in
include h l in
theorem push_a_zero (y : E → ℝ) {u : U} (hu : u ∈ R') : pushFun a y u = 0 := by
  by_contra k
  obtain ⟨j, rfl, -⟩ := exists_of_pushFun_ne_zero k
  exact h.disjoint _ (l.left j) hu

omit [Fintype U] in
include h l in
theorem push_b_zero (y : E → ℝ) {u : U} (hu : u ∈ R) : pushFun b y u = 0 := by
  by_contra k
  obtain ⟨j, rfl, -⟩ := exists_of_pushFun_ne_zero k
  exact h.disjoint _ hu (l.right j)

include h l in
/-- The combination has the weight one half on each side. -/
theorem mass_mid (y : Realization C) :
    mass R (mid a b y.1) = 1 / 2 ∧ mass R' (mid a b y.1) = 1 / 2 := by
  have a₁ : mass R (pushFun a y.1) = 1 := by
    refine (mass_all fun u hu ↦ ?_).trans (sum_eq_one (pushFun_mem l.close_aa y))
    obtain ⟨j, rfl, -⟩ := exists_of_pushFun_ne_zero hu
    exact l.left j
  have a₂ : mass R (pushFun b y.1) = 0 := mass_eq_zero fun u hu ↦ push_b_zero h l y.1 hu
  have a₃ : mass R' (pushFun a y.1) = 0 := mass_eq_zero fun u hu ↦ push_a_zero h l y.1 hu
  have a₄ : mass R' (pushFun b y.1) = 1 := by
    refine (mass_all fun u hu ↦ ?_).trans (sum_eq_one (pushFun_mem l.close_bb y))
    obtain ⟨j, rfl, -⟩ := exists_of_pushFun_ne_zero hu
    exact l.right j
  constructor
  · refine (mass_mix R (pushFun a y.1) (pushFun b y.1) (1 / 2)).trans ?_
    rw [a₁, a₂]
    norm_num
  · refine (mass_mix R' (pushFun a y.1) (pushFun b y.1) (1 / 2)).trans ?_
    rw [a₃, a₄]
    norm_num

/-- **From the complex of the line graph to the wall.** -/
def spread : C(Realization C, seamSet H R R') where
  toFun y := ⟨⟨mid a b y.1, mix_mem (s := 1 / 2) (l.near_ab y) (by norm_num) (by norm_num)⟩,
    mass_mid h l y⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun u ↦ ?_) _) _
    have h₁ : Continuous fun y : Realization C ↦ pushFun a y.1 u :=
      (continuous_apply u).comp
        (continuous_subtypeVal.comp (pushMap a l.close_aa).continuous)
    have h₂ : Continuous fun y : Realization C ↦ pushFun b y.1 u :=
      (continuous_apply u).comp
        (continuous_subtypeVal.comp (pushMap b l.close_bb).continuous)
    exact (continuous_const.mul h₁).add (continuous_const.mul h₂)

/-! ### The two maps are inverse to each other -/

include h l in
theorem push_a_pairUp (x : seamSet H R R') (u : U) :
    pushFun a (pairUp a b x.1.1) u = 2 * R.indicator x.1.1 u := by
  have e := sum_left h l x fun w ↦ if w = u then (1 : ℝ) else 0
  simp only [boole_mul] at e
  exact e.trans (congrArg (fun z ↦ 2 * z) ((Finset.sum_ite_eq' Finset.univ u
    (R.indicator x.1.1)).trans (if_pos (Finset.mem_univ _))))

include h l in
theorem push_b_pairUp (x : seamSet H R R') (u : U) :
    pushFun b (pairUp a b x.1.1) u = 2 * R'.indicator x.1.1 u := by
  have e := sum_right h l x fun w ↦ if w = u then (1 : ℝ) else 0
  simp only [boole_mul] at e
  exact e.trans (congrArg (fun z ↦ 2 * z) ((Finset.sum_ite_eq' Finset.univ u
    (R'.indicator x.1.1)).trans (if_pos (Finset.mem_univ _))))

theorem spread_collect (x : seamSet H R R') : spread h l (collect h l x) = x := by
  refine Subtype.ext (Subtype.ext (funext fun u ↦ ?_))
  change (1 - (1 / 2 : ℝ)) * pushFun a (pairUp a b x.1.1) u +
    1 / 2 * pushFun b (pairUp a b x.1.1) u = x.1.1 u
  rw [push_a_pairUp h l, push_b_pairUp h l]
  by_cases hu : u ∈ R
  · rw [Set.indicator_of_mem hu, Set.indicator_of_notMem (h.disjoint u hu)]
    ring
  by_cases hu' : u ∈ R'
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_mem hu']
    ring
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu', h.seam_zero x hu hu']
    ring

omit [Fintype U] in
include l in
/-- The weights of the two ends of an edge determine the weight of the edge. -/
theorem push_mul_push (y : Realization C) (k : E) :
    pushFun a y.1 (a k) * pushFun b y.1 (b k) = y.1 k := by
  have near : ∀ {i j : E}, y.1 i ≠ 0 → y.1 j ≠ 0 → a i = a j ∨ b i = b j := fun {i j} hi hj ↦
    ((l.share i j).1 (close_of_ne_zero y.2.1 hi hj)).1
  have one : ∀ {c : E → U}, (∀ j, y.1 j ≠ 0 → c j = c k) → pushFun c y.1 (c k) = 1 := by
    intro c hc
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (sum_eq_one y.2)
    by_cases hj : y.1 j = 0
    · rw [hj, ite_self]
    · exact if_pos (hc j hj)
  have own : ∀ {c d : E → U}, (∀ j, y.1 j ≠ 0 → c j = c k) →
      (∀ j, c j = c k → d j = d k → j = k) → pushFun d y.1 (d k) = y.1 k := by
    intro c d hc hi
    have z : ∀ j, j ≠ k → (if d j = d k then y.1 j else 0) = 0 := by
      intro j hj
      by_cases e : d j = d k
      · rw [if_pos e]
        by_contra n
        exact hj (hi j (hc j n) e)
      · exact if_neg e
    exact (Fintype.sum_eq_single k z).trans (if_pos rfl)
  by_cases hA : ∀ j, y.1 j ≠ 0 → a j = a k
  · rw [one (c := a) hA, own (c := a) (d := b) hA fun j e e' ↦ l.inj j k e e', one_mul]
  by_cases hB : ∀ j, y.1 j ≠ 0 → b j = b k
  · rw [one (c := b) hB, own (c := b) (d := a) hB fun j e e' ↦ l.inj j k e' e, mul_one]
  obtain ⟨i, ni, ei⟩ : ∃ i, y.1 i ≠ 0 ∧ a i ≠ a k := by
    by_contra c
    exact hA fun j n ↦ not_not.1 fun e ↦ c ⟨j, n, e⟩
  obtain ⟨j, nj, ej⟩ : ∃ j, y.1 j ≠ 0 ∧ b j ≠ b k := by
    by_contra c
    exact hB fun j n ↦ not_not.1 fun e ↦ c ⟨j, n, e⟩
  have hk : y.1 k = 0 := by
    by_contra n
    have ci := (near ni n).resolve_left ei
    have cj := (near nj n).resolve_right ej
    rcases near ni nj with e | e
    · exact ei (e.trans cj)
    · exact ej (e.symm.trans ci)
  rw [hk]
  by_contra n
  obtain ⟨p, e, np⟩ := exists_of_pushFun_ne_zero (left_ne_zero_of_mul n)
  obtain ⟨q, e', nq⟩ := exists_of_pushFun_ne_zero (right_ne_zero_of_mul n)
  rcases near np nq with c | c
  · exact nq ((congrArg y.1 (l.inj q k (c.symm.trans e) e')).trans hk)
  · exact np ((congrArg y.1 (l.inj p k e (c.trans e'))).trans hk)

theorem collect_spread (y : Realization C) : collect h l (spread h l y) = y := by
  refine Subtype.ext (funext fun k ↦ ?_)
  change 4 * (((1 - (1 / 2 : ℝ)) * pushFun a y.1 (a k) + 1 / 2 * pushFun b y.1 (a k)) *
    ((1 - (1 / 2 : ℝ)) * pushFun a y.1 (b k) + 1 / 2 * pushFun b y.1 (b k))) = y.1 k
  rw [push_b_zero h l y.1 (l.left k), push_a_zero h l y.1 (l.right k), ← l.push_mul_push y k]
  ring

/-- **The wall is the complex of cliques of the line graph.** -/
def wall : Retract (seamSet H R R') (Realization C) where
  i := spread h l
  r := collect h l
  H := ⟨fun p ↦ p.2, continuous_snd⟩
  r_i := collect_spread h l
  H_zero _ := rfl
  H_one x := (spread_collect h l x).symm
  H_i _ _ := rfl

end IsLine

end

end SmoothAsphericalDimFour.Aspherical
