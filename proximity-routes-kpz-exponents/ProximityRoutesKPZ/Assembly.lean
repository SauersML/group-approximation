/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Blocks
public import ProximityRoutesKPZ.Forest

/-!
# The deterministic half of the linear bound

If the cluster of bad squares around the two points is finite, the relative neighbourhood graph
joins the points nearest to them by a route whose length is at most a constant times the number of
squares of the cluster plus the number of points near it.
-/

@[expose] public section

set_option autoImplicit false

open Set Relation Metric MeasureTheory
open ProximityRoutesKPZ.Grid ProximityRoutesKPZ.Forest
open scoped ENNReal

namespace ProximityRoutesKPZ
namespace Linear

/-- Different pairs of points have different distances. -/
def GeneralDist (V : Set ℂ) : Prop :=
  ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ d ∈ V, a ≠ b → c ≠ d → dist a b = dist c d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-! ### Walks on the squares -/

lemma joined_symm {S : Set (ℤ × ℤ)} {a b : ℤ × ℤ} (h : Joined S a b) : Joined S b a :=
  rtg_mono (fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩) h.swap

lemma joined_mono {S T : Set (ℤ × ℤ)} (hST : S ⊆ T) {a b : ℤ × ℤ} (h : Joined S a b) :
    Joined T a b :=
  rtg_mono (fun _ _ h => ⟨hST h.1, hST h.2.1, h.2.2⟩) h

/-- One step from `a` towards `c`. -/
def toward (a c : ℤ) : ℤ := if a < c then a + 1 else if c < a then a - 1 else a

/-- A rectangle of squares is connected. -/
lemma joined_rect {S : Set (ℤ × ℤ)} (a b : ℤ × ℤ)
    (h : ∀ y : ℤ × ℤ, min a.1 b.1 ≤ y.1 → y.1 ≤ max a.1 b.1 → min a.2 b.2 ≤ y.2 →
      y.2 ≤ max a.2 b.2 → y ∈ S) : Joined S a b := by
  have key : ∀ (n : ℕ) (a : ℤ × ℤ), (a.1 - b.1).natAbs + (a.2 - b.2).natAbs = n →
      (∀ y : ℤ × ℤ, min a.1 b.1 ≤ y.1 → y.1 ≤ max a.1 b.1 → min a.2 b.2 ≤ y.2 →
        y.2 ≤ max a.2 b.2 → y ∈ S) → Joined S a b := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a hn h
      by_cases hab : a = b
      · subst hab
        exact ReflTransGen.refl
      have hne : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
        by_contra hc
        rw [not_or, not_not, not_not] at hc
        exact hab (Prod.ext hc.1 hc.2)
      set a' : ℤ × ℤ := (toward a.1 b.1, toward a.2 b.2) with ha'
      have h1 : a'.1 = toward a.1 b.1 := rfl
      have h2 : a'.2 = toward a.2 b.2 := rfl
      unfold toward at h1 h2
      have haS : a ∈ S := h a (by omega) (by omega) (by omega) (by omega)
      have haS' : a' ∈ S := by
        refine h a' ?_ ?_ ?_ ?_ <;> split_ifs at h1 h2 <;> omega
      have hnear : Near 1 a a' := by
        refine ⟨?_, ?_⟩ <;> rw [abs_le] <;> push_cast <;> split_ifs at h1 h2 <;> omega
      refine ReflTransGen.head ⟨haS, haS', hnear⟩ (ih _ ?_ a' rfl fun y y1 y2 y3 y4 => ?_)
      · split_ifs at h1 h2 <;> omega
      · refine h y ?_ ?_ ?_ ?_ <;> split_ifs at h1 h2 <;> omega
  exact key _ a rfl h

/-- A discrete intermediate value theorem. -/
lemma joined_crossing {S : Set (ℤ × ℤ)} {a b : ℤ × ℤ} (h : Joined S a b) (p : ℤ × ℤ → Prop)
    (ha : p a) (hb : ¬ p b) : ∃ i j, i ∈ S ∧ j ∈ S ∧ Near 1 i j ∧ p i ∧ ¬ p j := by
  induction h with
  | refl => exact (hb ha).elim
  | @tail b c _ hstep ih =>
    by_cases hpb : p b
    · exact ⟨b, c, hstep.1, hstep.2.1, hstep.2.2, hpb, hb⟩
    · exact ih hpb

lemma joined_induction {S : Set (ℤ × ℤ)} {a b : ℤ × ℤ} (h : Joined S a b) (p : ℤ × ℤ → Prop)
    (ha : p a) (hs : ∀ i j, i ∈ S → j ∈ S → Near 1 i j → p i → p j) : p b := by
  induction h with
  | refl => exact ha
  | tail _ hstep ih => exact hs _ _ hstep.1 hstep.2.1 hstep.2.2 ih

/-! ### Blocks near the cluster -/

/-- A square near the cluster. -/
def Nb (C : Finset (ℤ × ℤ)) (k : ℕ) (b : ℤ × ℤ) : Prop := ∃ c ∈ C, Near k c b

lemma Nb.mono {C : Finset (ℤ × ℤ)} {k l : ℕ} {b : ℤ × ℤ} (h : Nb C k b) (hkl : k ≤ l) :
    Nb C l b := by
  obtain ⟨c, hc, h1, h2⟩ := h
  exact ⟨c, hc, h1.trans (by exact_mod_cast hkl), h2.trans (by exact_mod_cast hkl)⟩

lemma Nb.step {C : Finset (ℤ × ℤ)} {k j : ℕ} {a b : ℤ × ℤ} (h : Nb C k a) (hab : Near j a b) :
    Nb C (k + j) b := by
  obtain ⟨c, hc, h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := hab
  refine ⟨c, hc, ?_, ?_⟩ <;> rw [abs_le] at * <;> push_cast <;> omega

/-- A square at distance `k + 1` from the cluster has a neighbour at distance `k`. -/
lemma Nb.pred {C : Finset (ℤ × ℤ)} {k : ℕ} {b : ℤ × ℤ} (h : Nb C (k + 1) b) :
    ∃ b', Near 1 b b' ∧ Nb C k b' := by
  obtain ⟨c, hc, h1, h2⟩ := h
  have e1 : ∀ x y : ℤ, |x - y| ≤ ((k + 1 : ℕ) : ℤ) →
      |y - toward y x| ≤ ((1 : ℕ) : ℤ) ∧ |x - toward y x| ≤ (k : ℤ) := by
    intro x y hxy
    rw [abs_le] at hxy ⊢
    rw [abs_le]
    unfold toward
    push_cast at hxy ⊢
    split_ifs <;> omega
  exact ⟨(toward b.1 c.1, toward b.2 c.2), ⟨(e1 _ _ h1).1, (e1 _ _ h2).1⟩, c, hc,
    (e1 _ _ h1).2, (e1 _ _ h2).2⟩

/-- The setting: a finite cluster of squares outside of which everything near it is good. -/
structure Setting (m : ℕ) (V : Set ℂ) (C : Finset (ℤ × ℤ)) : Prop where
  pos : 0 < m
  locFin : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite
  dists : GeneralDist V
  closed : ∀ c ∈ C, ∀ q, Near 5 c q → ¬ Good m V q → q ∈ C
  conn : ∃ root, Grown 5 root C

variable {m : ℕ} {V : Set ℂ} {C : Finset (ℤ × ℤ)}

lemma Setting.good (h : Setting m V C) {q : ℤ × ℤ} (hq : q ∉ C) (h5 : Nb C 5 q) : Good m V q := by
  obtain ⟨c, hc, hcq⟩ := h5
  by_contra hg
  exact hq (h.closed c hc q hcq hg)

lemma Setting.nonempty (h : Setting m V C) : C.Nonempty := by
  obtain ⟨root, hr⟩ := h.conn
  induction hr with
  | base => exact ⟨root, Finset.mem_singleton_self _⟩
  | add _ _ _ _ _ => exact ⟨_, Finset.mem_insert_self _ _⟩

/-- A good square holds a point. -/
lemma Good.exists_point {q : ℤ × ℤ} (hm : 0 < m) (h : Good m V q) : ∃ v ∈ V, big m v = q := by
  have hr : (0 : ℤ) < (ratio m : ℤ) := by
    have : 0 < ratio m := by unfold ratio; positivity
    exact_mod_cast this
  have e : up m ((ratio m : ℤ) * q.1, (ratio m : ℤ) * q.2) = q := by
    simp only [up, Int.mul_ediv_cancel_left _ hr.ne']
  obtain ⟨v, hv, hvi⟩ := h.full ((ratio m : ℤ) * q.1, (ratio m : ℤ) * q.2)
    (by rw [e]; exact near_refl _ _)
  exact ⟨v, hv, by rw [big_eq_up hm, hvi, e]⟩

/-- The squares at distance at most `3` from the cluster are connected. -/
lemma Setting.joined_W (h : Setting m V C) {a b : ℤ × ℤ} (ha : Nb C 3 a) (hb : Nb C 3 b) :
    Joined {x | Nb C 3 x} a b := by
  obtain ⟨root, hr⟩ := h.conn
  set W := {x | Nb C 3 x} with hW
  have box : ∀ (c x : ℤ × ℤ), c ∈ C → Near 3 c x → Joined W c x := by
    intro c x hc hx
    refine joined_rect c x fun y y1 y2 y3 y4 => ⟨c, hc, ?_, ?_⟩
    all_goals
      have hx1 := abs_le.1 hx.1
      have hx2 := abs_le.1 hx.2
      rw [abs_le]
      omega
  have link : ∀ c c' : ℤ × ℤ, c ∈ C → c' ∈ C → Near 5 c c' → Joined W c c' := by
    intro c c' hc hc' hcc
    have h1 := abs_le.1 hcc.1
    have h2 := abs_le.1 hcc.2
    push_cast at h1 h2
    set x : ℤ × ℤ := ((c.1 + c'.1) / 2, (c.2 + c'.2) / 2) with hx
    have e1 : x.1 = (c.1 + c'.1) / 2 := rfl
    have e2 : x.2 = (c.2 + c'.2) / 2 := rfl
    have n1 : Near 3 c x := by
      constructor <;> rw [abs_le] <;> push_cast <;> omega
    have n2 : Near 3 c' x := by
      constructor <;> rw [abs_le] <;> push_cast <;> omega
    exact (box c x hc n1).trans (joined_symm (box c' x hc' n2))
  have all : ∀ S, Grown 5 root S → S ⊆ C → ∀ c ∈ S, Joined W root c := by
    intro S hS
    induction hS with
    | base =>
      intro _ c hc
      rw [Finset.mem_singleton.1 hc]
      exact ReflTransGen.refl
    | @add S u w _ hu _ huw ih =>
      intro hsub c hc
      have hSC : S ⊆ C := (Finset.subset_insert _ _).trans hsub
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact (ih hSC u hu).trans (link u c (hSC hu) (hsub (Finset.mem_insert_self _ _)) huw)
      · exact ih hSC c hc
  obtain ⟨c, hc, hca⟩ := ha
  obtain ⟨c', hc', hcb⟩ := hb
  have p := (box c a hc hca)
  have p' := (box c' b hc' hcb)
  exact (joined_symm p).trans ((joined_symm (all C hr subset_rfl c hc)).trans
    ((all C hr subset_rfl c' hc').trans p'))

/-! ### The outside of the cluster -/

/-- A bound for the coordinates of the cluster. -/
def rad (C : Finset (ℤ × ℤ)) : ℤ := ∑ c ∈ C, (|c.1| + |c.2|)

lemma le_rad {c : ℤ × ℤ} (hc : c ∈ C) : |c.1| ≤ rad C ∧ |c.2| ≤ rad C := by
  have h := Finset.single_le_sum (f := fun c : ℤ × ℤ => |c.1| + |c.2|)
    (fun _ _ => by positivity) hc
  have h1 := abs_nonneg c.1
  have h2 := abs_nonneg c.2
  unfold rad
  constructor <;> omega

lemma rad_nonneg : 0 ≤ rad C := Finset.sum_nonneg fun _ _ => by positivity

/-- A square far away. -/
def farSq (C : Finset (ℤ × ℤ)) : ℤ × ℤ := (rad C + 4, rad C + 4)

/-- The squares of the unbounded component of the complement of `W`. -/
def Outer (C : Finset (ℤ × ℤ)) : Set (ℤ × ℤ) := {b | Joined {x | ¬ Nb C 3 x} (farSq C) b}

lemma not_Nb_of_far {b : ℤ × ℤ} (h : rad C + 3 < b.1 ∨ rad C + 3 < b.2 ∨ b.1 < -(rad C + 3) ∨
    b.2 < -(rad C + 3)) : ¬ Nb C 3 b := by
  rintro ⟨c, hc, h1, h2⟩
  have r1 := abs_le.1 (le_rad hc).1
  have r2 := abs_le.1 (le_rad hc).2
  rw [abs_le] at h1 h2
  push_cast at h1 h2
  omega

lemma far_mem_Outer {b : ℤ × ℤ} (h : rad C + 3 < |b.1| ∨ rad C + 3 < |b.2|) : b ∈ Outer C := by
  have h0 := rad_nonneg (C := C)
  have h' : rad C + 3 < b.1 ∨ b.1 < -(rad C + 3) ∨ rad C + 3 < b.2 ∨ b.2 < -(rad C + 3) := by
    rcases h with h | h <;> rcases lt_abs.1 h with h | h <;> omega
  have f1 : (farSq C).1 = rad C + 4 := rfl
  have f2 : (farSq C).2 = rad C + 4 := rfl
  by_cases h1 : rad C + 3 < b.1 ∨ b.1 < -(rad C + 3)
  · have p1 : Joined {x | ¬ Nb C 3 x} (farSq C) (b.1, rad C + 4) :=
      joined_rect _ _ fun y _ _ y3 _ => not_Nb_of_far (Or.inr (Or.inl (by
        simp only [f2, min_self] at y3
        omega)))
    have p2 : Joined {x | ¬ Nb C 3 x} (b.1, rad C + 4) b := by
      refine joined_rect _ _ fun y y1 y2 _ _ => not_Nb_of_far ?_
      simp only [min_self, max_self] at y1 y2
      rcases h1 with h1 | h1
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inl (by omega)))
    exact p1.trans p2
  · have h2 : rad C + 3 < b.2 ∨ b.2 < -(rad C + 3) := by omega
    have p1 : Joined {x | ¬ Nb C 3 x} (farSq C) (rad C + 4, b.2) :=
      joined_rect _ _ fun y y1 _ _ _ => not_Nb_of_far (Or.inl (by
        simp only [f1, min_self] at y1
        omega))
    have p2 : Joined {x | ¬ Nb C 3 x} (rad C + 4, b.2) b := by
      refine joined_rect _ _ fun y _ _ y3 y4 => not_Nb_of_far ?_
      simp only [min_self, max_self] at y3 y4
      rcases h2 with h2 | h2
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inr (by omega)))
    exact p1.trans p2

lemma Outer.step {a b : ℤ × ℤ} (ha : a ∈ Outer C) (ha3 : ¬ Nb C 3 a) (hb : ¬ Nb C 3 b)
    (hab : Near 1 a b) : b ∈ Outer C :=
  ha.tail ⟨ha3, hb, hab⟩

lemma not_Nb_of_Outer {b : ℤ × ℤ} (h : b ∈ Outer C) : ¬ Nb C 3 b := by
  induction h with
  | refl => exact not_Nb_of_far (Or.inl (by simp [farSq]))
  | tail _ hstep _ => exact hstep.2.1

/-! ### The region, the points and the forest -/

/-- The region, as a set of places. -/
def Reg (m : ℕ) (C : Finset (ℤ × ℤ)) : Set ℂ := {p | big m p ∉ Outer C ∨ Nb C 5 (big m p)}

/-- The points of the region. -/
def pts (m : ℕ) (V : Set ℂ) (C : Finset (ℤ × ℤ)) : Set ℂ := V ∩ Reg m C

/-- The points of the outer layers. -/
def outPts (m : ℕ) (V : Set ℂ) (C : Finset (ℤ × ℤ)) : Set ℂ :=
  {u | u ∈ pts m V C ∧ big m u ∈ Outer C}

/-- The lune of two points. -/
noncomputable def lune (u v : ℂ) : Set ℂ := ball u (dist u v) ∩ ball v (dist u v)

/-- A pair whose lune lies in the region. -/
def Adm (m : ℕ) (C : Finset (ℤ × ℤ)) (u v : ℂ) : Prop := lune u v ⊆ Reg m C

lemma Adm.symm {u v : ℂ} (h : Adm m C u v) : Adm m C v u := by
  unfold Adm lune at h ⊢
  rwa [inter_comm, dist_comm]

lemma finite_of_blocks (hm : 0 < m) (hV : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite) (j : ℕ)
    (T : Finset (ℤ × ℤ)) (S : Set ℂ) (hS : ∀ u ∈ S, u ∈ V ∧ ∃ c ∈ T, Near j c (big m u)) :
    S.Finite := by
  have : S ⊆ ⋃ c ∈ T, V ∩ closedBall 0 (‖ctr m c‖ + 3 / 2 * ((j + 1 / 2) * side m)) := by
    intro u hu
    obtain ⟨huV, c, hc, hcu⟩ := hS u hu
    refine mem_iUnion₂.2 ⟨c, hc, huV, mem_closedBall_zero_iff.2 ?_⟩
    have h1 := dist_ctr_le hm hcu
    rw [dist_eq_norm] at h1
    linarith [norm_le_insert' u (ctr m c)]
  exact (T.finite_toSet.biUnion fun c _ => hV _).subset this

lemma Setting.pts_finite (h : Setting m V C) : (pts m V C).Finite := by
  have h0 := rad_nonneg (C := C)
  set B : Finset (ℤ × ℤ) := Finset.Icc (-(rad C + 3)) (rad C + 3) ×ˢ
    Finset.Icc (-(rad C + 3)) (rad C + 3) with hB
  refine finite_of_blocks h.pos h.locFin 5 (B ∪ C) _ fun u hu => ⟨hu.1, ?_⟩
  rcases hu.2 with hu' | ⟨c, hc, hcu⟩
  · refine ⟨big m u, Finset.mem_union_left _ ?_, near_refl _ _⟩
    by_contra hb
    refine hu' (far_mem_Outer ?_)
    by_contra hc
    rw [not_or, not_lt, not_lt, abs_le, abs_le] at hc
    exact hb (Finset.mem_product.2 ⟨Finset.mem_Icc.2 hc.1, Finset.mem_Icc.2 hc.2⟩)
  · exact ⟨c, Finset.mem_union_right _ hc, hcu⟩

/-- Remark (F) for blocks at distance `2` to `4` from the cluster. -/
lemma Setting.mem_lune (h : Setting m V C) {u v p : ℂ} (huv : 3 * m < dist u v)
    (hpu : dist p u ≤ dist u v) (hpv : dist p v ≤ dist u v) (h1 : ¬ Nb C 1 (big m p))
    (h4 : Nb C 4 (big m p)) :
    ∃ w ∈ V, w ∈ lune u v ∧ dist w p < 6 * m ∧ Near 1 (big m p) (big m w) := by
  obtain ⟨w, hw, a, b, c, d⟩ := exists_mem_lune h.pos huv hpu hpv fun i hi => by
    have hnot : up m i ∉ C := fun hc => h1 ⟨up m i, hc, hi.symm⟩
    exact (h.good hnot (h4.step hi)).full i (near_refl _ _)
  exact ⟨w, hw, ⟨a, b⟩, c, d⟩

/-- A lune whose closure meets a square at distance `4` and which is long leaves no room. -/
lemma Setting.adm_shortest (h : Setting m V C) :
    ShortestAdmissible (pts m V C) (outPts m V C) (Adm m C) := by
  intro A hA hAO a ha b hb hmin p hp
  have hbX := hA hb
  have hbO : big m b ∉ Outer C := fun hc => Set.disjoint_left.1 hAO hb ⟨hbX, hc⟩
  have hno : ∀ z ∈ pts m V C, z ∉ lune a b := by
    intro z hz hzl
    have h1 : dist z a < dist a b := hzl.1
    have h2 : dist z b < dist a b := hzl.2
    by_cases hzA : z ∈ A
    · have := hmin a ha z hzA
      rw [dist_comm z a] at h1
      exact absurd this (not_le.2 h1)
    · exact absurd (hmin z ⟨hz, hzA⟩ b hb) (not_le.2 h2)
  by_contra hcon
  have hpO : big m p ∈ Outer C := by
    by_contra h'
    exact hcon (Or.inl h')
  have hp5 : ¬ Nb C 5 (big m p) := fun h' => hcon (Or.inr h')
  have hL := side_pos h.pos
  rcases le_or_gt (dist a b) (3 * m) with hshort | hlong
  · have hnear : Near 1 (big m b) (big m p) := by
      refine near_idx hL ?_
      have h2 : dist p b < dist a b := hp.2
      have h6 := six_le_side h.pos
      have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      rw [dist_comm, Nat.cast_one, one_mul]
      linarith
    by_cases hb3 : Nb C 3 (big m b)
    · exact hp5 ((hb3.step hnear).mono (by norm_num))
    · exact hbO (hpO.tail ⟨not_Nb_of_Outer hpO, hb3, hnear.symm⟩)
  · have hbp : dist p b ≤ dist a b := (hp.2 : dist p b < dist a b).le
    have hpa : dist p a ≤ dist a b := (hp.1 : dist p a < dist a b).le
    have hseg : ∀ z ∈ segment ℝ b p, dist z a ≤ dist a b ∧ dist z b ≤ dist a b := by
      intro z hz
      refine ⟨mem_closedBall.1 ((convex_closedBall a (dist a b)).segment_subset ?_ ?_ hz),
        mem_closedBall.1 ((convex_closedBall b (dist a b)).segment_subset ?_ ?_ hz)⟩
      · rw [mem_closedBall, dist_comm]
      · exact mem_closedBall.2 hpa
      · rw [mem_closedBall, dist_self]
        exact dist_nonneg
      · exact mem_closedBall.2 hbp
    obtain ⟨i, j, -, ⟨p', hp', rfl⟩, hij, hi, hj⟩ := joined_crossing
      (joined_of_convex hL (convex_segment b p) (left_mem_segment ℝ b p)
        (right_mem_segment ℝ b p)) (fun i => i ∉ Outer C) hbO (not_not.2 hpO)
    rw [not_not] at hj
    change big m p' ∈ Outer C at hj
    have hi3 : Nb C 3 i := by
      by_contra hi3
      exact hi (Outer.step hj (not_Nb_of_Outer hj) hi3 hij.symm)
    have h4 : Nb C 4 (big m p') := hi3.step hij
    have h1 : ¬ Nb C 1 (big m p') := fun h' => not_Nb_of_Outer hj (h'.mono (by norm_num))
    obtain ⟨w, hw, hwl, -, hwn⟩ :=
      h.mem_lune hlong (hseg p' hp').1 (hseg p' hp').2 h1 h4
    exact hno w ⟨hw, Or.inr (h4.step hwn)⟩ hwl

/-- A useful pair of the region. -/
def Use (m : ℕ) (V : Set ℂ) (C : Finset (ℤ × ℤ)) (a b : ℂ) : Prop :=
  Useful (pts m V C) (outPts m V C) (Adm m C) a b

lemma Use.symm {a b : ℂ} (h : Use m V C a b) : Use m V C b a := Or.symm h

/-- The lune of a useful pair holds no point. -/
lemma Setting.use_props (h : Setting m V C) {a b : ℂ} (hu : Use m V C a b) :
    a ∈ pts m V C ∧ b ∈ pts m V C ∧ rngAdj V a b := by
  have key : ∀ a b : ℂ, Oriented (pts m V C) (outPts m V C) (Adm m C) a b →
      a ∈ pts m V C ∧ b ∈ pts m V C ∧ rngAdj V a b := by
    intro a b ho
    refine ⟨ho.memA, ho.memB, fun e => ho.notMem (e ▸ ReflTransGen.refl), ?_⟩
    have hl := ho.lune h.pts_finite (fun _ _ h => h.symm) h.adm_shortest
    exact Set.disjoint_left.2 fun z hz hzV => Set.disjoint_left.1 hl hz ⟨hzV, ho.adm hz⟩
  rcases hu with hu | hu
  · exact key a b hu
  · obtain ⟨h1, h2, h3⟩ := key b a hu
    refine ⟨h2, h1, h3.1.symm, ?_⟩
    rw [inter_comm, dist_comm]
    exact h3.2

/-- A long useful pair avoids the squares at distance `2` to `4`. -/
lemma Setting.long_avoid (h : Setting m V C) {a b p : ℂ} (hr : rngAdj V a b)
    (hlong : 3 * m < dist a b) (hpa : dist p a ≤ dist a b) (hpb : dist p b ≤ dist a b)
    (h4 : Nb C 4 (big m p)) : Nb C 1 (big m p) := by
  by_contra h1
  obtain ⟨w, hw, hwl, -, -⟩ := h.mem_lune hlong hpa hpb h1 h4
  exact Set.disjoint_left.1 hr.2 hwl hw

/-- Along a long useful pair the squares are all close to the cluster, or all far from it. -/
lemma Setting.long_segment (h : Setting m V C) {a b p q : ℂ} (hr : rngAdj V a b)
    (hlong : 3 * m < dist a b) (hp : p ∈ segment ℝ a b) (hq : q ∈ segment ℝ a b)
    (h1 : Nb C 1 (big m p)) :
    Nb C 1 (big m q) ∧ Joined (idx (side m) '' segment ℝ a b) (big m p) (big m q) := by
  have hj := joined_of_convex (side_pos h.pos) (convex_segment a b) hp hq
  refine ⟨joined_induction hj (fun i => Nb C 1 i) h1 ?_, hj⟩
  rintro i j - ⟨z, hz, rfl⟩ hij hi
  have hza : dist z a ≤ dist a b ∧ dist z b ≤ dist a b := by
    refine ⟨mem_closedBall.1 ((convex_closedBall a (dist a b)).segment_subset ?_ ?_ hz),
      mem_closedBall.1 ((convex_closedBall b (dist a b)).segment_subset ?_ ?_ hz)⟩
    · rw [mem_closedBall, dist_self]
      exact dist_nonneg
    · rw [mem_closedBall, dist_comm]
    · exact mem_closedBall.2 le_rfl
    · rw [mem_closedBall, dist_self]
      exact dist_nonneg
  exact h.long_avoid hr hlong hza.1 hza.2 ((hi.step hij).mono (by norm_num))

/-! ### The roads which are used -/

/-- The roads: the long useful pairs at the cluster, and the short roads near it. -/
def Road (m : ℕ) (V : Set ℂ) (C : Finset (ℤ × ℤ)) (u v : ℂ) : Prop :=
  u ∈ V ∧ v ∈ V ∧ rngAdj V u v ∧
    ((Use m V C u v ∧ 3 * m < dist u v ∧ Nb C 1 (big m u) ∧ Nb C 1 (big m v)) ∨
      (dist u v ≤ 3 * m ∧ Nb C 10 (big m u) ∧ Nb C 10 (big m v)))

lemma rngAdj_symm {u v : ℂ} (h : rngAdj V u v) : rngAdj V v u := by
  refine ⟨h.1.symm, ?_⟩
  rw [inter_comm, dist_comm]
  exact h.2

lemma Road.symm {u v : ℂ} (h : Road m V C u v) : Road m V C v u := by
  obtain ⟨hu, hv, hr, h' | h'⟩ := h
  · exact ⟨hv, hu, rngAdj_symm hr, Or.inl ⟨h'.1.symm, by rw [dist_comm]; exact h'.2.1, h'.2.2.2,
      h'.2.2.1⟩⟩
  · exact ⟨hv, hu, rngAdj_symm hr, Or.inr ⟨by rw [dist_comm]; exact h'.1, h'.2.2, h'.2.1⟩⟩

lemma road_rev {u v : ℂ} (h : ReflTransGen (Road m V C) u v) : ReflTransGen (Road m V C) v u :=
  rtg_mono (fun _ _ h => h.symm) h.swap

/-- The squares next to `W` in one component of its complement are joined by roads. -/
lemma Setting.boundary_roads (h : Setting m V C) {β0 : ℤ × ℤ} (hβ0 : ¬ Nb C 3 β0) {u v : ℂ}
    (hu : u ∈ V) (hv : v ∈ V) (hu4 : Nb C 4 (big m u)) (hv4 : Nb C 4 (big m v))
    (huD : Joined {x | ¬ Nb C 3 x} β0 (big m u))
    (hvD : Joined {x | ¬ Nb C 3 x} β0 (big m v)) : ReflTransGen (Road m V C) u v := by
  set W : Set (ℤ × ℤ) := {x | Nb C 3 x} with hW
  set D : Set (ℤ × ℤ) := {x | Joined {x | ¬ Nb C 3 x} β0 x} with hD
  have hDW : ∀ x ∈ D, ¬ Nb C 3 x := by
    intro x hx
    induction hx with
    | refl => exact hβ0
    | tail _ hstep _ => exact hstep.2.1
  have hDconn : ∀ x ∈ D, Joined D β0 x := by
    intro x hx
    induction hx with
    | refl => exact ReflTransGen.refl
    | @tail y z hy hstep ih => exact ih.tail ⟨hy, hy.tail hstep, hstep.2.2⟩
  have hB : ∀ x ∈ D, Nb C 4 x → x ∈ {d ∈ D | ∃ c ∈ W, Near 1 d c} := by
    intro x hx h4
    obtain ⟨y, hxy, hy⟩ := Nb.pred (k := 3) h4
    exact ⟨hx, y, hy, hxy⟩
  have hcb := connected_boundary (C := W) (D := D) (fun a ha b hb => h.joined_W ha hb)
    (fun a ha b hb => (joined_symm (hDconn a ha)).trans (hDconn b hb))
    (Set.disjoint_left.2 fun x hxW hxD => hDW x hxD hxW)
    (fun a ha b hab hbW => ReflTransGen.tail ha ⟨hDW a ha, hbW, hab⟩)
    (hB _ huD hu4) (hB _ hvD hv4)
  have good : ∀ x ∈ {d ∈ D | ∃ c ∈ W, Near 1 d c}, x ∉ C ∧ Nb C 4 x ∧ Good m V x := by
    rintro x ⟨hx, c, hc, hxc⟩
    have h4 : Nb C 4 x := Nb.step (k := 3) hc hxc.symm
    have hxC : x ∉ C := fun hc => hDW x hx ⟨x, hc, near_refl _ _⟩
    exact ⟨hxC, h4, h.good hxC (h4.mono (by norm_num))⟩
  -- Lemma 2 gives roads
  have lem : ∀ x ∈ {d ∈ D | ∃ c ∈ W, Near 1 d c}, ∀ a b : ℂ, a ∈ V → b ∈ V →
      Near 1 x (big m a) → Near 1 x (big m b) → ReflTransGen (Road m V C) a b := by
    intro x hx a b ha hb hxa hxb
    obtain ⟨-, h4, hg⟩ := good x hx
    refine rtg_mono (fun c d hcd => ?_) (hg.joined h.pos h.locFin ha hb hxa hxb)
    obtain ⟨⟨hc, hd, hr, hlt⟩, n1, n2⟩ := hcd
    exact ⟨hc, hd, hr, Or.inr ⟨hlt.le, (h4.step n1).mono (by norm_num),
      (h4.step n2).mono (by norm_num)⟩⟩
  have walk : ∀ x, Joined {d ∈ D | ∃ c ∈ W, Near 1 d c} (big m u) x →
      x ∈ {d ∈ D | ∃ c ∈ W, Near 1 d c} ∧
        ∀ w ∈ V, big m w = x → ReflTransGen (Road m V C) u w := by
    intro x hx
    induction hx with
    | refl =>
      refine ⟨hB _ huD hu4, fun w hw hwx => lem _ (hB _ huD hu4) u w hu hw (near_refl _ _) ?_⟩
      rw [hwx]
      exact near_refl _ _
    | @tail y z _ hstep ih =>
      refine ⟨hstep.2.1, fun w hw hwz => ?_⟩
      obtain ⟨w0, hw0, hw0y⟩ := (good y hstep.1).2.2.exists_point h.pos
      refine (ih.2 w0 hw0 hw0y).trans (lem y hstep.1 w0 w hw0 hw ?_ ?_)
      · rw [hw0y]
        exact near_refl _ _
      · rw [hwz]
        exact hstep.2.2
  exact (walk _ hcb).2 v hv rfl

/-- From the nearest point, roads lead to the unbounded side of `W`. -/
lemma Setting.roads_out (h : Setting m V C) {s : ℂ} (hs : s ∈ pts m V C)
    (hs4 : Nb C 4 (big m s)) (hO : (outPts m V C).Nonempty) :
    ∃ g ∈ V, Nb C 4 (big m g) ∧ big m g ∈ Outer C ∧ ReflTransGen (Road m V C) s g := by
  obtain ⟨o, ho, hpath⟩ := exists_useful_path h.pts_finite (fun _ _ h => h.symm) h.adm_shortest
    (fun _ h => h.1) hO hs
  set Done : Prop := ∃ g ∈ V, Nb C 4 (big m g) ∧ big m g ∈ Outer C ∧
    ReflTransGen (Road m V C) s g with hDone
  set Inv : ℂ → Prop := fun u =>
    (Nb C 4 (big m u) → ReflTransGen (Road m V C) s u) ∧
    (¬ Nb C 4 (big m u) → ∃ g ∈ V, ReflTransGen (Road m V C) s g ∧ Nb C 4 (big m g) ∧
      ¬ Nb C 3 (big m g) ∧ Joined {x | ¬ Nb C 3 x} (big m g) (big m u)) with hInv
  -- on the unbounded side the invariant finishes the proof
  have finish : ∀ u ∈ V, big m u ∈ Outer C → Inv u → Done := by
    intro u hu huO hI
    by_cases h4 : Nb C 4 (big m u)
    · exact ⟨u, hu, h4, huO, hI.1 h4⟩
    · obtain ⟨g, hg, hr, g4, -, hj⟩ := hI.2 h4
      exact ⟨g, hg, g4, ReflTransGen.trans huO (joined_symm hj), hr⟩
  have main : ∀ u, ReflTransGen (Use m V C) s u → u ∈ pts m V C ∧ (Done ∨ Inv u) := by
    intro u hu
    induction hu with
    | refl =>
      exact ⟨hs, Or.inr ⟨fun _ => ReflTransGen.refl, fun hc => (hc hs4).elim⟩⟩
    | @tail u v _ huse ih =>
      obtain ⟨huX, hvX, hr⟩ := h.use_props huse
      refine ⟨hvX, ?_⟩
      rcases ih.2 with hd | hI
      · exact Or.inl hd
      by_cases huO : big m u ∈ Outer C
      · exact Or.inl (finish u huX.1 huO hI)
      right
      have hL := side_pos h.pos
      have h6 := six_le_side h.pos
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have near_of_short : dist u v ≤ 3 * m → Near 1 (big m u) (big m v) := by
        intro hsh
        refine near_idx hL ?_
        rw [Nat.cast_one, one_mul]
        linarith
      have ends : dist u u ≤ dist u v ∧ dist v v ≤ dist u v := by
        simp only [dist_self]
        exact ⟨dist_nonneg, dist_nonneg⟩
      have short_road : dist u v ≤ 3 * m → Nb C 10 (big m u) → Nb C 10 (big m v) →
          Road m V C u v := fun a b c => ⟨huX.1, hvX.1, hr, Or.inr ⟨a, b, c⟩⟩
      have huv : u ∈ segment ℝ u v := left_mem_segment ℝ u v
      have hvv : v ∈ segment ℝ u v := right_mem_segment ℝ u v
      by_cases hu4 : Nb C 4 (big m u)
      · have hru := hI.1 hu4
        have hlong1 : 3 * m < dist u v → Nb C 1 (big m u) := fun hlong =>
          h.long_avoid hr hlong ends.1 le_rfl hu4
        by_cases hv4 : Nb C 4 (big m v)
        · refine ⟨fun _ => ?_, fun hc => (hc hv4).elim⟩
          rcases le_or_gt (dist u v) (3 * m) with hsh | hlong
          · exact hru.tail (short_road hsh (hu4.mono (by norm_num)) (hv4.mono (by norm_num)))
          · have hu1 := hlong1 hlong
            exact hru.tail ⟨huX.1, hvX.1, hr, Or.inl ⟨huse, hlong, hu1,
              (h.long_segment hr hlong huv hvv hu1).1⟩⟩
        · refine ⟨fun hc => (hv4 hc).elim, fun _ => ?_⟩
          have hsh : dist u v ≤ 3 * m := by
            by_contra hlong
            rw [not_le] at hlong
            exact hv4 ((h.long_segment hr hlong huv hvv (hlong1 hlong)).1.mono (by norm_num))
          have hn := near_of_short hsh
          have hv3 : ¬ Nb C 3 (big m v) := fun h3 => hv4 (h3.mono (by norm_num))
          have hu3 : ¬ Nb C 3 (big m u) := fun h3 => hv4 (h3.step hn)
          exact ⟨u, huX.1, hru, hu4, hu3, ReflTransGen.single ⟨hu3, hv3, hn⟩⟩
      · obtain ⟨g, hg, hrg, g4, g3, hj⟩ := hI.2 hu4
        have hu3 : ¬ Nb C 3 (big m u) := fun h3 => hu4 (h3.mono (by norm_num))
        have far_of_long : 3 * m < dist u v → ∀ z ∈ segment ℝ u v, ¬ Nb C 1 (big m z) := by
          intro hlong z hz hz1
          exact hu4 ((h.long_segment hr hlong hz huv hz1).1.mono (by norm_num))
        by_cases hv4 : Nb C 4 (big m v)
        · have hsh : dist u v ≤ 3 * m := by
            by_contra hlong
            rw [not_le] at hlong
            exact far_of_long hlong v hvv
              (h.long_avoid hr hlong (dist_comm v u).le ends.2 hv4)
          have hn := near_of_short hsh
          have hv3 : ¬ Nb C 3 (big m v) := fun h3 => hu4 (h3.step hn.symm)
          refine ⟨fun _ => ?_, fun hc => (hc hv4).elim⟩
          exact hrg.trans (h.boundary_roads g3 hg hvX.1 g4 hv4 ReflTransGen.refl
            (hj.tail ⟨hu3, hv3, hn⟩))
        · refine ⟨fun hc => (hv4 hc).elim, fun _ => ⟨g, hg, hrg, g4, g3, hj.trans ?_⟩⟩
          rcases le_or_gt (dist u v) (3 * m) with hsh | hlong
          · exact ReflTransGen.single
              ⟨hu3, fun h3 => hv4 (h3.mono (by norm_num)), near_of_short hsh⟩
          · have hfar : ∀ i ∈ idx (side m) '' segment ℝ u v, ¬ Nb C 3 i := by
              rintro _ ⟨z, hz, rfl⟩ h3
              have hzuv : dist z u ≤ dist u v ∧ dist z v ≤ dist u v := by
                refine ⟨mem_closedBall.1 ((convex_closedBall u (dist u v)).segment_subset ?_ ?_ hz),
                  mem_closedBall.1 ((convex_closedBall v (dist u v)).segment_subset ?_ ?_ hz)⟩
                · exact mem_closedBall.2 ends.1
                · rw [mem_closedBall, dist_comm]
                · exact mem_closedBall.2 le_rfl
                · exact mem_closedBall.2 ends.2
              exact far_of_long hlong z hz
                (h.long_avoid hr hlong hzuv.1 hzuv.2 (h3.mono (by norm_num)))
            exact joined_mono (fun i hi => hfar i hi) (joined_of_convex hL (convex_segment u v) huv hvv)
  obtain ⟨hoX, hfin⟩ := main o hpath
  rcases hfin with hd | hI
  · exact hd
  · exact finish o hoX.1 ho.2 hI

/-- The points of the unbounded side of `W` are not empty. -/
lemma Setting.outPts_nonempty (h : Setting m V C) : (outPts m V C).Nonempty := by
  obtain ⟨c, hc, hmax⟩ := C.exists_max_image (fun c => c.1) h.nonempty
  set q : ℤ × ℤ := (c.1 + 4, c.2) with hq
  have hq4 : Nb C 4 q := ⟨c, hc, by simp [hq], by simp [hq]⟩
  have hqC : q ∉ C := fun hqC => by
    have := hmax q hqC
    simp only [hq] at this
    omega
  obtain ⟨v, hv, hvq⟩ := (h.good hqC (hq4.mono (by norm_num))).exists_point h.pos
  have far : ∀ x : ℤ × ℤ, c.1 + 4 ≤ x.1 → ¬ Nb C 3 x := by
    rintro x hx ⟨d, hd, h1, -⟩
    have := hmax d hd
    rw [abs_le] at h1
    push_cast at h1
    omega
  have h0 := rad_nonneg (C := C)
  have r := le_rad hc
  have r1 := (abs_le.1 r.1)
  set far1 : ℤ × ℤ := (2 * rad C + 8, c.2) with hf1
  have hfar1 : far1 ∈ Outer C := by
    refine far_mem_Outer (Or.inl ?_)
    have : (0 : ℤ) ≤ 2 * rad C + 8 := by omega
    simp only [hf1, abs_of_nonneg this]
    omega
  have p : Joined {x | ¬ Nb C 3 x} far1 q := by
    refine joined_rect _ _ fun y y1 _ _ _ => far y ?_
    simp only [hf1, hq] at y1
    omega
  have hqO : q ∈ Outer C := ReflTransGen.trans hfar1 p
  refine ⟨v, ⟨hv, Or.inr ?_⟩, ?_⟩
  · rw [hvq]
    exact hq4.mono (by norm_num)
  · rw [hvq]
    exact hqO

/-- The nearest point of a place in the cluster lies next to the cluster. -/
lemma Setting.nearest_near (h : Setting m V C) {y s : ℂ} (hy : big m y ∈ C)
    (hs : s ∈ nearest V y) : Nb C 3 (big m s) := by
  by_contra hcon
  have hL := side_pos h.pos
  have h6 := six_le_side h.pos
  have hm0 : (0 : ℝ) < m := by exact_mod_cast h.pos
  have hy0 : Nb C 0 (big m y) := ⟨_, hy, near_refl _ _⟩
  have hs0 : ¬ Nb C 0 (big m s) := by
    rintro ⟨c, hc, h1, h2⟩
    exact hcon ⟨c, hc, h1.trans (by norm_num), h2.trans (by norm_num)⟩
  obtain ⟨i, j, -, ⟨p, hp, rfl⟩, hij, hi, hj⟩ := joined_crossing
    (joined_of_convex hL (convex_segment y s) (left_mem_segment ℝ y s)
      (right_mem_segment ℝ y s)) (fun i => Nb C 0 i) hy0 hs0
  change ¬ Nb C 0 (big m p) at hj
  change Near 1 i (big m p) at hij
  have hpC : big m p ∉ C := fun hc => hj ⟨_, hc, near_refl _ _⟩
  have hp1 : Nb C 1 (big m p) := hi.step hij
  have hg := h.good hpC (hp1.mono (by norm_num))
  obtain ⟨w, hw, hwi⟩ := hg.full (idx m p) (by rw [← big_eq_up h.pos]; exact near_refl _ _)
  have hwp : dist w p < 3 * m := by
    refine (dist_lt_of_near hm0 (j := 0) (by rw [hwi]; exact near_refl _ _)).trans_le ?_
    push_cast
    linarith
  have hps : side m < dist p s := by
    by_contra hc
    rw [not_lt] at hc
    have : Near 1 (big m p) (big m s) := near_idx hL (by rw [Nat.cast_one, one_mul]; exact hc)
    exact hcon ((hp1.step this).mono (by norm_num))
  have hsplit : dist y p + dist p s = dist y s :=
    (mem_segment_iff_wbtw.1 hp).dist_add_dist
  have h1 := hs.2 w hw
  have h2 := dist_triangle y p w
  rw [dist_comm p w] at h2
  linarith

/-! ### Lengths -/

lemma pathLength_eq_zip : ∀ l : List ℂ,
    pathLength l = ((l.zip l.tail).map fun p => dist p.1 p.2).sum
  | [] => by simp [pathLength]
  | [_] => by simp [pathLength]
  | a :: b :: l => by
    have := pathLength_eq_zip (b :: l)
    simp only [pathLength, List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
    rw [this, List.tail_cons]

lemma zip_tail_props {R : ℂ → ℂ → Prop} : ∀ l : List ℂ, l.IsChain R → l.Nodup →
    (∀ p ∈ l.zip l.tail, R p.1 p.2 ∧ p.1 ∈ l ∧ p.2 ∈ l) ∧
      (l.zip l.tail).Pairwise fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: l, hc, hn => by
    rw [List.isChain_cons_cons] at hc
    rw [List.nodup_cons] at hn
    obtain ⟨ih1, ih2⟩ := zip_tail_props (b :: l) hc.2 hn.2
    simp only [List.tail_cons, List.zip_cons_cons] at ih1 ih2 ⊢
    refine ⟨fun p hp => ?_, List.pairwise_cons.2 ⟨fun q hq => ?_, ih2⟩⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨hc.1, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
      · obtain ⟨h1, h2, h3⟩ := ih1 p hp
        exact ⟨h1, List.mem_cons_of_mem _ h2, List.mem_cons_of_mem _ h3⟩
    · obtain ⟨-, h2, h3⟩ := ih1 q hq
      exact ⟨fun e => hn.1 (by dsimp only at e; rw [e]; exact h2),
        fun e => hn.1 (by dsimp only at e; rw [e]; exact h3)⟩

/-- The disc used to measure a long road. -/
noncomputable def disc (p : ℂ × ℂ) : Set ℂ := ball ((p.1 + p.2) / 2) (dist p.1 p.2 / 6)

/-- The squares around the cluster. -/
def around (C : Finset (ℤ × ℤ)) (k : ℕ) : Finset (ℤ × ℤ) := C.biUnion (box k)

lemma mem_around {k : ℕ} {b : ℤ × ℤ} : b ∈ around C k ↔ Nb C k b := by
  simp only [around, Finset.mem_biUnion, mem_box, Nb]

lemma card_around (k : ℕ) : (around C k).card ≤ C.card * (2 * k + 1) ^ 2 :=
  Finset.card_biUnion_le.trans (by
    simp only [card_box, Finset.sum_const, smul_eq_mul, le_refl])

lemma volume_block (hm : 0 < m) (b : ℤ × ℤ) :
    volume {p | big m p = b} ≤ ENNReal.ofReal (side m) ^ 2 := by
  have hL := side_pos hm
  set I : ℤ → Set ℝ := fun k => Ico (side m * k) (side m * (k + 1)) with hI
  have hsub : {p | big m p = b} ⊆ Complex.measurableEquivRealProd ⁻¹' (I b.1 ×ˢ I b.2) := by
    intro p hp
    have key : ∀ (x : ℝ) (k : ℤ), ⌊x / side m⌋ = k → x ∈ I k := by
      intro x k hk
      rw [Int.floor_eq_iff, le_div_iff₀ hL, div_lt_iff₀ hL] at hk
      exact ⟨by rw [mul_comm]; exact hk.1, by rw [mul_comm]; exact hk.2⟩
    exact ⟨key _ _ (congrArg Prod.fst hp), key _ _ (congrArg Prod.snd hp)⟩
  refine (measure_mono hsub).trans (le_of_eq ?_)
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, sq]
  congr 2 <;> ring

/-- The disc of a long road lies in squares near the cluster. -/
lemma Setting.disc_subset (h : Setting m V C) {a b : ℂ} (hr : rngAdj V a b)
    (hlong : 3 * m < dist a b) (ha : Nb C 1 (big m a)) (hb : Nb C 1 (big m b)) :
    disc (a, b) ⊆ ⋃ β ∈ around C 19, {p | big m p = β} := by
  intro p hp
  refine mem_iUnion₂.2 ⟨big m p, mem_around.2 ?_, rfl⟩
  have hL := side_pos h.pos
  set d := dist a b with hd
  have hd0 : 0 ≤ d := dist_nonneg
  have hmid : dist ((a + b) / 2) a = d / 2 ∧ dist ((a + b) / 2) b = d / 2 := by
    constructor
    · rw [hd, dist_eq_norm, dist_eq_norm, show (a + b) / 2 - a = (b - a) / 2 by ring, norm_div,
        norm_sub_rev]
      norm_num
    · rw [hd, dist_eq_norm, dist_eq_norm, show (a + b) / 2 - b = (a - b) / 2 by ring, norm_div]
      norm_num
  have hpm : dist p ((a + b) / 2) < d / 6 := hp
  have hpa : dist p a ≤ 2 / 3 * d := by
    have := dist_triangle p ((a + b) / 2) a
    linarith [hmid.1]
  have hpb : dist p b ≤ 2 / 3 * d := by
    have := dist_triangle p ((a + b) / 2) b
    linarith [hmid.2]
  rcases le_or_gt d (20 * side m) with hsmall | hbig
  · have : Near 14 (big m a) (big m p) := by
      refine near_idx hL ?_
      rw [dist_comm]
      push_cast
      linarith
    exact (ha.step this).mono (by norm_num)
  · set Λ : Set ℂ := closedBall a (d - 2 * side m) ∩ closedBall b (d - 2 * side m) with hΛ
    have hΛc : Convex ℝ Λ := (convex_closedBall _ _).inter (convex_closedBall _ _)
    have hpΛ : p ∈ Λ := ⟨mem_closedBall.2 (by linarith), mem_closedBall.2 (by linarith)⟩
    have hbad : ∀ z ∈ Λ, ¬ Good m V (big m z) := by
      intro z hz hg
      obtain ⟨v, hv, hvi⟩ := hg.full (idx m z)
        (by rw [← big_eq_up h.pos]; exact near_refl _ _)
      have hvz : big m v = big m z := by rw [big_eq_up h.pos, big_eq_up h.pos, hvi]
      have hdist : dist v z < 2 * side m := by
        refine (dist_lt_of_near hL (j := 0) (z := v) (w := z)
          (by change Near 0 (big m v) (big m z); rw [hvz]; exact near_refl _ _)).trans_le ?_
        push_cast
        linarith
      refine Set.disjoint_left.1 hr.2 ⟨mem_ball.2 ?_, mem_ball.2 ?_⟩ hv
      · have := dist_triangle v z a
        have h1 : dist z a ≤ d - 2 * side m := mem_closedBall.1 hz.1
        linarith
      · have := dist_triangle v z b
        have h1 : dist z b ≤ d - 2 * side m := mem_closedBall.1 hz.2
        linarith
    -- a point of `Λ` near `b`
    set t : ℝ := 3 * side m / d with ht
    have hdpos : 0 < d := by linarith
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hdpos]; linarith
    set p0 := AffineMap.lineMap b a t with hp0
    have h0b : dist p0 b = 3 * side m := by
      rw [hp0, dist_lineMap_left, Real.norm_of_nonneg ht0, dist_comm b a, ← hd, ht,
        div_mul_cancel₀ _ hdpos.ne']
    have h0a : dist p0 a = d - 3 * side m := by
      rw [hp0, dist_lineMap_right, Real.norm_of_nonneg (by linarith), dist_comm b a, ← hd, sub_mul,
        one_mul, ht, div_mul_cancel₀ _ hdpos.ne']
    have hp0Λ : p0 ∈ Λ := ⟨mem_closedBall.2 (by rw [h0a]; linarith),
      mem_closedBall.2 (by rw [h0b]; linarith)⟩
    have hp0C : big m p0 ∈ C := by
      have hn : Near 3 (big m b) (big m p0) := by
        refine near_idx hL ?_
        rw [dist_comm, h0b]
        push_cast
        linarith
      have h4 : Nb C 5 (big m p0) := (hb.step hn).mono (by norm_num)
      obtain ⟨c, hc, hcn⟩ := h4
      exact h.closed c hc _ hcn (hbad p0 hp0Λ)
    have : big m p ∈ C := by
      refine joined_induction (joined_of_convex hL hΛc hp0Λ hpΛ) (fun i => i ∈ C) hp0C ?_
      rintro i j - ⟨z, hz, rfl⟩ hij hi
      refine h.closed i hi _ ?_ (hbad z hz)
      exact ⟨hij.1.trans (by norm_num), hij.2.trans (by norm_num)⟩
    exact ⟨_, this, near_refl _ _⟩

/-- **The total length of long roads with disjoint discs is at most the area.** -/
lemma Setting.sum_sq_le (h : Setting m V C) (F : List (ℂ × ℂ))
    (hF : ∀ p ∈ F, rngAdj V p.1 p.2 ∧ 3 * m < dist p.1 p.2 ∧ Nb C 1 (big m p.1) ∧
      Nb C 1 (big m p.2))
    (hn : F.Nodup) (hd : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → Disjoint (disc p) (disc q)) :
    (F.map fun p => dist p.1 p.2 ^ 2).sum ≤ 36 * (C.card * 1521) * side m ^ 2 := by
  have hL := side_pos h.pos
  set S := F.toFinset with hS
  have hsum : (F.map fun p => dist p.1 p.2 ^ 2).sum = ∑ p ∈ S, dist p.1 p.2 ^ 2 := by
    rw [hS, List.sum_toFinset _ hn]
  have hvol : ∑ p ∈ S, volume (disc p) ≤ (around C 19).card • ENNReal.ofReal (side m) ^ 2 := by
    rw [← measure_biUnion_finset (s := S) (f := disc)
      (fun p hp q hq hpq => hd p (List.mem_toFinset.1 hp) q (List.mem_toFinset.1 hq) hpq)
      fun p _ => measurableSet_ball]
    have hsub : (⋃ p ∈ S, disc p) ⊆ ⋃ β ∈ around C 19, {z | big m z = β} := by
      refine iUnion₂_subset fun p hp => ?_
      obtain ⟨h1, h2, h3, h4⟩ := hF p (List.mem_toFinset.1 hp)
      exact h.disc_subset h1 h2 h3 h4
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    exact Finset.sum_le_card_nsmul _ _ _ fun β _ => volume_block h.pos β
  have hdisc : ∀ p ∈ S, ENNReal.ofReal (dist p.1 p.2 ^ 2 / 36) ≤ volume (disc p) := by
    intro p _
    rw [disc, Complex.volume_ball, ← ENNReal.ofReal_pow (by positivity)]
    have e : (dist p.1 p.2 / 6) ^ 2 = dist p.1 p.2 ^ 2 / 36 := by ring
    rw [e]
    refine le_mul_of_one_le_right zero_le ?_
    rw [ENNReal.one_le_coe_iff, ← NNReal.coe_le_coe, NNReal.coe_real_pi, NNReal.coe_one]
    linarith [Real.pi_gt_three]
  have hcard : (around C 19).card ≤ C.card * 1521 := card_around 19
  have key : ENNReal.ofReal (∑ p ∈ S, dist p.1 p.2 ^ 2 / 36)
      ≤ ENNReal.ofReal ((C.card * 1521 : ℕ) * side m ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun p _ => by positivity,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow hL.le]
    refine (Finset.sum_le_sum hdisc).trans (hvol.trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_left (by exact_mod_cast hcard) _
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity), ← Finset.sum_div] at key
  push_cast at key
  rw [hsum]
  linarith

/-- The points near the cluster. -/
def nearPts (m : ℕ) (V : Set ℂ) (C : Finset (ℤ × ℤ)) : Set ℂ := {u | u ∈ V ∧ Nb C 20 (big m u)}

lemma Setting.nearPts_finite (h : Setting m V C) : (nearPts m V C).Finite :=
  finite_of_blocks h.pos h.locFin 20 C _ fun _ hu => hu

/-- The constant of the deterministic bound. -/
noncomputable def lenConst (m : ℕ) : ℝ := 3 * m + 1 + 27378 * side m ^ 2

/-- The length of a path of roads without repeated points. -/
lemma Setting.pathLength_le (h : Setting m V C) {l : List ℂ} (hc : l.IsChain (Road m V C))
    (hn : l.Nodup) :
    pathLength l ≤ lenConst m * ((C.card : ℝ) + ((nearPts m V C).ncard : ℝ)) := by
  classical
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hL := side_pos h.pos
  have hK : 0 ≤ lenConst m := by unfold lenConst; positivity
  obtain ⟨hR, hP⟩ := zip_tail_props l hc hn
  set Z := l.zip l.tail with hZ
  -- the number of steps
  have hsteps : Z.length ≤ (nearPts m V C).ncard := by
    rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩
    · simp [hZ]
    · simp [hZ]
    have hall : ∀ v ∈ a :: b :: r, v ∈ nearPts m V C := by
      have mem : ∀ u v, Road m V C u v → u ∈ nearPts m V C ∧ v ∈ nearPts m V C := by
        rintro u v ⟨hu, hv, -, h' | h'⟩
        · exact ⟨⟨hu, h'.2.2.1.mono (by norm_num)⟩, ⟨hv, h'.2.2.2.mono (by norm_num)⟩⟩
        · exact ⟨⟨hu, h'.2.1.mono (by norm_num)⟩, ⟨hv, h'.2.2.mono (by norm_num)⟩⟩
      have : ∀ (x y : ℂ) (t : List ℂ), (x :: y :: t).IsChain (Road m V C) →
          ∀ v ∈ x :: y :: t, v ∈ nearPts m V C := by
        intro x y t
        induction t generalizing x y with
        | nil =>
          intro hc v hv
          rw [List.isChain_cons_cons] at hc
          rcases List.mem_cons.1 hv with rfl | hv
          · exact (mem _ _ hc.1).1
          · rw [List.mem_singleton.1 hv]
            exact (mem _ _ hc.1).2
        | cons z t ih =>
          intro hc v hv
          rw [List.isChain_cons_cons] at hc
          rcases List.mem_cons.1 hv with rfl | hv
          · exact (mem _ _ hc.1).1
          · exact ih y z hc.2 v hv
      exact this a b r hc
    have h1 : (a :: b :: r).length ≤ (nearPts m V C).ncard := by
      rw [← List.toFinset_card_of_nodup hn, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (fun v hv => hall v (List.mem_toFinset.1 hv)) h.nearPts_finite
    refine le_trans ?_ h1
    simp [hZ]
  set long : ℂ × ℂ → Bool := fun p => decide (3 * m < dist p.1 p.2 ∧ Nb C 1 (big m p.1) ∧
    Nb C 1 (big m p.2) ∧ Use m V C p.1 p.2) with hlong
  set F := Z.filter long with hF
  have hFmem : ∀ p ∈ F, p ∈ Z ∧ 3 * m < dist p.1 p.2 ∧ Nb C 1 (big m p.1) ∧
      Nb C 1 (big m p.2) ∧ Use m V C p.1 p.2 := by
    intro p hp
    rw [hF, List.mem_filter] at hp
    exact ⟨hp.1, of_decide_eq_true hp.2⟩
  -- every step is short, or its length is counted in `F`
  have hbound : ∀ (T : List (ℂ × ℂ)), (∀ p ∈ T, p ∈ Z) →
      (T.map fun p => dist p.1 p.2).sum
        ≤ 3 * m * T.length + ((T.filter long).map fun p => dist p.1 p.2).sum := by
    intro T
    induction T with
    | nil => simp
    | cons p T ih =>
      intro hT
      have ih' := ih fun q hq => hT q (List.mem_cons_of_mem _ hq)
      have hp := (hR p (hT p List.mem_cons_self)).1
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
      push_cast
      by_cases hpl : long p = true
      · rw [if_pos hpl, List.map_cons, List.sum_cons]
        linarith
      · rw [if_neg hpl]
        have hsh : dist p.1 p.2 ≤ 3 * m := by
          obtain ⟨-, -, -, h' | h'⟩ := hp
          · exact (hpl (decide_eq_true ⟨h'.2.1, h'.2.2.1, h'.2.2.2, h'.1⟩)).elim
          · exact h'.1
        linarith
  have hFsq : (F.map fun p => dist p.1 p.2 ^ 2).sum ≤ 36 * (C.card * 1521) * side m ^ 2 := by
    have hFP : F.Pairwise fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2 := hP.sublist List.filter_sublist
    have hFn : F.Nodup := hFP.imp fun h e => h.1 (by rw [e])
    refine h.sum_sq_le F (fun p hp => ?_) hFn ?_
    · obtain ⟨-, h1, h2, h3, h4⟩ := hFmem p hp
      exact ⟨(h.use_props h4).2.2, h1, h2, h3⟩
    have hdiff : F.Pairwise fun p q => Disjoint (disc p) (disc q) := by
      refine hFP.imp_of_mem fun {p q} hp hq hpq => ?_
      obtain ⟨-, -, -, -, up⟩ := hFmem p hp
      obtain ⟨-, -, -, -, uq⟩ := hFmem q hq
      obtain ⟨pa, pb, pr⟩ := h.use_props up
      obtain ⟨qa, qb, qr⟩ := h.use_props uq
      have hne : dist p.1 p.2 ≠ dist q.1 q.2 := by
        intro e
        rcases h.dists _ pa.1 _ pb.1 _ qa.1 _ qb.1 pr.1 qr.1 e with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hpq.1 h1
        · exact hpq.2 h1
      -- the shorter pair stays away from the middle of the longer one
      have key : ∀ (a b u v : ℂ), Use m V C a b → Use m V C u v → dist u v < dist a b →
          Disjoint (disc (a, b)) (disc (u, v)) := by
        intro a b u v hab huv hlt
        obtain ⟨hu, hv, -⟩ := h.use_props huv
        have hadm : Adm m C u v := by
          rcases huv with o | o
          · exact o.adm
          · exact o.adm.symm
        have far : ∀ a b : ℂ, Oriented (pts m V C) (outPts m V C) (Adm m C) a b →
            dist u v < dist a b →
            (Real.sqrt 3 - 1) / 2 * dist a b ≤ dist ((a + b) / 2) ((u + v) / 2) :=
          fun a b o hlt => o.midpoint_far h.pts_finite (fun _ _ h => h.symm) h.adm_shortest
            hu hv hadm hlt
        have hfar : (Real.sqrt 3 - 1) / 2 * dist a b ≤ dist ((a + b) / 2) ((u + v) / 2) := by
          rcases hab with o | o
          · exact far a b o hlt
          · have := far b a o (by rwa [dist_comm b a])
            rwa [dist_comm b a, add_comm b a] at this
        have h3 : (5 / 3 : ℝ) ≤ Real.sqrt 3 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]
          norm_num
        refine ball_disjoint_ball ?_
        have h1 : 1 / 3 * dist a b ≤ (Real.sqrt 3 - 1) / 2 * dist a b :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        dsimp only
        linarith
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (key q.1 q.2 p.1 p.2 uq up hlt).symm
      · exact key p.1 p.2 q.1 q.2 up uq hlt
    intro p hp q hq hpq
    have : Std.Symm fun p q : ℂ × ℂ => Disjoint (disc p) (disc q) := ⟨fun _ _ h => h.symm⟩
    exact hdiff.forall hp hq hpq
  have hFlen : F.length ≤ Z.length := List.length_filter_le _ _
  have hFsum : (F.map fun p => dist p.1 p.2).sum
      ≤ F.length + (F.map fun p => dist p.1 p.2 ^ 2).sum / 2 := by
    have : ∀ T : List (ℂ × ℂ), (T.map fun p => dist p.1 p.2).sum
        ≤ T.length + (T.map fun p => dist p.1 p.2 ^ 2).sum / 2 := by
      intro T
      induction T with
      | nil => simp
      | cons p T ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        push_cast
        nlinarith [sq_nonneg (dist p.1 p.2 - 1)]
    exact this F
  have h1 := hbound Z fun p hp => hp
  rw [← hF] at h1
  rw [pathLength_eq_zip, ← hZ]
  have hZN : (Z.length : ℝ) ≤ (nearPts m V C).ncard := by exact_mod_cast hsteps
  have hFN : (F.length : ℝ) ≤ (nearPts m V C).ncard := by exact_mod_cast hFlen.trans hsteps
  set N : ℝ := ((nearPts m V C).ncard : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set c : ℝ := (C.card : ℝ) with hc'
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have h2 : 3 * m * (Z.length : ℝ) ≤ 3 * m * N := mul_le_mul_of_nonneg_left hZN (by positivity)
  have h3 : 3 * (m : ℝ) * N + N + 27378 * side m ^ 2 * c ≤ lenConst m * (c + N) := by
    unfold lenConst
    have : 0 ≤ (3 * (m : ℝ) + 1) * c + 27378 * side m ^ 2 * N := by positivity
    nlinarith
  linarith

/-- **The deterministic bound.** -/
theorem Setting.exists_route (h : Setting m V C) {y z : ℂ} (hy : big m y ∈ C)
    (hz : big m z ∈ C) (hne : V.Nonempty) :
    ∃ l : List ℂ, (∀ v ∈ l, v ∈ V) ∧ l.IsChain (rngAdj V) ∧
      (∃ s ∈ nearest V y, l.head? = some s) ∧ (∃ t ∈ nearest V z, l.getLast? = some t) ∧
      pathLength l ≤ lenConst m * ((C.card : ℝ) + ((nearPts m V C).ncard : ℝ)) := by
  obtain ⟨s, hs⟩ := nonempty_nearest h.locFin hne y
  obtain ⟨t, ht⟩ := nonempty_nearest h.locFin hne z
  have reach : ∀ y s : ℂ, big m y ∈ C → s ∈ nearest V y →
      ∃ g ∈ V, Nb C 4 (big m g) ∧ big m g ∈ Outer C ∧ ReflTransGen (Road m V C) s g := by
    intro y s hy hs
    have h3 := h.nearest_near hy hs
    refine h.roads_out ⟨hs.1, Or.inr (h3.mono (by norm_num))⟩ (h3.mono (by norm_num))
      h.outPts_nonempty
  obtain ⟨g, hg, g4, gO, hsg⟩ := reach y s hy hs
  obtain ⟨g', hg', g4', gO', htg⟩ := reach z t hz ht
  have hfar : ¬ Nb C 3 (farSq C) := not_Nb_of_far (Or.inl (by simp [farSq]))
  have hst : ReflTransGen (Road m V C) s t :=
    hsg.trans ((h.boundary_roads hfar hg hg' g4 g4' gO gO').trans (road_rev htg))
  obtain ⟨l, hlc, hlh, hlg⟩ : ∃ l : List ℂ, l.IsChain (Road m V C) ∧ l.head? = some s ∧
      l.getLast? = some t := by
    obtain ⟨l, hc, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen hst
    exact ⟨s :: l, hc, rfl, by rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hlast]⟩
  obtain ⟨k, hkc, hkn, hkh, hkg, hksub, -⟩ := exists_nodup_chain l hlc
  have hsV : ∀ v ∈ k, v ∈ V := by
    intro v hv
    have : ∀ (r : List ℂ) (a : ℂ), (a :: r).IsChain (Road m V C) → a ∈ V →
        ∀ v ∈ a :: r, v ∈ V := by
      intro r
      induction r with
      | nil =>
        intro a _ ha v hv
        rwa [List.mem_singleton.1 hv]
      | cons b r ih =>
        intro a hc ha v hv
        rw [List.isChain_cons_cons] at hc
        rcases List.mem_cons.1 hv with rfl | hv
        · exact ha
        · exact ih b hc.2 hc.1.2.1 v hv
    cases k with
    | nil => simp at hv
    | cons a r =>
      rw [hlh] at hkh
      simp only [List.head?_cons, Option.some.injEq] at hkh
      exact this r a hkc (hkh ▸ hs.1) v hv
  exact ⟨k, hsV, hkc.imp fun _ _ h => h.2.2.1, ⟨s, hs, hkh.trans hlh⟩, ⟨t, ht, hkg.trans hlg⟩,
    h.pathLength_le hkc hkn⟩

end Linear
end ProximityRoutesKPZ
