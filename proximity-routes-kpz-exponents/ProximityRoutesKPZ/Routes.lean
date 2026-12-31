/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Geometry

/-!
# Routes

A route is at least as long as the distance between its ends. In a finite set of points the relative
neighbourhood graph, hence every network covered, joins any two points.
-/

@[expose] public section

set_option autoImplicit false

open Metric Set Relation

namespace ProximityRoutesKPZ

lemma pathLength_nonneg : ∀ l : List ℂ, 0 ≤ pathLength l
  | [] => by simp [pathLength]
  | [_] => by simp [pathLength]
  | x :: y :: l => by
    rw [pathLength]
    exact add_nonneg dist_nonneg (pathLength_nonneg (y :: l))

lemma dist_le_pathLength : ∀ (l : List ℂ) (x y : ℂ), l.head? = some x → l.getLast? = some y →
    dist x y ≤ pathLength l
  | [], _, _, h, _ => by simp at h
  | [a], x, y, h, h' => by
    simp only [List.head?_cons, Option.some.injEq] at h
    simp only [List.getLast?_singleton, Option.some.injEq] at h'
    subst h h'
    simp [pathLength]
  | a :: b :: l, x, y, h, h' => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    have ih := dist_le_pathLength (b :: l) b y rfl (by simpa [List.getLast?_cons_cons] using h')
    rw [pathLength]
    exact (dist_triangle a b y).trans (add_le_add le_rfl ih)

lemma routeDist_nonneg (E : Set ℂ → ℂ → ℂ → Prop) (V s t : Set ℂ) : 0 ≤ routeDist E V s t :=
  Real.sInf_nonneg (by rintro _ ⟨l, _, rfl⟩; exact pathLength_nonneg l)

/-- If some route exists, the shortest length is at least the distance between the ends. -/
lemma le_routeDist {E : Set ℂ → ℂ → ℂ → Prop} {V s t : Set ℂ} {d : ℝ}
    (hne : ∃ l, Connects E V s t l) (h : ∀ x ∈ s, ∀ y ∈ t, d ≤ dist x y) :
    d ≤ routeDist E V s t := by
  obtain ⟨l₀, hl₀⟩ := hne
  refine le_csInf ⟨_, l₀, hl₀, rfl⟩ ?_
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨x, hx, hx'⟩ := hl.head
  obtain ⟨y, hy, hy'⟩ := hl.last
  exact (h x hx y hy).trans (dist_le_pathLength l x y hx' hy')

/-- **The relative neighbourhood graph on a finite set is connected.** -/
theorem rng_reachable {V : Set ℂ} (hV : V.Finite) {x y : ℂ} (hx : x ∈ V) (hy : y ∈ V) :
    ReflTransGen (fun a b => a ∈ V ∧ b ∈ V ∧ rngAdj V a b) x y := by
  classical
  set R := fun a b => a ∈ V ∧ b ∈ V ∧ rngAdj V a b with hR
  by_contra hcon
  set bad : Set (ℂ × ℂ) := {q | q.1 ∈ V ∧ q.2 ∈ V ∧ ¬ ReflTransGen R q.1 q.2} with hbad
  have hfin : bad.Finite := (hV.prod hV).subset fun q hq => ⟨hq.1, hq.2.1⟩
  obtain ⟨q, hq, hmin⟩ := hfin.exists_minimalFor (fun q => dist q.1 q.2) bad ⟨(x, y), hx, hy, hcon⟩
  obtain ⟨ha, hb, hab⟩ := hq
  have hne : q.1 ≠ q.2 := fun h => hab (h ▸ ReflTransGen.refl)
  have hshort : ∀ a ∈ V, ∀ b ∈ V, dist a b < dist q.1 q.2 → ReflTransGen R a b := by
    intro a ha' b hb' hlt
    by_contra h
    have hm : (a, b) ∈ bad := ⟨ha', hb', h⟩
    exact absurd (hmin hm hlt.le) (not_le.2 hlt)
  by_cases hadj : rngAdj V q.1 q.2
  · exact hab (ReflTransGen.single ⟨ha, hb, hadj⟩)
  · have : ¬ Disjoint (ball q.1 (dist q.1 q.2) ∩ ball q.2 (dist q.1 q.2)) V :=
      fun h => hadj ⟨hne, h⟩
    obtain ⟨p, ⟨hp1, hp2⟩, hpV⟩ := not_disjoint_iff.1 this
    rw [mem_ball] at hp1 hp2
    exact hab ((hshort _ ha p hpV (by rwa [dist_comm])).trans (hshort p hpV _ hb hp2))

lemma exists_route_of_reflTransGen {E : Set ℂ → ℂ → ℂ → Prop} {V : Set ℂ} {x y : ℂ} (hx : x ∈ V)
    (h : ReflTransGen (fun a b => a ∈ V ∧ b ∈ V ∧ E V a b) x y) :
    ∃ l, Connects E V {x} {y} l := by
  obtain ⟨l, hc, hl⟩ := List.exists_isChain_cons_of_relationReflTransGen h
  have hmem : ∀ v ∈ x :: l, v ∈ V := by
    have key : ∀ (l : List ℂ) (a : ℂ), a ∈ V →
        (a :: l).IsChain (fun a b => a ∈ V ∧ b ∈ V ∧ E V a b) → ∀ v ∈ a :: l, v ∈ V := by
      intro l
      induction l with
      | nil => intro a ha _ v hv; rw [List.mem_singleton] at hv; exact hv ▸ ha
      | cons b l ih =>
        intro a ha hc v hv
        rw [List.isChain_cons_cons] at hc
        rcases List.mem_cons.1 hv with rfl | hv
        · exact ha
        · exact ih b hc.1.2.1 hc.2 v hv
    exact key l x hx hc
  refine ⟨x :: l, hmem, hc.imp fun _ _ h => h.2.2, ⟨x, rfl, rfl⟩, ⟨y, rfl, ?_⟩⟩
  rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x l), hl]

/-- Every network covered joins any two points of a finite set. -/
theorem exists_route_of_finite {E : Set ℂ → ℂ → ℂ → Prop} (hE : IsNetworkRule E) {V : Set ℂ}
    (hV : V.Finite) {x y : ℂ} (hx : x ∈ V) (hy : y ∈ V) : ∃ l, Connects E V {x} {y} l :=
  exists_route_of_reflTransGen hx <|
    ReflTransGen.mono (fun _ _ h => ⟨h.1, h.2.1, hE.of_rngAdj h.2.2⟩) _ _ (rng_reachable hV hx hy)

end ProximityRoutesKPZ
