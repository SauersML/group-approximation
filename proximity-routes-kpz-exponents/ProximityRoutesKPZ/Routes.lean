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

lemma dist_le_pathLength_of_mem : ∀ (l : List ℂ) (x v : ℂ), l.head? = some x → v ∈ l →
    dist x v ≤ pathLength l
  | [], _, _, h, _ => by simp at h
  | [a], x, v, h, hv => by
    simp only [List.head?_cons, Option.some.injEq] at h
    rw [List.mem_singleton] at hv
    subst h hv
    simp [pathLength]
  | a :: b :: l, x, v, h, hv => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    rw [pathLength]
    rcases List.mem_cons.1 hv with rfl | hv
    · rw [dist_self]
      exact add_nonneg dist_nonneg (pathLength_nonneg _)
    · have ih := dist_le_pathLength_of_mem (b :: l) b v rfl hv
      exact (dist_triangle a b v).trans (add_le_add le_rfl ih)

lemma pathLength_suffix_le : ∀ (p r : List ℂ), pathLength r ≤ pathLength (p ++ r)
  | [], _ => le_rfl
  | a :: p, r => by
    refine (pathLength_suffix_le p r).trans ?_
    rw [List.cons_append]
    cases h : p ++ r with
    | nil => simp [pathLength]
    | cons b m =>
      rw [pathLength]
      exact le_add_of_nonneg_left dist_nonneg

/-- Cutting out the loops of a chain keeps the ends and does not make it longer. -/
lemma exists_nodup_chain {R : ℂ → ℂ → Prop} : ∀ l : List ℂ, l.IsChain R →
    ∃ m : List ℂ, m.IsChain R ∧ m.Nodup ∧ m.head? = l.head? ∧ m.getLast? = l.getLast? ∧
      (∀ v ∈ m, v ∈ l) ∧ pathLength m ≤ pathLength l
  | [], h => ⟨[], h, List.nodup_nil, rfl, rfl, fun _ h => h, le_rfl⟩
  | [a], h => ⟨[a], h, List.nodup_singleton a, rfl, rfl, fun _ h => h, le_rfl⟩
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨m, hc, hn, hh, hl, hs, hlen⟩ := exists_nodup_chain (b :: l) h.2
    have hlast : (a :: b :: l).getLast? = m.getLast? := by
      rw [List.getLast?_cons_cons, hl]
    have hplen : pathLength (b :: l) ≤ pathLength (a :: b :: l) :=
      pathLength_suffix_le [a] (b :: l)
    by_cases ha : a ∈ m
    · obtain ⟨p, r, rfl⟩ := List.append_of_mem ha
      refine ⟨a :: r, (List.isChain_split.1 hc).2, hn.sublist (List.sublist_append_right _ _), rfl,
        ?_, fun v hv => List.mem_cons_of_mem _ (hs v (List.mem_append_right _ hv)),
        (pathLength_suffix_le p _).trans (hlen.trans hplen)⟩
      rw [hlast, List.getLast?_append_cons]
    · cases m with
      | nil => simp at hh
      | cons c m =>
        obtain rfl : c = b := by simpa using hh
        refine ⟨a :: c :: m, List.isChain_cons_cons.2 ⟨h.1, hc⟩, List.nodup_cons.2 ⟨ha, hn⟩, rfl,
          ?_, ?_, ?_⟩
        · rw [List.getLast?_cons_cons, hlast]
        · intro v hv
          rcases List.mem_cons.1 hv with rfl | hv
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hs v hv)
        · rw [pathLength, pathLength]
          exact add_le_add le_rfl hlen

lemma finite_lists {W : Set ℂ} (hW : W.Finite) (n : ℕ) :
    {l : List ℂ | l.length ≤ n ∧ ∀ v ∈ l, v ∈ W}.Finite := by
  induction n with
  | zero =>
    refine (finite_singleton []).subset fun l hl => ?_
    exact List.length_eq_zero_iff.1 (Nat.le_zero.1 hl.1)
  | succ n ih =>
    refine ((finite_singleton []).union (hW.image2 List.cons ih)).subset fun l hl => ?_
    cases l with
    | nil => exact Or.inl rfl
    | cons a l =>
      refine Or.inr ⟨a, hl.2 a List.mem_cons_self, l, ⟨?_, ?_⟩, rfl⟩
      · exact Nat.le_of_succ_le_succ hl.1
      · exact fun v hv => hl.2 v (List.mem_cons_of_mem _ hv)

lemma finite_nodup_lists {W : Set ℂ} (hW : W.Finite) :
    {l : List ℂ | l.Nodup ∧ ∀ v ∈ l, v ∈ W}.Finite := by
  classical
  refine (finite_lists hW hW.toFinset.card).subset fun l hl => ⟨?_, hl.2⟩
  rw [← List.toFinset_card_of_nodup hl.1]
  refine Finset.card_le_card fun v hv => ?_
  exact hW.mem_toFinset.2 (hl.2 v (List.mem_toFinset.1 hv))

/-- **A shortest route exists** as soon as some route does, if `V` has finitely many points in every
disc and there are finitely many possible starting points. -/
theorem exists_shortest {E : Set ℂ → ℂ → ℂ → Prop} {V s t : Set ℂ}
    (hV : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite) (hs : s.Finite) (hne : ∃ l, Connects E V s t l) :
    ∃ l, Connects E V s t l ∧ pathLength l = routeDist E V s t := by
  have short : ∀ l, Connects E V s t l →
      ∃ m, Connects E V s t m ∧ m.Nodup ∧ pathLength m ≤ pathLength l := by
    intro l hl
    obtain ⟨m, hc, hn, hh, hg, hsub, hlen⟩ := exists_nodup_chain l hl.chain
    refine ⟨m, ⟨fun v hv => hl.mem v (hsub v hv), hc, ?_, ?_⟩, hn, hlen⟩
    · rw [hh]; exact hl.head
    · rw [hg]; exact hl.last
  obtain ⟨l₀, hl₀⟩ := hne
  obtain ⟨m₀, hm₀, hn₀, _⟩ := short l₀ hl₀
  obtain ⟨B, hB⟩ := (hs.image fun x : ℂ => ‖x‖).bddAbove
  set cand := {m | Connects E V s t m ∧ m.Nodup ∧ pathLength m ≤ pathLength m₀} with hcand
  have hfin : cand.Finite := by
    refine (finite_nodup_lists (hV (B + pathLength m₀))).subset fun m hm => ⟨hm.2.1, fun v hv => ?_⟩
    obtain ⟨x, hx, hx'⟩ := hm.1.head
    refine ⟨hm.1.mem v hv, mem_closedBall_zero_iff.2 ?_⟩
    have h1 : ‖x‖ ≤ B := hB ⟨x, hx, rfl⟩
    have h2 := (dist_le_pathLength_of_mem m x v hx' hv).trans hm.2.2
    have h3 : ‖v‖ ≤ ‖x‖ + dist x v := by
      rw [dist_comm, dist_eq_norm]
      exact norm_le_norm_add_norm_sub' v x
    linarith
  obtain ⟨m, hm, hmin⟩ := hfin.exists_minimalFor pathLength cand ⟨m₀, hm₀, hn₀, le_rfl⟩
  refine ⟨m, hm.1, ?_⟩
  have hle : ∀ l, Connects E V s t l → pathLength m ≤ pathLength l := by
    intro l hl
    obtain ⟨m', hm', hn', hlen⟩ := short l hl
    refine le_trans ?_ hlen
    rcases le_total (pathLength m') (pathLength m₀) with h | h
    · rcases le_total (pathLength m) (pathLength m') with h' | h'
      · exact h'
      · exact hmin ⟨hm', hn', h⟩ h'
    · exact hm.2.2.trans h
  refine le_antisymm (le_csInf ⟨_, m, hm.1, rfl⟩ ?_) (csInf_le ⟨0, ?_⟩ ⟨m, hm.1, rfl⟩)
  · rintro _ ⟨l, hl, rfl⟩; exact hle l hl
  · rintro _ ⟨l, _, rfl⟩; exact pathLength_nonneg l

lemma finite_nearest {V : Set ℂ} (hV : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite) (y : ℂ) :
    (nearest V y).Finite := by
  rcases (nearest V y).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h]; exact finite_empty
  refine (hV (‖y‖ + dist y x)).subset fun z hz => ⟨hz.1, mem_closedBall_zero_iff.2 ?_⟩
  have h1 : dist y z ≤ dist y x := hz.2 x hx.1
  have h2 : ‖z‖ ≤ ‖y‖ + dist y z := by
    rw [dist_comm, dist_eq_norm]
    exact norm_le_norm_add_norm_sub' z y
  linarith

lemma nonempty_nearest {V : Set ℂ} (hV : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite)
    (hne : V.Nonempty) (y : ℂ) : (nearest V y).Nonempty := by
  obtain ⟨w, hw⟩ := hne
  set R := ‖y‖ + dist y w with hR
  have hnorm : ∀ z : ℂ, dist y z ≤ dist y w → z ∈ closedBall (0 : ℂ) R := by
    intro z hz
    have h2 : ‖z‖ ≤ ‖y‖ + dist y z := by
      rw [dist_comm, dist_eq_norm]
      exact norm_le_norm_add_norm_sub' z y
    exact mem_closedBall_zero_iff.2 (by rw [hR]; linarith)
  obtain ⟨x, hx, hmin⟩ := (hV R).exists_minimalFor (dist y) _ ⟨w, hw, hnorm w le_rfl⟩
  have hxw : dist y x ≤ dist y w := by
    rcases le_total (dist y x) (dist y w) with h | h
    · exact h
    · exact hmin ⟨hw, hnorm w le_rfl⟩ h
  refine ⟨x, hx.1, fun v hv => ?_⟩
  rcases le_total (dist y x) (dist y v) with h | h
  · exact h
  · exact hmin ⟨hv, hnorm v (h.trans hxw)⟩ h

end ProximityRoutesKPZ
