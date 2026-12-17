/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import TreeableNotStronglyTreeable.FixedPrice.Exterior

/-!
# Labelled graphs with few edges

A graph is a finite set `P` of natural numbers, its vertices, and a finite set `E` of labelled edges
`(p, v, q)`, from `p` to `q` with the label `v`.  Every path has a value in the group `G`.

`Ok x b P E`: each element of `G` is the value of a path between any two vertices, and `|E| + 1 ≤ |P| + b`.
A set of `b` generators of `G` gives such a graph (`exists_ok`).  In one with the least number of edges:

* no path with the value `1` uses some edge exactly once (`Least.once`);
* there are at most `72 b` labels such that each edge with another label lies in the middle of a long
  arc (`Least.exists_near`);
* a path that begins with twelve more edges of such an arc has not the value of a word with at most twelve
  letters (`Least.cut`).
-/

@[expose] public section

set_option autoImplicit false

namespace TreeableNotStronglyTreeable.FixedPrice

/-! ### Paths -/

section Paths

variable {V : Type}

/-- Where an edge with a direction starts. -/
def dst (d : (ℕ × V × ℕ) × Bool) : ℕ := cond d.2 d.1.1 d.1.2.2

/-- Where an edge with a direction ends. -/
def den (d : (ℕ × V × ℕ) × Bool) : ℕ := cond d.2 d.1.2.2 d.1.1

/-- The letter of an edge with a direction. -/
def lb (d : (ℕ × V × ℕ) × Bool) : V × Bool := (d.1.2.1, d.2)

/-- The same edge in the other direction. -/
def rv (d : (ℕ × V × ℕ) × Bool) : (ℕ × V × ℕ) × Bool := (d.1, !d.2)

theorem rv_rv (d : (ℕ × V × ℕ) × Bool) : rv (rv d) = d := by
  obtain ⟨e, b⟩ := d
  cases b <;> rfl

theorem dst_rv (d : (ℕ × V × ℕ) × Bool) : dst (rv d) = den d := by
  obtain ⟨e, b⟩ := d
  cases b <;> rfl

theorem den_rv (d : (ℕ × V × ℕ) × Bool) : den (rv d) = dst d := by
  obtain ⟨e, b⟩ := d
  cases b <;> rfl

theorem rv_ne (d : (ℕ × V × ℕ) × Bool) : rv d ≠ d := by
  obtain ⟨e, b⟩ := d
  intro h
  have h1 : (!b) = b := congrArg Prod.snd h
  cases b <;> exact absurd h1 (by decide)

theorem eq_rv {d d' : (ℕ × V × ℕ) × Bool} (h : d'.1 = d.1) (h1 : lb d' = bar (lb d)) :
    d' = rv d :=
  Prod.ext h (Prod.ext_iff.1 h1).2

/-- `IsPath E p l q`: the list `l` is a path in `E` from `p` to `q`. -/
def IsPath (E : Finset (ℕ × V × ℕ)) : ℕ → List ((ℕ × V × ℕ) × Bool) → ℕ → Prop
  | p, [], q => p = q
  | p, d :: l, q => d.1 ∈ E ∧ dst d = p ∧ IsPath E (den d) l q

variable {E F : Finset (ℕ × V × ℕ)}

theorem isPath_cons {p q : ℕ} {d : (ℕ × V × ℕ) × Bool} {l : List ((ℕ × V × ℕ) × Bool)} :
    IsPath E p (d :: l) q ↔ d.1 ∈ E ∧ dst d = p ∧ IsPath E (den d) l q := Iff.rfl

theorem isPath_append : ∀ (l l' : List ((ℕ × V × ℕ) × Bool)) (p q : ℕ),
    IsPath E p (l ++ l') q ↔ ∃ m, IsPath E p l m ∧ IsPath E m l' q
  | [], l', p, q => by
    constructor
    · exact fun h => ⟨p, rfl, h⟩
    · rintro ⟨m, h1, h2⟩
      have h3 : p = m := h1
      rw [h3]
      exact h2
  | d :: l, l', p, q => by
    rw [List.cons_append, isPath_cons, isPath_append l l']
    constructor
    · rintro ⟨h1, h2, m, h3, h4⟩
      exact ⟨m, ⟨h1, h2, h3⟩, h4⟩
    · rintro ⟨m, ⟨h1, h2, h3⟩, h4⟩
      exact ⟨h1, h2, m, h3, h4⟩

theorem IsPath.mono : ∀ (l : List ((ℕ × V × ℕ) × Bool)) (p q : ℕ), IsPath E p l q →
    (∀ d ∈ l, d.1 ∈ F) → IsPath F p l q
  | [], _, _, h, _ => h
  | d :: l, _, q, h, hF => ⟨hF d List.mem_cons_self, h.2.1,
      IsPath.mono l (den d) q h.2.2 fun y hy => hF y (List.mem_cons_of_mem _ hy)⟩

theorem IsPath.mem_edges : ∀ (l : List ((ℕ × V × ℕ) × Bool)) (p q : ℕ), IsPath E p l q →
    ∀ d ∈ l, d.1 ∈ E
  | [], _, _, _, _, hd => absurd hd List.not_mem_nil
  | d' :: l, _, q, h, d, hd => by
    rcases List.mem_cons.1 hd with hd | hd
    · rw [hd]
      exact h.1
    · exact IsPath.mem_edges l (den d') q h.2.2 d hd

theorem isPath_singleton {d : (ℕ × V × ℕ) × Bool} (h : d.1 ∈ E) : IsPath E (dst d) [d] (den d) :=
  ⟨h, rfl, rfl⟩

theorem IsPath.reverse : ∀ (l : List ((ℕ × V × ℕ) × Bool)) (p q : ℕ), IsPath E p l q →
    IsPath E q (l.map rv).reverse p
  | [], _, _, h => Eq.symm h
  | d :: l, p, q, h => by
    rw [List.map_cons, List.reverse_cons, isPath_append]
    refine ⟨den d, IsPath.reverse l (den d) q h.2.2, ?_⟩
    have h1 := isPath_singleton (E := E) (d := rv d) h.1
    rw [dst_rv, den_rv, h.2.1] at h1
    exact h1

theorem map_lb_reverse (l : List ((ℕ × V × ℕ) × Bool)) :
    ((l.map rv).reverse).map lb = FreeGroup.invRev (l.map lb) := by
  rw [invRev_eq, List.map_reverse, List.map_map, List.map_map]
  rfl

end Paths

/-! ### Values of paths -/

section Reach

variable {V G : Type} [Group G] (x : V → G)

/-- There is a path from `p` to `q` with the value `g`. -/
def Reach (E : Finset (ℕ × V × ℕ)) (p : ℕ) (g : G) (q : ℕ) : Prop :=
  ∃ l, IsPath E p l q ∧ val x (l.map lb) = g

variable {x} {E F : Finset (ℕ × V × ℕ)}

theorem Reach.refl (E : Finset (ℕ × V × ℕ)) (p : ℕ) : Reach x E p 1 p :=
  ⟨[], rfl, val_nil x⟩

theorem Reach.trans {p q r : ℕ} {g h : G} (h1 : Reach x E p g q) (h2 : Reach x E q h r) :
    Reach x E p (g * h) r := by
  obtain ⟨l, h3, h4⟩ := h1
  obtain ⟨l', h5, h6⟩ := h2
  exact ⟨l ++ l', (isPath_append l l' p r).2 ⟨q, h3, h5⟩, by
    rw [List.map_append, val_append, h4, h6]⟩

theorem Reach.symm {p q : ℕ} {g : G} (h : Reach x E p g q) : Reach x E q g⁻¹ p := by
  obtain ⟨l, h1, h2⟩ := h
  exact ⟨_, IsPath.reverse l p q h1, by rw [map_lb_reverse, val_invRev, h2]⟩

theorem Reach.mono {p q : ℕ} {g : G} (h : Reach x E p g q) (hE : E ⊆ F) : Reach x F p g q := by
  obtain ⟨l, h1, h2⟩ := h
  exact ⟨l, IsPath.mono l p q h1 fun d hd => hE (IsPath.mem_edges l p q h1 d hd), h2⟩

theorem reach_dart {d : (ℕ × V × ℕ) × Bool} (h : d.1 ∈ E) :
    Reach x E (dst d) (stp x (lb d)) (den d) :=
  ⟨[d], isPath_singleton h, by
    rw [List.map_cons, List.map_nil, val_cons, val_nil, mul_one]⟩

/-- A path can be moved to another graph, if this is possible for each of its edges.  A vertex `p` goes to
`ρ p`, and `γ p` is the value of the way from `p` to `ρ p`. -/
theorem Reach.of_path (ρ : ℕ → ℕ) (γ : ℕ → G) : ∀ (l : List ((ℕ × V × ℕ) × Bool)) (p q : ℕ),
    IsPath E p l q →
    (∀ d ∈ l, Reach x F (ρ (dst d)) ((γ (dst d))⁻¹ * stp x (lb d) * γ (den d)) (ρ (den d))) →
    Reach x F (ρ p) ((γ p)⁻¹ * val x (l.map lb) * γ q) (ρ q)
  | [], p, q, h, _ => by
    have h1 : p = q := h
    have h2 : (γ q)⁻¹ * val x ([].map lb) * γ q = 1 := by
      rw [List.map_nil, val_nil, mul_one, inv_mul_cancel]
    rw [h1, h2]
    exact Reach.refl F _
  | d :: l, p, q, h, hd => by
    have h1 := hd d List.mem_cons_self
    have h2 := Reach.of_path ρ γ l (den d) q h.2.2 fun y hy => hd y (List.mem_cons_of_mem _ hy)
    have h3 := h1.trans h2
    rw [h.2.1] at h3
    have h4 : (γ p)⁻¹ * stp x (lb d) * γ (den d) *
        ((γ (den d))⁻¹ * val x (l.map lb) * γ q) =
        (γ p)⁻¹ * val x ((d :: l).map lb) * γ q := by
      rw [List.map_cons, val_cons]
      group
    rwa [h4] at h3

/-- The same without the values `γ`. -/
theorem Reach.of_path_id (ρ : ℕ → ℕ) {l : List ((ℕ × V × ℕ) × Bool)} {p q : ℕ}
    (h : IsPath E p l q) (hd : ∀ d ∈ l, Reach x F (ρ (dst d)) (stp x (lb d)) (ρ (den d))) :
    Reach x F (ρ p) (val x (l.map lb)) (ρ q) := by
  have h1 := Reach.of_path (x := x) (F := F) ρ (fun _ => 1) l p q h fun d hd' => by
    rw [inv_one, one_mul, mul_one]
    exact hd d hd'
  rwa [inv_one, one_mul, mul_one] at h1

/-- Connected graphs stay connected if each edge can be replaced by a path. -/
theorem conn_transfer {P P' : Finset ℕ} (hc : ∀ p ∈ P, ∀ q ∈ P, ∀ g, Reach x E p g q)
    (ρ : ℕ → ℕ) (γ : ℕ → G)
    (hd : ∀ e ∈ E, ∃ s : Bool, Reach x F (ρ (dst (e, s)))
      ((γ (dst (e, s)))⁻¹ * stp x (lb (e, s)) * γ (den (e, s))) (ρ (den (e, s))))
    (hP : ∀ q' ∈ P', ∃ q ∈ P, ∃ h, Reach x F q' h (ρ q)) :
    ∀ p ∈ P', ∀ q ∈ P', ∀ g, Reach x F p g q := by
  have hd' : ∀ d : (ℕ × V × ℕ) × Bool, d.1 ∈ E →
      Reach x F (ρ (dst d)) ((γ (dst d))⁻¹ * stp x (lb d) * γ (den d)) (ρ (den d)) := by
    rintro ⟨e, b⟩ he
    obtain ⟨s, hs⟩ := hd e he
    by_cases hbs : b = s
    · rw [hbs]
      exact hs
    · have h1 : ((e, b) : (ℕ × V × ℕ) × Bool) = rv (e, s) := by
        refine Prod.ext rfl ?_
        change b = !s
        cases b <;> cases s <;> first | rfl | exact absurd rfl hbs
      have h2 := hs.symm
      have h3 : lb (rv (e, s) : (ℕ × V × ℕ) × Bool) = bar (lb (e, s)) := rfl
      rw [h1, dst_rv, den_rv, h3, stp_bar]
      have h4 : ((γ (dst (e, s)))⁻¹ * stp x (lb (e, s)) * γ (den (e, s)))⁻¹ =
          (γ (den (e, s)))⁻¹ * (stp x (lb (e, s)))⁻¹ * γ (dst (e, s)) := by
        group
      rwa [h4] at h2
  intro p' hp' q' hq' g
  obtain ⟨p, hp, h₁, h1⟩ := hP p' hp'
  obtain ⟨q, hq, h₂, h2⟩ := hP q' hq'
  obtain ⟨l, h3, h4⟩ := hc p hp q hq (γ p * h₁⁻¹ * g * h₂ * (γ q)⁻¹)
  have h5 := Reach.of_path (x := x) (F := F) ρ γ l p q h3 fun d hd1 =>
    hd' d (IsPath.mem_edges l p q h3 d hd1)
  have h6 := (h1.trans h5).trans h2.symm
  have h7 : h₁ * ((γ p)⁻¹ * val x (l.map lb) * γ q) * h₂⁻¹ = g := by
    rw [h4]
    group
  rwa [h7] at h6

variable (x)

/-- A connected graph with few edges, for `b` generators. -/
structure Ok (b : ℕ) (P : Finset ℕ) (E : Finset (ℕ × V × ℕ)) : Prop where
  ne : P.Nonempty
  src : ∀ e ∈ E, e.1 ∈ P
  tgt : ∀ e ∈ E, e.2.2 ∈ P
  conn : ∀ p ∈ P, ∀ q ∈ P, ∀ g, Reach x E p g q
  card : E.card + 1 ≤ P.card + b

/-- One with the least number of edges. -/
structure Least (b : ℕ) (P : Finset ℕ) (E : Finset (ℕ × V × ℕ)) : Prop where
  ok : Ok x b P E
  le : ∀ P' E', Ok x b P' E' → E.card ≤ E'.card

variable {x} {b : ℕ} {P : Finset ℕ}

theorem Ok.dst_mem (h : Ok x b P E) {d : (ℕ × V × ℕ) × Bool} (hd : d.1 ∈ E) : dst d ∈ P := by
  obtain ⟨e, s⟩ := d
  cases s
  · exact h.tgt e hd
  · exact h.src e hd

theorem Ok.den_mem (h : Ok x b P E) {d : (ℕ × V × ℕ) × Bool} (hd : d.1 ∈ E) : den d ∈ P := by
  rw [← dst_rv]
  exact h.dst_mem (d := rv d) hd

theorem Ok.exists_least (h : Ok x b P E) : ∃ P' E', Least x b P' E' := by
  classical
  have hex : ∃ n : ℕ, ∃ (P' : Finset ℕ) (E' : Finset (ℕ × V × ℕ)), Ok x b P' E' ∧ E'.card = n :=
    ⟨_, P, E, h, rfl⟩
  obtain ⟨P', E', h1, h2⟩ := Nat.find_spec hex
  refine ⟨P', E', h1, fun P'' E'' h3 => ?_⟩
  rw [h2]
  exact Nat.find_min' hex ⟨P'', E'', h3, rfl⟩

/-- A vertex without edges is the only vertex, and there are no edges. -/
theorem Ok.isolated (h : Ok x b P E) {u : ℕ} (hu : u ∈ P)
    (hd : ∀ y : (ℕ × V × ℕ) × Bool, y.1 ∈ E → dst y ≠ u) : E = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun e he => ?_
  obtain ⟨l, h1, -⟩ := h.conn u hu e.1 (h.src e he) 1
  cases l with
  | nil =>
    have h2 : u = e.1 := h1
    exact hd (e, true) he h2.symm
  | cons y l => exact hd y h1.1 h1.2.1

end Reach

/-! ### Changes of graphs -/

section Surgery

variable {V G : Type} [Group G] [DecidableEq V] {x : V → G} {E F : Finset (ℕ × V × ℕ)}
  {P : Finset ℕ} {b : ℕ}

/-- A vertex with only one edge can be removed together with this edge. -/
theorem Ok.prune (h : Ok x b P E) {d : (ℕ × V × ℕ) × Bool} (hd : d.1 ∈ E)
    (hy : ∀ y : (ℕ × V × ℕ) × Bool, y.1 ∈ E → dst y = dst d → y = d) :
    den d ≠ dst d ∧ Ok x b (P.erase (dst d)) (E.erase d.1) := by
  have hne : den d ≠ dst d := fun h1 =>
    rv_ne d (hy (rv d) hd (by rw [dst_rv, h1]))
  have hends : ∀ y : (ℕ × V × ℕ) × Bool, y.1 ∈ E.erase d.1 → dst y ≠ dst d := by
    intro y h1 h2
    rw [Finset.mem_erase] at h1
    exact h1.1 (by rw [hy y h1.2 h2])
  have hends' : ∀ y : (ℕ × V × ℕ) × Bool, y.1 ∈ E.erase d.1 → den y ≠ dst d := by
    intro y h1
    rw [← dst_rv]
    exact hends (rv y) h1
  refine ⟨hne, ⟨den d, Finset.mem_erase.2 ⟨hne, h.den_mem hd⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro e he
    exact Finset.mem_erase.2 ⟨hends (e, true) he, h.src e (Finset.mem_of_mem_erase he)⟩
  · intro e he
    exact Finset.mem_erase.2 ⟨hends (e, false) he, h.tgt e (Finset.mem_of_mem_erase he)⟩
  · refine conn_transfer h.conn (fun u => if u = dst d then den d else u)
      (fun u => if u = dst d then stp x (lb d) else 1) ?_ ?_
    · intro e he
      by_cases hed : e = d.1
      · refine ⟨d.2, ?_⟩
        have h1 : ((e, d.2) : (ℕ × V × ℕ) × Bool) = d := Prod.ext hed rfl
        rw [h1]
        try dsimp only
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hne, ite_eq_right hne, inv_mul_cancel, mul_one]
        exact Reach.refl _ _
      · refine ⟨true, ?_⟩
        have h1 : e ∈ E.erase d.1 := Finset.mem_erase.2 ⟨hed, he⟩
        try dsimp only
        rw [ite_eq_right (hends (e, true) h1), ite_eq_right (hends (e, true) h1),
          ite_eq_right (hends' (e, true) h1), ite_eq_right (hends' (e, true) h1), inv_one, one_mul, mul_one]
        exact reach_dart (d := (e, true)) h1
    · intro q hq
      refine ⟨q, Finset.mem_of_mem_erase hq, 1, ?_⟩
      try dsimp only
      rw [ite_eq_right (Finset.ne_of_mem_erase hq)]
      exact Reach.refl _ _
  · have h1 := Finset.card_erase_add_one hd
    have h2 := Finset.card_erase_add_one (h.dst_mem hd)
    have h3 := h.card
    omega

/-- In a smallest graph, no path with the value `1` uses some edge exactly once. -/
theorem Least.once (M : Least x b P E) {p q : ℕ} {l₁ l₂ : List ((ℕ × V × ℕ) × Bool)}
    {d : (ℕ × V × ℕ) × Bool} (hp : p ∈ P) (h : IsPath E p (l₁ ++ d :: l₂) q)
    (hv : val x ((l₁ ++ d :: l₂).map lb) = 1) (h1 : ∀ y ∈ l₁, y.1 ≠ d.1)
    (h2 : ∀ y ∈ l₂, y.1 ≠ d.1) : False := by
  obtain ⟨m, p1, p2⟩ := (isPath_append _ _ _ _).1 h
  obtain ⟨hd, hm, p3⟩ := isPath_cons.1 p2
  rw [← hm] at p1
  obtain ⟨ρ, hρq, hρ⟩ : ∃ ρ : ℕ → ℕ, ρ q = p ∧ ∀ u, u ≠ q → ρ u = u :=
    ⟨fun u => if u = q then p else u, ite_eq_left rfl, fun u hu => ite_eq_right hu⟩
  have hρp : ρ p = p := by
    by_cases hpq : p = q
    · rw [hpq] at hρq ⊢
      exact hρq
    · exact hρ p hpq
  obtain ⟨E', hE'⟩ : ∃ E' : Finset (ℕ × V × ℕ), E' =
      (E.erase d.1).image fun e => (ρ e.1, e.2.1, ρ e.2.2) := ⟨_, rfl⟩
  have hmap : ∀ y : (ℕ × V × ℕ) × Bool, y.1 ∈ E → y.1 ≠ d.1 →
      Reach x E' (ρ (dst y)) (stp x (lb y)) (ρ (den y)) := by
    intro y hy hyd
    have h3 : (ρ y.1.1, y.1.2.1, ρ y.1.2.2) ∈ E' := by
      rw [hE']
      exact Finset.mem_image.2 ⟨y.1, Finset.mem_erase.2 ⟨hyd, hy⟩, rfl⟩
    have h4 := reach_dart (x := x) (E := E')
      (d := (((ρ y.1.1, y.1.2.1, ρ y.1.2.2) : ℕ × V × ℕ), y.2)) h3
    obtain ⟨e, s⟩ := y
    cases s <;> exact h4
  have r1 := Reach.of_path_id (x := x) (F := E') ρ p1 fun y hy =>
    hmap y (IsPath.mem_edges _ _ _ p1 y hy) (h1 y hy)
  have r2 := Reach.of_path_id (x := x) (F := E') ρ p3 fun y hy =>
    hmap y (IsPath.mem_edges _ _ _ p3 y hy) (h2 y hy)
  rw [hρp] at r1
  rw [hρq] at r2
  have r3 := r1.symm.trans r2.symm
  have h5 : (val x (l₁.map lb))⁻¹ * (val x (l₂.map lb))⁻¹ = stp x (lb d) := by
    rw [List.map_append, List.map_cons, val_append, val_cons] at hv
    have h6 : val x (l₁.map lb) * stp x (lb d) * val x (l₂.map lb) = 1 := by
      rw [mul_assoc]
      exact hv
    have h7 := mul_eq_one_iff_eq_inv.1 h6
    have h8 : stp x (lb d) = (val x (l₁.map lb))⁻¹ * (val x (l₂.map lb))⁻¹ := by
      rw [← h7, inv_mul_cancel_left]
    exact h8.symm
  rw [h5] at r3
  have hok : Ok x b (P.image ρ) E' := by
    refine ⟨⟨_, Finset.mem_image_of_mem ρ hp⟩, ?_, ?_, ?_, ?_⟩
    · intro e he
      rw [hE'] at he
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.1 he
      exact Finset.mem_image_of_mem ρ (M.ok.src e₀ (Finset.mem_of_mem_erase he₀))
    · intro e he
      rw [hE'] at he
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.1 he
      exact Finset.mem_image_of_mem ρ (M.ok.tgt e₀ (Finset.mem_of_mem_erase he₀))
    · refine conn_transfer M.ok.conn ρ (fun _ => 1) ?_ ?_
      · intro e he
        try dsimp only
        by_cases hed : e = d.1
        · refine ⟨d.2, ?_⟩
          have h6 : ((e, d.2) : (ℕ × V × ℕ) × Bool) = d := Prod.ext hed rfl
          rw [h6, inv_one, one_mul, mul_one]
          exact r3
        · refine ⟨true, ?_⟩
          rw [inv_one, one_mul, mul_one]
          exact hmap (e, true) he hed
      · intro q' hq'
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq'
        exact ⟨u, hu, 1, Reach.refl _ _⟩
    · have h6 : E'.card ≤ (E.erase d.1).card := by
        rw [hE']
        exact Finset.card_image_le
      have h7 := Finset.card_erase_add_one hd
      have h8 : P.card ≤ (P.image ρ).card + 1 := by
        have h9 : P ⊆ insert q (P.image ρ) := by
          intro u hu
          by_cases huq : u = q
          · exact Finset.mem_insert.2 (Or.inl huq)
          · exact Finset.mem_insert.2 (Or.inr (Finset.mem_image.2 ⟨u, hu, hρ u huq⟩))
        exact (Finset.card_le_card h9).trans (Finset.card_insert_le _ _)
      have h10 := M.ok.card
      omega
  have h6 := M.le _ _ hok
  have h7 : E'.card ≤ (E.erase d.1).card := by
    rw [hE']
    exact Finset.card_image_le
  have h8 := Finset.card_erase_add_one hd
  omega

/-- The edge with the letter `l` from `a` to `b`. -/
def edgeOf (l : V × Bool) (a b : ℕ) : ℕ × V × ℕ := cond l.2 (a, l.1, b) (b, l.1, a)

omit [DecidableEq V] in
theorem reach_edgeOf {l : V × Bool} {a b : ℕ} (h : edgeOf l a b ∈ F) :
    Reach x F a (stp x l) b := by
  have h1 := reach_dart (x := x) (E := F) (d := (edgeOf l a b, l.2)) h
  obtain ⟨v, s⟩ := l
  cases s <;> exact h1

omit [DecidableEq V] in
theorem edgeOf_ends (l : V × Bool) (a b : ℕ) :
    ((edgeOf l a b).1 = a ∨ (edgeOf l a b).1 = b) ∧
      ((edgeOf l a b).2.2 = a ∨ (edgeOf l a b).2.2 = b) := by
  obtain ⟨v, s⟩ := l
  cases s
  · exact ⟨Or.inr rfl, Or.inl rfl⟩
  · exact ⟨Or.inl rfl, Or.inr rfl⟩

/-- Between two vertices one can add a path with new vertices that reads a given word. -/
theorem exists_fresh (x : V → G) : ∀ (ζ : List (V × Bool)), ζ ≠ [] → ∀ (P : Finset ℕ) (a b : ℕ),
    a ∈ P → ∃ (N : Finset ℕ) (F : Finset (ℕ × V × ℕ)), Disjoint P N ∧
      (∀ e ∈ F, (e.1 ∈ N ∨ e.1 = a ∨ e.1 = b) ∧ (e.2.2 ∈ N ∨ e.2.2 = a ∨ e.2.2 = b)) ∧
      F.card ≤ N.card + 1 ∧ F.card ≤ ζ.length ∧ Reach x F a (val x ζ) b ∧
      ∀ n ∈ N, ∃ h, Reach x F n h a
  | [], h, _, _, _, _ => absurd rfl h
  | [l], _, P, a, b, _ => by
    refine ⟨∅, {edgeOf l a b}, Finset.disjoint_empty_right P, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      rw [Finset.mem_singleton.1 he]
      exact ⟨Or.inr (edgeOf_ends l a b).1, Or.inr (edgeOf_ends l a b).2⟩
    · exact (Finset.card_singleton _).le.trans (Nat.le_add_left _ _)
    · exact (Finset.card_singleton _).le
    · rw [val_cons, val_nil, mul_one]
      exact reach_edgeOf (Finset.mem_singleton_self _)
    · exact fun n hn => absurd hn (Finset.notMem_empty n)
  | l :: l' :: ζ, _, P, a, b, ha => by
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset P
    obtain ⟨N, F, h1, h2, h3, h4, h5, h6⟩ := exists_fresh x (l' :: ζ) (List.cons_ne_nil _ _)
      (insert c P) c b (Finset.mem_insert_self c P)
    have hcN : c ∉ N := Finset.disjoint_left.1 h1 (Finset.mem_insert_self c P)
    have hsub : F ⊆ insert (edgeOf l a c) F := Finset.subset_insert _ _
    have hac : Reach x (insert (edgeOf l a c) F) a (stp x l) c :=
      reach_edgeOf (Finset.mem_insert_self _ _)
    refine ⟨insert c N, insert (edgeOf l a c) F, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine Finset.disjoint_left.2 fun u hu hu' => ?_
      rcases Finset.mem_insert.1 hu' with h | h
      · exact hc (by rw [← h]; exact hu)
      · exact Finset.disjoint_left.1 h1 (Finset.mem_insert_of_mem hu) h
    · have hcase : ∀ u : ℕ, u ∈ N ∨ u = c ∨ u = b → u ∈ insert c N ∨ u = a ∨ u = b := by
        rintro u (h | h | h)
        · exact Or.inl (Finset.mem_insert_of_mem h)
        · exact Or.inl (Finset.mem_insert.2 (Or.inl h))
        · exact Or.inr (Or.inr h)
      have hcase' : ∀ u : ℕ, u = a ∨ u = c → u ∈ insert c N ∨ u = a ∨ u = b := by
        rintro u (h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Finset.mem_insert.2 (Or.inl h))
      intro e he
      rcases Finset.mem_insert.1 he with h | h
      · rw [h]
        exact ⟨hcase' _ (edgeOf_ends l a c).1, hcase' _ (edgeOf_ends l a c).2⟩
      · exact ⟨hcase _ (h2 e h).1, hcase _ (h2 e h).2⟩
    · rw [Finset.card_insert_of_notMem hcN]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right h3 1)
    · rw [List.length_cons]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right h4 1)
    · rw [val_cons]
      exact hac.trans (h5.mono hsub)
    · intro n hn
      rcases Finset.mem_insert.1 hn with h | h
      · rw [h]
        exact ⟨_, hac.symm⟩
      · obtain ⟨g, hg⟩ := h6 n h
        exact ⟨_, (hg.mono hsub).trans hac.symm⟩

/-- A set of `b` generators gives a graph with `|E| + 1 ≤ |P| + b`. -/
theorem exists_ok (hx : ∀ g : G, ∃ w, val x w = g) (S : Finset G)
    (hS : Subgroup.closure (S : Set G) = ⊤) : ∃ P E, Ok x S.card P E := by
  classical
  have key : ∀ S : Finset G, ∃ (P : Finset ℕ) (E : Finset (ℕ × V × ℕ)), 0 ∈ P ∧
      (∀ e ∈ E, e.1 ∈ P ∧ e.2.2 ∈ P) ∧ (∀ p ∈ P, ∃ h, Reach x E p h 0) ∧
      (∀ s ∈ S, Reach x E 0 s 0) ∧ E.card + 1 ≤ P.card + S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨{0}, ∅, Finset.mem_singleton_self 0, fun e he => absurd he (Finset.notMem_empty e),
        ?_, fun s hs => absurd hs (Finset.notMem_empty s), by simp⟩
      intro p hp
      rw [Finset.mem_singleton.1 hp]
      exact ⟨1, Reach.refl _ _⟩
    | insert s S hs ih =>
      obtain ⟨P, E, h0, h1, h2, h3, h4⟩ := ih
      obtain ⟨ζ, hζ⟩ := hx s
      by_cases hz : ζ = []
      · refine ⟨P, E, h0, h1, h2, ?_, ?_⟩
        · intro t ht
          rcases Finset.mem_insert.1 ht with h | h
          · rw [h, ← hζ, hz, val_nil]
            exact Reach.refl _ _
          · exact h3 t h
        · rw [Finset.card_insert_of_notMem hs]
          omega
      · obtain ⟨N, F, k1, k2, k3, -, k5, k6⟩ := exists_fresh x ζ hz P 0 0 h0
        have hEs : E ⊆ E ∪ F := Finset.subset_union_left
        have hFs : F ⊆ E ∪ F := Finset.subset_union_right
        have hcase : ∀ u : ℕ, u ∈ N ∨ u = 0 ∨ u = 0 → u ∈ P ∪ N := by
          rintro u (h | h | h)
          · exact Finset.mem_union_right _ h
          · rw [h]
            exact Finset.mem_union_left _ h0
          · rw [h]
            exact Finset.mem_union_left _ h0
        refine ⟨P ∪ N, E ∪ F, Finset.mem_union_left _ h0, ?_, ?_, ?_, ?_⟩
        · intro e he
          rcases Finset.mem_union.1 he with h | h
          · exact ⟨Finset.mem_union_left _ (h1 e h).1, Finset.mem_union_left _ (h1 e h).2⟩
          · exact ⟨hcase _ (k2 e h).1, hcase _ (k2 e h).2⟩
        · intro p hp
          rcases Finset.mem_union.1 hp with h | h
          · obtain ⟨g, hg⟩ := h2 p h
            exact ⟨g, hg.mono hEs⟩
          · obtain ⟨g, hg⟩ := k6 p h
            exact ⟨g, hg.mono hFs⟩
        · intro t ht
          rcases Finset.mem_insert.1 ht with h | h
          · rw [h, ← hζ]
            exact k5.mono hFs
          · exact (h3 t h).mono hEs
        · have k7 := Finset.card_union_le E F
          rw [Finset.card_union_of_disjoint k1, Finset.card_insert_of_notMem hs]
          omega
  obtain ⟨P, E, h0, h1, h2, h3, h4⟩ := key S
  let H : Subgroup G :=
    { carrier := {g | Reach x E 0 g 0}
      mul_mem' := fun h h' => Reach.trans h h'
      one_mem' := Reach.refl E 0
      inv_mem' := fun h => Reach.symm h }
  have hH : ∀ g, Reach x E 0 g 0 := by
    intro g
    have h5 : Subgroup.closure (S : Set G) ≤ H := (Subgroup.closure_le H).2 fun s hs => h3 s hs
    rw [hS] at h5
    exact h5 (Subgroup.mem_top g)
  refine ⟨P, E, ⟨0, h0⟩, fun e he => (h1 e he).1, fun e he => (h1 e he).2, ?_, h4⟩
  intro p hp q hq g
  obtain ⟨g₁, k1⟩ := h2 p hp
  obtain ⟨g₂, k2⟩ := h2 q hq
  have k3 := (k1.trans (hH (g₁⁻¹ * g * g₂))).trans k2.symm
  have k4 : g₁ * (g₁⁻¹ * g * g₂) * g₂⁻¹ = g := by group
  rwa [k4] at k3

end Surgery

/-! ### Long arcs -/

section Arcs

variable {V G : Type} [Group G] {x : V → G} {E F : Finset (ℕ × V × ℕ)} {P : Finset ℕ} {b : ℕ}

/-- At each vertex between two consecutive edges `d, d'` of the list, only `d` and `d'` meet. -/
def Thin (E : Finset (ℕ × V × ℕ)) :
    (ℕ × V × ℕ) × Bool → List ((ℕ × V × ℕ) × Bool) → Prop
  | _, [] => True
  | d, d' :: A => dst d' = den d ∧
      (∀ y : (ℕ × V × ℕ) × Bool, y.1 ∈ E → dst y = den d → y = rv d ∨ y = d') ∧ Thin E d' A

/-- The same in another graph whose further edges do not meet these vertices. -/
theorem Thin.change : ∀ (A : List ((ℕ × V × ℕ) × Bool)) (d : (ℕ × V × ℕ) × Bool), Thin E d A →
    (∀ y ∈ A, ∀ z : (ℕ × V × ℕ) × Bool, z.1 ∈ F → dst z = dst y → z.1 ∈ E) → Thin F d A
  | [], _, _, _ => trivial
  | d' :: A, d, h, hF => by
    refine ⟨h.1, fun y hy hyd => ?_, Thin.change A d' h.2.2 fun z hz =>
      hF z (List.mem_cons_of_mem _ hz)⟩
    exact h.2.1 y (hF d' List.mem_cons_self y hy (hyd.trans h.1.symm)) hyd

/-- An edge that is not in the list does not meet the vertices between. -/
theorem Thin.avoid {z : (ℕ × V × ℕ) × Bool} (hz : z.1 ∈ E) :
    ∀ (A : List ((ℕ × V × ℕ) × Bool)) (d : (ℕ × V × ℕ) × Bool), Thin E d A → z.1 ≠ d.1 →
      (∀ y ∈ A, y.1 ≠ z.1) → ∀ y ∈ A, dst y ≠ dst z
  | [], _, _, _, _, _, hy => absurd hy List.not_mem_nil
  | d' :: A, d, h, h1, h2, y, hy => by
    rcases List.mem_cons.1 hy with hy | hy
    · rw [hy]
      intro h3
      rcases h.2.1 z hz (h3.symm.trans h.1) with h4 | h4
      · have h5 : z.1 = (rv d).1 := congrArg Prod.fst h4
        exact h1 h5
      · exact h2 d' List.mem_cons_self (congrArg Prod.fst h4).symm
    · exact Thin.avoid hz A d' h.2.2 (fun h3 => h2 d' List.mem_cons_self h3.symm)
        (fun a ha => h2 a (List.mem_cons_of_mem _ ha)) y hy

variable [DecidableEq V]

/-- When the edge `d` has been removed, the edges of a thin list after `d` can be removed one after the
other. -/
theorem Ok.prune_list : ∀ (A : List ((ℕ × V × ℕ) × Bool)) (d : (ℕ × V × ℕ) × Bool)
    (P : Finset ℕ) (E : Finset (ℕ × V × ℕ)), Ok x b P E → den d ∈ P → d.1 ∉ E → Thin E d A →
    ∃ P' E', Ok x b P' E' ∧ (E'.card + A.length ≤ E.card ∨ E'.card = 0)
  | [], _, P, E, h, _, _, _ => ⟨P, E, h, Or.inl (by simp)⟩
  | d' :: A, d, P, E, h, hu, hd, hT => by
    have hy : ∀ y : (ℕ × V × ℕ) × Bool, y.1 ∈ E → dst y = den d → y = d' := by
      intro y hy1 hy2
      rcases hT.2.1 y hy1 hy2 with h1 | h1
      · rw [h1] at hy1
        exact absurd hy1 hd
      · exact h1
    by_cases hd' : d'.1 ∈ E
    · obtain ⟨h1, h2⟩ := h.prune hd' fun y hy1 hy2 => hy y hy1 (hy2.trans hT.1)
      obtain ⟨P', E', h3, h4⟩ := Ok.prune_list A d' _ _ h2
        (Finset.mem_erase.2 ⟨h1, h.den_mem hd'⟩) (Finset.notMem_erase _ _)
        (Thin.change A d' hT.2.2 fun _ _ z hz _ => Finset.mem_of_mem_erase hz)
      refine ⟨P', E', h3, ?_⟩
      have h5 := Finset.card_erase_add_one hd'
      rw [List.length_cons]
      omega
    · have h1 : E = ∅ := h.isolated hu fun y hy1 hy2 => hd' (by rw [← hy y hy1 hy2]; exact hy1)
      exact ⟨P, E, h, Or.inr (by rw [h1, Finset.card_empty])⟩

/-- In a smallest graph, a path that begins with an edge `d`, used only once, and with the edges of a thin
list `A`, has not the value of a word that is at most as long as `A`. -/
theorem Least.cut (M : Least x b P E) {d : (ℕ × V × ℕ) × Bool} {A l : List ((ℕ × V × ℕ) × Bool)}
    {q : ℕ} {ζ : List (V × Bool)} (h : IsPath E (dst d) (d :: (A ++ l)) q)
    (hA : ζ.length ≤ A.length) (hv : val x ζ = val x ((d :: (A ++ l)).map lb))
    (h1 : ∀ y ∈ A ++ l, y.1 ≠ d.1) (hT : Thin E d A) (hq : ∀ y ∈ A, dst y ≠ q) : False := by
  obtain ⟨hd, -, hp⟩ := isPath_cons.1 h
  have hdP := M.ok.dst_mem hd
  by_cases hz : ζ = []
  · rw [hz, val_nil] at hv
    exact M.once (l₁ := []) hdP h hv.symm (fun y hy => absurd hy List.not_mem_nil) h1
  have hpA : ∀ y ∈ A, dst y ≠ dst d := by
    cases A with
    | nil => exact fun y hy => absurd hy List.not_mem_nil
    | cons d' A =>
      intro y hy h2
      have hd' : d'.1 ≠ d.1 := h1 d' (List.mem_append_left _ List.mem_cons_self)
      rcases List.mem_cons.1 hy with hy | hy
      · rw [hy] at h2
        rcases hT.2.1 d hd (h2.symm.trans hT.1) with h3 | h3
        · exact rv_ne d h3.symm
        · exact hd' (congrArg Prod.fst h3).symm
      · exact Thin.avoid hd A d' hT.2.2 hd'.symm (fun a ha =>
          h1 a (List.mem_append_left _ (List.mem_cons_of_mem _ ha))) y hy h2
  have hAP : ∀ y ∈ A, dst y ∈ P := fun y hy =>
    M.ok.dst_mem (IsPath.mem_edges _ _ _ hp y (List.mem_append_left _ hy))
  have hqP : q ∈ P := by
    rcases List.eq_nil_or_concat' (d :: (A ++ l)) with h2 | ⟨L, y, h2⟩
    · exact absurd h2 (List.cons_ne_nil _ _)
    · rw [h2] at h
      obtain ⟨m, -, h3⟩ := (isPath_append _ _ _ _).1 h
      have h4 : den y = q := h3.2.2
      rw [← h4]
      exact M.ok.den_mem h3.1
  obtain ⟨N, F, k1, k2, k3, k4, k5, k6⟩ := exists_fresh x ζ hz P (dst d) q hdP
  -- the ends of the new edges are no vertices of the list
  have hF : ∀ z : (ℕ × V × ℕ) × Bool, z.1 ∈ F → ∀ y ∈ A, dst z ≠ dst y := by
    intro z hz1 y hy h2
    have h3 : dst z ∈ N ∨ dst z = dst d ∨ dst z = q := by
      obtain ⟨e, s⟩ := z
      cases s
      · exact (k2 e hz1).2
      · exact (k2 e hz1).1
    rw [h2] at h3
    rcases h3 with h3 | h3 | h3
    · exact Finset.disjoint_left.1 k1 (hAP y hy) h3
    · exact hpA y hy h3
    · exact hq y hy h3
  have hE1 : E.erase d.1 ⊆ E.erase d.1 ∪ F := Finset.subset_union_left
  have hF1 : F ⊆ E.erase d.1 ∪ F := Finset.subset_union_right
  have hok : Ok x b (P ∪ N) (E.erase d.1 ∪ F) := by
    have hcase : ∀ u : ℕ, u ∈ N ∨ u = dst d ∨ u = q → u ∈ P ∪ N := by
      rintro u (h2 | h2 | h2)
      · exact Finset.mem_union_right _ h2
      · rw [h2]
        exact Finset.mem_union_left _ hdP
      · rw [h2]
        exact Finset.mem_union_left _ hqP
    refine ⟨⟨_, Finset.mem_union_left _ hdP⟩, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.1 he with h2 | h2
      · exact Finset.mem_union_left _ (M.ok.src e (Finset.mem_of_mem_erase h2))
      · exact hcase _ (k2 e h2).1
    · intro e he
      rcases Finset.mem_union.1 he with h2 | h2
      · exact Finset.mem_union_left _ (M.ok.tgt e (Finset.mem_of_mem_erase h2))
      · exact hcase _ (k2 e h2).2
    · refine conn_transfer M.ok.conn (fun u => u) (fun _ => 1) ?_ ?_
      · intro e he
        try dsimp only
        by_cases hed : e = d.1
        · refine ⟨d.2, ?_⟩
          have h2 : ((e, d.2) : (ℕ × V × ℕ) × Bool) = d := Prod.ext hed rfl
          rw [h2, inv_one, one_mul, mul_one]
          have h3 : Reach x (E.erase d.1 ∪ F) (den d) (val x ((A ++ l).map lb)) q :=
            ⟨A ++ l, IsPath.mono _ _ _ hp fun y hy => hE1 (Finset.mem_erase.2
              ⟨h1 y hy, IsPath.mem_edges _ _ _ hp y hy⟩), rfl⟩
          have h4 := (k5.mono hF1).trans h3.symm
          rwa [hv, List.map_cons, val_cons, mul_inv_cancel_right] at h4
        · refine ⟨true, ?_⟩
          rw [inv_one, one_mul, mul_one]
          exact reach_dart (d := (e, true)) (hE1 (Finset.mem_erase.2 ⟨hed, he⟩))
      · intro u hu
        rcases Finset.mem_union.1 hu with h2 | h2
        · exact ⟨u, h2, 1, Reach.refl _ _⟩
        · obtain ⟨g, hg⟩ := k6 u h2
          exact ⟨dst d, hdP, g, hg.mono hF1⟩
    · have h2 := Finset.card_erase_add_one hd
      have h3 := Finset.card_union_le (E.erase d.1) F
      have h4 := M.ok.card
      rw [Finset.card_union_of_disjoint k1]
      omega
  have hlen : 1 ≤ ζ.length := List.length_pos_iff.2 hz
  have hdF : d.1 ∉ E.erase d.1 ∪ F := by
    intro h2
    rcases Finset.mem_union.1 h2 with h2 | h2
    · exact Finset.notMem_erase _ _ h2
    · cases A with
      | nil =>
        rw [List.length_nil] at hA
        omega
      | cons d' A =>
        exact hF (rv d) h2 d' List.mem_cons_self (by rw [dst_rv, hT.1])
  obtain ⟨P', E', h2, h3⟩ := Ok.prune_list A d _ _ hok
    (Finset.mem_union_left _ (M.ok.den_mem hd)) hdF
    (Thin.change A d hT fun y hy z hz1 hz2 => by
      rcases Finset.mem_union.1 hz1 with h2 | h2
      · exact Finset.mem_of_mem_erase h2
      · exact absurd hz2 (hF z h2 y hy))
  have h4 := M.le _ _ h2
  have h5 := Finset.card_erase_add_one hd
  have h6 := Finset.card_union_le (E.erase d.1) F
  omega

/-! ### The edges near the branching vertices -/

/-- All edges with their two directions. -/
def darts (E : Finset (ℕ × V × ℕ)) : Finset ((ℕ × V × ℕ) × Bool) :=
  E ×ˢ (Finset.univ : Finset Bool)

omit [DecidableEq V] in
theorem mem_darts {d : (ℕ × V × ℕ) × Bool} : d ∈ darts E ↔ d.1 ∈ E := by
  rw [darts, Finset.mem_product]
  exact and_iff_left (Finset.mem_univ _)

omit [DecidableEq V] in
theorem card_darts : (darts E).card = 2 * E.card := by
  rw [darts, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]

/-- The number of edges that meet at a vertex; a loop counts twice. -/
def deg (E : Finset (ℕ × V × ℕ)) (u : ℕ) : ℕ := ((darts E).filter fun d => dst d = u).card

/-- In a smallest graph with edges, at least two edges meet at each vertex. -/
theorem Least.two_le_deg (M : Least x b P E) (hE : E.Nonempty) {u : ℕ} (hu : u ∈ P) :
    2 ≤ deg E u := by
  by_contra hlt
  have h1 : ((darts E).filter fun d => dst d = u).card ≤ 1 := by
    rw [deg] at hlt
    omega
  rw [Finset.card_le_one] at h1
  by_cases hd : ∃ d : (ℕ × V × ℕ) × Bool, d.1 ∈ E ∧ dst d = u
  · obtain ⟨d, hd, hdu⟩ := hd
    obtain ⟨-, h2⟩ := M.ok.prune hd fun y hy hyd =>
      h1 y (Finset.mem_filter.2 ⟨mem_darts.2 hy, hyd.trans hdu⟩) d
        (Finset.mem_filter.2 ⟨mem_darts.2 hd, hdu⟩)
    have h3 := M.le _ _ h2
    have h4 := Finset.card_erase_add_one hd
    omega
  · have h2 := M.ok.isolated hu fun y hy hyu => hd ⟨y, hy, hyu⟩
    rw [h2] at hE
    exact Finset.not_nonempty_empty hE

/-- The edges at the branching vertices. -/
def branch (E : Finset (ℕ × V × ℕ)) : Finset ((ℕ × V × ℕ) × Bool) :=
  (darts E).filter fun d => 3 ≤ deg E (dst d)

theorem Least.card_branch (M : Least x b P E) (hE : E.Nonempty) : (branch E).card ≤ 6 * b := by
  have h1 : (darts E).card = ∑ u ∈ P, deg E u :=
    Finset.card_eq_sum_card_fiberwise (f := dst) fun _ hd =>
      M.ok.dst_mem (mem_darts.1 (Finset.mem_coe.1 hd))
  have h2 : (branch E).card = ∑ u ∈ P, ((branch E).filter fun d => dst d = u).card :=
    Finset.card_eq_sum_card_fiberwise (f := dst) fun _ hd =>
      M.ok.dst_mem (mem_darts.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).1)
  have h3 : ∀ u ∈ P, ((branch E).filter fun d => dst d = u).card + 6 ≤ 3 * deg E u := by
    intro u hu
    have h4 := M.two_le_deg hE hu
    by_cases h5 : 3 ≤ deg E u
    · have h6 : ((branch E).filter fun d => dst d = u).card ≤ deg E u :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      omega
    · have h6 : ((branch E).filter fun d => dst d = u) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun d hd => ?_
        obtain ⟨h7, h8⟩ := Finset.mem_filter.1 hd
        have h9 := (Finset.mem_filter.1 h7).2
        rw [h8] at h9
        exact h5 h9
      rw [h6, Finset.card_empty]
      omega
  have h4 := Finset.sum_le_sum h3
  rw [Finset.sum_add_distrib, ← h2, ← Finset.mul_sum, ← h1, card_darts, Finset.sum_const,
    smul_eq_mul] at h4
  have h5 := M.ok.card
  omega

/-- At a vertex where two edges meet, each edge has one next edge. -/
theorem exists_next (E : Finset (ℕ × V × ℕ)) : ∃ nxt : (ℕ × V × ℕ) × Bool → (ℕ × V × ℕ) × Bool,
    ∀ d, d.1 ∈ E → deg E (den d) = 2 →
      ∀ y : (ℕ × V × ℕ) × Bool, y.1 ∈ E → dst y = den d → y = rv d ∨ y = nxt d := by
  have h : ∀ d : (ℕ × V × ℕ) × Bool, ∃ d' : (ℕ × V × ℕ) × Bool, d.1 ∈ E → deg E (den d) = 2 →
      ∀ y : (ℕ × V × ℕ) × Bool, y.1 ∈ E → dst y = den d → y = rv d ∨ y = d' := by
    intro d
    by_cases hd : d.1 ∈ E ∧ deg E (den d) = 2
    · obtain ⟨a, a', -, h1⟩ := Finset.card_eq_two.1 hd.2
      have h2 : ∀ y : (ℕ × V × ℕ) × Bool, y.1 ∈ E → dst y = den d → y = a ∨ y = a' := by
        intro y hy hyd
        have h3 : y ∈ (darts E).filter fun d' => dst d' = den d :=
          Finset.mem_filter.2 ⟨mem_darts.2 hy, hyd⟩
        rw [h1, Finset.mem_insert, Finset.mem_singleton] at h3
        exact h3
      rcases h2 (rv d) hd.1 (dst_rv d) with h3 | h3
      · exact ⟨a', fun _ _ y hy hyd => by rw [h3]; exact h2 y hy hyd⟩
      · exact ⟨a, fun _ _ y hy hyd => by rw [h3]; exact (h2 y hy hyd).symm⟩
    · exact ⟨d, fun h1 h2 => (hd ⟨h1, h2⟩).elim⟩
  choose nxt hnxt using h
  exact ⟨nxt, hnxt⟩

/-- There are at most `72 b` labels such that an edge with another label is followed by twelve edges
without a branching, on every path that does not turn back. -/
theorem Least.exists_near (M : Least x b P E) : ∃ S : Finset V, S.card ≤ 72 * b ∧
    ∀ (d : (ℕ × V × ℕ) × Bool) (A : List ((ℕ × V × ℕ) × Bool)) (q : ℕ), d.1 ∈ E →
      (lb d).1 ∉ S → A.length ≤ 12 → IsPath E (den d) A q →
      (d :: A).IsChain (fun a a' => a' ≠ rv a) → Thin E d A := by
  rcases Finset.eq_empty_or_nonempty E with hE | hE
  · refine ⟨∅, by simp, fun d A q hd => ?_⟩
    rw [hE] at hd
    exact absurd hd (Finset.notMem_empty _)
  obtain ⟨nxt, hnxt⟩ := exists_next E
  obtain ⟨near, hnear⟩ : ∃ near : ℕ → Finset ((ℕ × V × ℕ) × Bool),
      ∀ i, near i = (branch E).image (nxt^[i]) := ⟨_, fun _ => rfl⟩
  have hcard : ∀ i, (near i).card ≤ 6 * b := fun i => by
    rw [hnear]
    exact Finset.card_image_le.trans (M.card_branch hE)
  have hstep : ∀ i y, y ∈ near i → nxt y ∈ near (i + 1) := by
    intro i y hy
    rw [hnear] at hy ⊢
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_image.2 ⟨z, hz, Function.iterate_succ_apply' nxt i z⟩
  have key : ∀ (A : List ((ℕ × V × ℕ) × Bool)) (d : (ℕ × V × ℕ) × Bool) (q k : ℕ),
      A.length ≤ k → d.1 ∈ E → IsPath E (den d) A q →
      (d :: A).IsChain (fun a a' => a' ≠ rv a) → (∀ i < k, rv d ∉ near i) → Thin E d A := by
    intro A
    induction A with
    | nil => exact fun _ _ _ _ _ _ _ _ => trivial
    | cons d' A ih =>
      intro d q k hk hd hp hc hn
      obtain ⟨hd', hdd, hp'⟩ := isPath_cons.1 hp
      obtain ⟨hc1, hc2⟩ := List.isChain_cons_cons.1 hc
      rw [List.length_cons] at hk
      have h2 := M.two_le_deg hE (M.ok.den_mem hd)
      have h3 : ¬ 3 ≤ deg E (den d) := by
        intro h3
        refine hn 0 (by omega) ?_
        rw [hnear]
        refine Finset.mem_image.2 ⟨rv d, Finset.mem_filter.2 ⟨mem_darts.2 hd, ?_⟩, rfl⟩
        rw [dst_rv]
        exact h3
      have h4 : deg E (den d) = 2 := by omega
      have h5 := hnxt d hd h4
      have h6 : d' = nxt d := (h5 d' hd' hdd).resolve_left hc1
      refine ⟨hdd, fun y hy hyd => ?_, ih d' q (k - 1) (by omega) hd' hp' hc2 ?_⟩
      · rw [h6]
        exact h5 y hy hyd
      · intro i hi h7
        have h8 : den (rv d') = den d := by rw [den_rv, hdd]
        have h9 := hnxt (rv d') hd' (by rw [h8]; exact h4) (rv d) hd (by rw [dst_rv, h8])
        rw [rv_rv] at h9
        have h10 : rv d = nxt (rv d') := h9.resolve_left fun h => hc1 h.symm
        refine hn (i + 1) (by omega) ?_
        rw [h10]
        exact hstep i _ h7
  refine ⟨((Finset.range 12).biUnion near).image fun d => d.1.2.1, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    refine (Finset.card_biUnion_le_card_mul _ _ (6 * b) fun i _ => hcard i).trans ?_
    rw [Finset.card_range]
    omega
  · intro d A q hd hS hA hp hc
    refine key A d q 12 hA hd hp hc fun i hi h => hS ?_
    exact Finset.mem_image.2 ⟨rv d, Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, h⟩, rfl⟩

end Arcs

end TreeableNotStronglyTreeable.FixedPrice
