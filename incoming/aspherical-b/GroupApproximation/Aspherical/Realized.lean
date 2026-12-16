import GroupApproximation.Aspherical.Tower

/-!
# Groups realized by finite graphs

A group `Γ` is *realized* by a finite graph if there are group elements on the edges such that the
transport on the complex of cliques is full and faithful, and every element belongs to a closed walk
at one vertex (`IsRealized`).  So `Γ` is the fundamental group of the complex of cliques, and one
can read it off the edges.

* `isRealized_unit`: the trivial group, by a point.
* `isRealized_int`: the infinite cyclic group, by a circle with four edges.
* `IsRealized.hnn`: **if `Γ` is realized, and `a`, `b` in `Γ` have infinite order, then
  `⟨Γ, t | t * b = a * t⟩` is realized.**
* `IsRealized.congr`: isomorphic groups.

The graphs are explicit.  In the third statement the new graph contains the old one as a full
subgraph, see `grow_adj` and `grow_old`.
-/

namespace GroupApproximation.Aspherical

open Topology Set
open scoped unitInterval

noncomputable section

open IsCut (seamSet)

/-! ## All elements have laps -/

namespace Lap

variable {V : Type} {G : SimpleGraph V} {Γ : Type} [Group Γ] {γ : Voltage G Γ} {v₀ : V} {a b : Γ}

/-- The walk that stays at `v₀`. -/
def rest₀ (γ : Voltage G Γ) (v₀ : V) : Lap γ v₀ 1 where
  walk _ := v₀
  len := 0
  start := rfl
  step _ := Or.inl rfl
  rest _ _ := rfl
  elt := rfl

/-- A product, with the first factor split off. -/
theorem upTo_head (χ : ℕ → Γ) (N : ℕ) : upTo χ (N + 1) = χ 0 * upTo (fun j ↦ χ (j + 1)) N := by
  induction N with
  | zero => rw [upTo_succ, upTo_zero, upTo_zero, one_mul, mul_one]
  | succ N ih => rw [upTo_succ, ih, upTo_succ, mul_assoc]

/-- The product along a walk that is run backwards. -/
theorem upTo_back (γ : Voltage G Γ) (w : ℕ → V) (hw : ∀ k, Close G (w k) (w (k + 1))) (N : ℕ) :
    upTo (fun k ↦ γ.g (w (N - k)) (w (N - (k + 1)))) N =
      (upTo (fun k ↦ γ.g (w k) (w (k + 1))) N)⁻¹ := by
  induction N with
  | zero => rw [upTo_zero, upTo_zero, inv_one]
  | succ N ih =>
    have e : ∀ j, N + 1 - (j + 1) = N - j := fun j ↦ by omega
    rw [upTo_head, upTo_succ, mul_inv_rev, ← ih]
    refine congrArg₂ (· * ·) ?_ (upTo_congr fun k _ ↦ ?_)
    · exact (congrArg₂ γ.g (congrArg w (Nat.sub_zero _)) (congrArg w (e 0))).trans
        (γ.g_symm (hw N))
    · exact congrArg₂ γ.g (congrArg w (e k)) (congrArg w (e (k + 1)))

theorem back_step (l : Lap γ v₀ a) (k : ℕ) :
    Close G (l.walk (l.len - k)) (l.walk (l.len - (k + 1))) := by
  rcases Nat.lt_or_ge k l.len with h | h
  · rw [show l.len - k = l.len - (k + 1) + 1 by omega]
    exact (l.step _).symm
  · rw [Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_of_le (show l.len ≤ k + 1 by omega)]
    exact Or.inl rfl

/-- **The walk back.** -/
def inv (l : Lap γ v₀ a) : Lap γ v₀ a⁻¹ where
  walk k := l.walk (l.len - k)
  len := l.len
  start := (congrArg l.walk (Nat.sub_zero _)).trans (l.rest l.len le_rfl)
  step := l.back_step
  rest _ h := (congrArg l.walk (Nat.sub_eq_zero_of_le h)).trans l.start
  elt := (upTo_back γ l.walk l.step l.len).trans (congrArg Inv.inv l.elt)

variable (γ v₀) in
/-- The elements that have laps. -/
def elements : Subgroup Γ where
  carrier := {a | Nonempty (Lap γ v₀ a)}
  mul_mem' := fun ⟨l⟩ ⟨l'⟩ ↦ ⟨l.mul l'⟩
  one_mem' := ⟨rest₀ γ v₀⟩
  inv_mem' := fun ⟨l⟩ ↦ ⟨l.inv⟩

end Lap

/-! ## Realized groups -/

/-- `Γ` is the fundamental group of the complex of cliques of a finite graph, and this is given by
elements on the edges. -/
def IsRealized (Γ : Type) [Group Γ] : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (γ : Voltage G Γ) (v₀ : V),
    γ.transport.Full ∧ γ.transport.Faithful ∧ ∀ a, Nonempty (Lap γ v₀ a)

/-- **The HNN extension of a realized group over infinite cyclic subgroups is realized.** -/
theorem IsRealized.hnn {Γ : Type} [Group Γ] (h : IsRealized Γ) {a b : Γ}
    (hb : Function.Injective (zpowersHom Γ b)) (ha : Function.Injective (zpowersHom Γ a)) :
    IsRealized (Letter hb ha) := by
  obtain ⟨V, _, _, G, γ, v₀, h₁, h₂, h₃⟩ := h
  obtain ⟨l⟩ := h₃ a
  obtain ⟨l'⟩ := h₃ b
  refine ⟨Grown l l', inferInstance, inferInstance, grow l l', growVoltage l l' hb ha,
    growOld l l' v₀, grow_full l l' hb ha h₁ h₂, grow_faithful l l' hb ha h₁ h₂, fun c ↦ ?_⟩
  have e := letter_gen hb ha (Lap.elements (growVoltage l l' hb ha) (growOld l l' v₀))
    (fun g ↦ (h₃ g).elim fun k ↦ ⟨oldLap l l' hb ha k⟩) ⟨letterLap l l' hb ha⟩
  exact (e.symm ▸ Subgroup.mem_top c :
    c ∈ Lap.elements (growVoltage l l' hb ha) (growOld l l' v₀))

/-- A group isomorphic to a realized group is realized. -/
theorem IsRealized.congr {Γ Γ' : Type} [Group Γ] [Group Γ'] (h : IsRealized Γ) (e : Γ ≃* Γ') :
    IsRealized Γ' := by
  obtain ⟨V, _, _, G, γ, v₀, h₁, h₂, h₃⟩ := h
  refine ⟨V, inferInstance, inferInstance, G, γ.map e.toMonoidHom, v₀, ?_, ?_, fun a ↦ ?_⟩
  · intro x y g
    obtain ⟨p, hp⟩ := h₁ x y (e.symm g)
    refine ⟨p, ?_⟩
    rw [γ.transport_map]
    change e (γ.transport.hol p) = g
    rw [hp, e.apply_symm_apply]
  · intro x p hp
    rw [γ.transport_map] at hp
    have hp' : e (γ.transport.hol p) = 1 := hp
    exact h₂ x p ((map_eq_one_iff e e.injective).1 hp')
  · obtain ⟨l⟩ := h₃ (e.symm a)
    have k : Lap (γ.map e.toMonoidHom) v₀ (e.toMonoidHom (e.symm a)) :=
      l.map id e.toMonoidHom (fun _ _ k ↦ k) fun _ _ ↦ rfl
    exact ⟨k.cast (e.apply_symm_apply a)⟩

/-! ## A point -/

/-- The trivial elements on the edges. -/
def oneVoltage {V : Type} (G : SimpleGraph V) (Γ : Type) [Group Γ] : Voltage G Γ where
  g _ _ := 1
  self _ := rfl
  symm _ _ _ := inv_one.symm
  tri _ _ _ _ _ _ := one_mul 1

/-- The graph with one vertex. -/
abbrev dot : SimpleGraph Unit := ⊥

instance : Subsingleton (Realization dot) := by
  have e : ∀ x : Realization dot, x.1 () = 1 := fun x ↦
    (Fintype.sum_unique x.1).symm.trans (sum_eq_one x.2)
  exact ⟨fun x y ↦ Subtype.ext (funext fun _ ↦ (e x).trans (e y).symm)⟩

theorem dot_full : (oneVoltage dot Unit).transport.Full := by
  intro x y g
  obtain rfl := Subsingleton.elim x y
  exact ⟨Path.refl x, rfl⟩

theorem dot_faithful : (oneVoltage dot Unit).transport.Faithful := by
  intro x p _
  obtain rfl : p = Path.refl x := Path.ext (funext fun _ ↦ Subsingleton.elim _ _)
  exact Path.Homotopic.refl _

/-- The trivial group is realized by a point. -/
theorem isRealized_unit : IsRealized Unit :=
  ⟨Unit, inferInstance, inferInstance, dot, oneVoltage dot Unit, (), dot_full, dot_faithful,
    fun _ ↦ ⟨Lap.rest₀ _ _⟩⟩

/-! ## A circle with four edges -/

/-- One more vertex `n`, joined to `c`. -/
def tail {V : Type} (G : SimpleGraph V) (c : V) : SimpleGraph (V ⊕ Unit) := hang G fun _ ↦ {c}

theorem tail_isFold {V : Type} (G : SimpleGraph V) (c : V) :
    IsFold (tail G c) G Sum.inl (Sum.elim id fun _ ↦ c) :=
  hang_isFold (fun _ ↦ rfl) fun _ _ h ↦ Or.inl h

theorem tail_new {V : Type} {G : SimpleGraph V} {c : V} {v : V ⊕ Unit}
    (h : (tail G c).Adj (Sum.inr ()) v) : v = Sum.inl c := by
  rcases v with v | v
  · exact congrArg Sum.inl (hang_inr_inl.1 h)
  · exact absurd h hang_inr_inr

/-- The vertices of a walk with three edges. -/
abbrev Four : Type := ((Unit ⊕ Unit) ⊕ Unit) ⊕ Unit

/-- The four vertices. -/
def p₀ : Four := Sum.inl (Sum.inl (Sum.inl ()))
@[inherit_doc p₀] def p₁ : Four := Sum.inl (Sum.inl (Sum.inr ()))
@[inherit_doc p₀] def p₂ : Four := Sum.inl (Sum.inr ())
@[inherit_doc p₀] def p₃ : Four := Sum.inr ()

/-- The walk `p₀, p₁, p₂, p₃`. -/
def line : SimpleGraph Four := tail (tail (tail dot ()) (Sum.inr ())) (Sum.inr ())

theorem tail_spec {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (c : V)
    (h : (oneVoltage G Unit).transport.Full ∧ (oneVoltage G Unit).transport.Faithful) :
    (oneVoltage (tail G c) Unit).transport.Full ∧ (oneVoltage (tail G c) Unit).transport.Faithful :=
  ⟨(tail_isFold G c).full h.1, (tail_isFold G c).faithful h.1 h.2⟩

theorem line_spec : (oneVoltage line Unit).transport.Full ∧
    (oneVoltage line Unit).transport.Faithful :=
  tail_spec _ (tail_spec _ (tail_spec _ ⟨dot_full, dot_faithful⟩))

theorem line_01 : line.Adj p₀ p₁ :=
  hang_inl_inl.2 (hang_inl_inl.2 (SimpleGraph.Adj.symm (hang_inr_inl.2 rfl)))

theorem line_12 : line.Adj p₁ p₂ :=
  hang_inl_inl.2 (SimpleGraph.Adj.symm (hang_inr_inl.2 rfl))

theorem line_23 : line.Adj p₂ p₃ := SimpleGraph.Adj.symm (hang_inr_inl.2 rfl)

theorem line_3 {v : Four} (h : line.Adj p₃ v) : v = p₂ := tail_new h

theorem line_20 : ¬ line.Adj p₂ p₀ := fun h ↦
  Sum.inl_ne_inr (Sum.inl.inj (tail_new (hang_inl_inl.1 h)))

/-- The new edge, from the last vertex to the first one. -/
def lastEdge (u u' : Four) : Prop := u = p₃ ∧ u' = p₀

theorem p₃_ne_p₀ : p₃ ≠ p₀ := Sum.inr_ne_inl

/-- The new edge gets the generator of `ℤ`. -/
def circleSeam : Seam (oneVoltage line (Multiplicative ℤ)) lastEdge {p₃} {p₀} where
  e _ _ := Multiplicative.ofAdd 1
  left _ _ h := h.1
  right _ _ h := h.2
  disjoint u h h' := p₃_ne_p₀ ((show u = p₃ from h).symm.trans h')
  apart u u' h h' k := by
    obtain rfl : u = p₃ := h
    obtain rfl : u' = p₀ := h'
    exact absurd (line_3 k) (fun e ↦ Sum.inl_ne_inr (Sum.inl.inj e))
  leftSide _ _ _ _ _ _ := one_mul _
  rightSide _ _ _ _ _ _ := mul_one _
  full u u' v h k k' := by
    obtain ⟨rfl, rfl⟩ := h
    rw [line_3 k] at k'
    exact line_20 k'

/-- The circle with four edges. -/
def circle : SimpleGraph Four := sew line lastEdge

/-- The elements on the edges of the circle. -/
def circleVoltage : Voltage circle (Multiplicative ℤ) := circleSeam.sew

/-- The wall is a point: the middle of the new edge. -/
theorem circle_wall : Subsingleton (seamSet circle {p₃} {p₀}) := by
  have single : ∀ (x : Four → ℝ) (u : Four), mass {u} x = x u := by
    intro x u
    have z : ∀ w, w ≠ u → ({u} : Set Four).indicator x w = 0 := fun w hw ↦
      Set.indicator_of_notMem (show w ∉ ({u} : Set Four) from hw) x
    unfold mass
    rw [Fintype.sum_eq_single u z]
    exact Set.indicator_of_mem (Set.mem_singleton u) x
  have e : ∀ v : seamSet circle {p₃} {p₀}, ∀ u, v.1.1 u = if u = p₃ ∨ u = p₀ then 1 / 2 else 0 := by
    intro v u
    split_ifs with h
    · rcases h with rfl | rfl
      · exact (single _ _).symm.trans v.2.1
      · exact (single _ _).symm.trans v.2.2
    · rw [not_or] at h
      exact circleSeam.isCut.seam_zero v h.1 h.2
  exact ⟨fun v w ↦ Subtype.ext (Subtype.ext (funext fun u ↦ (e v u).trans (e w u).symm))⟩

/-- **The circle has the fundamental group `ℤ`.** -/
theorem circle_spec : circleVoltage.transport.Full ∧ circleVoltage.transport.Faithful := by
  have hc : IsCut circle line {p₃} {p₀} := circleSeam.isCut
  have k₀ : circle.Adj p₃ p₀ := circleSeam.adj_iff.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨v₀, -⟩ := hc.exists_mid (u := p₃) (u' := p₀) rfl rfl k₀
  have hs := circle_wall
  have : PathConnectedSpace (seamSet circle {p₃} {p₀}) :=
    ⟨⟨v₀⟩, fun v w ↦ (Subsingleton.elim v w) ▸ Joined.refl v⟩
  have old : ∀ u v, line.Adj u v → circleVoltage.g u v =
      (1 : Unit →* Multiplicative ℤ) ((oneVoltage line Unit).g u v) :=
    fun u v k ↦ circleSeam.val_old k
  have l : base (hc.left v₀) = p₃ := by
    have e := base_spec (hc.left v₀)
    rw [hc.left_apply] at e
    exact Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul e)
  have r : base (hc.right v₀) = p₀ := by
    have e := base_spec (hc.right v₀)
    rw [hc.right_apply] at e
    exact Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul e)
  have cross : circleVoltage.g p₃ p₀ = Multiplicative.ofAdd 1 := circleSeam.val_new ⟨rfl, rfl⟩
  constructor
  · refine hc.full _ old line_spec.1 v₀ fun S _ h ↦ eq_top_iff.2 fun x _ ↦ ?_
    rw [l, r, cross] at h
    have e := S.zpow_mem h x.toAdd
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one] at e
    exact e
  · refine hc.faithful _ old line_spec.1 line_spec.2 v₀ fun Λ _ f s _ ↦
      ⟨zpowersHom Λ s, MonoidHom.ext fun x ↦ ?_, ?_⟩
    · rw [show x = 1 from rfl, map_one, map_one]
    · rw [l, r, cross, zpowersHom_one]

/-- The lap around the circle. -/
def circleLap : Lap circleVoltage p₀ (Multiplicative.ofAdd 1) := by
  have a : ∀ {u v}, line.Adj u v → circle.Adj u v := fun k ↦ circleSeam.adj_iff.2 (Or.inl k)
  refine (Lap.square circleVoltage (Or.inr (a line_01)) (Or.inr (a line_12)) (Or.inr (a line_23))
    (Or.inr (circleSeam.adj_iff.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))))).cast ?_
  have e₁ : circleVoltage.g p₀ p₁ = 1 := circleSeam.val_old line_01
  have e₂ : circleVoltage.g p₁ p₂ = 1 := circleSeam.val_old line_12
  have e₃ : circleVoltage.g p₂ p₃ = 1 := circleSeam.val_old line_23
  have e₄ : circleVoltage.g p₃ p₀ = Multiplicative.ofAdd 1 := circleSeam.val_new ⟨rfl, rfl⟩
  rw [e₁, e₂, e₃, e₄, one_mul, one_mul, one_mul]

/-- **The infinite cyclic group is realized** by a circle with four edges. -/
theorem isRealized_int : IsRealized (Multiplicative ℤ) := by
  refine ⟨Four, inferInstance, inferInstance, circle, circleVoltage, p₀, circle_spec.1,
    circle_spec.2, fun a ↦ ?_⟩
  have h : Multiplicative.ofAdd (1 : ℤ) ∈ Lap.elements circleVoltage p₀ := ⟨circleLap⟩
  have e := (Lap.elements circleVoltage p₀).zpow_mem h a.toAdd
  rw [← ofAdd_zsmul, smul_eq_mul, mul_one] at e
  exact e

end

end GroupApproximation.Aspherical
