/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Aspherical.LineGraph

/-!
# Attaching a cylinder keeps a complex aspherical

**Theorem** (`grow_isAsph`).  Let `G` be a finite graph with elements of a group `Γ` on its edges,
such that the transport on the complex of cliques is full and faithful, and let this complex be
aspherical.  Then the complex of the graph `grow` of `Loops.lean`, with the fundamental group
`⟨Γ, t | a * t = t * b⟩`, is aspherical too.

*The proof.*  Cut the new complex along the wall in the middle of the cylinder.

* What is left folds back onto `G`, so it is aspherical.  Its loops inject, because `Γ` is contained
  in the larger group.
* The edges through the wall run in a zigzag around the cylinder.  So their line graph is a circle
  (`cylinder_isLine`), and the wall is a circle.  One of its loops has the element `b` of infinite
  order, seen from one side.  So its loops inject as well.

Now the wall lemma gives the theorem.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace SmoothAsphericalDimFour.Aspherical

open Topology Set

noncomputable section

open IsCut (seamSet)

/-! ## The vertices of a circle, in their order -/

section Spot

variable {X : Type} {n : ℕ} {p q : ZMod n → X}

/-- The vertex with the number `k`, if `p` lists the even vertices and `q` the odd ones. -/
def spot (p q : ZMod n → X) (k : ℕ) : X :=
  if k % 2 = 0 then p ((k / 2 : ℕ) : ZMod n) else q ((k / 2 : ℕ) : ZMod n)

theorem spot_even (v : ℕ) : spot p q (2 * v) = p (v : ZMod n) := by
  unfold spot
  rw [if_pos (by omega), show 2 * v / 2 = v by omega]

theorem spot_odd (v : ℕ) : spot p q (2 * v + 1) = q (v : ZMod n) := by
  unfold spot
  rw [if_neg (by omega), show (2 * v + 1) / 2 = v by omega]

theorem spot_next (v : ℕ) : spot p q (2 * v + 1 + 1) = p ((v : ZMod n) + 1) := by
  rw [show 2 * v + 1 + 1 = 2 * (v + 1) by ring, spot_even, Nat.cast_add, Nat.cast_one]

theorem spot_wrap : spot p q (2 * n) = spot p q 0 :=
  (spot_even n).trans ((congrArg p ((ZMod.natCast_self n).trans Nat.cast_zero.symm)).trans
    (spot_even 0).symm)

theorem natCast_eq {v w : ℕ} (hv : v ≤ n) (hw : w ≤ n) (e : (v : ZMod n) = (w : ZMod n)) :
    v = w ∨ (v = 0 ∧ w = n) ∨ (v = n ∧ w = 0) := by
  have e' : v % n = w % n := (ZMod.natCast_eq_natCast_iff' v w n).1 e
  rcases hv.lt_or_eq with hv | hv <;> rcases hw.lt_or_eq with hw | hw
  · rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hw] at e'
    exact Or.inl e'
  · rw [Nat.mod_eq_of_lt hv, hw, Nat.mod_self] at e'
    exact Or.inr (Or.inl ⟨e', hw⟩)
  · rw [Nat.mod_eq_of_lt hw, hv, Nat.mod_self] at e'
    exact Or.inr (Or.inr ⟨hv, e'.symm⟩)
  · exact Or.inl (hv.trans hw.symm)

/-- The vertices are different, except that the last number is again the first vertex. -/
theorem spot_inj (hp : Function.Injective p) (hq : Function.Injective q) (hpq : ∀ i j, p i ≠ q j)
    {v w : ℕ} (hv : v ≤ 2 * n) (hw : w ≤ 2 * n) (e : spot p q v = spot p q w) :
    v = w ∨ (v = 0 ∧ w = 2 * n) ∨ (v = 2 * n ∧ w = 0) := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' v <;> obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' w
  · rw [spot_even, spot_even] at e
    have k := natCast_eq (show i ≤ n by omega) (show j ≤ n by omega) (hp e)
    omega
  · rw [spot_even, spot_odd] at e
    exact absurd e (hpq _ _)
  · rw [spot_odd, spot_even] at e
    exact absurd e.symm (hpq _ _)
  · rw [spot_odd, spot_odd] at e
    have k := natCast_eq (show i ≤ n by omega) (show j ≤ n by omega) (hq e)
    omega

/-- Vertices with numbers that differ by at most one, also around the end, are equal or joined. -/
theorem close_spot {H : SimpleGraph X} (hx : ∀ k, Close H (spot p q k) (spot p q (k + 1))) {v w : ℕ}
    (h : (v = w ∨ v + 1 = w ∨ w + 1 = v) ∨ (v = 0 ∧ w + 1 = 2 * n) ∨ (w = 0 ∧ v + 1 = 2 * n)) :
    Close H (spot p q v) (spot p q w) := by
  rcases h with (rfl | rfl | rfl) | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inl rfl
  · exact hx v
  · exact (hx w).symm
  · have k := hx w
    rw [h, spot_wrap] at k
    exact k.symm
  · have k := hx v
    rw [h, spot_wrap] at k
    exact k

end Spot

/-! ## The zigzag through the wall of a cylinder -/

section Zigzag

variable {V : Type} {n : ℕ}

theorem c_inj {v w : ℕ} (hv : v ≤ 2 * n) (hw : w ≤ 2 * n)
    (e : (spot c₀ c₁ v : Cyl V n) = spot c₀ c₁ w) :
    v = w ∨ (v = 0 ∧ w = 2 * n) ∨ (v = 2 * n ∧ w = 0) :=
  spot_inj (p := (c₀ : ZMod n → Cyl V n)) (q := c₁)
    (fun _ _ k ↦ Sum.inr.inj (Sum.inl.inj (Sum.inl.inj k)))
    (fun _ _ k ↦ Sum.inr.inj (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj k))))
    (fun _ _ k ↦ Sum.inr_ne_inl (Sum.inl.inj (Sum.inl.inj k))) hv hw e

theorem m_inj {v w : ℕ} (hv : v ≤ 2 * n) (hw : w ≤ 2 * n)
    (e : (spot m₀ m₁ v : Cyl V n) = spot m₀ m₁ w) :
    v = w ∨ (v = 0 ∧ w = 2 * n) ∨ (v = 2 * n ∧ w = 0) :=
  spot_inj (p := (m₀ : ZMod n → Cyl V n)) (q := m₁)
    (fun _ _ k ↦ Sum.inr.inj k) (fun _ _ k ↦ Sum.inr.inj (Sum.inl.inj k))
    (fun _ _ k ↦ Sum.inr_ne_inl k) hv hw e

/-- The edge with the number `k` of the zigzag. -/
theorem seam_at (k : ℕ) :
    seamRel (spot c₀ c₁ (k / 2) : Cyl V n) (spot m₀ m₁ ((k + 1) / 2)) := by
  obtain ⟨v, rfl | rfl | rfl | rfl⟩ :
      ∃ v, k = 4 * v ∨ k = 4 * v + 1 ∨ k = 4 * v + 2 ∨ k = 4 * v + 3 := ⟨k / 4, by omega⟩
  · rw [show 4 * v / 2 = 2 * v by omega, show (4 * v + 1) / 2 = 2 * v by omega, spot_even,
      spot_even]
    exact ⟨v, Or.inl ⟨rfl, rfl⟩⟩
  · rw [show (4 * v + 1) / 2 = 2 * v by omega, show (4 * v + 1 + 1) / 2 = 2 * v + 1 by omega,
      spot_even, spot_odd]
    exact ⟨v, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · rw [show (4 * v + 2) / 2 = 2 * v + 1 by omega, show (4 * v + 2 + 1) / 2 = 2 * v + 1 by omega,
      spot_odd, spot_odd]
    exact ⟨v, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · rw [show (4 * v + 3) / 2 = 2 * v + 1 by omega,
      show (4 * v + 3 + 1) / 2 = 2 * v + 1 + 1 by omega, spot_odd, spot_next]
    exact ⟨v, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

/-- Every edge through the wall has a number. -/
theorem exists_number [NeZero n] {u u' : Cyl V n} (h : seamRel u u') :
    ∃ k < 4 * n, spot c₀ c₁ (k / 2) = u ∧ spot m₀ m₁ ((k + 1) / 2) = u' := by
  obtain ⟨i, h⟩ := h
  have hi := ZMod.val_lt i
  have ei : ((i.val : ℕ) : ZMod n) = i := ZMod.natCast_zmod_val i
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨4 * i.val, by omega, ?_, ?_⟩
    · rw [show 4 * i.val / 2 = 2 * i.val by omega, spot_even, ei]
    · rw [show (4 * i.val + 1) / 2 = 2 * i.val by omega, spot_even, ei]
  · refine ⟨4 * i.val + 1, by omega, ?_, ?_⟩
    · rw [show (4 * i.val + 1) / 2 = 2 * i.val by omega, spot_even, ei]
    · rw [show (4 * i.val + 1 + 1) / 2 = 2 * i.val + 1 by omega, spot_odd, ei]
  · refine ⟨4 * i.val + 2, by omega, ?_, ?_⟩
    · rw [show (4 * i.val + 2) / 2 = 2 * i.val + 1 by omega, spot_odd, ei]
    · rw [show (4 * i.val + 2 + 1) / 2 = 2 * i.val + 1 by omega, spot_odd, ei]
  · refine ⟨4 * i.val + 3, by omega, ?_, ?_⟩
    · rw [show (4 * i.val + 3) / 2 = 2 * i.val + 1 by omega, spot_odd, ei]
    · rw [show (4 * i.val + 3 + 1) / 2 = 2 * i.val + 1 + 1 by omega, spot_next, ei]

variable {G : SimpleGraph V} {f g : ZMod n → V}

theorem c_step (k : ℕ) : Close (cylOpen G f g) (spot c₀ c₁ k) (spot c₀ c₁ (k + 1)) := by
  obtain ⟨v, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [spot_even, spot_odd]
    exact Or.inr (hang_inl_inl.2 (hang_inl_inl.2 (hang_inr_inl.2 (Or.inr (Or.inl rfl)))))
  · rw [spot_odd, spot_next]
    exact Or.inr (hang_inl_inl.2 (hang_inl_inl.2 (SimpleGraph.Adj.symm (hang_inr_inl.2 (Or.inr
      (Or.inr (congrArg Sum.inr (add_sub_cancel_right (v : ZMod n) 1).symm)))))))

theorem m_step (k : ℕ) : Close (cylOpen G f g) (spot m₀ m₁ k) (spot m₀ m₁ (k + 1)) := by
  obtain ⟨v, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [spot_even, spot_odd]
    exact Or.inr (hang_inr_inl.2 (Or.inr (Or.inl rfl)))
  · rw [spot_odd, spot_next]
    exact Or.inr (SimpleGraph.Adj.symm (hang_inr_inl.2 (Or.inr (Or.inr
      (congrArg Sum.inr (add_sub_cancel_right (v : ZMod n) 1).symm)))))

/-- **The edges through the wall of a cylinder form a circle.** -/
theorem cylinder_isLine [NeZero n] (hn : 2 ≤ n)
    (h : IsCut (cylinder G f g) (cylOpen G f g) cSide mSide)
    (hs : ∀ u ∈ cSide, ∀ u' ∈ mSide, (cylinder G f g).Adj u u' ↔ seamRel u u') :
    IsLine (cylinder G f g) cSide mSide (necklace (4 * n))
      (fun k ↦ spot c₀ c₁ (k.1 / 2)) (fun k ↦ spot m₀ m₁ ((k.1 + 1) / 2)) := by
  have hN : 4 ≤ 4 * n := by omega
  have hc : ∀ k, Close (cylinder G f g) (spot c₀ c₁ k) (spot c₀ c₁ (k + 1)) := fun k ↦
    h.close_le (c_step k)
  have hm : ∀ k, Close (cylinder G f g) (spot m₀ m₁ k) (spot m₀ m₁ (k + 1)) := fun k ↦
    h.close_le (m_step k)
  -- equal ends, in terms of the numbers
  have ec : ∀ {j k : ℕ}, j < 4 * n → k < 4 * n →
      (spot c₀ c₁ (j / 2) : Cyl V n) = spot c₀ c₁ (k / 2) → j / 2 = k / 2 := by
    intro j k hj hk e
    have := c_inj (show j / 2 ≤ 2 * n by omega) (show k / 2 ≤ 2 * n by omega) e
    omega
  have em : ∀ {j k : ℕ}, j < 4 * n → k < 4 * n →
      (spot m₀ m₁ ((j + 1) / 2) : Cyl V n) = spot m₀ m₁ ((k + 1) / 2) →
        (j + 1) / 2 = (k + 1) / 2 ∨ ((j + 1) / 2 = 0 ∧ (k + 1) / 2 = 2 * n) ∨
          ((j + 1) / 2 = 2 * n ∧ (k + 1) / 2 = 0) := fun hj hk e ↦
    m_inj (by omega) (by omega) e
  have number : ∀ j k : Fin (4 * n), (cylinder G f g).Adj (spot c₀ c₁ (j.1 / 2))
      (spot m₀ m₁ ((k.1 + 1) / 2)) → ∃ i < 4 * n, i / 2 = j.1 / 2 ∧
        ((i + 1) / 2 = (k.1 + 1) / 2 ∨ ((i + 1) / 2 = 0 ∧ (k.1 + 1) / 2 = 2 * n) ∨
          ((i + 1) / 2 = 2 * n ∧ (k.1 + 1) / 2 = 0)) := by
    intro j k e
    obtain ⟨i, hi, e₁, e₂⟩ := exists_number
      ((hs _ (seam_left (seam_at j.1)) _ (seam_right (seam_at k.1))).1 e)
    exact ⟨i, hi, ec hi j.2 e₁, em hi k.2 e₂⟩
  have share : ∀ j k : Fin (4 * n), Close (necklace (4 * n)) j k ↔
      (spot c₀ c₁ (j.1 / 2) : Cyl V n) = spot c₀ c₁ (k.1 / 2) ∨
        (spot m₀ m₁ ((j.1 + 1) / 2) : Cyl V n) = spot m₀ m₁ ((k.1 + 1) / 2) := by
    intro j k
    have hj := j.2
    have hk := k.2
    refine (close_necklace hN).trans ⟨fun e ↦ ?_, fun e ↦ ?_⟩
    · have e' : j.1 / 2 = k.1 / 2 ∨ (j.1 + 1) / 2 = (k.1 + 1) / 2 ∨
          ((j.1 + 1) / 2 = 0 ∧ (k.1 + 1) / 2 = 2 * n) ∨
            ((j.1 + 1) / 2 = 2 * n ∧ (k.1 + 1) / 2 = 0) := by omega
      rcases e' with e | e | ⟨e, e'⟩ | ⟨e, e'⟩
      · exact Or.inl (congrArg _ e)
      · exact Or.inr (congrArg _ e)
      · rw [e, e', spot_wrap]
        exact Or.inr rfl
      · rw [e, e', spot_wrap]
        exact Or.inr rfl
    · rcases e with e | e
      · have := ec hj hk e
        omega
      · have := em hj hk e
        omega
  constructor
  · exact fun k ↦ seam_left (seam_at k.1)
  · exact fun k ↦ seam_right (seam_at k.1)
  · exact fun k ↦ (hs _ (seam_left (seam_at k.1)) _ (seam_right (seam_at k.1))).2 (seam_at k.1)
  · intro u hu u' hu' k
    obtain ⟨i, hi, e, e'⟩ := exists_number ((hs u hu u' hu').1 k)
    exact ⟨⟨i, hi⟩, e, e'⟩
  · intro j k e e'
    have hj := j.2
    have hk := k.2
    have := ec hj hk e
    have := em hj hk e'
    exact Fin.ext (by omega)
  · have back : ∀ j k : Fin (4 * n), spot c₀ c₁ (j.1 / 2) = (spot c₀ c₁ (k.1 / 2) : Cyl V n) →
        Close (cylinder G f g) (spot m₀ m₁ ((j.1 + 1) / 2)) (spot m₀ m₁ ((k.1 + 1) / 2)) := by
      intro j k e
      have := ec j.2 k.2 e
      exact close_spot hm (v := (j.1 + 1) / 2) (w := (k.1 + 1) / 2) (by omega)
    have front : ∀ j k : Fin (4 * n),
        spot m₀ m₁ ((j.1 + 1) / 2) = (spot m₀ m₁ ((k.1 + 1) / 2) : Cyl V n) →
        Close (cylinder G f g) (spot c₀ c₁ (j.1 / 2)) (spot c₀ c₁ (k.1 / 2)) := by
      intro j k e
      have hj := j.2
      have hk := k.2
      have := em hj hk e
      exact close_spot hc (v := j.1 / 2) (w := k.1 / 2) (by omega)
    intro j k
    refine (share j k).trans ⟨fun h ↦ ⟨h, ?_, ?_⟩, fun h ↦ h.1⟩
    · exact h.elim (fun e ↦ Or.inl e) (front j k)
    · exact h.elim (back j k) (fun e ↦ Or.inl e)
  · intro j k e e'
    have hj := j.2
    have hk := k.2
    obtain ⟨i, hi, a, b⟩ := number j k e
    obtain ⟨i', hi', a', b'⟩ := number k j e'
    refine (share j k).1 ((close_necklace hN).2 ?_)
    rcases b with b | b | b <;> rcases b' with b' | b' | b' <;> omega

end Zigzag

/-! ## One more cylinder -/

section Attach

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n : ℕ} [NeZero n]
  {f g : ZMod n → V} {Γ : Type} [Group Γ]

theorem fine_isAsph (hf : ∀ i, Close G (f i) (f (i + 1))) (h : IsAsph (Realization G)) :
    IsAsph (Realization (fine G f)) :=
  fine_isFold.isAsph ((fineOdd_isFold hf).isAsph h)

/-- **Attaching a cylinder keeps a complex aspherical.** -/
theorem attach_isAsph (γ : Voltage G Γ) {a b : Γ} (hn : 2 ≤ n)
    (hf : ∀ i, Close G (f i) (f (i + 1))) (hg : ∀ i, Close G (g i) (g (i + 1)))
    (hd : ∀ i j, f i ≠ g j) (ea : γ.around f = a) (eb : γ.around g = b)
    (hb : Function.Injective (zpowersHom Γ b)) (ha : Function.Injective (zpowersHom Γ a))
    (h : γ.transport.Full) (h' : γ.transport.Faithful) (h'' : IsAsph (Realization G)) :
    IsAsph (Realization (cylinder G f g)) := by
  let s := attachSeam γ hf hg hd ea eb hb ha
  have hc : IsCut (cylinder G f g) (cylOpen G f g) cSide mSide := s.isCut
  have hs : ∀ u ∈ cSide, ∀ u' ∈ mSide, (cylinder G f g).Adj u u' ↔ seamRel u u' :=
    fun _ hu _ hu' ↦ s.adj_sides hu hu'
  have faithful : (γ.pull (cylBack_simplicial hf hg)).transport.Faithful := by
    rw [pull_cylBack γ hf hg]
    exact fine_faithful _ (inl_step hg) (fine_full γ hf h) (fine_faithful γ hf h h')
  have old : ∀ u v, (cylOpen G f g).Adj u v → (attachVoltage γ hf hg hd ea eb hb ha).g u v =
      (HNNExtension.of : Γ →* Letter hb ha) ((γ.pull (cylBack_simplicial hf hg)).g u v) :=
    fun u v k ↦ s.val_old k
  -- the wall is a circle
  obtain ⟨_, _, -, -, p, -, hp⟩ := exists_wall_loop γ hf hg hc hs
  have circle := necklace_spec (show 4 ≤ 4 * n by omega)
  let W := IsLine.wall hc (cylinder_isLine hn hc hs)
  -- its loops inject into the complement
  have side : ((γ.pull (cylBack_simplicial hf hg)).transport.comap hc.right).Faithful := by
    refine Transport.faithful_of_power (W.faithful_comap circle.2.1) _ p ?_
    exact (congrArg (fun c ↦ Function.Injective (zpowersHom Γ c)) (hp.trans eb)).mpr hb
  exact hc.isAsph (W.isAsph circle.2.2) (fine_isAsph (inl_step hg) (fine_isAsph hf h''))
    (hc.injective_incl (attachVoltage γ hf hg hd ea eb hb ha) old (HNNExtension.of_injective _)
      faithful)
    (InjectiveOnLoops.of_comp (g := hc.retract) side.injectiveOnLoops)

end Attach

/-! ## One step of the tower -/

section Grow

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {Γ : Type} [Group Γ]
  {γ : Voltage G Γ} {v₀ : V} {a b : Γ} (l : Lap γ v₀ a) (l' : Lap γ v₀ b)

/-- **The complex stays aspherical in one step of the tower.** -/
theorem grow_isAsph (hb : Function.Injective (zpowersHom Γ b))
    (ha : Function.Injective (zpowersHom Γ a)) (h : γ.transport.Full) (h' : γ.transport.Faithful)
    (h'' : IsAsph (Realization G)) : IsAsph (Realization (grow l l')) :=
  attach_isAsph (hungVoltage l l') (by unfold size; omega) (leftWalk_step l l')
    (rightWalk_step l l') (walks_disjoint l l') (around_left l l') (around_right l l') hb ha
    (fine_full γ (firstWalk_step l l') h) (fine_faithful γ (firstWalk_step l l') h h')
    (fine_isAsph (firstWalk_step l l') h'')

end Grow

end

end SmoothAsphericalDimFour.Aspherical
