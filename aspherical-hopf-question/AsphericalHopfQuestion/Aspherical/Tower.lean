/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.CutTransport
public import AsphericalHopfQuestion.Aspherical.Loops

/-!
# Attaching a cylinder gives the HNN extension

**Theorem** (`grow_full`, `grow_faithful`).  Let `G` be a finite graph with elements of a group
`Γ` on its edges, such that the transport on the complex of cliques is full and faithful: the
fundamental group is `Γ`.  Let two closed walks at a vertex have the elements `a` and `b` of
infinite order.  Then the explicit finite graph `grow` of `Loops.lean`, which contains `G` as a
full subgraph, has the same property for the group `⟨Γ, t | a * t = t * b⟩`.

*The proof.*  Cut the new complex along the wall in the middle of the cylinder.  What is left folds
back onto `G`.  One loop in the wall runs once around the cylinder (`exists_wall_loop`).  Seen from
the two sides it has the elements `a` and `b`, and to cross the wall costs `t`.  So the group of the
new complex has the presentation of the HNN extension.  It is not needed that the wall is a circle.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Topology Set
open scoped unitInterval

noncomputable section

open IsCut (seamSet half_ne)

/-! ## The seam is a cut -/

theorem Seam.isCut {U : Type} {K : SimpleGraph U} {Γ : Type} [Group Γ] {κ : Voltage K Γ}
    {S : U → U → Prop} {R R' : Set U} (s : Seam κ S R R') : IsCut (Aspherical.sew K S) K R R' where
  disjoint := s.disjoint
  le _ _ k := s.adj_iff.2 (Or.inl k)
  same u v k := by
    rcases s.adj_iff.1 k with k | k | k
    · exact Or.inl k
    · exact Or.inr (Or.inl ⟨s.left u v k, s.right u v k⟩)
    · exact Or.inr (Or.inr ⟨s.left v u k, s.right v u k⟩)
  apart u hu v hv := s.apart u v hu hv
  common _ hu _ hu' k _ k₁ k₂ := s.common ((s.adj_sides hu hu').1 k) k₁ k₂

/-- The middle of an edge across the cut. -/
theorem IsCut.exists_mid {U : Type} [Fintype U] {H K : SimpleGraph U} {R R' : Set U}
    (h : IsCut H K R R') {u u' : U} (hu : u ∈ R) (hu' : u' ∈ R') (k : H.Adj u u') :
    ∃ m : seamSet H R R', ∀ w, m.1.1 w ≠ 0 → w = u ∨ w = u' := by
  classical
  let x : U → ℝ := fun w ↦ if w = u ∨ w = u' then 1 / 2 else 0
  have x₀ : ∀ w, ¬ (w = u ∨ w = u') → x w = 0 := fun w e ↦ if_neg e
  have x₁ : x u = 1 / 2 := if_pos (Or.inl rfl)
  have x₂ : x u' = 1 / 2 := if_pos (Or.inr rfl)
  have xs : ∀ w, x w ≠ 0 → w = u ∨ w = u' := fun w e ↦ not_not.1 fun e' ↦ e (x₀ w e')
  have pos : ∀ w, 0 ≤ x w := by
    intro w
    by_cases e : w = u ∨ w = u'
    · rw [show x w = 1 / 2 from if_pos e]
      norm_num
    · exact (x₀ w e).ge
  have total : ∑ w, x w = 1 := by
    rw [Fintype.sum_eq_add u u' k.ne fun w e ↦ x₀ w (not_or.2 e), x₁, x₂]
    norm_num
  have m₁ : mass R x = 1 / 2 := by
    have z : ∀ w, w ≠ u → R.indicator x w = 0 := by
      intro w e
      by_cases hw : w ∈ R
      · rw [Set.indicator_of_mem hw]
        exact x₀ w (not_or.2 ⟨e, fun e' ↦ h.disjoint w hw (e' ▸ hu')⟩)
      · exact Set.indicator_of_notMem hw x
    unfold mass
    rw [Fintype.sum_eq_single u z, Set.indicator_of_mem hu, x₁]
  have m₂ : mass R' x = 1 / 2 := by
    have z : ∀ w, w ≠ u' → R'.indicator x w = 0 := by
      intro w e
      by_cases hw : w ∈ R'
      · rw [Set.indicator_of_mem hw]
        exact x₀ w (not_or.2 ⟨fun e' ↦ h.disjoint w (e' ▸ hu) hw, e⟩)
      · exact Set.indicator_of_notMem hw x
    unfold mass
    rw [Fintype.sum_eq_single u' z, Set.indicator_of_mem hu', x₂]
  refine ⟨⟨⟨x, ⟨pos, fun v w hne hadj ↦ ?_⟩, Set.toFinite _,
    (finsum_eq_sum_of_fintype _).trans total⟩, m₁, m₂⟩, xs⟩
  by_contra e
  rw [not_or] at e
  rcases xs v e.1 with rfl | rfl <;> rcases xs w e.2 with rfl | rfl
  · exact hne rfl
  · exact hadj k
  · exact hadj k.symm
  · exact hne rfl

/-! ## The loop in the wall of a cylinder -/

section Loop

variable {V : Type} [Fintype V] {G : SimpleGraph V} {n : ℕ} [NeZero n] {f g : ZMod n → V}
  {Γ : Type} [Group Γ] (γ : Voltage G Γ)

/-- **The wall of a cylinder** is connected, and one of its loops has the elements of the two closed
walks, seen from the two sides. -/
theorem exists_wall_loop (hf : ∀ i, Close G (f i) (f (i + 1))) (hg : ∀ i, Close G (g i) (g (i + 1)))
    (h : IsCut (cylinder G f g) (cylOpen G f g) cSide mSide)
    (hs : ∀ u ∈ cSide, ∀ u' ∈ mSide, (cylinder G f g).Adj u u' ↔ seamRel u u') :
    PathConnectedSpace (seamSet (cylinder G f g) cSide mSide) ∧
      ∃ v₀, base (h.left v₀) = c₀ 0 ∧ base (h.right v₀) = m₀ 0 ∧ ∃ p : Path v₀ v₀,
        (γ.pull (cylBack_simplicial hf hg)).transport.hol (p.map h.left.continuous) = γ.around f ∧
        (γ.pull (cylBack_simplicial hf hg)).transport.hol (p.map h.right.continuous) =
          γ.around g := by
  have hm : ∀ u u' : Cyl V n, seamRel u u' → ∃ m : seamSet (cylinder G f g) cSide mSide,
      ∀ w, m.1.1 w ≠ 0 → w = u ∨ w = u' := fun u u' k ↦
    h.exists_mid (seam_left k) (seam_right k) ((hs u (seam_left k) u' (seam_right k)).2 k)
  choose m hm using hm
  -- the two vertices of a middle
  have bl : ∀ u u' (k : seamRel u u'), base (h.left (m u u' k)) = u := by
    intro u u' k
    have e := base_spec (h.left (m u u' k))
    rcases hm u u' k _ (h.support_left _ e) with e' | e'
    · exact e'
    · rw [h.left_apply, e', Set.indicator_of_notMem (h.symm.disjoint u' (seam_right k)),
        mul_zero] at e
      exact absurd rfl e
  have br : ∀ u u' (k : seamRel u u'), base (h.right (m u u' k)) = u' := by
    intro u u' k
    have e := base_spec (h.right (m u u' k))
    rcases hm u u' k _ (h.support_right _ e) with e' | e'
    · rw [h.right_apply, e', Set.indicator_of_notMem (h.disjoint u (seam_left k)), mul_zero] at e
      exact absurd rfl e
    · exact e'
  let L := (γ.pull (cylBack_simplicial hf hg)).transport.comap h.left
  let M := (γ.pull (cylBack_simplicial hf hg)).transport.comap h.right
  -- the straight path between two middles
  have step : ∀ {u u' w w' : Cyl V n} (k : seamRel u u') (k' : seamRel w w'),
      Close (cylinder G f g) u w → Close (cylinder G f g) u' w' → Close (cylinder G f g) u w' →
      Close (cylinder G f g) u' w → ∃ p : Path (m u u' k) (m w w' k'),
        L.hol p = γ.g (cylBack f g u) (cylBack f g w) ∧
        M.hol p = γ.g (cylBack f g u') (cylBack f g w') := by
    intro u u' w w' k k' e₁ e₂ e₃ e₄
    have near : Near (m u u' k).1 (m w w' k').1 := by
      intro p q hp hq
      rcases hm u u' k p hp with rfl | rfl <;> rcases hm w w' k' q hq with rfl | rfl
      · exact e₁
      · exact e₃
      · exact e₄
      · exact e₂
    refine ⟨IsCut.seamPath near, ?_, ?_⟩
    · refine (h.hol_side (γ.pull (cylBack_simplicial hf hg)) (Or.inl rfl) h.left h.left_apply
        near).trans ?_
      rw [bl, bl]
      rfl
    · refine (h.hol_side (γ.pull (cylBack_simplicial hf hg)) (Or.inr rfl) h.right h.right_apply
        near).trans ?_
      rw [br, br]
      rfl
  -- the edges of the seam and of the two circles
  have k₀ : ∀ i, seamRel (c₀ i : Cyl V n) (m₀ i) := fun i ↦ ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  have k₁ : ∀ i, seamRel (c₀ i : Cyl V n) (m₁ i) := fun i ↦ ⟨i, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have k₂ : ∀ i, seamRel (c₁ i : Cyl V n) (m₁ i) := fun i ↦
    ⟨i, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have k₃ : ∀ i, seamRel (c₁ i : Cyl V n) (m₀ (i + 1)) := fun i ↦
    ⟨i, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  have cr : ∀ {u u' : Cyl V n}, seamRel u u' → Close (cylinder G f g) u u' := fun k ↦
    Or.inr ((hs _ (seam_left k) _ (seam_right k)).2 k)
  have cc : ∀ i, Close (cylinder G f g) (c₀ i) (c₁ i) := fun i ↦ Or.inr (h.le _ _
    (hang_inl_inl.2 (hang_inl_inl.2 (hang_inr_inl.2 (Or.inr (Or.inl rfl))))))
  have cc' : ∀ i, Close (cylinder G f g) (c₁ i) (c₀ (i + 1)) := fun i ↦ Or.inr (h.le _ _
    (hang_inl_inl.2 (hang_inl_inl.2 (SimpleGraph.Adj.symm (hang_inr_inl.2 (Or.inr (Or.inr
      (congrArg Sum.inr (add_sub_cancel_right i 1).symm))))))))
  have mm : ∀ i, Close (cylinder G f g) (m₀ i) (m₁ i) := fun i ↦ Or.inr (h.le _ _
    (hang_inr_inl.2 (Or.inr (Or.inl rfl))))
  have mm' : ∀ i, Close (cylinder G f g) (m₁ i) (m₀ (i + 1)) := fun i ↦ Or.inr (h.le _ _
    (SimpleGraph.Adj.symm (hang_inr_inl.2 (Or.inr (Or.inr
      (congrArg Sum.inr (add_sub_cancel_right i 1).symm))))))
  -- four steps
  have s₁ := fun i ↦ step (k₀ i) (k₁ i) (Or.inl rfl) (mm i) (cr (k₁ i)) (cr (k₀ i)).symm
  have s₂ := fun i ↦ step (k₁ i) (k₂ i) (cc i) (Or.inl rfl) (cr (k₁ i)) (cr (k₂ i)).symm
  have s₃ := fun i ↦ step (k₂ i) (k₃ i) (Or.inl rfl) (mm' i) (cr (k₃ i)) (cr (k₂ i)).symm
  have s₄ := fun i ↦ step (k₃ i) (k₀ (i + 1)) (cc' i) (Or.inl rfl) (cr (k₃ i))
    (cr (k₀ (i + 1))).symm
  have block : ∀ i, ∃ p : Path (m _ _ (k₀ i)) (m _ _ (k₀ (i + 1))),
      L.hol p = γ.steps f i ∧ M.hol p = γ.steps g i := by
    intro i
    obtain ⟨p₁, a₁, b₁⟩ := s₁ i
    obtain ⟨p₂, a₂, b₂⟩ := s₂ i
    obtain ⟨p₃, a₃, b₃⟩ := s₃ i
    obtain ⟨p₄, a₄, b₄⟩ := s₄ i
    refine ⟨((p₁.trans p₂).trans p₃).trans p₄, ?_, ?_⟩
    · rw [L.hol_trans, L.hol_trans, L.hol_trans, a₁, a₂, a₃, a₄]
      change γ.g (f i) (f i) * γ.g (f i) (f i) * γ.g (f i) (f i) * γ.g (f i) (f (i + 1)) = _
      rw [γ.self, one_mul, one_mul, one_mul]
      rfl
    · rw [M.hol_trans, M.hol_trans, M.hol_trans, b₁, b₂, b₃, b₄]
      change γ.g (g i) (g i) * γ.g (g i) (g i) * γ.g (g i) (g (i + 1)) *
        γ.g (g (i + 1)) (g (i + 1)) = _
      rw [γ.self, γ.self, one_mul, one_mul, mul_one]
      rfl
  have around : ∀ (k : ℕ) (j : ZMod n), j = (k : ZMod n) →
      ∃ p : Path (m _ _ (k₀ 0)) (m _ _ (k₀ j)),
        L.hol p = along (γ.steps f) k ∧ M.hol p = along (γ.steps g) k := by
    intro k
    induction k with
    | zero =>
      intro j hj
      obtain rfl : j = 0 := hj.trans Nat.cast_zero
      exact ⟨Path.refl _, L.hol_refl _, M.hol_refl _⟩
    | succ k ih =>
      intro j hj
      obtain rfl : j = (k : ZMod n) + 1 := hj.trans (Nat.cast_succ k)
      obtain ⟨p, a, b⟩ := ih _ rfl
      obtain ⟨q, a', b'⟩ := block (k : ZMod n)
      exact ⟨p.trans q, by rw [L.hol_trans, a, a', along_succ], by
        rw [M.hol_trans, b, b', along_succ]⟩
  refine ⟨?_, m _ _ (k₀ 0), bl _ _ _, br _ _ _, around n 0 (ZMod.natCast_self n).symm⟩
  -- the wall is connected
  have j₀ : ∀ i, Joined (m _ _ (k₀ 0)) (m _ _ (k₀ i)) := fun i ↦
    (around i.val i (ZMod.natCast_zmod_val i).symm).elim fun p _ ↦ ⟨p⟩
  have j₁ : ∀ i, Joined (m _ _ (k₀ 0)) (m _ _ (k₁ i)) := fun i ↦
    (j₀ i).trans ((s₁ i).elim fun p _ ↦ ⟨p⟩)
  have j₂ : ∀ i, Joined (m _ _ (k₀ 0)) (m _ _ (k₂ i)) := fun i ↦
    (j₁ i).trans ((s₂ i).elim fun p _ ↦ ⟨p⟩)
  have j₃ : ∀ i, Joined (m _ _ (k₀ 0)) (m _ _ (k₃ i)) := fun i ↦
    (j₂ i).trans ((s₃ i).elim fun p _ ↦ ⟨p⟩)
  have all : ∀ v, Joined (m _ _ (k₀ 0)) v := by
    intro v
    obtain ⟨u, hu, hu0⟩ := exists_of_mass (half_ne v.2.1)
    obtain ⟨u', hu', hu0'⟩ := exists_of_mass (half_ne v.2.2)
    have k : seamRel u u' := by
      rcases close_of_ne_zero v.1.2.1 hu0 hu0' with e | e
      · exact absurd hu' (e ▸ h.disjoint u hu)
      · exact (hs u hu u' hu').1 e
    have near : Near (m u u' k).1 v.1 := by
      intro p q hp hq
      rcases hm u u' k p hp with rfl | rfl
      · exact close_of_ne_zero v.1.2.1 hu0 hq
      · exact close_of_ne_zero v.1.2.1 hu0' hq
    refine Joined.trans ?_ ⟨IsCut.seamPath near⟩
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := id k
    · exact j₀ i
    · exact j₁ i
    · exact j₂ i
    · exact j₃ i
  exact ⟨⟨m _ _ (k₀ 0)⟩, fun v w ↦ (all v).symm.trans (all w)⟩

end Loop

/-! ## One more cylinder -/

section Attach

variable {V : Type} {G : SimpleGraph V} {n : ℕ} {f g : ZMod n → V} {Γ : Type} [Group Γ]
  (γ : Voltage G Γ)

theorem inl_step (hg : ∀ i, Close G (g i) (g (i + 1))) (i : ZMod n) :
    Close (fine G f) (Sum.inl (Sum.inl (g i))) (Sum.inl (Sum.inl (g (i + 1)))) :=
  close_inl.2 (close_inl.2 (hg i))

theorem pull_cylBack (hf : ∀ i, Close G (f i) (f (i + 1))) (hg : ∀ i, Close G (g i) (g (i + 1))) :
    γ.pull (cylBack_simplicial hf hg) = (γ.pull (fineBack_simplicial hf)).pull
      (fineBack_simplicial (inl_step (f := f) hg)) :=
  Voltage.ext_g (by
    rintro ((((v | i) | i) | i) | i) ((((w | j) | j) | j) | j) <;> rfl)

variable [Fintype V] [DecidableEq V] [NeZero n]

/-- Hanging a fine circle on a closed walk does not change the group. -/
theorem fine_full (hf : ∀ i, Close G (f i) (f (i + 1))) (h : γ.transport.Full) :
    (γ.pull (fineBack_simplicial hf)).transport.Full := by
  have e : γ.pull (fineBack_simplicial hf) = (γ.pull (fineOdd_isFold hf).back).pull
      (fine_isFold (G := G) (f := f)).back :=
    Voltage.ext_g (by rintro ((v | i) | i) ((w | j) | j) <;> rfl)
  rw [e]
  exact fine_isFold.full ((fineOdd_isFold hf).full h)

theorem fine_faithful (hf : ∀ i, Close G (f i) (f (i + 1))) (h : γ.transport.Full)
    (h' : γ.transport.Faithful) : (γ.pull (fineBack_simplicial hf)).transport.Faithful := by
  have e : γ.pull (fineBack_simplicial hf) = (γ.pull (fineOdd_isFold hf).back).pull
      (fine_isFold (G := G) (f := f)).back :=
    Voltage.ext_g (by rintro ((v | i) | i) ((w | j) | j) <;> rfl)
  rw [e]
  exact fine_isFold.faithful ((fineOdd_isFold hf).full h) ((fineOdd_isFold hf).faithful h h')

/-- **Attaching a cylinder gives the HNN extension.** -/
theorem attach_spec {a b : Γ} (hf : ∀ i, Close G (f i) (f (i + 1)))
    (hg : ∀ i, Close G (g i) (g (i + 1))) (hd : ∀ i j, f i ≠ g j) (ea : γ.around f = a)
    (eb : γ.around g = b) (hb : Function.Injective (zpowersHom Γ b))
    (ha : Function.Injective (zpowersHom Γ a)) (h : γ.transport.Full)
    (h' : γ.transport.Faithful) :
    (attachVoltage γ hf hg hd ea eb hb ha).transport.Full ∧
      (attachVoltage γ hf hg hd ea eb hb ha).transport.Faithful := by
  have hc : IsCut (cylinder G f g) (cylOpen G f g) cSide mSide :=
    (attachSeam γ hf hg hd ea eb hb ha).isCut
  obtain ⟨_, v₀, hl, hr, p, hp, hp'⟩ := exists_wall_loop γ hf hg hc
    fun u hu u' hu' ↦ (attachSeam γ hf hg hd ea eb hb ha).adj_sides hu hu'
  have full : (γ.pull (cylBack_simplicial hf hg)).transport.Full := by
    rw [pull_cylBack γ hf hg]
    exact fine_full _ (inl_step hg) (fine_full γ hf h)
  have faithful : (γ.pull (cylBack_simplicial hf hg)).transport.Faithful := by
    rw [pull_cylBack γ hf hg]
    exact fine_faithful _ (inl_step hg) (fine_full γ hf h) (fine_faithful γ hf h h')
  have old : ∀ u v, (cylOpen G f g).Adj u v → (attachVoltage γ hf hg hd ea eb hb ha).g u v =
      (HNNExtension.of : Γ →* Letter hb ha) ((γ.pull (cylBack_simplicial hf hg)).g u v) :=
    fun u v k ↦ (attachSeam γ hf hg hd ea eb hb ha).val_old k
  have cross := attachSeam_first γ hf hg hd ea eb hb ha
  constructor
  · refine hc.full _ old full v₀ ?_
    rw [hl, hr, cross]
    exact letter_gen hb ha
  · refine hc.faithful _ old full faithful v₀ ?_
    intro Λ _ φ x k
    have e := k p
    rw [hp, hp', ea, eb] at e
    rw [hl, hr, cross]
    refine letter_lift hb ha φ x fun z ↦ ?_
    have e' : SemiconjBy x (φ b) (φ a) := e.symm
    have e'' : x * φ b ^ z.toAdd = φ a ^ z.toAdd * x := e'.zpow_right z.toAdd
    rw [zpowersHom_apply, zpowersHom_apply, map_zpow, map_zpow]
    exact e''.symm

end Attach

/-! ## One step of the tower -/

section Grow

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {Γ : Type} [Group Γ]
  {γ : Voltage G Γ} {v₀ : V} {a b : Γ} (l : Lap γ v₀ a) (l' : Lap γ v₀ b)
  (hb : Function.Injective (zpowersHom Γ b)) (ha : Function.Injective (zpowersHom Γ a))

theorem grow_spec (h : γ.transport.Full) (h' : γ.transport.Faithful) :
    (growVoltage l l' hb ha).transport.Full ∧ (growVoltage l l' hb ha).transport.Faithful :=
  attach_spec (hungVoltage l l') (leftWalk_step l l') (rightWalk_step l l') (walks_disjoint l l')
    (around_left l l') (around_right l l') hb ha (fine_full γ (firstWalk_step l l') h)
    (fine_faithful γ (firstWalk_step l l') h h')

/-- **The new graph is full for the HNN extension**: every element is the element of a path between
any two points. -/
theorem grow_full (h : γ.transport.Full) (h' : γ.transport.Faithful) :
    (growVoltage l l' hb ha).transport.Full :=
  (grow_spec l l' hb ha h h').1

/-- **The new graph is faithful for the HNN extension**: a loop with the element `1` is
contractible. -/
theorem grow_faithful (h : γ.transport.Full) (h' : γ.transport.Faithful) :
    (growVoltage l l' hb ha).transport.Faithful :=
  (grow_spec l l' hb ha h h').2

end Grow

end

end AsphericalHopfQuestion.Aspherical
