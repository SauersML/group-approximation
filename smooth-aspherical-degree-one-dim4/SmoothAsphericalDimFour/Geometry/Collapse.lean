/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Aspherical.Transfer
public import SmoothAsphericalDimFour.Aspherical.Necklace
public import SmoothAsphericalDimFour.Aspherical.Interface

/-!
# Universality goes up along collapses

For the asphericity of `L`.  If the complex of `H` deforms to that of a graph `G` mapped into it,
and the pulled back group elements make `G` universal, then `H` is universal with its elements
(`universal_of_deform`).  Two moves: removing a dominated vertex (`universal_of_fold`) and removing
a dominated edge (`universal_of_edge`).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency.types false

open Topology Set
open scoped unitInterval

noncomputable section

namespace SmoothAsphericalDimFour.Aspherical

variable {U W Γ : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] [Group Γ]
  {H : SimpleGraph U} {G : SimpleGraph W} {ι : W → U}

/-- The straight homotopy from the identity to `ι ∘ r`. -/
def deformHomotopy (hι : IsSimplicial G H ι) (r : C(Realization H, Realization G))
    (hn : ∀ x, Near x (pushMap ι hι (r x))) :
    (ContinuousMap.id (Realization H)).Homotopy ((pushMap ι hι).comp r) where
  toFun p := straight (hn p.2) p.1
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    have h1 : Continuous fun p : I × Realization H => (p.1 : ℝ) :=
      continuous_subtypeVal.comp continuous_fst
    have h2 : Continuous fun p : I × Realization H => p.2.1 v :=
      (continuous_apply v).comp (continuous_subtypeVal.comp continuous_snd)
    have h3 : Continuous fun p : I × Realization H => (pushMap ι hι (r p.2)).1 v :=
      (continuous_apply v).comp (continuous_subtypeVal.comp
        ((pushMap ι hι).continuous.comp (r.continuous.comp continuous_snd)))
    exact ((continuous_const.sub h1).mul h2).add (h1.mul h3)
  map_zero_left x := (straight (hn x)).source
  map_one_left x := (straight (hn x)).target

/-- **Universality goes up along a deformation retraction.** -/
theorem universal_of_deform (hι : IsSimplicial G H ι) (r : C(Realization H, Realization G))
    (hri : ∀ z, r (pushMap ι hι z) = z) (hn : ∀ x, Near x (pushMap ι hι (r x)))
    (γ : Voltage H Γ) (h : (γ.pull hι).IsUniversal) : γ.IsUniversal := by
  set i := pushMap ι hι with hi
  set K := deformHomotopy hι r hn with hK
  have e : γ.transport.comap i = (γ.pull hι).transport.gauge (γ.shift hι) :=
    γ.transport_push hι
  have cfull : (γ.transport.comap i).Full := by
    intro x y c
    obtain ⟨p, hp⟩ := h.full x y ((γ.shift hι x)⁻¹ * c * γ.shift hι y)
    refine ⟨p, ?_⟩
    rw [e]
    change γ.shift hι x * (γ.pull hι).transport.hol p * (γ.shift hι y)⁻¹ = c
    rw [hp]
    group
  have cfaith : (γ.transport.comap i).Faithful := by
    intro x p hp
    refine h.faithful x p ?_
    rw [e] at hp
    change γ.shift hι x * (γ.pull hι).transport.hol p * (γ.shift hι x)⁻¹ = 1 at hp
    have := congrArg (fun a => (γ.shift hι x)⁻¹ * a * γ.shift hι x) hp
    simpa [mul_assoc] using this
  have full : γ.transport.Full := by
    intro x y c
    let a : Path x (i (r x)) := K.evalAt x
    let b : Path y (i (r y)) := K.evalAt y
    obtain ⟨q, hq⟩ := cfull (r x) (r y) ((γ.transport.hol a)⁻¹ * c * γ.transport.hol b)
    have hq' : γ.transport.hol (q.map i.continuous) = (γ.transport.hol a)⁻¹ * c *
        γ.transport.hol b := hq
    refine ⟨(a.trans (q.map i.continuous)).trans b.symm, ?_⟩
    rw [Transport.hol_trans, Transport.hol_trans, Transport.hol_symm, hq']
    group
  refine ⟨full, ?_, ?_⟩
  · intro x p hp
    have : PathConnectedSpace (Realization H) :=
      ⟨⟨x⟩, fun a b => (full a b 1).elim fun q _ => ⟨q⟩⟩
    refine injectiveOnLoops_of_homotopy r i K x p (cfaith _ _ ?_)
    change γ.transport.hol ((p.map r.continuous).map i.continuous) = 1
    let M : C(I × I, Realization H) := ⟨fun z => K (z.2, p z.1), (map_continuous K).comp
      (continuous_snd.prodMk (p.continuous.comp continuous_fst))⟩
    have h₀ : row M 0 = p.toContinuousMap := ContinuousMap.ext fun s => K.apply_zero (p s)
    have h₁ : row M 1 = ((p.map r.continuous).map i.continuous).toContinuousMap :=
      ContinuousMap.ext fun s => K.apply_one (p s)
    have h₂ : col M 1 = col M 0 := ContinuousMap.ext fun t =>
      congrArg (fun y => K (t, y)) (p.target.trans p.source.symm)
    have e₁ : γ.transport.ev (row M 0) = 1 := by
      rw [h₀, ← γ.transport.hol_eq_ev]
      exact hp
    have e2 := γ.transport.square M
    rw [e₁, h₂, h₁, one_mul] at e2
    rw [γ.transport.hol_eq_ev]
    exact mul_left_cancel (e2.symm.trans (mul_one _).symm)
  · let R : Retract (Realization H) (Realization G) :=
      { i := i
        r := r
        H := K.toContinuousMap
        r_i := hri
        H_zero := fun y => K.apply_zero y
        H_one := fun y => K.apply_one y
        H_i := fun t z => by
          change straight (hn (i z)) t = i z
          exact straight_self _ (congrArg i (hri z)) t }
    exact R.isAsph h.asph

/-- **A dominated vertex.** -/
theorem universal_of_fold {r : U → W} (hf : IsFold H G ι r) (γ : Voltage H Γ)
    (h : (γ.pull hf.incl).IsUniversal) : γ.IsUniversal :=
  universal_of_deform hf.incl (pushMap r hf.back) hf.push_push hf.near_push γ h

/-! ## A dominated edge -/

section Edge

variable (H) (u v w : U)

/-- `H` without the edge `uv`. -/
def delEdge : SimpleGraph U := H.deleteEdges {s(u, v)}

/-- Move the common part of the coordinates of `u` and `v` to `w`. -/
def moveFun (x : U → ℝ) (z : U) : ℝ :=
  x z + min (x u) (x v) * ((if z = w then 2 else 0) - (if z = u then 1 else 0) -
    (if z = v then 1 else 0))

variable {H u v w}

theorem delEdge_simplicial : IsSimplicial (delEdge H u v) H id := fun a b h =>
  h.imp id fun h => (H.deleteEdges_adj.1 h).1

theorem moveFun_of_zero {x : U → ℝ} (h : min (x u) (x v) = 0) : moveFun u v w x = x := by
  funext z
  rw [moveFun, h, zero_mul, add_zero]

theorem moveFun_mem (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hd : ∀ z, Close H z u → Close H z v → Close H z w) (x : Realization H) :
    moveFun u v w x.1 ∈ Realization (delEdge H u v) := by
  have x0 : ∀ z, 0 ≤ x.1 z := x.2.1.1
  have m0 : 0 ≤ min (x.1 u) (x.1 v) := le_min (x0 u) (x0 v)
  have y0 : ∀ z, 0 ≤ moveFun u v w x.1 z := by
    intro z
    unfold moveFun
    have h1 := min_le_left (x.1 u) (x.1 v)
    have h2 := min_le_right (x.1 u) (x.1 v)
    have := x0 z
    by_cases hzu : z = u
    · subst hzu
      rw [if_neg huw, if_pos rfl, if_neg huv]
      linarith
    by_cases hzv : z = v
    · subst hzv
      rw [if_neg hvw, if_neg hzu, if_pos rfl]
      linarith
    rw [if_neg hzu, if_neg hzv]
    split_ifs <;> linarith
  have supp : ∀ z, moveFun u v w x.1 z ≠ 0 → x.1 z ≠ 0 ∨ (z = w ∧ 0 < min (x.1 u) (x.1 v)) := by
    intro z hz
    rcases m0.lt_or_eq with hm | hm
    · by_cases hzw : z = w
      · exact Or.inr ⟨hzw, hm⟩
      refine Or.inl fun h => hz (le_antisymm ?_ (y0 z))
      unfold moveFun
      rw [h, if_neg hzw, zero_add]
      refine mul_nonpos_of_nonneg_of_nonpos m0 ?_
      split_ifs <;> norm_num
    · rw [moveFun_of_zero hm.symm] at hz
      exact Or.inl hz
  have close : ∀ a b, moveFun u v w x.1 a ≠ 0 → moveFun u v w x.1 b ≠ 0 → Close H a b := by
    intro a b ha hb
    have toW : ∀ c, x.1 c ≠ 0 → 0 < min (x.1 u) (x.1 v) → Close H c w := by
      intro c hc hm
      have hu : x.1 u ≠ 0 := (hm.trans_le (min_le_left _ _)).ne'
      have hv : x.1 v ≠ 0 := (hm.trans_le (min_le_right _ _)).ne'
      exact hd c (close_of_ne_zero x.2.1 hc hu) (close_of_ne_zero x.2.1 hc hv)
    rcases supp a ha with h1 | ⟨h1, m1⟩ <;> rcases supp b hb with h2 | ⟨h2, m2⟩
    · exact close_of_ne_zero x.2.1 h1 h2
    · rw [h2]
      exact toW a h1 m2
    · rw [h1]
      exact (toW b h2 m1).symm
    · rw [h1, h2]
      exact Or.inl rfl
  have notboth : moveFun u v w x.1 u = 0 ∨ moveFun u v w x.1 v = 0 := by
    rcases le_total (x.1 u) (x.1 v) with h | h
    · refine Or.inl ?_
      unfold moveFun
      rw [min_eq_left h, if_neg huw, if_pos rfl, if_neg huv]
      ring
    · refine Or.inr ?_
      unfold moveFun
      rw [min_eq_right h, if_neg hvw, if_neg huv.symm, if_pos rfl]
      ring
  refine ⟨⟨y0, fun a b hab hadj => ?_⟩, Set.toFinite _, ?_⟩
  · by_contra h
    rw [not_or] at h
    rcases close a b h.1 h.2 with c | c
    · exact hab c
    refine hadj ((H.deleteEdges_adj).2 ⟨c, fun he => ?_⟩)
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact notboth.elim h.1 h.2
    · exact notboth.elim h.2 h.1
  · rw [finsum_eq_sum_of_fintype]
    have hs : ∑ z, x.1 z = 1 := by
      rw [← finsum_eq_sum_of_fintype]
      exact x.2.2.2
    unfold moveFun
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq', hs]
    simp only [Finset.mem_univ, if_true]
    ring

/-- The retraction onto the complex without the edge. -/
def moveMap (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hd : ∀ z, Close H z u → Close H z v → Close H z w) :
    C(Realization H, Realization (delEdge H u v)) where
  toFun x := ⟨moveFun u v w x.1, moveFun_mem huv huw hvw hd x⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun z => ?_) _
    have c : ∀ a : U, Continuous fun x : Realization H => x.1 a := fun a =>
      (continuous_apply a).comp continuous_subtypeVal
    exact (c z).add (((c u).min (c v)).mul continuous_const)

/-- **A dominated edge.** -/
theorem universal_of_edge (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hd : ∀ z, Close H z u → Close H z v → Close H z w) (γ : Voltage H Γ)
    (h : (γ.pull (delEdge_simplicial (H := H) (u := u) (v := v))).IsUniversal) :
    γ.IsUniversal := by
  have hid : ∀ y : Realization (delEdge H u v), (pushMap id delEdge_simplicial y).1 = y.1 := by
    intro y
    exact pushFun_id y.1
  refine universal_of_deform delEdge_simplicial (moveMap huv huw hvw hd) (fun z => ?_)
    (fun x => ?_) γ h
  · refine Subtype.ext ?_
    change moveFun u v w (pushMap id delEdge_simplicial z).1 = z.1
    rw [hid]
    refine moveFun_of_zero ?_
    have z0 : ∀ a, 0 ≤ z.1 a := z.2.1.1
    have hn : ¬ (delEdge H u v).Adj u v := fun k =>
      ((H.deleteEdges_adj).1 k).2 rfl
    rcases z.2.1.2 u v huv hn with e | e
    · rw [e, min_eq_left (z0 v)]
    · rw [e, min_eq_right (z0 u)]
  · intro a b ha hb
    rw [hid] at hb
    change moveFun u v w x.1 b ≠ 0 at hb
    have m0 : 0 ≤ min (x.1 u) (x.1 v) := le_min (x.2.1.1 u) (x.2.1.1 v)
    rcases m0.lt_or_eq with hm | hm
    swap
    · rw [moveFun_of_zero hm.symm] at hb
      exact close_of_ne_zero x.2.1 ha hb
    have hu : x.1 u ≠ 0 := (hm.trans_le (min_le_left _ _)).ne'
    have hv : x.1 v ≠ 0 := (hm.trans_le (min_le_right _ _)).ne'
    by_cases hbw : b = w
    · rw [hbw]
      exact hd a (close_of_ne_zero x.2.1 ha hu) (close_of_ne_zero x.2.1 ha hv)
    have hxb : x.1 b ≠ 0 := by
      intro h0
      have huvb : b ≠ u ∧ b ≠ v :=
        ⟨fun e => hu (e ▸ h0), fun e => hv (e ▸ h0)⟩
      refine hb ?_
      unfold moveFun
      rw [h0, if_neg hbw, if_neg huvb.1, if_neg huvb.2]
      ring
    exact close_of_ne_zero x.2.1 ha hxb

end Edge

end SmoothAsphericalDimFour.Aspherical

/-! ## Sequences of moves -/

namespace SmoothAsphericalDimFour.Aspherical

variable {U : Type} [Fintype U] [DecidableEq U]

/-- `(S', H')` is reached from `(S, H)` by removing dominated edges and dominated vertices.  The graph
of the pair is the one induced by `H` on `S`. -/
inductive Collapses (S : Finset U) (H : SimpleGraph U) : Finset U → SimpleGraph U → Prop
  | refl : Collapses S H S H
  | edge {S' : Finset U} {H' : SimpleGraph U} (h : Collapses S H S' H') (u v w : S')
      (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
      (hd : ∀ z : S', Close (H'.induce S') z u → Close (H'.induce S') z v →
        Close (H'.induce S') z w) :
      Collapses S H S' (delEdge H' u v)
  | vertex {S' : Finset U} {H' : SimpleGraph U} (h : Collapses S H S' H') (u w : U)
      (hw : w ∈ S') (huw : u ≠ w) (ha : H'.Adj u w)
      (hd : ∀ z ∈ S', (z = u ∨ H'.Adj z u) → (z = w ∨ H'.Adj z w)) :
      Collapses S H (S'.erase u) H'

theorem Collapses.subset {S S' : Finset U} {H H' : SimpleGraph U} (h : Collapses S H S' H') :
    S' ⊆ S := by
  induction h with
  | refl => exact subset_rfl
  | edge _ _ _ _ _ _ _ _ ih => exact ih
  | vertex _ _ _ _ _ _ _ ih => exact (Finset.erase_subset _ _).trans ih

theorem Collapses.le {S S' : Finset U} {H H' : SimpleGraph U} (h : Collapses S H S' H') :
    H' ≤ H := by
  induction h with
  | refl => exact le_rfl
  | edge _ _ _ _ _ _ _ _ ih => exact (SimpleGraph.deleteEdges_le _).trans ih
  | vertex _ _ _ _ _ _ _ ih => exact ih

/-- The inclusion of the smaller complex. -/
theorem Collapses.simplicial {S S' : Finset U} {H H' : SimpleGraph U} (h : Collapses S H S' H') :
    IsSimplicial (H'.induce S') (H.induce S) (fun z : S' => ⟨z.1, h.subset z.2⟩) := by
  rintro a b (rfl | hab)
  · exact Or.inl rfl
  · exact Or.inr (h.le hab)

/-- **Universality goes up along a sequence of moves.** -/
theorem Collapses.universal {S S' : Finset U} {H H' : SimpleGraph U} (h : Collapses S H S' H')
    {Γ : Type} [Group Γ] (γ : Voltage (H.induce S) Γ) (hu : (γ.pull h.simplicial).IsUniversal) :
    γ.IsUniversal := by
  induction h with
  | refl => exact hu
  | @edge S' H' h u v w huv huw hvw hd ih =>
    refine ih (universal_of_edge (H := H'.induce S') huv huw hvw hd (γ.pull h.simplicial) ?_)
    have e : (delEdge H' (u : U) v).induce S' = delEdge (H'.induce S') u v := by
      ext a b
      simp only [delEdge, SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff, Sym2.eq_iff, Subtype.ext_iff]
    revert hu
    generalize (Collapses.edge h u v w huv huw hvw hd).simplicial = hs
    revert hs
    rw [e]
    exact fun _ hu => hu
  | @vertex S' H' h u w hw huw ha hd ih =>
    refine ih ?_
    by_cases hu' : u ∈ S'
    swap
    · have key : ∀ (T : Finset U) (c : Collapses S H T H'), T = S' →
          (γ.pull c.simplicial).IsUniversal → (γ.pull h.simplicial).IsUniversal := by
        intro T c e v
        subst e
        exact v
      exact key _ (Collapses.vertex h u w hw huw ha hd) (Finset.erase_eq_of_notMem hu') hu
    have hwe : w ∈ S'.erase u := Finset.mem_erase.2 ⟨huw.symm, hw⟩
    set ι : ↥(S'.erase u) → ↥S' := fun z => ⟨z.1, Finset.mem_of_mem_erase z.2⟩ with hι
    set r : ↥S' → ↥(S'.erase u) := fun z =>
      if hz : z.1 = u then ⟨w, hwe⟩ else ⟨z.1, Finset.mem_erase.2 ⟨hz, z.2⟩⟩ with hr
    have rval : ∀ z : S', (r z).1 = if z.1 = u then w else z.1 := by
      intro z
      simp only [hr]
      split_ifs <;> rfl
    have hclose : ∀ a b : S', Close (H'.induce S') a b ↔ a.1 = b.1 ∨ H'.Adj a.1 b.1 :=
      fun a b => or_congr Subtype.ext_iff Iff.rfl
    have hclose' : ∀ a b : ↥(S'.erase u),
        Close (H'.induce ↑(S'.erase u)) a b ↔ a.1 = b.1 ∨ H'.Adj a.1 b.1 :=
      fun a b => or_congr Subtype.ext_iff Iff.rfl
    have hf : IsFold (H'.induce S') (H'.induce ↑(S'.erase u)) ι r := by
      refine ⟨fun v => ?_, fun a b k => ?_, fun a b k => ?_, fun a b k => ?_⟩
      · refine Subtype.ext ?_
        rw [rval]
        exact if_neg (Finset.mem_erase.1 v.2).1
      · rw [hclose]
        exact (hclose' a b).1 k
      · rw [hclose']
        rw [hclose] at k
        rw [rval, rval]
        split_ifs with h1 h2 h2
        · exact Or.inl rfl
        · have := hd b.1 b.2 (k.imp (fun e => e.symm.trans h1) fun e => h1 ▸ H'.adj_symm e)
          exact this.imp Eq.symm fun e => H'.adj_symm e
        · exact hd a.1 a.2 (k.imp (fun e => e.trans h2) fun e => h2 ▸ e)
        · exact k
      · rw [hclose] at k ⊢
        change a.1 = (r b).1 ∨ H'.Adj a.1 (r b).1
        rw [rval]
        split_ifs with h2
        · exact hd a.1 a.2 (k.imp (fun e => e.trans h2) fun e => h2 ▸ e)
        · exact k
    exact universal_of_fold hf (γ.pull h.simplicial) hu

end SmoothAsphericalDimFour.Aspherical
