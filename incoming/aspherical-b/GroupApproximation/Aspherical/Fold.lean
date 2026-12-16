import GroupApproximation.Aspherical.VoltageTransport

/-!
# Folding a complex of cliques (part B2, second step)

A map `f` between the vertices of two finite graphs that sends equal or joined vertices to equal or
joined vertices gives a continuous map between the complexes of cliques (`pushMap`).

Let `G` sit in `H` by `ι`, with a map `r` back.  If every vertex `u'` can be replaced by `ι (r u')`
next to all its neighbours, then `H` *folds* onto `G` (`IsFold`), and the two complexes are homotopy
equivalent (`IsFold.homotopyEquiv`): the homotopy runs along straight segments.

*How this is used.*  A circle of new vertices, twice as fine as a closed walk in `G` and hung on it,
folds onto `G` in two steps: first the even vertices, each of which has all its neighbours next to
one vertex of `G`, then the odd ones.  The walk may stop and may turn back.
-/

namespace GroupApproximation.Aspherical

open Topology Set
open scoped unitInterval

noncomputable section

/-- The map sends equal or joined vertices to equal or joined vertices. -/
def IsSimplicial {U V : Type} (H : SimpleGraph U) (G : SimpleGraph V) (f : U → V) : Prop :=
  ∀ u u', Close H u u' → Close G (f u) (f u')

section Push

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {H : SimpleGraph U} {G : SimpleGraph V} {K : SimpleGraph W}

/-- The image of a point: add up the coordinates over each vertex. -/
def pushFun (f : U → V) (x : U → ℝ) (v : V) : ℝ := ∑ u, if f u = v then x u else 0

omit [Fintype V] in
theorem exists_of_pushFun_ne_zero {f : U → V} {x : U → ℝ} {v : V} (h : pushFun f x v ≠ 0) :
    ∃ u, f u = v ∧ x u ≠ 0 := by
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases e : f u = v
  · rw [if_pos e] at hu
    exact ⟨u, e, hu⟩
  · rw [if_neg e] at hu
    exact absurd rfl hu

theorem pushFun_mem {f : U → V} (hf : IsSimplicial H G f) (x : Realization H) :
    pushFun f x.1 ∈ Realization G := by
  refine ⟨⟨fun v ↦ Finset.sum_nonneg fun u _ ↦ ?_, fun v w hne hadj ↦ ?_⟩, Set.toFinite _, ?_⟩
  · split_ifs
    · exact x.2.1.1 u
    · exact le_rfl
  · by_contra h
    rw [not_or] at h
    obtain ⟨u, rfl, hu⟩ := exists_of_pushFun_ne_zero h.1
    obtain ⟨u', rfl, hu'⟩ := exists_of_pushFun_ne_zero h.2
    exact (hf u u' (close_of_ne_zero x.2.1 hu hu')).elim hne hadj
  · have hx : ∑ u, x.1 u = 1 := (finsum_eq_sum_of_fintype _).symm.trans x.2.2.2
    rw [finsum_eq_sum_of_fintype]
    unfold pushFun
    rw [Finset.sum_comm, ← hx]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_ite_eq Finset.univ (f u) fun _ ↦ x.1 u, if_pos (Finset.mem_univ _)]

/-- The map between the complexes of cliques. -/
def pushMap (f : U → V) (hf : IsSimplicial H G f) : C(Realization H, Realization G) where
  toFun x := ⟨pushFun f x.1, pushFun_mem hf x⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun v ↦ ?_) _
    refine continuous_finset_sum _ fun u _ ↦ ?_
    split_ifs
    · exact (continuous_apply u).comp continuous_subtype_val
    · exact continuous_const

omit [Fintype W] in
theorem pushFun_comp (f : U → V) (g : V → W) (x : U → ℝ) :
    pushFun g (pushFun f x) = pushFun (g ∘ f) x := by
  funext w
  unfold pushFun
  have h : ∀ v, (if g v = w then ∑ u, (if f u = v then x u else 0) else 0) =
      ∑ u, if f u = v then (if g (f u) = w then x u else 0) else 0 := by
    intro v
    by_cases e : g v = w
    · rw [if_pos e]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases e' : f u = v
      · rw [if_pos e', if_pos e', e', if_pos e]
      · rw [if_neg e', if_neg e']
    · rw [if_neg e]
      refine (Finset.sum_eq_zero fun u _ ↦ ?_).symm
      by_cases e' : f u = v
      · rw [if_pos e', e', if_neg e]
      · rw [if_neg e']
  rw [Finset.sum_congr rfl fun v _ ↦ h v, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_ite_eq Finset.univ (f u) fun _ ↦ if g (f u) = w then x u else 0,
    if_pos (Finset.mem_univ _)]
  rfl

theorem pushFun_id [DecidableEq U] (x : U → ℝ) : pushFun id x = x := by
  funext u
  unfold pushFun
  exact (Finset.sum_ite_eq' Finset.univ u x).trans (if_pos (Finset.mem_univ _))

end Push

/-! ## Folds -/

/-- `H` folds onto `G`: `G` sits in `H` by `ι`, and next to its neighbours every vertex `u'` can be
replaced by `ι (r u')`. -/
structure IsFold {U V : Type} (H : SimpleGraph U) (G : SimpleGraph V) (ι : V → U) (r : U → V) :
    Prop where
  retract : ∀ v, r (ι v) = v
  incl : IsSimplicial G H ι
  back : IsSimplicial H G r
  near : ∀ u u', Close H u u' → Close H u (ι (r u'))

namespace IsFold

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] {H : SimpleGraph U}
  {G : SimpleGraph V} {ι : V → U} {r : U → V}

theorem push_push (h : IsFold H G ι r) (x : Realization G) :
    pushMap r h.back (pushMap ι h.incl x) = x := by
  refine Subtype.ext ?_
  change pushFun r (pushFun ι x.1) = x.1
  rw [pushFun_comp, show r ∘ ι = id from funext h.retract, pushFun_id]

/-- A point and its image lie together in a clique. -/
theorem near_push (h : IsFold H G ι r) (x : Realization H) :
    Near x (pushMap ι h.incl (pushMap r h.back x)) := by
  intro v w hv hw
  have hw' : pushFun ι (pushFun r x.1) w ≠ 0 := hw
  rw [pushFun_comp] at hw'
  obtain ⟨u, rfl, hu⟩ := exists_of_pushFun_ne_zero hw'
  exact h.near v u (close_of_ne_zero x.2.1 hv hu)

/-- The homotopy from the identity to the fold, along straight segments. -/
def homotopy (h : IsFold H G ι r) : (ContinuousMap.id (Realization H)).Homotopy
    ((pushMap ι h.incl).comp (pushMap r h.back)) where
  toFun p := straight (h.near_push p.2) p.1
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun v ↦ ?_) _
    have h1 : Continuous fun p : I × Realization H ↦ (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun p : I × Realization H ↦ p.2.1 v :=
      (continuous_apply v).comp (continuous_subtype_val.comp continuous_snd)
    have h3 : Continuous fun p : I × Realization H ↦
        (pushMap ι h.incl (pushMap r h.back p.2)).1 v :=
      (continuous_apply v).comp (continuous_subtype_val.comp
        ((pushMap ι h.incl).continuous.comp ((pushMap r h.back).continuous.comp continuous_snd)))
    exact ((continuous_const.sub h1).mul h2).add (h1.mul h3)
  map_zero_left x := (straight (h.near_push x)).source
  map_one_left x := (straight (h.near_push x)).target

/-- **A fold is a homotopy equivalence.** -/
def homotopyEquiv (h : IsFold H G ι r) :
    ContinuousMap.HomotopyEquiv (Realization H) (Realization G) where
  toFun := pushMap r h.back
  invFun := pushMap ι h.incl
  left_inv := ⟨h.homotopy.symm⟩
  right_inv := by
    have e : (pushMap r h.back).comp (pushMap ι h.incl) = ContinuousMap.id (Realization G) :=
      ContinuousMap.ext h.push_push
    exact (congrArg (fun f ↦ ContinuousMap.Homotopic f (ContinuousMap.id (Realization G))) e).mpr
      (ContinuousMap.Homotopic.refl _)

end IsFold

end

end GroupApproximation.Aspherical
