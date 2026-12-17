/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Fold
public import AsphericalHopfQuestion.Aspherical.WallTransport

/-!
# Pulling back group elements, and hanging new vertices on a graph

* `Voltage.pull`: group elements on the edges of `G` pull back along a simplicial map.
* `Voltage.transport_push`: the transport of the image of a path is the transport of the path, for
  the pulled back group elements, up to a change of coordinates at the ends.
* `hang G A`: new vertices, not joined to each other; the new vertex `n` is joined to the vertices
  in `A n`.  If all of `A n` lies next to one vertex `c n` in `A n`, then the new graph folds onto
  `G` (`hang_isFold`).
* `fine f`: a circle hung on a closed walk `f` in `G`, twice as fine as the walk.  Its odd vertices
  hang on `G`, its even vertices on `G` and the odd ones.  So it folds onto `G` in two steps
  (`fineOdd_isFold`, `fine_isFold`).  The walk may stop, and it may turn back.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Topology Set
open scoped unitInterval

noncomputable section

/-! ## Pulling back the group elements -/

/-- Two choices of group elements are equal if all their elements are. -/
theorem Voltage.ext_g {V : Type} {G : SimpleGraph V} {Γ : Type} [Group Γ] {γ γ' : Voltage G Γ}
    (h : ∀ v w, γ.g v w = γ'.g v w) : γ = γ' := by
  obtain ⟨g, _, _, _⟩ := γ
  obtain ⟨g', _, _, _⟩ := γ'
  obtain rfl : g = g' := funext fun v ↦ funext fun w ↦ h v w
  rfl

namespace Voltage

variable {U V : Type} {H : SimpleGraph U} {G : SimpleGraph V} {Γ : Type} [Group Γ]
  (γ : Voltage G Γ) {f : U → V}

/-- The group elements of the image edges. -/
def pull (hf : IsSimplicial H G f) : Voltage H Γ where
  g u u' := γ.g (f u) (f u')
  self u := γ.self (f u)
  symm u u' h := γ.g_symm (hf u u' (Or.inr h))
  tri u v w h₁ h₂ h₃ := γ.g_tri (hf u v (Or.inr h₁)) (hf v w (Or.inr h₂)) (hf u w (Or.inr h₃))

variable [Fintype U] [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem pushFun_pos {x : U → ℝ} (h0 : ∀ u, 0 ≤ x u) {u : U} (hu : 0 < x u) :
    0 < pushFun f x (f u) := by
  refine Finset.sum_pos' (fun u' _ ↦ ?_) ⟨u, Finset.mem_univ u, ?_⟩
  · split_ifs
    · exact h0 u'
    · exact le_rfl
  · rw [if_pos rfl]
    exact hu

theorem push_mem_star (hf : IsSimplicial H G f) {x : Realization H} {u : U}
    (h : x ∈ openStar H u) : pushMap f hf x ∈ openStar G (f u) :=
  pushFun_pos x.2.1.1 h

/-- The change of coordinates between a point and its image. -/
def shift (hf : IsSimplicial H G f) (x : Realization H) : Γ :=
  γ.g (base (pushMap f hf x)) (f (base x))

/-- **The transport of the image of a path.** -/
theorem transport_push (hf : IsSimplicial H G f) :
    γ.transport.comap (pushMap f hf) = (γ.pull hf).transport.gauge (γ.shift hf) := by
  refine Transport.ext_of_cover (U := openStar H) isOpen_star exists_mem_star _ _ fun u c hc ↦ ?_
  have e1 : (γ.transport.comap (pushMap f hf)).ev c =
      γ.g (base (pushMap f hf (c 0))) (f u) * γ.g (f u) (base (pushMap f hf (c 1))) := by
    rw [Transport.ev_comap]
    exact γ.ev_star ((pushMap f hf).comp c) fun t ↦ push_mem_star hf (hc t)
  have e2 : (γ.pull hf).transport.ev c =
      γ.g (f (base (c 0))) (f u) * γ.g (f u) (f (base (c 1))) := (γ.pull hf).ev_star c hc
  have own : ∀ x : Realization H, Close G (base (pushMap f hf x)) (f (base x)) := fun x ↦
    close_base (push_mem_star hf (mem_star (base_spec x)))
  have hu : ∀ t, Close G (base (pushMap f hf (c t))) (f u) := fun t ↦
    close_base (push_mem_star hf (hc t))
  have hb : ∀ t, Close G (f (base (c t))) (f u) := fun t ↦ hf _ _ (close_base (hc t))
  rw [e1, Transport.ev_gauge, e2]
  unfold shift
  rw [← γ.g_symm (own (c 1)), ← γ.g_tri (own (c 0)) (hb 0) (hu 0),
    ← γ.g_tri (hb 1).symm (own (c 1)).symm (hu 1).symm]
  group

end Voltage

/-! ## Hanging vertices -/

section Hang

variable {V N : Type} (G : SimpleGraph V) (A : N → Set V)

/-- One direction of the graph `hang`. -/
def hangRel : V ⊕ N → V ⊕ N → Prop
  | Sum.inl v, Sum.inl w => G.Adj v w
  | Sum.inr n, Sum.inl v => v ∈ A n
  | _, Sum.inr _ => False

/-- New vertices `n`, joined to the vertices in `A n` and to nothing else. -/
def hang : SimpleGraph (V ⊕ N) := SimpleGraph.fromRel (hangRel G A)

variable {G A}

theorem hang_inl_inl {v w : V} : (hang G A).Adj (Sum.inl v) (Sum.inl w) ↔ G.Adj v w := by
  rw [hang, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact (show G.Adj w v from h).symm
  · exact fun h ↦ ⟨fun e ↦ h.ne (Sum.inl.inj e), Or.inl h⟩

theorem hang_inr_inl {n : N} {v : V} : (hang G A).Adj (Sum.inr n) (Sum.inl v) ↔ v ∈ A n := by
  rw [hang, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact False.elim h
  · exact fun h ↦ ⟨Sum.inr_ne_inl, Or.inl h⟩

theorem hang_inr_inr {n m : N} : ¬ (hang G A).Adj (Sum.inr n) (Sum.inr m) := by
  rw [hang, SimpleGraph.fromRel_adj]
  rintro ⟨-, h | h⟩
  · exact h
  · exact h

theorem close_inl {v w : V} : Close (hang G A) (Sum.inl v) (Sum.inl w) ↔ Close G v w :=
  or_congr Sum.inl_injective.eq_iff hang_inl_inl

/-- **Hanging vertices folds back**, if all of `A n` lies next to one vertex `c n` in `A n`. -/
theorem hang_isFold {c : N → V} (hc : ∀ n, c n ∈ A n) (hA : ∀ n, ∀ v ∈ A n, Close G v (c n)) :
    IsFold (hang G A) G Sum.inl (Sum.elim id c) where
  retract _ := rfl
  incl _ _ h := close_inl.2 h
  back := by
    rintro (v | n) (w | m) (h | h)
    · exact Or.inl (Sum.inl.inj h)
    · exact Or.inr (hang_inl_inl.1 h)
    · exact absurd h Sum.inl_ne_inr
    · exact hA m v (hang_inr_inl.1 h.symm)
    · exact absurd h Sum.inr_ne_inl
    · exact (hA n w (hang_inr_inl.1 h)).symm
    · exact Or.inl (congrArg c (Sum.inr.inj h))
    · exact absurd h hang_inr_inr
  near := by
    rintro (v | n) (w | m) (h | h)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h Sum.inl_ne_inr
    · exact close_inl.2 (hA m v (hang_inr_inl.1 h.symm))
    · exact absurd h Sum.inr_ne_inl
    · exact Or.inr h
    · obtain rfl := Sum.inr.inj h
      exact Or.inr (hang_inr_inl.2 (hc n))
    · exact absurd h hang_inr_inr

end Hang

/-! ## A circle hung on a closed walk -/

section Fine

variable {V : Type} (G : SimpleGraph V) {n : ℕ} (f : ZMod n → V)

/-- The odd vertices: the vertex `i` hangs on `f i` and `f (i + 1)`. -/
def fineOdd : SimpleGraph (V ⊕ ZMod n) := hang G fun i ↦ {f i, f (i + 1)}

/-- The fine circle: the even vertex `i` hangs on `f i` and on the odd vertices `i - 1` and `i`. -/
def fine : SimpleGraph ((V ⊕ ZMod n) ⊕ ZMod n) :=
  hang (fineOdd G f) fun i ↦ {Sum.inl (f i), Sum.inr i, Sum.inr (i - 1)}

variable {G f}

theorem fineOdd_isFold (hf : ∀ i, Close G (f i) (f (i + 1))) :
    IsFold (fineOdd G f) G Sum.inl (Sum.elim id f) := by
  refine hang_isFold (fun i ↦ Or.inl rfl) fun i v hv ↦ ?_
  rcases hv with h | h
  · exact Or.inl h
  · have h' : v = f (i + 1) := h
    rw [h']
    exact (hf i).symm

theorem fine_isFold :
    IsFold (fine G f) (fineOdd G f) Sum.inl (Sum.elim id fun i ↦ Sum.inl (f i)) := by
  refine hang_isFold (fun i ↦ Or.inl rfl) fun i v hv ↦ ?_
  rcases hv with h | h | h
  · exact Or.inl h
  · rw [h]
    exact Or.inr (hang_inr_inl.2 (Or.inl rfl))
  · have h' : v = Sum.inr (i - 1) := h
    rw [h']
    refine Or.inr (hang_inr_inl.2 (Or.inr ?_))
    change f i = f (i - 1 + 1)
    rw [sub_add_cancel]

end Fine

end

end AsphericalHopfQuestion.Aspherical
