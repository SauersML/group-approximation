import Mathlib

/-!
# Gluing two spaces along open subsets

Let `P` be an open subset of two spaces `A` and `B`, by open embeddings `j : P → A` and `j' : P → B`.
`Glued` is the space `A ⊔ B` with `j p` and `j' p` identified.

* `Glued.isOpenEmbedding_left`, `Glued.isOpenEmbedding_right`: `A` and `B` are open subspaces.
* `Glued.left_eq_right`: they meet exactly in `P`.
* `Glued.t2Space`: the space is Hausdorff if `A` and `B` are, and if the pairs `(j p, j' p)` form a
  closed subset of `A × B`.
* `Glued.compactSpace`: the space is compact if two compact sets, one in `A` and one in `B`, cover it.
* `Glued.desc`: maps from `A` and `B` that agree on `P` give a map from the space.
-/

namespace GroupApproximation.Aspherical

open Set Topology

variable {P A B Z : Type*} {j : P → A} {j' : P → B}

/-- The points `j p` and `j' p` are the same. -/
def gluedRel (j : P → A) (j' : P → B) : A ⊕ B → A ⊕ B → Prop
  | .inl a, .inl a' => a = a'
  | .inl a, .inr b => ∃ p, j p = a ∧ j' p = b
  | .inr b, .inl a => ∃ p, j p = a ∧ j' p = b
  | .inr b, .inr b' => b = b'

/-- The equivalence relation of the gluing. -/
def gluedSetoid (hj : Function.Injective j) (hj' : Function.Injective j') : Setoid (A ⊕ B) where
  r := gluedRel j j'
  iseqv :=
    { refl := by
        rintro (a | b)
        · exact Eq.refl a
        · exact Eq.refl b
      symm := by
        rintro (a | b) (a' | b') h
        · exact Eq.symm h
        · exact h
        · exact h
        · exact Eq.symm h
      trans := by
        rintro (a | b) (a' | b') (a'' | b'') h h'
        · exact Eq.trans h h'
        · have h1 : a = a' := h
          obtain ⟨p, hp, hp'⟩ := h'
          exact ⟨p, hp.trans h1.symm, hp'⟩
        · obtain ⟨p, hp, hp'⟩ := h
          obtain ⟨q, hq, hq'⟩ := h'
          have e : p = q := hj' (hp'.trans hq'.symm)
          exact hp.symm.trans ((congrArg j e).trans hq)
        · have h1 : b' = b'' := h'
          obtain ⟨p, hp, hp'⟩ := h
          exact ⟨p, hp, hp'.trans h1⟩
        · have h1 : a' = a'' := h'
          obtain ⟨p, hp, hp'⟩ := h
          exact ⟨p, hp.trans h1, hp'⟩
        · obtain ⟨p, hp, hp'⟩ := h
          obtain ⟨q, hq, hq'⟩ := h'
          have e : p = q := hj (hp.trans hq.symm)
          exact hp'.symm.trans ((congrArg j' e).trans hq')
        · have h1 : b = b' := h
          obtain ⟨p, hp, hp'⟩ := h'
          exact ⟨p, hp, hp'.trans h1.symm⟩
        · exact Eq.trans h h' }

/-- **The glued space.** -/
def Glued (hj : Function.Injective j) (hj' : Function.Injective j') : Type _ :=
  Quotient (gluedSetoid hj hj')

namespace Glued

section Points

variable (hj : Function.Injective j) (hj' : Function.Injective j')

/-- The copy of `A`. -/
def left (a : A) : Glued hj hj' := Quotient.mk (gluedSetoid hj hj') (Sum.inl a)

/-- The copy of `B`. -/
def right (b : B) : Glued hj hj' := Quotient.mk (gluedSetoid hj hj') (Sum.inr b)

theorem rel_of_eq {x y : A ⊕ B}
    (h : Quotient.mk (gluedSetoid hj hj') x = Quotient.mk (gluedSetoid hj hj') y) :
    gluedRel j j' x y := by
  have h1 := Quotient.exact h
  exact h1

theorem left_injective : Function.Injective (left hj hj') := fun a a' h ↦
  rel_of_eq hj hj' (x := Sum.inl a) (y := Sum.inl a') h

theorem right_injective : Function.Injective (right hj hj') := fun b b' h ↦
  rel_of_eq hj hj' (x := Sum.inr b) (y := Sum.inr b') h

theorem left_eq_right {a : A} {b : B} :
    left hj hj' a = right hj hj' b ↔ ∃ p, j p = a ∧ j' p = b := by
  constructor
  · intro h
    exact rel_of_eq hj hj' (x := Sum.inl a) (y := Sum.inr b) h
  · intro h
    exact Quotient.sound (s := gluedSetoid hj hj') (show gluedRel j j' (Sum.inl a) (Sum.inr b) from h)

theorem left_glue (p : P) : left hj hj' (j p) = right hj hj' (j' p) :=
  (left_eq_right hj hj').2 ⟨p, rfl, rfl⟩

theorem exists_rep (y : Glued hj hj') : (∃ a, left hj hj' a = y) ∨ ∃ b, right hj hj' b = y := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep y
  rcases x with a | b
  · exact Or.inl ⟨a, rfl⟩
  · exact Or.inr ⟨b, rfl⟩

theorem range_union : range (left hj hj') ∪ range (right hj hj') = univ :=
  eq_univ_of_forall fun y ↦ exists_rep hj hj' y

theorem right_preimage_left (U : Set A) :
    right hj hj' ⁻¹' (left hj hj' '' U) = j' '' (j ⁻¹' U) := by
  ext b
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨p, hp, hp'⟩ := (left_eq_right hj hj').1 h
    refine ⟨p, ?_, hp'⟩
    change j p ∈ U
    rwa [hp]
  · rintro ⟨p, hp, rfl⟩
    exact ⟨j p, hp, left_glue hj hj' p⟩

theorem left_preimage_right (U : Set B) :
    left hj hj' ⁻¹' (right hj hj' '' U) = j '' (j' ⁻¹' U) := by
  ext a
  constructor
  · rintro ⟨b, hb, h⟩
    obtain ⟨p, hp, hp'⟩ := (left_eq_right hj hj').1 h.symm
    refine ⟨p, ?_, hp⟩
    change j' p ∈ U
    rwa [hp']
  · rintro ⟨p, hp, rfl⟩
    exact ⟨j' p, hp, (left_glue hj hj' p).symm⟩

end Points

section Topological

variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Z]
  (hj : Function.Injective j) (hj' : Function.Injective j')

instance : TopologicalSpace (Glued hj hj') :=
  inferInstanceAs (TopologicalSpace (Quotient (gluedSetoid hj hj')))

theorem isOpen_iff {S : Set (Glued hj hj')} :
    IsOpen S ↔ IsOpen (left hj hj' ⁻¹' S) ∧ IsOpen (right hj hj' ⁻¹' S) := Iff.rfl

theorem continuous_left : Continuous (left hj hj') :=
  continuous_def.2 fun _ hS ↦ ((isOpen_iff hj hj').1 hS).1

theorem continuous_right : Continuous (right hj hj') :=
  continuous_def.2 fun _ hS ↦ ((isOpen_iff hj hj').1 hS).2

theorem isOpenEmbedding_left [TopologicalSpace P] (hc : Continuous j) (ho : IsOpenMap j') :
    IsOpenEmbedding (left hj hj') :=
  .of_continuous_injective_isOpenMap (continuous_left hj hj') (left_injective hj hj') fun U hU ↦
    (isOpen_iff hj hj').2 ⟨by rwa [(left_injective hj hj').preimage_image], by
      rw [right_preimage_left]
      exact ho _ (hU.preimage hc)⟩

theorem isOpenEmbedding_right [TopologicalSpace P] (hc : Continuous j') (ho : IsOpenMap j) :
    IsOpenEmbedding (right hj hj') :=
  .of_continuous_injective_isOpenMap (continuous_right hj hj') (right_injective hj hj') fun U hU ↦
    (isOpen_iff hj hj').2 ⟨by
      rw [left_preimage_right]
      exact ho _ (hU.preimage hc), by rwa [(right_injective hj hj').preimage_image]⟩

/-- **The glued space is Hausdorff** if the identified pairs form a closed set. -/
theorem t2Space [T2Space A] [T2Space B] (h₁ : IsOpenEmbedding (left hj hj'))
    (h₂ : IsOpenEmbedding (right hj hj')) (h : IsClosed (range fun p ↦ (j p, j' p))) :
    T2Space (Glued hj hj') := by
  have mixed : ∀ a b, left hj hj' a ≠ right hj hj' b → ∃ u v : Set (Glued hj hj'),
      IsOpen u ∧ IsOpen v ∧ left hj hj' a ∈ u ∧ right hj hj' b ∈ v ∧ Disjoint u v := by
    intro a b hab
    have h3 : (a, b) ∈ (range fun p ↦ (j p, j' p))ᶜ := by
      rintro ⟨p, hp⟩
      exact hab ((left_eq_right hj hj').2 ⟨p, congrArg Prod.fst hp, congrArg Prod.snd hp⟩)
    obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := isOpen_prod_iff.1 h.isOpen_compl a b h3
    refine ⟨left hj hj' '' U, right hj hj' '' V, h₁.isOpenMap U hU, h₂.isOpenMap V hV,
      mem_image_of_mem _ haU, mem_image_of_mem _ hbV, Set.disjoint_left.2 ?_⟩
    rintro _ ⟨a', ha', rfl⟩ ⟨b', hb', h4⟩
    obtain ⟨p, hp, hp'⟩ := (left_eq_right hj hj').1 h4.symm
    exact hUV (show (a', b') ∈ U ×ˢ V from ⟨ha', hb'⟩) ⟨p, Prod.ext hp hp'⟩
  refine ⟨fun y y' hy ↦ ?_⟩
  rcases exists_rep hj hj' y with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
    rcases exists_rep hj hj' y' with ⟨a', rfl⟩ | ⟨b', rfl⟩
  · obtain ⟨u, v, hu, hv, hau, hav, huv⟩ := t2_separation fun e : a = a' ↦ hy (congrArg (left hj hj') e)
    exact ⟨_, _, h₁.isOpenMap u hu, h₁.isOpenMap v hv, mem_image_of_mem _ hau,
      mem_image_of_mem _ hav, (disjoint_image_iff h₁.injective).2 huv⟩
  · exact mixed a b' hy
  · obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := mixed a' b hy.symm
    exact ⟨v, u, hv, hu, hbv, hau, huv.symm⟩
  · obtain ⟨u, v, hu, hv, hbu, hbv, huv⟩ := t2_separation fun e : b = b' ↦ hy (congrArg (right hj hj') e)
    exact ⟨_, _, h₂.isOpenMap u hu, h₂.isOpenMap v hv, mem_image_of_mem _ hbu,
      mem_image_of_mem _ hbv, (disjoint_image_iff h₂.injective).2 huv⟩

/-- **The glued space is compact** if it is covered by a compact set in each of the two pieces. -/
theorem compactSpace {C : Set A} {D : Set B} (hC : IsCompact C) (hD : IsCompact D)
    (h₁ : ∀ a, a ∉ C → ∃ p, j p = a ∧ j' p ∈ D) (h₂ : ∀ b, b ∉ D → ∃ p, j' p = b ∧ j p ∈ C) :
    CompactSpace (Glued hj hj') := by
  have h3 : left hj hj' '' C ∪ right hj hj' '' D = univ := by
    refine eq_univ_of_forall fun y ↦ ?_
    rcases exists_rep hj hj' y with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · by_cases ha : a ∈ C
      · exact Or.inl (mem_image_of_mem _ ha)
      · obtain ⟨p, rfl, hp⟩ := h₁ a ha
        exact Or.inr ⟨j' p, hp, (left_glue hj hj' p).symm⟩
    · by_cases hb : b ∈ D
      · exact Or.inr (mem_image_of_mem _ hb)
      · obtain ⟨p, rfl, hp⟩ := h₂ b hb
        exact Or.inl ⟨j p, hp, left_glue hj hj' p⟩
  refine ⟨?_⟩
  rw [← h3]
  exact (hC.image (continuous_left hj hj')).union (hD.image (continuous_right hj hj'))

/-- **Maps from the glued space.** -/
def desc (f : C(A, Z)) (g : C(B, Z)) (h : ∀ p, f (j p) = g (j' p)) : C(Glued hj hj', Z) where
  toFun := Quotient.lift (s := gluedSetoid hj hj') (Sum.elim f g) (by
    rintro (a | b) (a' | b') e
    · exact congrArg (fun x ↦ f x) (show a = a' from e)
    · obtain ⟨p, rfl, rfl⟩ := (show ∃ p, j p = a ∧ j' p = b' from e)
      exact h p
    · obtain ⟨p, rfl, rfl⟩ := (show ∃ p, j p = a' ∧ j' p = b from e)
      exact (h p).symm
    · exact congrArg (fun x ↦ g x) (show b = b' from e))
  continuous_toFun := (f.continuous.sumElim g.continuous).quotient_lift _

theorem desc_left (f : C(A, Z)) (g : C(B, Z)) (h : ∀ p, f (j p) = g (j' p)) (a : A) :
    desc hj hj' f g h (left hj hj' a) = f a := rfl

theorem desc_right (f : C(A, Z)) (g : C(B, Z)) (h : ∀ p, f (j p) = g (j' p)) (b : B) :
    desc hj hj' f g h (right hj hj' b) = g b := rfl

end Topological

end Glued

end GroupApproximation.Aspherical
