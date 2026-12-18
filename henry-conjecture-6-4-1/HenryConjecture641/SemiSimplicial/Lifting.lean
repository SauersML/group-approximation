/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.SemiSimplicial.Defs

/-!
# Trivial fibrations of semi-simplicial sets have the lifting property against all injections

In a semi-simplicial set there are no degenerate simplices, so an injective map `A ⟶ B` is built by
adding simplices along their boundaries. We choose the lift simplex by simplex, by recursion on the
dimension. As consequences, trivial fibrations have sections, and their source is a Kan complex if
the target is one.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory Opposite

namespace HenryConjecture641.Lib

namespace SSSet

theorem app_congr {X Y : SSSet} {f g : X ⟶ Y} (h : f = g) (k : SemiSimplexCategoryᵒᵖ)
    (x : X.obj k) : f.app k x = g.app k x := by
  rw [h]

theorem map_op_comp (X : SSSet) {k l m : SemiSimplexCategory} (a : k ⟶ l) (b : l ⟶ m)
    (x : X.obj (op m)) : X.map (a ≫ b).op x = X.map a.op (X.map b.op x) := by
  rw [op_comp, Functor.map_comp_apply]

theorem map_op_id (X : SSSet) {k : SemiSimplexCategory} (x : X.obj (op k)) :
    X.map (𝟙 k).op x = x := by
  rw [op_id, Functor.map_id_apply]

/-- A face map either lowers the dimension or is an identity. -/
theorem lt_or_eq_id {l k : SemiSimplexCategory} (β : l ⟶ k) :
    l.len < k.len ∨ ∃ h : l = k, β = eqToHom h := by
  rcases (len_le β).lt_or_eq with h | h
  · exact Or.inl h
  · obtain rfl : l = k := SemiSimplexCategory.ext h
    refine Or.inr ⟨rfl, SemiSimplexCategory.toSimplexCategory.map_injective ?_⟩
    rw [eqToHom_refl, CategoryTheory.Functor.map_id]
    exact SimplexCategory.eq_id_of_mono _

/-- A map of semi-simplicial sets, given on simplices; it is enough to check the faces of smaller
dimension. -/
def homMk {B X : SSSet} (g : ∀ k : SemiSimplexCategory, B.obj (op k) → X.obj (op k))
    (h : ∀ (k l : SemiSimplexCategory) (β : l ⟶ k), l.len < k.len → ∀ b,
      g l (B.map β.op b) = X.map β.op (g k b)) : B ⟶ X where
  app k := ↾(g k.unop)
  naturality := by
    rintro ⟨k⟩ ⟨l⟩ f
    ext b
    change g l (B.map f.unop.op b) = X.map f.unop.op (g k b)
    generalize f.unop = β
    change l ⟶ k at β
    rcases lt_or_eq_id β with hlt | ⟨rfl, rfl⟩
    · exact h k l β hlt b
    · rw [eqToHom_refl, map_op_id, map_op_id]

@[simp]
theorem homMk_app {B X : SSSet} (g : ∀ k : SemiSimplexCategory, B.obj (op k) → X.obj (op k))
    (h : ∀ (k l : SemiSimplexCategory) (β : l ⟶ k), l.len < k.len → ∀ b,
      g l (B.map β.op b) = X.map β.op (g k b)) (k : SemiSimplexCategory) (b : B.obj (op k)) :
    (homMk g h).app (op k) b = g k b := rfl

/-- The lifting property of a trivial fibration, for a family of simplices on the boundary. -/
theorem TrivFib.fill {X Y : SSSet} {p : X ⟶ Y} (hp : TrivFib p) {n : ℕ} (y : Y.obj (op ⟨n⟩))
    (ξ : ∀ k : SemiSimplexCategory, k.len < n → (k ⟶ ⟨n⟩) → X.obj (op k))
    (hξ : ∀ (k : SemiSimplexCategory) (hk : k.len < n) (α : k ⟶ ⟨n⟩) (l : SemiSimplexCategory)
      (hl : l.len < n) (β : l ⟶ k), X.map β.op (ξ k hk α) = ξ l hl (β ≫ α))
    (hy : ∀ (k : SemiSimplexCategory) (hk : k.len < n) (α : k ⟶ ⟨n⟩),
      p.app (op k) (ξ k hk α) = Y.map α.op y) :
    ∃ x : X.obj (op ⟨n⟩), p.app (op ⟨n⟩) x = y ∧
      ∀ (k : SemiSimplexCategory) (hk : k.len < n) (α : k ⟶ ⟨n⟩), X.map α.op x = ξ k hk α := by
  let t : boundary n ⟶ X :=
    homMk (B := boundary n)
      (fun k (a : {_α : k ⟶ SemiSimplexCategory.mk n // k.len < n}) => ξ k a.2 a.1)
      (fun k l β _ (a : {_α : k ⟶ SemiSimplexCategory.mk n // k.len < n}) =>
        (congrArg (ξ l (lt_of_le_of_lt (len_le β) a.2))
          ((toFunctor_map_val (boundarySub n) β.op a).trans (simplex_map β.op a.1))).trans
          (hξ k a.2 a.1 l (lt_of_le_of_lt (len_le β) a.2) β).symm)
  have sq : CommSq t (boundaryι n) p (yonedaEquiv.symm y) := by
    constructor
    ext ⟨k⟩ a
    let a' : {_α : k ⟶ SemiSimplexCategory.mk n // k.len < n} := a
    exact hy k a'.2 a'.1
  have := hp n
  refine ⟨yonedaEquiv sq.lift, ?_, fun k hk α => ?_⟩
  · rw [← yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  · rw [map_yonedaEquiv]
    exact app_congr sq.fac_left (op k)
      (⟨α, hk⟩ : {_α : k ⟶ SemiSimplexCategory.mk n // k.len < n})

section Lift

variable {A B X Y : SSSet} (i : A ⟶ B) (p : X ⟶ Y) (u : A ⟶ X) (v : B ⟶ Y)

open Classical in
/-- The lift, simplex by simplex. The value is `none` if there is no choice that fits the values
chosen before; for a trivial fibration this never happens. -/
noncomputable def liftAux (k : SemiSimplexCategory) (b : B.obj (op k)) : Option (X.obj (op k)) :=
  if h : ∃ x : X.obj (op k), p.app (op k) x = v.app (op k) b ∧
      (∀ a, i.app (op k) a = b → u.app (op k) a = x) ∧
      ∀ (l : SemiSimplexCategory) (_ : l.len < k.len) (β : l ⟶ k),
        liftAux l (B.map β.op b) = some (X.map β.op x)
  then some h.choose else none
termination_by k.len

variable {i p u v}

theorem liftAux_spec (hi : ∀ k : SemiSimplexCategory, Function.Injective (i.app (op k)))
    (hp : TrivFib p) (w : u ≫ p = i ≫ v) (n : ℕ) :
    ∀ (k : SemiSimplexCategory) (_ : k.len = n) (b : B.obj (op k)),
      ∃ x : X.obj (op k), liftAux i p u v k b = some x ∧ p.app (op k) x = v.app (op k) b ∧
        (∀ a, i.app (op k) a = b → u.app (op k) a = x) ∧
        ∀ (l : SemiSimplexCategory) (_ : l.len < k.len) (β : l ⟶ k),
          liftAux i p u v l (B.map β.op b) = some (X.map β.op x) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro ⟨m⟩ hk b
    obtain rfl : m = n := hk
    suffices h : ∃ x : X.obj (op ⟨m⟩), p.app (op ⟨m⟩) x = v.app (op ⟨m⟩) b ∧
        (∀ a, i.app (op ⟨m⟩) a = b → u.app (op ⟨m⟩) a = x) ∧
        ∀ (l : SemiSimplexCategory) (_ : l.len < m) (β : l ⟶ ⟨m⟩),
          liftAux i p u v l (B.map β.op b) = some (X.map β.op x) by
      refine ⟨h.choose, ?_, h.choose_spec⟩
      rw [liftAux]
      exact dite_eq_left h
    by_cases hb : ∃ a, i.app (op ⟨m⟩) a = b
    · obtain ⟨a, rfl⟩ := hb
      refine ⟨u.app _ a, app_congr w _ a, fun a' h => by rw [hi _ h], fun l hl β => ?_⟩
      obtain ⟨x, hx, -, hx', -⟩ := ih l.len hl l rfl (B.map β.op (i.app _ a))
      rw [hx, ← hx' (A.map β.op a) (NatTrans.naturality_apply i β.op a),
        NatTrans.naturality_apply]
    · have key := fun (l : SemiSimplexCategory) (hl : l.len < m) (β : l ⟶ ⟨m⟩) =>
        ih l.len hl l rfl (B.map β.op b)
      choose ξ h1 h2 h3 h4 using key
      obtain ⟨x, hx, hx'⟩ := hp.fill (v.app _ b) ξ (fun k hk α l hl β => by
          rcases lt_or_eq_id β with hlt | ⟨rfl, rfl⟩
          · have e := h4 k hk α l hlt β
            rw [← map_op_comp, h1 l hl (β ≫ α)] at e
            exact (Option.some.inj e).symm
          · simp only [eqToHom_refl, map_op_id, Category.id_comp])
        (fun k hk α => by rw [h2, NatTrans.naturality_apply])
      refine ⟨x, hx, fun a ha => absurd ⟨a, ha⟩ hb, fun l hl β => ?_⟩
      rw [h1 l hl β, hx']

/-- **Trivial fibrations have the right lifting property against all injective maps.** -/
theorem TrivFib.hasLiftingProperty_of_injective (hp : TrivFib p)
    (hi : ∀ k : SemiSimplexCategory, Function.Injective (i.app (op k))) :
    HasLiftingProperty i p where
  sq_hasLift {u v} sq := by
    have key := fun (k : SemiSimplexCategory) (b : B.obj (op k)) =>
      liftAux_spec hi hp sq.w k.len k rfl b
    choose g h1 h2 h3 h4 using key
    refine ⟨⟨{ l := homMk g (fun k l β hlt b => ?_), fac_left := ?_, fac_right := ?_ }⟩⟩
    · have e := h4 k b l hlt β
      rw [h1] at e
      exact Option.some.inj e
    · ext ⟨k⟩ a
      exact (h3 k _ a rfl).symm
    · ext ⟨k⟩ b
      exact h2 k b

theorem injective_of_mono (i : A ⟶ B) [Mono i] (k : SemiSimplexCategory) :
    Function.Injective (i.app (op k)) := fun a a' h => by
  have e : yonedaEquiv.symm a ≫ i = yonedaEquiv.symm a' ≫ i := by
    rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right, h]
  exact yonedaEquiv.symm.injective ((cancel_mono i).1 e)

theorem TrivFib.hasLiftingProperty (hp : TrivFib p) (i : A ⟶ B) [Mono i] :
    HasLiftingProperty i p :=
  hp.hasLiftingProperty_of_injective (injective_of_mono i)

end Lift

/-- Every map to the target of a trivial fibration lifts. -/
theorem TrivFib.exists_lift {X Y Z : SSSet} {p : X ⟶ Y} (hp : TrivFib p) (f : Z ⟶ Y) :
    ∃ g : Z ⟶ X, g ≫ p = f := by
  let e : (⊥ : Subfunctor Z).toFunctor ⟶ X :=
    homMk (B := (⊥ : Subfunctor Z).toFunctor)
      (fun k (a : (⊥ : Subfunctor Z).obj (op k)) => False.elim a.2)
      (fun k _ _ _ (a : (⊥ : Subfunctor Z).obj (op k)) => False.elim a.2)
  have sq : CommSq e (⊥ : Subfunctor Z).ι p f := by
    constructor
    ext k a
    let a' : (⊥ : Subfunctor Z).obj k := a
    exact False.elim a'.2
  have := hp.hasLiftingProperty (⊥ : Subfunctor Z).ι
  exact ⟨sq.lift, sq.fac_right⟩

/-- **Trivial fibrations have sections.** -/
theorem TrivFib.exists_section {X Y : SSSet} {p : X ⟶ Y} (hp : TrivFib p) :
    ∃ s : Y ⟶ X, s ≫ p = 𝟙 Y :=
  hp.exists_lift (𝟙 Y)

/-- The source of a trivial fibration is a Kan complex if the target is one. -/
theorem TrivFib.kan {X Y : SSSet} {p : X ⟶ Y} (hp : TrivFib p) (hY : Kan Y) : Kan X := by
  intro n k f
  obtain ⟨g, hg⟩ := hY n k (f ≫ p)
  have sq : CommSq f (hornι (n + 1) k) p g := ⟨hg.symm⟩
  have := hp.hasLiftingProperty_of_injective (i := hornι (n + 1) k)
    (fun _ => Subtype.val_injective)
  exact ⟨sq.lift, sq.fac_left⟩

end SSSet

end HenryConjecture641.Lib
