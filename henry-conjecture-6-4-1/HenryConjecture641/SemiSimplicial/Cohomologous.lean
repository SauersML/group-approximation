/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.SemiSimplicial.Cochains
public import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Maps that agree in the localization are cohomologous

Let `L` be the localization of the semi-simplicial Kan complexes at the trivial fibrations. If
`L f = L g` for two maps `f, g : X ⟶ Y`, then `f* c - g* c` is a coboundary for every cocycle `c`
on `Y`, with any coefficients (`exists_eq_δ_of_localization_map_eq`).

Two lifts `f, g` of one map through a trivial fibration can be mixed: every colouring of the
vertices with two colours gives a lift that is `f` on the faces of the first colour and `g` on those
of the second (`TrivFib.exists_mix`). With `Kan.exists_cutδ_eq` this shows that `f` and `g` are
cohomologous. So trivial fibrations between Kan complexes are inverted by cohomology, and
cohomology factors through `L`.

The Kan condition cannot be left out: over the semi-simplicial set with one vertex and nothing else,
every non-empty set of vertices is a trivial fibration.

The proof is direct. A trivial fibration `p` has a section `s`; the map `p ≫ s` and the identity are
two lifts of `p` through `p`, so they are cohomologous by the mixed lifts above, and `s` gives the
inverse of `p` in cohomology (`trivFib_isInvertedBy_cohomology`).
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory Opposite

namespace HenryConjecture641.Lib

namespace SSSet

/-! ## Mixing two lifts -/

/-- The simplices of `Z` with their vertices coloured in two colours. -/
def coloured (Z : SSSet) : SSSet where
  obj k := Z.obj k × (Fin (k.unop.len + 1) → Bool)
  map f := ↾fun w => (Z.map f w.1, fun x => w.2 (vert f.unop x))
  map_id k := by
    refine ConcreteCategory.hom_ext _ _
      fun (w : Z.obj k × (Fin (k.unop.len + 1) → Bool)) => ?_
    change ((Z.map (𝟙 k) w.1, fun x => w.2 (vert (𝟙 k : k ⟶ k).unop x)) :
      Z.obj k × (Fin (k.unop.len + 1) → Bool)) = w
    refine Prod.ext (Functor.map_id_apply Z k w.1) (funext fun x => ?_)
    exact congrArg w.2 ((congrArg (fun β : k.unop ⟶ k.unop => vert β x)
      (unop_id (X := k))).trans (vert_id x))
  map_comp {k l m} f g := by
    refine ConcreteCategory.hom_ext _ _
      fun (w : Z.obj k × (Fin (k.unop.len + 1) → Bool)) => ?_
    change ((Z.map (f ≫ g) w.1, fun x => w.2 (vert (f ≫ g).unop x)) :
      Z.obj m × (Fin (m.unop.len + 1) → Bool)) =
        (Z.map g (Z.map f w.1), fun x => w.2 (vert f.unop (vert g.unop x)))
    refine Prod.ext (Functor.map_comp_apply Z f g w.1) (funext fun x => ?_)
    exact congrArg w.2 ((congrArg (fun β : m.unop ⟶ k.unop => vert β x)
      (unop_comp (f := f) (g := g))).trans (vert_comp g.unop f.unop x))

/-- The simplices of one colour. -/
def oneColour (Z : SSSet) : Subfunctor (coloured Z) where
  obj k := {w : Z.obj k × (Fin (k.unop.len + 1) → Bool) | ∃ b, w.2 = fun _ => b}
  map := by
    rintro k l f (w : Z.obj k × (Fin (k.unop.len + 1) → Bool)) ⟨b, hb⟩
    change ∃ b' : Bool, (fun x : Fin (l.unop.len + 1) => w.2 (vert f.unop x)) = fun _ => b'
    exact ⟨b, funext fun x => congrFun hb (vert f.unop x)⟩

/-- **Two lifts of the same map through a trivial fibration can be mixed.** -/
theorem TrivFib.exists_mix {X Y Z : SSSet} {p : X ⟶ Y} (hp : TrivFib p) (f g : Z ⟶ X)
    (h : f ≫ p = g ≫ p) :
    ∃ T : ∀ k : SemiSimplexCategory, (Fin (k.len + 1) → Bool) → Z.obj (op k) → X.obj (op k),
      (∀ k z, T k (fun _ => true) z = f.app (op k) z) ∧
      (∀ k z, T k (fun _ => false) z = g.app (op k) z) ∧
      ∀ (k l : SemiSimplexCategory) (β : l ⟶ k) (χ : Fin (k.len + 1) → Bool) (z : Z.obj (op k)),
        T l (fun x => χ (vert β x)) (Z.map β.op z) = X.map β.op (T k χ z) := by
  let u : (oneColour Z).toFunctor ⟶ X :=
    homMk (B := (oneColour Z).toFunctor)
      (fun k (w : {w : Z.obj (op k) × (Fin (k.len + 1) → Bool) // ∃ b, w.2 = fun _ => b}) =>
        if w.1.2 0 = true then f.app (op k) w.1.1 else g.app (op k) w.1.1) (by
        rintro k l β - ⟨⟨z, χ⟩, b, hb⟩
        change χ = fun _ => b at hb
        subst hb
        change (if b = true then f.app (op l) (Z.map β.op z) else g.app (op l) (Z.map β.op z)) =
          X.map β.op (if b = true then f.app (op k) z else g.app (op k) z)
        cases b
        · exact NatTrans.naturality_apply g β.op z
        · exact NatTrans.naturality_apply f β.op z)
  let v : coloured Z ⟶ Y :=
    homMk (B := coloured Z)
      (fun k (w : Z.obj (op k) × (Fin (k.len + 1) → Bool)) => (f ≫ p).app (op k) w.1)
      (fun k l β _ (w : Z.obj (op k) × (Fin (k.len + 1) → Bool)) =>
      NatTrans.naturality_apply (f ≫ p) β.op w.1)
  have sq : CommSq u (oneColour Z).ι p v := by
    constructor
    ext ⟨k⟩ ⟨⟨z, χ⟩, b, hb⟩
    change χ = fun _ => b at hb
    subst hb
    change p.app (op k) (if b = true then f.app (op k) z else g.app (op k) z) =
      (f ≫ p).app (op k) z
    cases b
    · exact (app_congr h (op k) z).symm
    · rfl
  have := hp.hasLiftingProperty (oneColour Z).ι
  refine ⟨fun k χ z => sq.lift.app (op k) ((z, χ) : Z.obj (op k) × (Fin (k.len + 1) → Bool)),
    fun k z => ?_, fun k z => ?_, fun k l β χ z => ?_⟩
  · exact app_congr sq.fac_left (op k)
      (⟨(z, fun _ => true), true, rfl⟩ :
        {w : Z.obj (op k) × (Fin (k.len + 1) → Bool) // ∃ b, w.2 = fun _ => b})
  · exact app_congr sq.fac_left (op k)
      (⟨(z, fun _ => false), false, rfl⟩ :
        {w : Z.obj (op k) × (Fin (k.len + 1) → Bool) // ∃ b, w.2 = fun _ => b})
  · exact NatTrans.naturality_apply sq.lift β.op
      ((z, χ) : Z.obj (op k) × (Fin (k.len + 1) → Bool))

theorem succAbove_lt_iff {n : ℕ} (i : Fin (n + 1)) (a : Fin n) (j : ℕ) :
    (i.succAbove a).val < j ↔ a.val < cut i j := by
  unfold cut
  rcases Fin.castSucc_lt_or_lt_succ i a with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    have h' : a.val < i.val := h
    rw [Fin.val_castSucc]
    split_ifs <;> omega
  · rw [Fin.succAbove_of_lt_succ _ _ h]
    have h' : i.val < a.val + 1 := h
    rw [Fin.val_succ]
    split_ifs <;> omega

variable {A : Type*} [AddCommGroup A]

/-- **Two lifts of the same map through a trivial fibration are cohomologous**, if they start at a
Kan complex. -/
theorem TrivFib.exists_eq_δ {X Y Z : SSSet} {p : X ⟶ Y} (hp : TrivFib p) (hZ : Kan Z)
    (f g : Z ⟶ X) (h : f ≫ p = g ≫ p) {N : ℕ} (c : X.obj (op ⟨N + 1⟩) → A)
    (hc : δ (N + 1) c = 0) :
    ∃ w : Z.obj (op ⟨N⟩) → A, ∀ z,
      c (f.app (op ⟨N + 1⟩) z) - c (g.app (op ⟨N + 1⟩) z) = δ N w z := by
  obtain ⟨T, hf, hg, hT⟩ := hp.exists_mix f g h
  let s : ℕ → Z.obj (op ⟨N + 1⟩) → A := fun j z =>
    c (T ⟨N + 1⟩ (fun a => decide (a.val < j)) z) - c (g.app (op ⟨N + 1⟩) z)
  have s0 : ∀ z, s 0 z = 0 := by
    intro z
    have e : (fun a : Fin (N + 1 + 1) => decide (a.val < 0)) = fun _ => false := by
      funext a
      simp
    change c (T ⟨N + 1⟩ (fun a : Fin (N + 1 + 1) => decide (a.val < 0)) z) - _ = 0
    rw [e, hg, sub_self]
  have hs : ∀ j u, cutδ s j u = 0 := by
    intro j u
    have e1 : δ (N + 1) c (T ⟨N + 2⟩ (fun a => decide (a.val < j)) u) = 0 :=
      congrFun hc _
    have e2 : δ (N + 1) c (g.app (op ⟨N + 2⟩) u) = 0 := congrFun hc _
    refine Eq.trans ?_ (sub_eq_zero.2 (e1.trans e2.symm))
    rw [δ_apply, δ_apply, ← Finset.sum_sub_distrib]
    simp only [cutδ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_sub]
    congr 1
    have e3 : (fun a : Fin (N + 1 + 1) => decide (a.val < cut i j)) =
        fun a : Fin (N + 1 + 1) => decide ((vert (coface i) a).val < j) := by
      funext a
      rw [vert_coface, decide_eq_decide]
      exact (succAbove_lt_iff i a j).symm
    change c (T ⟨N + 1⟩ (fun a : Fin (N + 1 + 1) => decide (a.val < cut i j)) (Z.face i u)) -
      c (g.app (op ⟨N + 1⟩) (Z.face i u)) = _
    rw [e3, app_face]
    exact congrArg (fun y => c y - _)
      (hT ⟨N + 2⟩ ⟨N + 1⟩ (coface i) (fun a => decide (a.val < j)) u)
  obtain ⟨r, hr⟩ := hZ.exists_cutδ_eq s hs s0 (N + 2) le_rfl
  refine ⟨r (N + 1), fun z => ?_⟩
  have e : (fun a : Fin (N + 1 + 1) => decide (a.val < N + 2)) = fun _ => true := by
    funext a
    simp only [decide_eq_true_eq]
    omega
  have e1 : s (N + 2) z = c (f.app (op ⟨N + 1⟩) z) - c (g.app (op ⟨N + 1⟩) z) := by
    change c (T ⟨N + 1⟩ (fun a : Fin (N + 1 + 1) => decide (a.val < N + 2)) z) - _ = _
    rw [e, hf]
  rw [← e1, ← hr (N + 2) le_rfl z, δ_apply]
  simp only [cutδ]
  refine Finset.sum_congr rfl fun i _ => ?_
  have c' : cut i.val (N + 2) = N + 1 := ite_eq_left i.isLt
  rw [c']

/-! ## Cohomology as a functor on the localization -/

/-- Cocycles of degree `N + 1`, up to coboundaries. -/
def cohomologous (X : SSSet) (A : Type*) [AddCommGroup A] (N : ℕ) :
    Setoid {c : X.obj (op ⟨N + 1⟩) → A // δ (N + 1) c = 0} where
  r c c' := ∃ w : X.obj (op ⟨N⟩) → A, c.1 - c'.1 = δ N w
  iseqv :=
    { refl := fun c => ⟨0, by rw [sub_self, map_zero]⟩
      symm := fun ⟨w, h⟩ => ⟨-w, by rw [map_neg, ← h, neg_sub]⟩
      trans := fun ⟨w, h⟩ ⟨w', h'⟩ =>
        ⟨w + w', by rw [map_add, ← h, ← h', sub_add_sub_cancel]⟩ }

/-- A cocycle pulled back along a map. -/
def pull {X Y : SSSet} (f : X ⟶ Y) {N : ℕ} (c : {c : Y.obj (op ⟨N + 1⟩) → A // δ (N + 1) c = 0}) :
    {c : X.obj (op ⟨N + 1⟩) → A // δ (N + 1) c = 0} :=
  ⟨fun x => c.1 (f.app (op ⟨N + 1⟩) x),
    funext fun x => (δ_app f (N + 1) c.1 x).trans (congrFun c.2 _)⟩

theorem pull_rel {X Y : SSSet} (f : X ⟶ Y) {N : ℕ}
    ⦃c c' : {c : Y.obj (op ⟨N + 1⟩) → A // δ (N + 1) c = 0}⦄
    (h : (cohomologous Y A N).r c c') : (cohomologous X A N).r (pull f c) (pull f c') := by
  obtain ⟨w, hw⟩ := h
  exact ⟨fun x => w (f.app (op ⟨N⟩) x),
    funext fun x => (congrFun hw _).trans (δ_app f N w x).symm⟩

universe a

/-- Cohomology in degree `N + 1`, as a contravariant functor to sets. -/
def cohomology (A : Type a) [AddCommGroup A] (N : ℕ) : SSSet ⥤ (Type a)ᵒᵖ where
  obj X := op (Quotient (cohomologous X A N))
  map f := (↾(Quotient.map (sa := cohomologous _ A N) (sb := cohomologous _ A N) (pull f)
    (pull_rel f))).op
  map_id X := by
    apply Quiver.Hom.unop_inj
    ext q
    induction q using Quotient.inductionOn
    rfl
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    ext q
    induction q using Quotient.inductionOn
    rfl

theorem cohomology_map_eq_iff {A : Type a} [AddCommGroup A] {N : ℕ} {X Y : SSSet} (f g : X ⟶ Y) :
    (cohomology A N).map f = (cohomology A N).map g ↔
      ∀ c : Y.obj (op ⟨N + 1⟩) → A, δ (N + 1) c = 0 → ∃ w : X.obj (op ⟨N⟩) → A, ∀ x,
        c (f.app (op ⟨N + 1⟩) x) - c (g.app (op ⟨N + 1⟩) x) = δ N w x := by
  constructor
  · intro h c hc
    have e : Quotient.mk (cohomologous X A N) (pull f ⟨c, hc⟩) =
        Quotient.mk (cohomologous X A N) (pull g ⟨c, hc⟩) :=
      ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop h)
        (Quotient.mk (cohomologous Y A N) ⟨c, hc⟩)
    obtain ⟨w, hw⟩ : (cohomologous X A N).r (pull f ⟨c, hc⟩) (pull g ⟨c, hc⟩) :=
      Quotient.exact e
    exact ⟨w, fun x => congrFun hw x⟩
  · intro h
    apply Quiver.Hom.unop_inj
    ext q
    induction q using Quotient.inductionOn with
    | h c =>
      obtain ⟨w, hw⟩ := h c.1 c.2
      exact Quotient.sound (s := cohomologous X A N) ⟨w, funext hw⟩

/-- Cohomology inverts the trivial fibrations between Kan complexes. -/
theorem trivFib_isInvertedBy_cohomology (A : Type a) [AddCommGroup A] (N : ℕ) :
    trivFib.IsInvertedBy (Kan.ι ⋙ cohomology A N) := by
  intro X Y p hp
  have hp' : TrivFib p.hom := hp
  obtain ⟨s, hs⟩ := hp'.exists_section
  have e : (cohomology A N).map (p.hom ≫ s) = (cohomology A N).map (𝟙 X.obj) := by
    rw [cohomology_map_eq_iff]
    intro c hc
    refine hp'.exists_eq_δ X.property (p.hom ≫ s) (𝟙 X.obj) ?_ c hc
    rw [Category.assoc, hs, Category.comp_id, Category.id_comp]
  exact ⟨⟨(cohomology A N).map s,
    ((cohomology A N).map_comp p.hom s).symm.trans (e.trans ((cohomology A N).map_id _)),
    ((cohomology A N).map_comp s p.hom).symm.trans
      ((congrArg (cohomology A N).map hs).trans ((cohomology A N).map_id _))⟩⟩

/-- **Maps that agree in the localization are cohomologous.** `L` is any localization of the Kan
complexes at the trivial fibrations. -/
theorem exists_eq_δ_of_localization_map_eq {D : Type*} [Category* D]
    (L : Kan.FullSubcategory ⥤ D) [L.IsLocalization trivFib] {X Y : Kan.FullSubcategory}
    (f g : X ⟶ Y) (h : L.map f = L.map g) {A : Type a} [AddCommGroup A] {N : ℕ}
    (c : Y.obj.obj (op ⟨N + 1⟩) → A) (hc : δ (N + 1) c = 0) :
    ∃ w : X.obj.obj (op ⟨N⟩) → A, ∀ x,
      c (f.hom.app (op ⟨N + 1⟩) x) - c (g.hom.app (op ⟨N + 1⟩) x) = δ N w x := by
  let F := Kan.ι ⋙ cohomology A N
  let e := Localization.fac F (trivFib_isInvertedBy_cohomology A N) L
  have key : F.map f = F.map g := by
    rw [← NatIso.naturality_1 e f, ← NatIso.naturality_1 e g, Functor.comp_map, Functor.comp_map, h]
  exact (cohomology_map_eq_iff f.hom g.hom).1 key c hc

/-- The same for Mathlib's construction of the localization and coefficients modulo 2, where signs
do not matter. -/
theorem cohomologous_of_Q_map_eq {X Y : Kan.FullSubcategory} (f g : X ⟶ Y)
    (h : trivFib.Q.map f = trivFib.Q.map g) (n : ℕ)
    (c : Y.obj.obj (op ⟨n + 1⟩) → ZMod 2) (hc : δ (n + 1) c = 0) :
    ∃ w : X.obj.obj (op ⟨n⟩) → ZMod 2, ∀ s,
      c (f.hom.app _ s) + c (g.hom.app _ s) = δ n w s := by
  obtain ⟨w, hw⟩ := exists_eq_δ_of_localization_map_eq trivFib.Q f g h c hc
  refine ⟨w, fun s => ?_⟩
  rw [← hw s, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

end SSSet

end HenryConjecture641.Lib
