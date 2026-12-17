import GroupApproximation.Cobordism.InfCat

/-!
# Checks of the definition of symmetric monoidal (∞,n)-categories

* A map of sets, viewed as a map of discrete simplicial sets, is a weak equivalence in the sense of
  `IsWeakEq` if and only if it is bijective (`isWeakEq_discrete_iff`).
* Every commutative monoid is a symmetric monoidal (∞,n)-category for every `n` (`ofMonoid`), and there
  the tensor product, read off from the simplicial circle, is the addition (`tensor_ofMonoid`).

What is not tested: every weak equivalence shown in the check files is bijective in each degree, and every map
shown not to be one is a map of discrete sets. So nothing here tests homotopies. The example `ofMonoid` shows that
the conditions can be met together; it does not show that `segal`, `complete`, `globular` or `line` exclude anything.
-/

set_option autoImplicit false

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory

universe u

namespace GroupApproximation.Cobordism

-- `open Simplicial` would also bring in `|X|` for the geometric realization, and then `{x : T | p x}` is not
-- understood any more.
local notation "⦋" n "⦌" => SimplexCategory.mk n
local notation "Δ[" n "]" => SSet.stdSimplex.obj (SimplexCategory.mk n)

/-! ## Homotopies -/

/-- A homotopy from a map on the cylinder. -/
noncomputable def homotopyMk {X Y : SSet.{u}} {f g : X ⟶ Y} (h : X ⊗ Δ[1] ⟶ Y)
    (h₀ : SSet.ι₀ ≫ h = f) (h₁ : SSet.ι₁ ≫ h = g) : SSet.Homotopy f g :=
  { h := h
    h₀ := h₀
    h₁ := h₁
    rel := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => (x.1.2 : False).elim :
    SSet.RelativeMorphism.Homotopy (SSet.RelativeMorphism.botEquiv.symm f)
      (SSet.RelativeMorphism.botEquiv.symm g) }

lemma homotopy_of_eq {X Y : SSet.{u}} {f g : X ⟶ Y} (h : f = g) : Nonempty (SSet.Homotopy f g) := by
  subst h
  exact ⟨homotopyMk (fst _ _ ≫ f) (by simp) (by simp)⟩

/-- A map that is bijective in every dimension is a weak equivalence. -/
theorem isWeakEq_of_bijective {A B : SSet.{u}} (f : A ⟶ B)
    (h : ∀ L, Function.Bijective (f.app L)) : IsWeakEq f := by
  have h1 : ∀ L, IsIso (f.app L) := fun L => (isIso_iff_bijective _).2 (h L)
  have h2 : IsIso f := NatIso.isIso_of_isIso_app f
  intro K _
  refine ⟨fun a => ⟨inv f ≫ a, homotopy_of_eq (IsIso.hom_inv_id_assoc f a)⟩, ?_⟩
  rintro b b' ⟨H⟩
  refine ⟨homotopyMk (inv f ▷ Δ[1] ≫ H.h) ?_ ?_⟩
  · rw [SSet.ι₀_comp_assoc, H.h₀, IsIso.inv_hom_id_assoc]
  · rw [SSet.ι₁_comp_assoc, H.h₁, IsIso.inv_hom_id_assoc]

/-! ## Discrete simplicial sets -/

/-- A set as a constant simplicial set. -/
def discrete (S : Type u) : SSet.{u} where
  obj _ := S
  map _ := 𝟙 S
  map_id _ := rfl
  map_comp _ _ := (Category.id_comp (𝟙 S)).symm

/-- A map of sets as a map of constant simplicial sets. -/
def discreteMap {S T : Type u} (f : S → T) : discrete S ⟶ discrete T where
  app _ := ↾f
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The map to a discrete simplicial set with one value. -/
def toDiscrete (Y : SSet.{u}) {S : Type u} (s : S) : Y ⟶ discrete S where
  app _ := ↾fun _ => s
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

lemma exists_eq_toDiscrete {S : Type u} {m : SimplexCategory}
    (h : SSet.stdSimplex.{u}.obj m ⟶ discrete S) : ∃ s : S, h = toDiscrete _ s :=
  ⟨SSet.yonedaEquiv h, SSet.yonedaEquiv.injective rfl⟩

instance discrete_kanComplex (S : Type u) : SSet.KanComplex (discrete S) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  choose s hs using fun (j : Fin (n + 2)) (hj : j ≠ i) => exists_eq_toDiscrete (f j hj)
  obtain ⟨j₀, hj₀⟩ := exists_ne i
  have key : ∀ (j : Fin (n + 2)) (hj : j ≠ i), s j hj = s j₀ hj₀ := by
    intro j hj
    cases n with
    | zero =>
      have two : ∀ a b c : Fin 2, a ≠ c → b ≠ c → a = b := by decide
      obtain rfl : j = j₀ := two j j₀ i hj hj₀
      rfl
    | succ n =>
      have lt : ∀ (a b : Fin (n + 3)) (ha : a ≠ i) (hb : b ≠ i), a < b → s a ha = s b hb := by
        intro a b ha hb hab
        have h := hf a b ha hb hab
        rw [hs a ha, hs b hb] at h
        exact congrArg SSet.yonedaEquiv h
      rcases lt_trichotomy j j₀ with h | h | h
      · exact lt _ _ _ _ h
      · subst h
        rfl
      · exact (lt _ _ _ _ h).symm
  exact ⟨toDiscrete _ (s j₀ hj₀), fun j hj =>
    (congrArg (fun t => toDiscrete Δ[n] t) (key j hj).symm).trans (hs j hj).symm⟩

/-- Homotopic maps to a discrete simplicial set are equal. -/
lemma eq_of_homotopy {Y : SSet.{u}} {S : Type u} {f g : Y ⟶ discrete S} (H : SSet.Homotopy f g) :
    f = g := by
  have h0 : ∀ y : Y.obj (op ⦋0⦌), f.app (op ⦋0⦌) y = g.app (op ⦋0⦌) y := by
    intro y
    obtain ⟨s, hs⟩ := exists_eq_toDiscrete (lift (SSet.const y) (𝟙 Δ[1]) ≫ H.h)
    have hy : Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y :=
      (congrArg (fun θ : ⦋0⦌ ⟶ ⦋0⦌ => Y.map θ.op y) SimplexCategory.const_eq_id).trans
        (ConcreteCategory.congr_hom (CategoryTheory.Functor.map_id Y (op ⦋0⦌)) y)
    have e : ∀ v : (Δ[1] : SSet.{u}).obj (op ⦋0⦌), H.h.app (op ⦋0⦌) (y, v) = s := fun v => by
      have h1 : H.h.app (op ⦋0⦌) (Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y, v) = s :=
        ConcreteCategory.congr_hom (congr_app hs (op ⦋0⦌)) v
      rwa [hy] at h1
    have a : H.h.app (op ⦋0⦌) (y, (SSet.ι₀.app (op ⦋0⦌) y).2) = f.app (op ⦋0⦌) y :=
      ConcreteCategory.congr_hom (congr_app H.h₀ (op ⦋0⦌)) y
    have b : H.h.app (op ⦋0⦌) (y, (SSet.ι₁.app (op ⦋0⦌) y).2) = g.app (op ⦋0⦌) y :=
      ConcreteCategory.congr_hom (congr_app H.h₁ (op ⦋0⦌)) y
    exact a.symm.trans ((e _).trans ((e _).symm.trans b))
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun y => ?_
  have hf := ConcreteCategory.congr_hom
    (f.naturality (SimplexCategory.const ⦋0⦌ L.unop 0).op) y
  have hg := ConcreteCategory.congr_hom
    (g.naturality (SimplexCategory.const ⦋0⦌ L.unop 0).op) y
  exact hf.symm.trans ((h0 _).trans hg)

/-- Along a weak equivalence every map to a discrete simplicial set extends uniquely. -/
lemma IsWeakEq.hom_discrete {A B : SSet.{u}} {i : A ⟶ B} (hi : IsWeakEq i) (S : Type u) :
    (∀ a : A ⟶ discrete S, ∃ b, i ≫ b = a) ∧
      ∀ b b' : B ⟶ discrete S, i ≫ b = i ≫ b' → b = b' := by
  refine ⟨fun a => ?_, fun b b' h => ?_⟩
  · obtain ⟨b, ⟨H⟩⟩ := (hi (discrete S)).1 a
    exact ⟨b, eq_of_homotopy H⟩
  · obtain ⟨H⟩ := (hi (discrete S)).2 b b' (homotopy_of_eq h)
    exact eq_of_homotopy H

/-- **Check of `IsWeakEq`**: a map of sets is a weak equivalence if and only if it is bijective. In
particular two points are not weakly equivalent to one point. -/
theorem isWeakEq_discrete_iff {S T : Type u} (f : S → T) :
    IsWeakEq (discreteMap f) ↔ Function.Bijective f := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => isWeakEq_of_bijective _ fun _ => h⟩
  · obtain ⟨b, hb⟩ := (h.hom_discrete S).1 (𝟙 (discrete S))
    have hl : ∀ s, b.app (op ⦋0⦌) (f s) = s := fun s =>
      ConcreteCategory.congr_hom (congr_app hb (op ⦋0⦌)) s
    intro s s' e
    exact (hl s).symm.trans ((congrArg (fun t => b.app (op ⦋0⦌) t) e).trans (hl s'))
  · intro t
    have h1 : ∀ s : S, (⟨True⟩ : ULift.{u} Prop) = ⟨∃ s', f s' = f s⟩ := fun s =>
      congrArg ULift.up (propext ⟨fun _ => ⟨s, rfl⟩, fun _ => trivial⟩)
    have h2 : discreteMap f ≫ discreteMap (fun _ : T => (⟨True⟩ : ULift.{u} Prop)) =
        discreteMap f ≫ discreteMap (fun t : T => (⟨∃ s, f s = t⟩ : ULift.{u} Prop)) :=
      SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun s => h1 s
    have e := (h.hom_discrete (ULift.{u} Prop)).2 _ _ h2
    have e' : (⟨True⟩ : ULift.{u} Prop) = ⟨∃ s, f s = t⟩ :=
      ConcreteCategory.congr_hom (congr_app e (op ⦋0⦌)) t
    exact (congrArg ULift.down e').mp trivial

/-! ## Commutative monoids -/

/-- A presheaf is injectively fibrant if maps to its values extend uniquely along weak equivalences. -/
lemma isInjFibrant_of_unique {J : Type} [Category.{0} J] (X : J ⥤ SSet.{u})
    (hX : ∀ (j : J) {A B : SSet.{u}} (i : A ⟶ B), IsWeakEq i →
      (∀ a : A ⟶ X.obj j, ∃ b, i ≫ b = a) ∧ ∀ b b' : B ⟶ X.obj j, i ≫ b = i ≫ b' → b = b') :
    IsInjFibrant X := by
  intro A B i _ hi f
  choose g hg using fun j => (hX j (i.app j) (hi j)).1 (f.app j)
  refine ⟨{ app := g, naturality := fun j j' φ => ?_ }, NatTrans.ext (funext hg)⟩
  have e1 : i.app j ≫ B.map φ ≫ g j' = f.app j ≫ X.map φ := by
    rw [← Category.assoc, ← i.naturality, Category.assoc, hg, f.naturality]
  have e2 : i.app j ≫ g j ≫ X.map φ = f.app j ≫ X.map φ := by
    rw [← Category.assoc, hg]
  exact (hX j' (i.app j) (hi j)).2 _ _ (e1.trans e2.symm)

section Monoid

variable {A : Type u} [AddCommMonoid A]

/-- Summation over the fibres of a pointed map. -/
def sumMap {a b : ℕ} (f : Fin a → Option (Fin b)) (x : Fin a → A) (j : Fin b) : A :=
  ∑ i, if f i = some j then x i else 0

lemma sumMap_some {a : ℕ} (x : Fin a → A) : sumMap some x = x := by
  funext j
  simp [sumMap]

lemma sumMap_comp {a b c : ℕ} (f : Fin a → Option (Fin b)) (g : Fin b → Option (Fin c))
    (x : Fin a → A) : sumMap (fun i => (f i).bind g) x = sumMap g (sumMap f x) := by
  funext k
  change ∑ i, (if (f i).bind g = some k then x i else 0) =
    ∑ j, if g j = some k then ∑ i, (if f i = some j then x i else 0) else 0
  have h : ∀ j, (if g j = some k then ∑ i, (if f i = some j then x i else 0) else 0) =
      ∑ i, if f i = some j then (if g j = some k then x i else 0) else 0 := by
    intro j
    by_cases hj : g j = some k <;> simp [hj]
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases f i with _ | j <;> simp

lemma sumMap_proj {m : ℕ} (i : Fin m) (x : Fin m → A) (c : Fin 1) :
    sumMap (b := 1) (FinPt.proj i) x c = x i := by
  obtain rfl : c = 0 := Subsingleton.elim _ _
  have h : ∀ j : Fin m, (if (if j = i then some (0 : Fin 1) else none) = some 0 then x j else 0) =
      if j = i then x j else 0 := by
    intro j
    by_cases hj : j = i <;> simp [hj]
  change ∑ j, (if (if j = i then some (0 : Fin 1) else none) = some 0 then x j else 0) = x i
  rw [Finset.sum_congr rfl fun j _ => h j]
  simp

variable (A)

/-- The presheaf of a commutative monoid: `⟨m⟩` goes to the set `Aᵐ`, whatever the simplices are. -/
def monoidPresheaf (n : ℕ) : Idx n ⥤ SSet.{u} where
  obj I := discrete (Fin I.1.card → A)
  map f := discreteMap (sumMap f.1)
  map_id _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => sumMap_some x
  map_comp f g := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => sumMap_comp f.1 g.1 x

variable {A}

lemma monoidPresheaf_line {n : ℕ} (m : FinPt) (K : Fin n → SimplexCategoryᵒᵖ) (i : Fin n)
    {p q : SimplexCategoryᵒᵖ} (θ : p ⟶ q) (L : SimplexCategoryᵒᵖ) (x : Fin m.card → A) :
    ((line m K i ⋙ monoidPresheaf A n).map θ).app L x = x :=
  sumMap_some x

lemma bijective_of_eq_self {S : Type u} (f : S → S) (h : ∀ x, f x = x) : Function.Bijective f :=
  ⟨fun x y e => (h x).symm.trans (e.trans (h y)), fun y => ⟨y, h y⟩⟩

/-- The entry of an element of `(A¹)ᵐ`. -/
abbrev entry {m : ℕ} (z : Fin m → Fin 1 → A) (i : Fin m) (c : Fin 1) : A := z i c

variable (A)

/-- **Check of `SymMonInfCat`**: every commutative monoid is a symmetric monoidal (∞,n)-category in which all
morphisms are identities. -/
def ofMonoid (n : ℕ) : SymMonInfCat.{u} n where
  X := monoidPresheaf A n
  fibrant := isInjFibrant_of_unique _ fun I _ _ _ hi => hi.hom_discrete (Fin I.1.card → A)
  gamma m K := isWeakEq_of_bijective _ fun L => by
    have e : ∀ (x : Fin m → A) (i : Fin m) (c : Fin 1),
        entry ((gammaMap (monoidPresheaf A n) m K).app L x) i c = x i :=
      fun x i c => sumMap_proj i x c
    constructor
    · intro x y h
      funext i
      exact (e x i 0).symm.trans ((congrArg (fun z : Fin m → Fin 1 → A => z i 0) h).trans (e y i 0))
    · intro z
      refine ⟨fun i => entry z i 0, ?_⟩
      funext i
      funext c
      refine (e _ i c).trans ?_
      exact congrArg (entry z i) (Subsingleton.elim (0 : Fin 1) c)
  segal m K i k := isWeakEq_of_bijective _ fun L => by
    have e1 := monoidPresheaf_line (A := A) m K i (SimplexCategory.δ (Fin.last (k + 1))).op L
    have e2 := monoidPresheaf_line (A := A) m K i (SimplexCategory.mkOfSucc (Fin.last k)).op L
    have e3 := monoidPresheaf_line (A := A) m K i
      (SimplexCategory.const ⦋0⦌ ⦋k⦌ (Fin.last k)).op L
    have e4 := monoidPresheaf_line (A := A) m K i (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op L
    constructor
    · intro x y h
      have h' := congrArg (fun z => z.1.1) h
      exact (e1 x).symm.trans (h'.trans (e1 y))
    · rintro ⟨⟨a, b⟩, h⟩
      have h' : a = b := (e3 a).symm.trans (h.trans (e4 b))
      exact ⟨a, Subtype.ext (Prod.ext (e1 a) ((e2 a).trans h'))⟩
  complete m K i _ := isWeakEq_of_bijective _ fun L => by
    have e := monoidPresheaf_line (A := A) m K i (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0).op L
    constructor
    · intro x y h
      have h' := congrArg (fun z => z.1) h
      exact (e x).symm.trans (h'.trans (e y))
    · rintro ⟨t, ht⟩
      exact ⟨t, Subtype.ext (e t)⟩
  globular _ _ _ _ _ _ _ := isWeakEq_of_bijective _ fun _ =>
    bijective_of_eq_self _ fun x => sumMap_some x

/-- **Check of `circle`**: in the category with one object given by a commutative monoid the composite of
two arrows, that is, the inner face of a 2-simplex, is the sum. The map is written out here with `sumMap` and
`cutMap`; by definition it is the one that `ofMonoid` and `circle` give. -/
theorem tensor_ofMonoid (x : Fin 2 → A) :
    sumMap (cutMap (SimplexCategory.Hom.toOrderHom (SimplexCategory.δ (1 : Fin 3)))) x =
      fun _ : Fin 1 => x 0 + x 1 := by
  funext c
  obtain rfl : c = 0 := Subsingleton.elim _ _
  have h : ∀ j : Fin 2, cutMap (SimplexCategory.Hom.toOrderHom (SimplexCategory.δ (1 : Fin 3))) j =
      some (0 : Fin 1) := fun j => (cutMap_eq_some_iff _ _ _).2 (by revert j; decide)
  change ∑ j : Fin 2, (if cutMap (SimplexCategory.Hom.toOrderHom (SimplexCategory.δ (1 : Fin 3))) j =
    some (0 : Fin 1) then x j else 0) = x 0 + x 1
  rw [Fin.sum_univ_two, if_pos (h 0), if_pos (h 1)]

end Monoid

end GroupApproximation.Cobordism
