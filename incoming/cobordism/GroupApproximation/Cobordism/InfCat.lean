import GroupApproximation.Cobordism.Index

/-!
# Symmetric monoidal (∞,n)-categories

The model is the one of Lurie, Barwick, and Grady and Pavlov (arXiv:2111.01095, Section 2.1, there with
one more factor for smooth parameters): simplicial presheaves on `Γ × Δⁿ` that are injectively fibrant and
satisfy Segal's condition on finite pointed sets, the Segal condition and Rezk's completeness in each
of the `n` directions, and constancy after a zero.

The conditions are closest to Definitions 2.4, 2.7 and 3.3 of Calaque and Scheimbauer (arXiv:1509.08906).
As there, completeness in a direction is only asked for where zeros follow; Grady and Pavlov ask for it at
every multi-index.

Direction `0` is the direction in which 1-morphisms are composed, direction `n - 1` the one of
`n`-morphisms.

Nothing in this file is a claim about the cobordism hypothesis. It only contains definitions.
-/

set_option autoImplicit false

open CategoryTheory Opposite

universe u

namespace GroupApproximation.Cobordism

-- `open Simplicial` would also bring in `|X|` for the geometric realization, and then `{x : T | p x}` is not
-- understood any more.
local notation "⦋" n "⦌" => SimplexCategory.mk n

/-! ## Weak equivalences and fibrant presheaves -/

/-- Weak equivalences of simplicial sets: `f : A → B` is one if composition with `f` gives a bijection
`[B, K] → [A, K]` of homotopy classes of maps for every Kan complex `K`. -/
def IsWeakEq {A B : SSet.{u}} (f : A ⟶ B) : Prop :=
  ∀ (K : SSet.{u}) [SSet.KanComplex K],
    (∀ a : A ⟶ K, ∃ b : B ⟶ K, Nonempty (SSet.Homotopy (f ≫ b) a)) ∧
      ∀ b b' : B ⟶ K, Nonempty (SSet.Homotopy (f ≫ b) (f ≫ b')) → Nonempty (SSet.Homotopy b b')

/-- Injectively fibrant presheaves: every map into `X` extends along every monomorphism that is a weak
equivalence at each index. -/
def IsInjFibrant {J : Type} [Category.{0} J] (X : J ⥤ SSet.{u}) : Prop :=
  ∀ ⦃A B : J ⥤ SSet.{u}⦄ (i : A ⟶ B) [Mono i], (∀ j, IsWeakEq (i.app j)) →
    ∀ f : A ⟶ X, ∃ g : B ⟶ X, i ≫ g = f

lemma map_app_map_app {J : Type} [Category.{0} J] (X : J ⥤ SSet.{u}) {a b c : J} (f : a ⟶ b)
    (g : b ⟶ c) (L : SimplexCategoryᵒᵖ) (x : (X.obj a).obj L) :
    (X.map g).app L ((X.map f).app L x) = (X.map (f ≫ g)).app L x := by
  rw [X.map_comp]
  rfl

/-! ## Segal's condition on finite pointed sets -/

/-- The `m`-fold power of a simplicial set. -/
def power (Y : SSet.{u}) (m : ℕ) : SSet.{u} where
  obj L := Fin m → Y.obj L
  map θ := ↾fun y i => Y.map θ (y i)
  map_id L := ConcreteCategory.hom_ext _ _ fun y => funext fun i =>
    ConcreteCategory.congr_hom (CategoryTheory.Functor.map_id Y L) (y i)
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun y => funext fun i =>
    ConcreteCategory.congr_hom (CategoryTheory.Functor.map_comp Y θ θ') (y i)

/-- The comparison map `X⟨m⟩ → (X⟨1⟩)ᵐ`. -/
def gammaMap {n : ℕ} (X : Idx n ⥤ SSet.{u}) (m : ℕ) (K : Fin n → SimplexCategoryᵒᵖ) :
    X.obj (⟨m⟩, K) ⟶ power (X.obj (⟨1⟩, K)) m where
  app L := ↾fun x i => (X.map (Prod.mkHom (FinPt.proj i) (𝟙 K))).app L x
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => funext fun i =>
    ConcreteCategory.congr_hom ((X.map (Prod.mkHom (FinPt.proj i) (𝟙 K))).naturality θ) x

/-! ## The Segal condition -/

/-- The fibre product of simplicial sets, written out. For the maps used below, which are Kan fibrations
when the presheaf is injectively fibrant, it is also the homotopy fibre product. -/
def fibProd {A B C : SSet.{u}} (f : A ⟶ C) (g : B ⟶ C) : SSet.{u} where
  obj L := {p : A.obj L × B.obj L // f.app L p.1 = g.app L p.2}
  map θ := ↾fun p => ⟨(A.map θ p.1.1, B.map θ p.1.2),
    (ConcreteCategory.congr_hom (f.naturality θ) p.1.1).trans
      ((congrArg (fun z => C.map θ z) p.2).trans
        (ConcreteCategory.congr_hom (g.naturality θ) p.1.2).symm)⟩
  map_id L := ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (Prod.ext
    (ConcreteCategory.congr_hom (CategoryTheory.Functor.map_id A L) p.1.1)
    (ConcreteCategory.congr_hom (CategoryTheory.Functor.map_id B L) p.1.2))
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (Prod.ext
    (ConcreteCategory.congr_hom (CategoryTheory.Functor.map_comp A θ θ') p.1.1)
    (ConcreteCategory.congr_hom (CategoryTheory.Functor.map_comp B θ θ') p.1.2))

lemma last_vertex_eq (k : ℕ) :
    SimplexCategory.const ⦋0⦌ ⦋k⦌ (Fin.last k) ≫ SimplexCategory.δ (Fin.last (k + 1)) =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.mkOfSucc (Fin.last k) := by
  refine SimplexCategory.Hom.ext_zero_left _ _ ?_
  change (Fin.last (k + 1)).succAbove (Fin.last k) = (Fin.last k).castSucc
  rw [Fin.succAbove_last]

/-- The Segal map of a simplicial space `Y`: a chain of `k + 1` composable arrows is a chain of `k`
arrows and one more arrow that starts where the chain ends. -/
def segalMap (Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (k : ℕ) :
    Y.obj (op ⦋k + 1⦌) ⟶
      fibProd (Y.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ (Fin.last k)).op)
        (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) where
  app L := ↾fun x => ⟨((Y.map (SimplexCategory.δ (Fin.last (k + 1))).op).app L x,
      (Y.map (SimplexCategory.mkOfSucc (Fin.last k)).op).app L x), by
    change (Y.map _).app L ((Y.map _).app L x) = (Y.map _).app L ((Y.map _).app L x)
    rw [map_app_map_app, map_app_map_app, ← op_comp, ← op_comp, last_vertex_eq]⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (Prod.ext
    (ConcreteCategory.congr_hom
      ((Y.map (SimplexCategory.δ (Fin.last (k + 1))).op).naturality θ) x)
    (ConcreteCategory.congr_hom
      ((Y.map (SimplexCategory.mkOfSucc (Fin.last k)).op).naturality θ) x))

/-! ## Completeness -/

/-- An arrow of the simplicial space `Y` that is an identity. -/
def IsIdentity (Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (L : SimplexCategoryᵒᵖ)
    (e : (Y.obj (op ⦋1⦌)).obj L) : Prop :=
  ∃ x : (Y.obj (op ⦋0⦌)).obj L, (Y.map (SimplexCategory.σ (0 : Fin 1)).op).app L x = e

lemma IsIdentity.map {Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {L L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L')
    (e : ⦋1⦌ ⟶ ⦋3⦌) {t : (Y.obj (op ⦋3⦌)).obj L} (h : IsIdentity Y L ((Y.map e.op).app L t)) :
    IsIdentity Y L' ((Y.map e.op).app L' ((Y.obj (op ⦋3⦌)).map θ t)) := by
  obtain ⟨x, hx⟩ := h
  refine ⟨(Y.obj (op ⦋0⦌)).map θ x, ?_⟩
  exact (ConcreteCategory.congr_hom
      ((Y.map (SimplexCategory.σ (0 : Fin 1)).op).naturality θ) x).trans
    ((congrArg (fun z => (Y.obj (op ⦋1⦌)).map θ z) hx).trans
      (ConcreteCategory.congr_hom ((Y.map e.op).naturality θ) t).symm)

/-- Invertible arrows with a chosen left and a chosen right inverse: chains `0 → 1 → 2 → 3` in which the
composites `0 → 2` and `1 → 3` are identities. The arrow in question is `1 → 2`. -/
def invertibles (Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}) : (Y.obj (op ⦋3⦌)).Subcomplex where
  obj L := {t |
    IsIdentity Y L ((Y.map (SimplexCategory.mkOfLe (0 : Fin 4) 2 (by decide)).op).app L t) ∧
      IsIdentity Y L ((Y.map (SimplexCategory.mkOfLe (1 : Fin 4) 3 (by decide)).op).app L t)}
  map θ := fun _ ht => ⟨ht.1.map θ _, ht.2.map θ _⟩

/-- The map from objects to invertible arrows that sends an object to its identity. -/
def completeMap (Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}) :
    Y.obj (op ⦋0⦌) ⟶ (invertibles Y : SSet.{u}) :=
  SSet.Subcomplex.lift (Y.map (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0).op) (by
    have key : ∀ (e : ⦋1⦌ ⟶ ⦋3⦌) (L : SimplexCategoryᵒᵖ) (x : (Y.obj (op ⦋0⦌)).obj L),
        (Y.map (SimplexCategory.σ (0 : Fin 1)).op).app L x =
          (Y.map e.op).app L ((Y.map (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0).op).app L x) := by
      intro e L x
      have h : SimplexCategory.σ (0 : Fin 1) = e ≫ SimplexCategory.const ⦋3⦌ ⦋0⦌ 0 :=
        (SimplexCategory.eq_const_to_zero _).trans (SimplexCategory.eq_const_to_zero _).symm
      rw [map_app_map_app, ← op_comp, ← h]
    rintro L _ ⟨x, rfl⟩
    exact ⟨⟨x, key _ L x⟩, ⟨x, key _ L x⟩⟩)

/-! ## The definition -/

/-- A symmetric monoidal (∞,n)-category. -/
structure SymMonInfCat (n : ℕ) where
  /-- the presheaf on `Γ × Δⁿ` -/
  X : Idx n ⥤ SSet.{u}
  /-- strict maps into `X` compute the right homotopy classes -/
  fibrant : IsInjFibrant X
  /-- `X⟨m⟩` is the `m`-fold power of `X⟨1⟩` -/
  gamma : ∀ (m : ℕ) (K : Fin n → SimplexCategoryᵒᵖ), IsWeakEq (gammaMap X m K)
  /-- composition exists and is unique up to coherent homotopy, in each direction -/
  segal : ∀ (m : FinPt) (K : Fin n → SimplexCategoryᵒᵖ) (i : Fin n) (k : ℕ),
    IsWeakEq (segalMap (line m K i ⋙ X) k)
  /-- invertible morphisms are the same as paths between objects, in each direction -/
  complete : ∀ (m : FinPt) (K : Fin n → SimplexCategoryᵒᵖ) (i : Fin n),
    (∀ j, i < j → K j = op ⦋0⦌) → IsWeakEq (completeMap (line m K i ⋙ X))
  /-- source and target of a higher morphism have the same source and target: after a zero in the
  direction `i` the presheaf does not depend on the later directions -/
  globular : ∀ (m : FinPt) {K K' : Fin n → SimplexCategoryᵒᵖ} (g : K ⟶ K') (i : Fin n),
    K i = op ⦋0⦌ → (∀ j ≤ i, IsIso (g j)) → IsWeakEq (X.map (Prod.mkHom (𝟙 m) g))

end GroupApproximation.Cobordism
