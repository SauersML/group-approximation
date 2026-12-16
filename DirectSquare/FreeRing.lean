/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DirectSquare.Steinberg
public import DirectSquare.WordGroup
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.MonoidAlgebra.Support

/-!
# The Steinberg group of a free ring is finitely presented

Let `X` be a finite alphabet and `ℤ⟨X⟩` the free ring on `X`. The group `KMGroup X d` of the file
`WordGroup` is isomorphic to the Steinberg group `St_{d+5}(ℤ⟨X⟩)`:

* `phi` sends `g(i, j, none)` to `xᵢⱼ(1)` and `g(i, j, some a)` to `xᵢⱼ(a)`;
* `psi` sends `xᵢⱼ(p)` to the product of the elements `word X d u i j`, taken over the monomials `u`
  of `p` with their coefficients as exponents. This makes sense because these elements commute with
  each other.

So `St_{d+5}(ℤ⟨X⟩)` is finitely presented (`steinbergFreeAlgebra_isFinitelyPresented`).
-/

@[expose] public section

set_option autoImplicit false

open scoped commutatorElement

namespace DirectSquare

namespace WordGroup

noncomputable section

/-! ### Monomials -/

section Monomials

variable (X : Type*) (k : Type*) [CommSemiring k]

/-- The canonical basis monomial belonging to a free word. -/
def wordMonomial (w : FreeMonoid X) :
    FreeAlgebra k X :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid
    (R := k) (X := X)).symm (MonoidAlgebra.single w 1)

/-- Multiplication of basis monomials is free-word concatenation. -/
theorem wordMonomial_mul (u v : FreeMonoid X) :
    wordMonomial X k u * wordMonomial X k v = wordMonomial X k (u * v) := by
  apply (FreeAlgebra.equivMonoidAlgebraFreeMonoid
    (R := k) (X := X)).injective
  simp [wordMonomial]

@[simp] theorem wordMonomial_one : wordMonomial X k 1 = 1 := by
  unfold wordMonomial
  rw [← MonoidAlgebra.one_def]
  exact (FreeAlgebra.equivMonoidAlgebraFreeMonoid
    (R := k) (X := X)).symm.map_one

/-- A one-letter basis monomial is the corresponding canonical free-algebra
generator. -/
theorem wordMonomial_of (x : X) :
    wordMonomial X k (FreeMonoid.of x) = FreeAlgebra.ι k x := by
  apply (FreeAlgebra.equivMonoidAlgebraFreeMonoid
    (R := k) (X := X)).injective
  simp [wordMonomial, FreeAlgebra.equivMonoidAlgebraFreeMonoid]

end Monomials

variable (X : Type*) (d : ℕ)

/-! ## The homomorphism to `St_{d+5}(ℤ⟨X⟩)` -/

/-- The coefficient of a generator. -/
def coef : Option X → FreeAlgebra ℤ X
  | none => 1
  | some a => FreeAlgebra.ι ℤ a

theorem coef_none : coef X none = 1 := rfl

theorem coef_some (a : X) : coef X (some a) = FreeAlgebra.ι ℤ a := rfl

/-- Images of the generators. -/
def phiGen (g : Gen X d) : SteinbergGroup (Fin (d + 5)) (FreeAlgebra ℤ X) :=
  if h : g.1 = g.2.1 then 1 else SteinbergGroup.x g.1 g.2.1 h (coef X g.2.2)

theorem phiGen_diag (i : Fin (d + 5)) (s : Option X) : phiGen X d (i, i, s) = 1 := by
  unfold phiGen
  exact dif_pos rfl

theorem phiGen_of_ne (i j : Fin (d + 5)) (s : Option X) (h : i ≠ j) :
    phiGen X d (i, j, s) = SteinbergGroup.x i j h (coef X s) := by
  unfold phiGen
  exact dif_neg h

theorem phi_rels : ∀ r ∈ rels X d, FreeGroup.lift (phiGen X d) r = 1 := by
  intro r hr
  rcases hr with ((⟨⟨i, s⟩, rfl⟩ | ⟨⟨⟨⟨i, j, s⟩, ⟨k, l, t⟩⟩, hij, hkl, hjk, hil⟩, rfl⟩) |
      ⟨⟨⟨i, j, k, t⟩, hij, hjk, hik⟩, rfl⟩) | ⟨⟨⟨i, j, k, a⟩, hij, hjk, hik⟩, rfl⟩
  · change FreeGroup.lift (phiGen X d) (FreeGroup.of ((i, i, s) : Gen X d)) = 1
    rw [FreeGroup.lift_apply_of]
    exact phiGen_diag X d i s
  · change FreeGroup.lift (phiGen X d)
      ⁅FreeGroup.of ((i, j, s) : Gen X d), FreeGroup.of ((k, l, t) : Gen X d)⁆ = 1
    simp only [map_commutatorElement, FreeGroup.lift_apply_of]
    rw [phiGen_of_ne X d i j s hij, phiGen_of_ne X d k l t hkl]
    exact (SteinbergGroup.x_commute_of_ne i j k l hij hkl hjk (Ne.symm hil) _ _).commutator_eq
  · change FreeGroup.lift (phiGen X d)
      (⁅FreeGroup.of ((i, j, none) : Gen X d), FreeGroup.of ((j, k, t) : Gen X d)⁆ *
        (FreeGroup.of ((i, k, t) : Gen X d))⁻¹) = 1
    simp only [map_mul, map_inv, map_commutatorElement, FreeGroup.lift_apply_of]
    rw [phiGen_of_ne X d i j none hij, phiGen_of_ne X d j k t hjk, phiGen_of_ne X d i k t hik,
      SteinbergGroup.x_commutator i j k hij hjk hik, coef_none, one_mul (coef X t),
      mul_inv_cancel]
  · change FreeGroup.lift (phiGen X d)
      (⁅FreeGroup.of ((i, j, some a) : Gen X d), FreeGroup.of ((j, k, none) : Gen X d)⁆ *
        (FreeGroup.of ((i, k, some a) : Gen X d))⁻¹) = 1
    simp only [map_mul, map_inv, map_commutatorElement, FreeGroup.lift_apply_of]
    rw [phiGen_of_ne X d i j (some a) hij, phiGen_of_ne X d j k none hjk,
      phiGen_of_ne X d i k (some a) hik, SteinbergGroup.x_commutator i j k hij hjk hik,
      coef_none, mul_one (coef X (some a)), mul_inv_cancel]

/-- The homomorphism `φ : KMGroup X d → St_{d+5}(ℤ⟨X⟩)`. -/
def phi : KMGroup X d →* SteinbergGroup (Fin (d + 5)) (FreeAlgebra ℤ X) :=
  PresentedGroup.toGroup (phi_rels X d)

theorem phi_gen (i j : Fin (d + 5)) (s : Option X) (h : i ≠ j) :
    phi X d (gen X d i j s) = SteinbergGroup.x i j h (coef X s) := by
  change PresentedGroup.toGroup (phi_rels X d) (PresentedGroup.of ((i, j, s) : Gen X d)) = _
  rw [PresentedGroup.toGroup.of]
  exact phiGen_of_ne X d i j s h

/-- `φ` sends the word of `u` to the Steinberg generator of the monomial `u`. -/
theorem phi_word (u : List X) (i j : Fin (d + 5)) (h : i ≠ j) :
    phi X d (word X d u i j) =
      SteinbergGroup.x i j h (wordMonomial X ℤ (FreeMonoid.ofList u)) := by
  induction u generalizing i j with
  | nil =>
      rw [word_nil, phi_gen X d i j none h, coef_none, FreeMonoid.ofList_nil, wordMonomial_one]
  | cons a u ih =>
      have hip : i ≠ spare i j := (spare_ne_left i j).symm
      have hpj : spare i j ≠ j := spare_ne_right i j
      rw [word_cons, map_commutatorElement, phi_gen X d i (spare i j) (some a) hip,
        ih (spare i j) j hpj, SteinbergGroup.x_commutator i (spare i j) j hip hpj h, coef_some,
        FreeMonoid.ofList_cons, ← wordMonomial_mul, wordMonomial_of]

/-- The words at the index pair `(i, j)`. -/
def rootWords (i j : Fin (d + 5)) : Set (KMGroup X d) :=
  Set.range fun u : List X => word X d u i j

theorem closure_commute (i j k l : Fin (d + 5)) (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k)
    (hil : i ≠ l) {g h : KMGroup X d} (hg : g ∈ Subgroup.closure (rootWords X d i j))
    (hh : h ∈ Subgroup.closure (rootWords X d k l)) : Commute g h := by
  refine commute_of_mem_closure ?_ hg hh
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  exact word_commute_word X d u v i j k l hij hkl hjk hil

/-- The root subgroup generated by the words at `(i, j)`. -/
def RootGroup (i j : Fin (d + 5)) (_hij : i ≠ j) : Type _ :=
  ↥(Subgroup.closure (rootWords X d i j))

instance rootGroup_commGroup (i j : Fin (d + 5)) (hij : i ≠ j) :
    CommGroup (RootGroup X d i j hij) :=
  { (inferInstanceAs (Group ↥(Subgroup.closure (rootWords X d i j))) :
      Group ↥(Subgroup.closure (rootWords X d i j))) with
    mul_comm := fun a b => Subtype.ext
      (closure_commute X d i j i j hij hij (Ne.symm hij) hij (Subtype.property a)
        (Subtype.property b)).eq }

/-- The word of a monomial, as an element of the root subgroup. -/
def rootElem (i j : Fin (d + 5)) (hij : i ≠ j) (w : FreeMonoid X) : RootGroup X d i j hij :=
  Subtype.mk (word X d (FreeMonoid.toList w) i j)
    (Subgroup.subset_closure
      (Set.mem_range_self (f := fun u : List X => word X d u i j) (FreeMonoid.toList w)))

/-- The additive extension of `rootElem` to `ℤ⟨X⟩`. -/
def rootSum (i j : Fin (d + 5)) (hij : i ≠ j) (p : FreeAlgebra ℤ X) :
    Additive (RootGroup X d i j hij) :=
  Finsupp.liftAddHom (α := FreeMonoid X) (M := ℤ) (N := Additive (RootGroup X d i j hij))
    (fun w => zmultiplesHom (Additive (RootGroup X d i j hij))
      (Additive.ofMul (rootElem X d i j hij w)))
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℤ) (X := X) p).coeff

theorem rootSum_add (i j : Fin (d + 5)) (hij : i ≠ j) (p q : FreeAlgebra ℤ X) :
    rootSum X d i j hij (p + q) = rootSum X d i j hij p + rootSum X d i j hij q := by
  unfold rootSum
  simp only [map_add, MonoidAlgebra.coeff_add]

theorem rootSum_monomial (i j : Fin (d + 5)) (hij : i ≠ j) (w : FreeMonoid X) :
    rootSum X d i j hij (wordMonomial X ℤ w) = Additive.ofMul (rootElem X d i j hij w) := by
  unfold rootSum wordMonomial
  rw [AlgEquiv.apply_symm_apply, MonoidAlgebra.coeff_single, Finsupp.liftAddHom_apply_single,
    zmultiplesHom_apply]
  exact one_zsmul (Additive.ofMul (rootElem X d i j hij w))

/-- The root map `ψ_{ij} : ℤ⟨X⟩ → KMGroup X d`. -/
def psiRoot (i j : Fin (d + 5)) (hij : i ≠ j) (p : FreeAlgebra ℤ X) : KMGroup X d :=
  Subtype.val (Additive.toMul (rootSum X d i j hij p))

theorem psiRoot_add (i j : Fin (d + 5)) (hij : i ≠ j) (p q : FreeAlgebra ℤ X) :
    psiRoot X d i j hij (p + q) = psiRoot X d i j hij p * psiRoot X d i j hij q := by
  exact congrArg (fun z : Additive (RootGroup X d i j hij) => Subtype.val (Additive.toMul z))
    (rootSum_add X d i j hij p q)

theorem psiRoot_monomial (i j : Fin (d + 5)) (hij : i ≠ j) (w : FreeMonoid X) :
    psiRoot X d i j hij (wordMonomial X ℤ w) = word X d (FreeMonoid.toList w) i j := by
  exact congrArg (fun z : Additive (RootGroup X d i j hij) => Subtype.val (Additive.toMul z))
    (rootSum_monomial X d i j hij w)

theorem psiRoot_mem (i j : Fin (d + 5)) (hij : i ≠ j) (p : FreeAlgebra ℤ X) :
    psiRoot X d i j hij p ∈ Subgroup.closure (rootWords X d i j) :=
  Subtype.property (Additive.toMul (rootSum X d i j hij p))

theorem psiRoot_commute (i j k l : Fin (d + 5)) (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k)
    (hil : i ≠ l) (p q : FreeAlgebra ℤ X) :
    Commute (psiRoot X d i j hij p) (psiRoot X d k l hkl q) :=
  closure_commute X d i j k l hij hkl hjk hil (psiRoot_mem X d i j hij p)
    (psiRoot_mem X d k l hkl q)

theorem psiRoot_zero (i j : Fin (d + 5)) (hij : i ≠ j) : psiRoot X d i j hij 0 = 1 := by
  have h : psiRoot X d i j hij 0 * psiRoot X d i j hij 0 = psiRoot X d i j hij 0 * 1 := by
    rw [← psiRoot_add, add_zero, mul_one]
  exact mul_left_cancel h

theorem psiRoot_neg (i j : Fin (d + 5)) (hij : i ≠ j) (p : FreeAlgebra ℤ X) :
    psiRoot X d i j hij (-p) = (psiRoot X d i j hij p)⁻¹ := by
  have h : psiRoot X d i j hij p * psiRoot X d i j hij (-p) = 1 := by
    rw [← psiRoot_add, add_neg_cancel, psiRoot_zero]
  exact eq_inv_of_mul_eq_one_right h

/-- Induction over `ℤ⟨X⟩`: sums, negatives and monomials. -/
@[elab_as_elim]
theorem freeAlgebra_induction {P : FreeAlgebra ℤ X → Prop}
    (hadd : ∀ p q, P p → P q → P (p + q)) (hneg : ∀ p, P p → P (-p))
    (hw : ∀ w, P (wordMonomial X ℤ w)) (p : FreeAlgebra ℤ X) : P p := by
  have h0 : P 0 := by
    have h := hadd _ _ (hw 1) (hneg _ (hw 1))
    rwa [add_neg_cancel] at h
  have key : ∀ q : MonoidAlgebra ℤ (FreeMonoid X),
      P ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℤ) (X := X)).symm q) := by
    intro q
    induction q using MonoidAlgebra.induction_linear with
    | zero => rwa [map_zero]
    | add x y hx hy =>
        rw [map_add]
        exact hadd _ _ hx hy
    | single m r =>
        induction r using Int.induction_on with
        | zero => rwa [MonoidAlgebra.single_zero, map_zero]
        | succ i ih =>
            rw [MonoidAlgebra.single_add, map_add]
            exact hadd _ _ ih (hw m)
        | pred i ih =>
            rw [sub_eq_add_neg, MonoidAlgebra.single_add, map_add,
              MonoidAlgebra.single_neg m (1 : ℤ), map_neg]
            exact hadd _ _ ih (hneg _ (hw m))
  have h := key (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℤ) (X := X) p)
  rwa [AlgEquiv.symm_apply_apply] at h

/-- The adjacent relation with a word as right entry. -/
theorem adj_word (i j k : Fin (d + 5)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (v : List X)
    (a : FreeAlgebra ℤ X) :
    ⁅psiRoot X d i j hij a, word X d v j k⁆ =
      psiRoot X d i k hik (a * wordMonomial X ℤ (FreeMonoid.ofList v)) := by
  refine freeAlgebra_induction X ?_ ?_ ?_ a
  · intro p q hp hq
    rw [psiRoot_add X d i j hij p q, comm_mul_left, hp, hq,
      (psiRoot_commute X d i j i k hij hik (Ne.symm hij) hik p
        (q * wordMonomial X ℤ (FreeMonoid.ofList v))).eq,
      mul_inv_cancel_right, add_mul,
      psiRoot_add X d i k hik (p * wordMonomial X ℤ (FreeMonoid.ofList v))
        (q * wordMonomial X ℤ (FreeMonoid.ofList v))]
    exact (psiRoot_commute X d i k i k hik hik (Ne.symm hik) hik _ _).eq
  · intro p hp
    rw [psiRoot_neg X d i j hij p, commutatorElement_inv_left, ← commutatorElement_inv, hp,
      (psiRoot_commute X d i j i k hij hik (Ne.symm hij) hik p
        (p * wordMonomial X ℤ (FreeMonoid.ofList v))).inv_right.inv_left.eq,
      inv_mul_cancel_right, neg_mul,
      psiRoot_neg X d i k hik (p * wordMonomial X ℤ (FreeMonoid.ofList v))]
  · intro w
    rw [psiRoot_monomial X d i j hij w,
      word_append X d (FreeMonoid.toList w) v i j k hij hjk hik,
      wordMonomial_mul, psiRoot_monomial X d i k hik, FreeMonoid.toList_mul,
      FreeMonoid.toList_ofList]

/-- The adjacent Steinberg relation for the root maps. -/
theorem psiRoot_adjacent (i j k : Fin (d + 5)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (a b : FreeAlgebra ℤ X) :
    ⁅psiRoot X d i j hij a, psiRoot X d j k hjk b⁆ = psiRoot X d i k hik (a * b) := by
  refine freeAlgebra_induction X ?_ ?_ ?_ b
  · intro q r hq hr
    rw [psiRoot_add X d j k hjk q r, comm_mul_right, hq, hr,
      mul_assoc (psiRoot X d i k hik (a * q)) (psiRoot X d j k hjk q)
        (psiRoot X d i k hik (a * r)),
      (psiRoot_commute X d j k i k hjk hik (Ne.symm hik) hjk q (a * r)).eq, ← mul_assoc,
      mul_inv_cancel_right, mul_add, psiRoot_add X d i k hik (a * q) (a * r)]
  · intro q hq
    rw [psiRoot_neg X d j k hjk q, commutatorElement_inv_right, ← commutatorElement_inv, hq,
      (psiRoot_commute X d j k i k hjk hik (Ne.symm hik) hjk q (a * q)).inv_right.inv_left.eq,
      inv_mul_cancel_right, mul_neg, psiRoot_neg X d i k hik (a * q)]
  · intro w
    rw [psiRoot_monomial X d j k hjk w]
    have h := adj_word X d i j k hij hjk hik (FreeMonoid.toList w) a
    rwa [FreeMonoid.ofList_toList] at h

/-- Images of the Steinberg generators. -/
def psiGen (g : SteinbergGenerator (Fin (d + 5)) (FreeAlgebra ℤ X)) : KMGroup X d :=
  psiRoot X d g.row g.column g.row_ne_column g.coefficient

theorem psi_rels : ∀ r ∈ SteinbergGroup.relations (I := Fin (d + 5)) (R := FreeAlgebra ℤ X),
    FreeGroup.lift (psiGen X d) r = 1 := by
  intro r hr
  change SteinbergGroup.IsRelation r at hr
  cases hr with
  | add i j hij a b =>
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      exact mul_inv_eq_one.mpr (psiRoot_add X d i j hij a b).symm
  | commute i j k l hij hkl hjk hli a b =>
      simp only [map_commutatorElement, FreeGroup.lift_apply_of]
      exact (psiRoot_commute X d i j k l hij hkl hjk (Ne.symm hli) a b).commutator_eq
  | adjacent i j k hij hjk hik a b =>
      simp only [map_mul, map_inv, map_commutatorElement, FreeGroup.lift_apply_of]
      exact mul_inv_eq_one.mpr (psiRoot_adjacent X d i j k hij hjk hik a b)

/-- The homomorphism `ψ : St_{d+5}(ℤ⟨X⟩) → KMGroup X d`. -/
def psi : SteinbergGroup (Fin (d + 5)) (FreeAlgebra ℤ X) →* KMGroup X d :=
  PresentedGroup.toGroup (psi_rels X d)

theorem psi_x (i j : Fin (d + 5)) (h : i ≠ j) (a : FreeAlgebra ℤ X) :
    psi X d (SteinbergGroup.x i j h a) = psiRoot X d i j h a := by
  exact PresentedGroup.toGroup.of (psi_rels X d)

theorem psi_comp_phi : (psi X d).comp (phi X d) = MonoidHom.id (KMGroup X d) := by
  apply PresentedGroup.ext
  rintro ⟨i, j, s⟩
  change psi X d (phi X d (gen X d i j s)) = gen X d i j s
  by_cases h : i = j
  · subst h
    rw [gen_diag, map_one, map_one]
  · rw [phi_gen X d i j s h, psi_x]
    cases s with
    | none =>
        have h1 := psiRoot_monomial X d i j h 1
        rw [wordMonomial_one, FreeMonoid.toList_one, word_nil] at h1
        exact h1
    | some a =>
        have h1 := psiRoot_monomial X d i j h (FreeMonoid.of a)
        rw [wordMonomial_of, FreeMonoid.toList_of, word_cons, word_nil,
          gen_adj_some X d i (spare i j) j a (spare_ne_left i j).symm (spare_ne_right i j) h]
          at h1
        exact h1

theorem phi_psiRoot (i j : Fin (d + 5)) (h : i ≠ j) (p : FreeAlgebra ℤ X) :
    phi X d (psiRoot X d i j h p) = SteinbergGroup.x i j h p := by
  refine freeAlgebra_induction X ?_ ?_ ?_ p
  · intro q r hq hr
    rw [psiRoot_add, map_mul, hq, hr, SteinbergGroup.x_mul]
  · intro q hq
    rw [psiRoot_neg, map_inv, hq, SteinbergGroup.x_neg]
  · intro w
    rw [psiRoot_monomial, phi_word X d (FreeMonoid.toList w) i j h, FreeMonoid.ofList_toList]

theorem phi_comp_psi :
    (phi X d).comp (psi X d) =
      MonoidHom.id (SteinbergGroup (Fin (d + 5)) (FreeAlgebra ℤ X)) := by
  apply PresentedGroup.ext
  rintro ⟨i, j, h, a⟩
  change phi X d (psi X d (SteinbergGroup.x i j h a)) = SteinbergGroup.x i j h a
  rw [psi_x]
  exact phi_psiRoot X d i j h a

/-- `KMGroup X d ≅ St_{d+5}(ℤ⟨X⟩)`. -/
def kmEquiv : KMGroup X d ≃* SteinbergGroup (Fin (d + 5)) (FreeAlgebra ℤ X) :=
  MonoidHom.toMulEquiv (phi X d) (psi X d) (psi_comp_phi X d) (phi_comp_psi X d)

/-- For a finite alphabet `X`, the Steinberg group `St_{d+5}(ℤ⟨X⟩)` is finitely presented. -/
theorem steinbergFreeAlgebra_isFinitelyPresented [Finite X] :
    Group.IsFinitelyPresented (SteinbergGroup (Fin (d + 5)) (FreeAlgebra ℤ X)) := by
  have := kmGroup_isFinitelyPresented X d
  exact Group.IsFinitelyPresented.equiv (kmEquiv X d)

end

end WordGroup

end DirectSquare
