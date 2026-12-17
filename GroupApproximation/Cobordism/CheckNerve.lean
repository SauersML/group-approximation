import GroupApproximation.Cobordism.CheckDualizable

/-!
# Checks of the Segal condition and of completeness

A commutative monoid `A` gives a simplicial space with one object, in which the arrows are the elements of `A` and
composition is addition (`oneObject A`).
* It satisfies the Segal condition (`isWeakEq_segalMap_oneObject`).
* It is complete if and only if `0` is the only invertible element of `A` (`isWeakEq_completeMap_oneObject_iff`).
  So it is complete for `ℕ`, but not for `ℤ`, where the arrow `1` is invertible and not an identity.

So completeness is not an empty condition. In this example `invertibles` contains exactly the invertible arrows
(`mem_invertibles_oneObject_iff`). No example here shows that the Segal condition excludes anything.
-/

set_option autoImplicit false

open CategoryTheory Opposite

universe u

namespace GroupApproximation.Cobordism

-- `open Simplicial` would also bring in `|X|` for the geometric realization, and then `{x : T | p x}` is not
-- understood any more.
local notation "⦋" n "⦌" => SimplexCategory.mk n

variable (A : Type u) [AddCommMonoid A]

/-- The simplicial space with one object whose arrows are the elements of `A`. -/
def oneObject : SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  Functor.prod' circle ((Functor.const _).obj (fun i => i.elim0 : Fin 0 → SimplexCategoryᵒᵖ)) ⋙
    monoidPresheaf A 0

variable {A}

/-! ## The Segal condition -/

/-- If `θ` sends the edge `j` to the edge `i₀`, then the entry `j` after restriction along `θ` is the entry `i₀`. -/
lemma sumMap_cutMap_single {a b : ℕ} (θ : Fin (b + 1) →o Fin (a + 1)) (v : Fin a → A) (j : Fin b) (i₀ : Fin a)
    (h₀ : θ j.castSucc = i₀.castSucc) (h₁ : θ j.succ = i₀.succ) : sumMap (cutMap θ) v j = v i₀ := by
  have h : ∀ i, (if θ j.castSucc ≤ i.castSucc ∧ i.succ ≤ θ j.succ then v i else 0) =
      if i = i₀ then v i else 0 := by
    intro i
    refine if_congr ?_ rfl rfl
    rw [h₀, h₁]
    constructor
    · rintro ⟨h2, h3⟩
      have h2' : i₀.val ≤ i.val := h2
      have h3' : i.val + 1 ≤ i₀.val + 1 := h3
      exact Fin.ext (by omega)
    · intro e
      rw [e]
      exact ⟨le_rfl, le_rfl⟩
  rw [sumMap_cutMap, Finset.sum_congr rfl fun i _ => h i, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

lemma succAbove_last_eq {k : ℕ} (v : Fin (k + 1)) : (Fin.last (k + 1)).succAbove v = v.castSucc := by
  rw [Fin.succAbove_last]

lemma segal_fst {k : ℕ} (x : Fin (k + 1) → A) (j : Fin k) :
    sumMap (cutMap (SimplexCategory.Hom.toOrderHom (SimplexCategory.δ (Fin.last (k + 1))))) x j =
      x j.castSucc :=
  sumMap_cutMap_single _ x j j.castSucc (succAbove_last_eq j.castSucc)
    ((succAbove_last_eq j.succ).trans (Fin.ext rfl))

lemma segal_snd {k : ℕ} (x : Fin (k + 1) → A) (c : Fin 1) :
    sumMap (cutMap (SimplexCategory.Hom.toOrderHom (SimplexCategory.mkOfSucc (Fin.last k)))) x c =
      x (Fin.last k) := by
  obtain rfl : c = 0 := Subsingleton.elim _ _
  exact sumMap_cutMap_single _ x 0 (Fin.last k) rfl rfl

variable (A) in
/-- **Check of `segalMap`**: a chain of `k + 1` elements is a chain of `k` elements and one more element. -/
theorem isWeakEq_segalMap_oneObject (k : ℕ) : IsWeakEq (segalMap (oneObject A) k) := by
  refine isWeakEq_of_bijective _ fun L => ?_
  have e1 : ∀ x : Fin (k + 1) → A,
      ((segalMap (oneObject A) k).app L x).1.1 = fun j : Fin k => x j.castSucc :=
    fun x => funext fun j => segal_fst x j
  have e2 : ∀ x : Fin (k + 1) → A,
      ((segalMap (oneObject A) k).app L x).1.2 = fun _ : Fin 1 => x (Fin.last k) :=
    fun x => funext fun c => segal_snd x c
  constructor
  · intro (x : Fin (k + 1) → A) (y : Fin (k + 1) → A) h
    have h1 := (e1 x).symm.trans ((congrArg (fun z => z.1.1) h).trans (e1 y))
    have h2 := (e2 x).symm.trans ((congrArg (fun z => z.1.2) h).trans (e2 y))
    refine funext fun i : Fin (k + 1) => ?_
    refine Fin.lastCases (motive := fun i => x i = y i) ?_ (fun j => ?_) i
    · exact congrFun h2 (0 : Fin 1)
    · exact congrFun h1 j
  · rintro ⟨⟨a, b⟩, h⟩
    refine ⟨Fin.snoc (α := fun _ => A) a (coord₁ b), Subtype.ext (Prod.ext ?_ ?_)⟩
    · refine (e1 _).trans (funext fun j : Fin k => ?_)
      exact Fin.snoc_castSucc (α := fun _ => A) _ _ _
    · refine (e2 _).trans (funext fun c : Fin 1 => ?_)
      obtain rfl : c = 0 := Subsingleton.elim _ _
      exact Fin.snoc_last (α := fun _ => A) _ _

/-! ## Completeness -/

lemma sumMap_empty {b : ℕ} (f : Fin 0 → Option (Fin b)) (x : Fin 0 → A) : sumMap f x = 0 :=
  funext fun _ => by simp [sumMap]

/-- The only identity is `0`. -/
lemma isIdentity_oneObject_iff (L : SimplexCategoryᵒᵖ) (e : Fin 1 → A) :
    IsIdentity (oneObject A) L e ↔ e 0 = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    exact congrFun (hx.symm.trans (degen₀_eq x)) (0 : Fin 1)
  · intro h
    exact ⟨(fun i => i.elim0 : Fin 0 → A),
      (degen₀_eq (fun i => i.elim0 : Fin 0 → A)).trans (funext (Fin.forall_fin_one.2 h.symm))⟩

lemma edge_zero_two (t : Fin 3 → A) :
    sumMap (cutMap (SimplexCategory.Hom.toOrderHom
      (SimplexCategory.mkOfLe (0 : Fin 4) 2 (by decide)))) t (0 : Fin 1) = t 0 + t 1 :=
  (eval_three _ t 0 true true false (by decide) (by decide) (by decide)).trans (by simp)

lemma edge_one_three (t : Fin 3 → A) :
    sumMap (cutMap (SimplexCategory.Hom.toOrderHom
      (SimplexCategory.mkOfLe (1 : Fin 4) 3 (by decide)))) t (0 : Fin 1) = t 1 + t 2 :=
  (eval_three _ t 0 false true true (by decide) (by decide) (by decide)).trans (by simp)

/-- The chain `t` consists of an arrow with a left and a right inverse if and only if the sums are zero. -/
lemma mem_invertibles_oneObject_iff (L : SimplexCategoryᵒᵖ) (t : Fin 3 → A) :
    t ∈ (invertibles (oneObject A)).obj L ↔ t 0 + t 1 = 0 ∧ t 1 + t 2 = 0 :=
  and_congr
    ((isIdentity_oneObject_iff L (sumMap (cutMap (SimplexCategory.Hom.toOrderHom
      (SimplexCategory.mkOfLe (0 : Fin 4) 2 (by decide)))) t)).trans (by rw [edge_zero_two]))
    ((isIdentity_oneObject_iff L (sumMap (cutMap (SimplexCategory.Hom.toOrderHom
      (SimplexCategory.mkOfLe (1 : Fin 4) 3 (by decide)))) t)).trans (by rw [edge_one_three]))

variable (A) in
/-- **Check of `completeMap`**: the category with one object given by `A` is complete if and only if `0` is the only
invertible element of `A`. -/
theorem isWeakEq_completeMap_oneObject_iff :
    IsWeakEq (completeMap (oneObject A)) ↔ ∀ a b : A, a + b = 0 → a = 0 := by
  have hc : ∀ x : Fin 0 → A,
      sumMap (cutMap (SimplexCategory.Hom.toOrderHom (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0))) x = 0 :=
    fun x => sumMap_empty _ x
  constructor
  · intro h a b hab
    have h1 : completeMap (oneObject A) ≫ (invertibles (oneObject A)).ι =
        completeMap (oneObject A) ≫ toDiscrete _ (0 : Fin 3 → A) :=
      SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => hc x
    have h2 := (h.hom_discrete (Fin 3 → A)).2 _ _ h1
    have ht : (![b, a, b] : Fin 3 → A) ∈ (invertibles (oneObject A)).obj (op ⦋0⦌) :=
      (mem_invertibles_oneObject_iff _ _).2 ⟨(add_comm b a).trans hab, hab⟩
    have h3 : (![b, a, b] : Fin 3 → A) = 0 :=
      ConcreteCategory.congr_hom (congr_app h2 (op ⦋0⦌)) ⟨_, ht⟩
    exact congrFun h3 1
  · intro hA
    refine isWeakEq_of_bijective _ fun L => ⟨fun x y _ => funext fun i : Fin 0 => i.elim0, ?_⟩
    rintro ⟨t, ht⟩
    obtain ⟨h1, h2⟩ := (mem_invertibles_oneObject_iff L t).1 ht
    refine ⟨(fun i => i.elim0 : Fin 0 → A),
      Subtype.ext ((hc (fun i => i.elim0 : Fin 0 → A)).trans (funext fun i : Fin 3 => ?_))⟩
    match i with
    | 0 => exact (hA _ _ h1).symm
    | 1 => exact (hA _ _ h2).symm
    | 2 => exact (hA _ _ ((add_comm _ _).trans h2)).symm

/-- The natural numbers as a category with one object are complete. -/
theorem complete_nat : IsWeakEq (completeMap (oneObject ℕ)) :=
  (isWeakEq_completeMap_oneObject_iff ℕ).2 fun a b h => by omega

/-- The integers as a category with one object are not complete. -/
theorem not_complete_int : ¬ IsWeakEq (completeMap (oneObject ℤ)) := fun h =>
  one_ne_zero ((isWeakEq_completeMap_oneObject_iff ℤ).1 h 1 (-1) (by norm_num))

end GroupApproximation.Cobordism
