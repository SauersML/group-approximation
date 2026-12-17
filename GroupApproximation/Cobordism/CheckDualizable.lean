import GroupApproximation.Cobordism.Dualizable
import GroupApproximation.Cobordism.CheckInfCat

/-!
# Checks of the definition of fully dualizable objects

In the symmetric monoidal (∞,n)-category given by a commutative monoid, `0 < n`, an object is fully dualizable if
and only if it has an inverse (`isFullyDualizable_ofMonoid_iff`). So in `ℕ` only `0` is fully dualizable, and in
`ℤ` every object is.

One direction shows that `AdjData` does force a dual, the other one that the simplices listed there fit
together. Most wrong faces in the direction of composition would be noticed. The second direction and the triangle
identities are not tested, since all 2-arrows are identities here.
-/

set_option autoImplicit false

open CategoryTheory Opposite

universe u

namespace GroupApproximation.Cobordism

-- `open Simplicial` would also bring in `|X|` for the geometric realization, and then `{x : T | p x}` is not
-- understood any more.
local notation "⦋" n "⦌" => SimplexCategory.mk n

section Faces

variable {A : Type u} [AddCommMonoid A]

/-! ## Faces and degeneracies of the nerve of a commutative monoid -/

/-- The faces of a 2-simplex. -/
abbrev face₂ (i : Fin 3) : Fin 2 →o Fin 3 := SimplexCategory.Hom.toOrderHom (SimplexCategory.δ i)

/-- The faces of a 3-simplex. -/
abbrev face₃ (i : Fin 4) : Fin 3 →o Fin 4 := SimplexCategory.Hom.toOrderHom (SimplexCategory.δ i)

/-- The degeneracies of a 1-simplex. -/
abbrev degen₁ (i : Fin 2) : Fin 3 →o Fin 2 := SimplexCategory.Hom.toOrderHom (SimplexCategory.σ i)

/-- The degeneracy of a 0-simplex. -/
abbrev degen₀ : Fin 2 →o Fin 1 := SimplexCategory.Hom.toOrderHom (SimplexCategory.σ (0 : Fin 1))

lemma sumMap_cutMap {a b : ℕ} (θ : Fin (b + 1) →o Fin (a + 1)) (v : Fin a → A) (j : Fin b) :
    sumMap (cutMap θ) v j =
      ∑ i, if θ j.castSucc ≤ i.castSucc ∧ i.succ ≤ θ j.succ then v i else 0 :=
  Finset.sum_congr rfl fun i _ => if_congr (cutMap_eq_some_iff θ i j) rfl rfl

lemma eval_one {b : ℕ} (θ : Fin (b + 1) →o Fin 2) (v : Fin 1 → A) (j : Fin b) (c₀ : Bool)
    (h₀ : decide (θ j.castSucc ≤ (0 : Fin 1).castSucc ∧ (0 : Fin 1).succ ≤ θ j.succ) = c₀) :
    sumMap (cutMap θ) v j = if c₀ = true then v 0 else 0 := by
  subst h₀
  rw [sumMap_cutMap, Fin.sum_univ_one]
  simp only [decide_eq_true_eq]

lemma eval_two {b : ℕ} (θ : Fin (b + 1) →o Fin 3) (v : Fin 2 → A) (j : Fin b) (c₀ c₁ : Bool)
    (h₀ : decide (θ j.castSucc ≤ (0 : Fin 2).castSucc ∧ (0 : Fin 2).succ ≤ θ j.succ) = c₀)
    (h₁ : decide (θ j.castSucc ≤ (1 : Fin 2).castSucc ∧ (1 : Fin 2).succ ≤ θ j.succ) = c₁) :
    sumMap (cutMap θ) v j = (if c₀ = true then v 0 else 0) + (if c₁ = true then v 1 else 0) := by
  subst h₀ h₁
  rw [sumMap_cutMap, Fin.sum_univ_two]
  simp only [decide_eq_true_eq]

lemma eval_three {b : ℕ} (θ : Fin (b + 1) →o Fin 4) (v : Fin 3 → A) (j : Fin b) (c₀ c₁ c₂ : Bool)
    (h₀ : decide (θ j.castSucc ≤ (0 : Fin 3).castSucc ∧ (0 : Fin 3).succ ≤ θ j.succ) = c₀)
    (h₁ : decide (θ j.castSucc ≤ (1 : Fin 3).castSucc ∧ (1 : Fin 3).succ ≤ θ j.succ) = c₁)
    (h₂ : decide (θ j.castSucc ≤ (2 : Fin 3).castSucc ∧ (2 : Fin 3).succ ≤ θ j.succ) = c₂) :
    sumMap (cutMap θ) v j = (if c₀ = true then v 0 else 0) + (if c₁ = true then v 1 else 0) +
      (if c₂ = true then v 2 else 0) := by
  subst h₀ h₁ h₂
  rw [sumMap_cutMap, Fin.sum_univ_three]
  simp only [decide_eq_true_eq]

lemma face₂_two (v : Fin 2 → A) : sumMap (cutMap (face₂ 2)) v = ![v 0] :=
  funext (Fin.forall_fin_one.2
    ((eval_two (face₂ 2) v 0 true false (by decide) (by decide)).trans (by simp)))

lemma face₂_zero (v : Fin 2 → A) : sumMap (cutMap (face₂ 0)) v = ![v 1] :=
  funext (Fin.forall_fin_one.2
    ((eval_two (face₂ 0) v 0 false true (by decide) (by decide)).trans (by simp)))

lemma face₂_one (v : Fin 2 → A) : sumMap (cutMap (face₂ 1)) v = ![v 0 + v 1] :=
  funext (Fin.forall_fin_one.2
    ((eval_two (face₂ 1) v 0 true true (by decide) (by decide)).trans (by simp)))

lemma face₃_three (v : Fin 3 → A) : sumMap (cutMap (face₃ 3)) v = ![v 0, v 1] :=
  funext (Fin.forall_fin_two.2
    ⟨(eval_three (face₃ 3) v 0 true false false (by decide) (by decide) (by decide)).trans (by simp),
      (eval_three (face₃ 3) v 1 false true false (by decide) (by decide) (by decide)).trans (by simp)⟩)

lemma face₃_zero (v : Fin 3 → A) : sumMap (cutMap (face₃ 0)) v = ![v 1, v 2] :=
  funext (Fin.forall_fin_two.2
    ⟨(eval_three (face₃ 0) v 0 false true false (by decide) (by decide) (by decide)).trans (by simp),
      (eval_three (face₃ 0) v 1 false false true (by decide) (by decide) (by decide)).trans (by simp)⟩)

lemma face₃_one (v : Fin 3 → A) : sumMap (cutMap (face₃ 1)) v = ![v 0 + v 1, v 2] :=
  funext (Fin.forall_fin_two.2
    ⟨(eval_three (face₃ 1) v 0 true true false (by decide) (by decide) (by decide)).trans (by simp),
      (eval_three (face₃ 1) v 1 false false true (by decide) (by decide) (by decide)).trans (by simp)⟩)

lemma face₃_two (v : Fin 3 → A) : sumMap (cutMap (face₃ 2)) v = ![v 0, v 1 + v 2] :=
  funext (Fin.forall_fin_two.2
    ⟨(eval_three (face₃ 2) v 0 true false false (by decide) (by decide) (by decide)).trans (by simp),
      (eval_three (face₃ 2) v 1 false true true (by decide) (by decide) (by decide)).trans (by simp)⟩)

lemma degen₁_zero (v : Fin 1 → A) : sumMap (cutMap (degen₁ 0)) v = ![0, v 0] :=
  funext (Fin.forall_fin_two.2
    ⟨(eval_one (degen₁ 0) v 0 false (by decide)).trans (by simp),
      (eval_one (degen₁ 0) v 1 true (by decide)).trans (by simp)⟩)

lemma degen₁_one (v : Fin 1 → A) : sumMap (cutMap (degen₁ 1)) v = ![v 0, 0] :=
  funext (Fin.forall_fin_two.2
    ⟨(eval_one (degen₁ 1) v 0 true (by decide)).trans (by simp),
      (eval_one (degen₁ 1) v 1 false (by decide)).trans (by simp)⟩)

lemma degen₀_eq (v : Fin 0 → A) : sumMap (cutMap degen₀) v = ![0] :=
  funext (Fin.forall_fin_one.2 (by simp [sumMap]))

end Faces

section Monoid

variable (A : Type u) [AddCommMonoid A] (n : ℕ)

/-! ## The planes of a commutative monoid -/

variable {A} in
/-- The entry of an element of `A¹`. -/
abbrev coord₁ (z : Fin 1 → A) : A := z 0

variable {A} in
/-- The entries of an element of `A²`. -/
abbrev coord₂ (z : Fin 2 → A) (i : Fin 2) : A := z i

/-- The bisimplicial set in which objects are composed by the tensor product. -/
abbrev tensorGrid : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u := grid (monoidPresheaf A n) 0

/-- The bisimplicial set in which `(k + 1)`-morphisms are composed. -/
abbrev higherGrid (k : ℕ) : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u :=
  grid (monoidPresheaf A n) (k + 1)

variable {A n}

lemma vt_tensorGrid {a b b' : ℕ} (θ : ⦋b'⦌ ⟶ ⦋b⦌) (x : Fin a → A) :
    (vt (a := a) (tensorGrid A n) θ x : Fin a → A) = x :=
  (congrArg (fun f : circle.obj (op ⦋a⦌) ⟶ circle.obj (op ⦋a⦌) => sumMap (a := a) (b := a) f x)
    (circle.map_id (op ⦋a⦌))).trans (sumMap_some x)

lemma hz_higherGrid {k a a' b : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (x : Fin 1 → A) :
    (hz (b := b) (higherGrid A n k) θ x : Fin 1 → A) = x :=
  sumMap_some x

lemma vt_higherGrid {k a b b' : ℕ} (θ : ⦋b'⦌ ⟶ ⦋b⦌) (x : Fin 1 → A) :
    (vt (a := a) (higherGrid A n k) θ x : Fin 1 → A) = x :=
  sumMap_some x

lemma hz_hz_higherGrid {k a a' a'' b : ℕ} (θ' : ⦋a''⦌ ⟶ ⦋a'⦌) (θ : ⦋a'⦌ ⟶ ⦋a⦌) (x : Fin 1 → A) :
    (hz (b := b) (higherGrid A n k) θ' (hz (b := b) (higherGrid A n k) θ x) : Fin 1 → A) = x :=
  (hz_higherGrid (n := n) (k := k) (b := b) θ' (hz (b := b) (higherGrid A n k) θ x)).trans
    (hz_higherGrid (n := n) (k := k) (b := b) θ x)

lemma vt_vt_hz_higherGrid {k a a' b b' b'' : ℕ} (φ' : ⦋b''⦌ ⟶ ⦋b'⦌) (φ : ⦋b'⦌ ⟶ ⦋b⦌) (θ : ⦋a'⦌ ⟶ ⦋a⦌)
    (x : Fin 1 → A) :
    (vt (a := a') (higherGrid A n k) φ' (vt (a := a') (higherGrid A n k) φ
      (hz (b := b) (higherGrid A n k) θ x)) : Fin 1 → A) = x :=
  (vt_higherGrid (n := n) (k := k) (a := a') φ'
    (vt (a := a') (higherGrid A n k) φ (hz (b := b) (higherGrid A n k) θ x))).trans
    ((vt_higherGrid (n := n) (k := k) (a := a') φ (hz (b := b) (higherGrid A n k) θ x)).trans
      (hz_higherGrid (n := n) (k := k) (b := b) θ x))

lemma sumMap_eqToHom {I J : Idx n} (h : I = J) (x : Fin I.1.card → A) :
    HEq (sumMap (a := I.1.card) (b := J.1.card) (eqToHom h).1 x) x := by
  subst h
  exact heq_of_eq (sumMap_some x)

lemma toArrow_zero (x : Fin 1 → A) :
    (toArrow (k := 0) (monoidPresheaf A n) x : Fin 1 → A) = ![x 0] :=
  (eq_of_heq (sumMap_eqToHom (plane_arrow n 0).symm x)).trans
    (funext (Fin.forall_fin_one.2 rfl))

lemma adj_transport {W : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u}
    {f f' g g' : W.obj (op ⦋1⦌, op ⦋0⦌)} (hf : f = f') (hg : g = g') (a : AdjData W f g) :
    Nonempty (AdjData W f' g') := by
  subst hf hg
  exact ⟨a⟩

/-- Mutually inverse elements are adjoint, that is, dual to each other. -/
def adjOfInverse (x y : A) (hxy : x + y = 0) :
    AdjData (tensorGrid A n) (![x] : Fin 1 → A) (![y] : Fin 1 → A) :=
  have hyx : y + x = 0 := (add_comm y x).trans hxy
  { s := (![x, y] : Fin 2 → A)
    s_fst := face₂_two ![x, y]
    s_snd := face₂_zero ![x, y]
    t := (![y, x] : Fin 2 → A)
    t_fst := face₂_two ![y, x]
    t_snd := face₂_zero ![y, x]
    unit := (![0] : Fin 1 → A)
    unit_source := (vt_tensorGrid _ _).trans
      (degen₀_eq (hz (b := 0) (tensorGrid A n) (SimplexCategory.δ (1 : Fin 2)) (![x] : Fin 1 → A))).symm
    unit_target := (vt_tensorGrid _ _).trans
      ((face₂_one ![x, y]).trans (congrArg (fun a : A => ![a]) hxy)).symm
    counit := (![0] : Fin 1 → A)
    counit_source := (vt_tensorGrid _ _).trans
      ((face₂_one ![y, x]).trans (congrArg (fun a : A => ![a]) hyx)).symm
    counit_target := (vt_tensorGrid _ _).trans
      (degen₀_eq (hz (b := 0) (tensorGrid A n) (SimplexCategory.δ (0 : Fin 2)) (![x] : Fin 1 → A))).symm
    fgf := (![x, y, x] : Fin 3 → A)
    fgf_left := face₃_three ![x, y, x]
    fgf_right := face₃_zero ![x, y, x]
    unitF := (![0, x] : Fin 2 → A)
    unitF_fst := face₂_two ![0, x]
    unitF_snd := (face₂_zero ![0, x]).trans (vt_tensorGrid _ _).symm
    unitF_source := (vt_tensorGrid _ _).trans (degen₁_zero ![x]).symm
    unitF_target := (vt_tensorGrid _ _).trans
      ((face₃_one ![x, y, x]).trans (congrArg (fun a : A => ![a, x]) hxy)).symm
    fCounit := (![x, 0] : Fin 2 → A)
    fCounit_fst := (face₂_two ![x, 0]).trans (vt_tensorGrid _ _).symm
    fCounit_snd := face₂_zero ![x, 0]
    fCounit_source := (vt_tensorGrid _ _).trans
      ((face₃_two ![x, y, x]).trans (congrArg (fun a : A => ![x, a]) hyx)).symm
    fCounit_target := (vt_tensorGrid _ _).trans (degen₁_one ![x]).symm
    triF := (![x] : Fin 1 → A)
    triF_fst := (vt_tensorGrid _ _).trans
      ((face₂_one ![0, x]).trans (congrArg (fun a : A => ![a]) (zero_add x))).symm
    triF_snd := (vt_tensorGrid _ _).trans
      ((face₂_one ![x, 0]).trans (congrArg (fun a : A => ![a]) (add_zero x))).symm
    triF_comp := (vt_tensorGrid _ _).trans (vt_tensorGrid _ _).symm
    triF_left := funext fun i : Fin 0 => i.elim0
    triF_right := funext fun i : Fin 0 => i.elim0
    gfg := (![y, x, y] : Fin 3 → A)
    gfg_left := face₃_three ![y, x, y]
    gfg_right := face₃_zero ![y, x, y]
    gUnit := (![y, 0] : Fin 2 → A)
    gUnit_fst := (face₂_two ![y, 0]).trans (vt_tensorGrid _ _).symm
    gUnit_snd := face₂_zero ![y, 0]
    gUnit_source := (vt_tensorGrid _ _).trans (degen₁_one ![y]).symm
    gUnit_target := (vt_tensorGrid _ _).trans
      ((face₃_two ![y, x, y]).trans (congrArg (fun a : A => ![y, a]) hxy)).symm
    counitG := (![0, y] : Fin 2 → A)
    counitG_fst := face₂_two ![0, y]
    counitG_snd := (face₂_zero ![0, y]).trans (vt_tensorGrid _ _).symm
    counitG_source := (vt_tensorGrid _ _).trans
      ((face₃_one ![y, x, y]).trans (congrArg (fun a : A => ![a, y]) hyx)).symm
    counitG_target := (vt_tensorGrid _ _).trans (degen₁_zero ![y]).symm
    triG := (![y] : Fin 1 → A)
    triG_fst := (vt_tensorGrid _ _).trans
      ((face₂_one ![y, 0]).trans (congrArg (fun a : A => ![a]) (add_zero y))).symm
    triG_snd := (vt_tensorGrid _ _).trans
      ((face₂_one ![0, y]).trans (congrArg (fun a : A => ![a]) (zero_add y))).symm
    triG_comp := (vt_tensorGrid _ _).trans (vt_tensorGrid _ _).symm
    triG_left := funext fun i : Fin 0 => i.elim0
    triG_right := funext fun i : Fin 0 => i.elim0 }

/-- In the higher planes every morphism is an identity, and it is adjoint to itself. -/
def adjSelf (k : ℕ) (x : Fin 1 → A) : AdjData (higherGrid A n k) x x where
  s := x
  s_fst := hz_higherGrid _ _
  s_snd := hz_higherGrid _ _
  t := x
  t_fst := hz_higherGrid _ _
  t_snd := hz_higherGrid _ _
  unit := x
  unit_source := (vt_higherGrid _ _).trans (hz_hz_higherGrid _ _ _).symm
  unit_target := (vt_higherGrid _ _).trans (hz_higherGrid _ _).symm
  counit := x
  counit_source := (vt_higherGrid _ _).trans (hz_higherGrid _ _).symm
  counit_target := (vt_higherGrid _ _).trans (hz_hz_higherGrid _ _ _).symm
  fgf := x
  fgf_left := hz_higherGrid _ _
  fgf_right := hz_higherGrid _ _
  unitF := x
  unitF_fst := hz_higherGrid _ _
  unitF_snd := (hz_higherGrid _ _).trans (vt_higherGrid _ _).symm
  unitF_source := (vt_higherGrid _ _).trans (hz_higherGrid _ _).symm
  unitF_target := (vt_higherGrid _ _).trans (hz_higherGrid _ _).symm
  fCounit := x
  fCounit_fst := (hz_higherGrid _ _).trans (vt_higherGrid _ _).symm
  fCounit_snd := hz_higherGrid _ _
  fCounit_source := (vt_higherGrid _ _).trans (hz_higherGrid _ _).symm
  fCounit_target := (vt_higherGrid _ _).trans (hz_higherGrid _ _).symm
  triF := x
  triF_fst := (vt_higherGrid _ _).trans (hz_higherGrid _ _).symm
  triF_snd := (vt_higherGrid _ _).trans (hz_higherGrid _ _).symm
  triF_comp := (vt_higherGrid _ _).trans (vt_higherGrid _ _).symm
  triF_left := (hz_higherGrid _ _).trans (vt_vt_hz_higherGrid _ _ _ _).symm
  triF_right := (hz_higherGrid _ _).trans (vt_vt_hz_higherGrid _ _ _ _).symm
  gfg := x
  gfg_left := hz_higherGrid _ _
  gfg_right := hz_higherGrid _ _
  gUnit := x
  gUnit_fst := (hz_higherGrid _ _).trans (vt_higherGrid _ _).symm
  gUnit_snd := hz_higherGrid _ _
  gUnit_source := (vt_higherGrid _ _).trans (hz_higherGrid _ _).symm
  gUnit_target := (vt_higherGrid _ _).trans (hz_higherGrid _ _).symm
  counitG := x
  counitG_fst := hz_higherGrid _ _
  counitG_snd := (hz_higherGrid _ _).trans (vt_higherGrid _ _).symm
  counitG_source := (vt_higherGrid _ _).trans (hz_higherGrid _ _).symm
  counitG_target := (vt_higherGrid _ _).trans (hz_higherGrid _ _).symm
  triG := x
  triG_fst := (vt_higherGrid _ _).trans (hz_higherGrid _ _).symm
  triG_snd := (vt_higherGrid _ _).trans (hz_higherGrid _ _).symm
  triG_comp := (vt_higherGrid _ _).trans (vt_higherGrid _ _).symm
  triG_left := (hz_higherGrid _ _).trans (vt_vt_hz_higherGrid _ _ _ _).symm
  triG_right := (hz_higherGrid _ _).trans (vt_vt_hz_higherGrid _ _ _ _).symm

/-! ## Fully dualizable means invertible -/

variable (A n)

/-- The invertible objects, and all higher morphisms. -/
def invertibleFamily : ∀ k, Set (Mor (monoidPresheaf A n) k)
  | 0 => {z | ∃ w : A, coord₁ z + w = 0}
  | _ + 1 => Set.univ

lemma invertibleFamily_closed :
    ClosedUnderAdjoints (monoidPresheaf A n) (invertibleFamily A n) := by
  intro k _ f hf
  cases k with
  | zero =>
    obtain ⟨w, hw⟩ := hf
    have hw' : w + coord₁ f = 0 := (add_comm _ _).trans hw
    have h1 := adj_transport (toArrow_zero (n := n) f).symm
      (toArrow_zero (n := n) (![w] : Fin 1 → A)).symm (adjOfInverse (n := n) _ _ hw)
    have h2 := adj_transport (toArrow_zero (n := n) (![w] : Fin 1 → A)).symm
      (toArrow_zero (n := n) f).symm (adjOfInverse (n := n) _ _ hw')
    obtain ⟨a⟩ := h1
    obtain ⟨b⟩ := h2
    exact ⟨⟨(![w] : Fin 1 → A), ⟨_, hw'⟩, a, fun _ => ⟨Set.mem_univ _, Set.mem_univ _⟩⟩,
      ⟨(![w] : Fin 1 → A), ⟨_, hw'⟩, b, fun _ => ⟨Set.mem_univ _, Set.mem_univ _⟩⟩⟩
  | succ k =>
    exact ⟨⟨f, Set.mem_univ _, adjSelf k _, fun _ => ⟨Set.mem_univ _, Set.mem_univ _⟩⟩,
      ⟨f, Set.mem_univ _, adjSelf k _, fun _ => ⟨Set.mem_univ _, Set.mem_univ _⟩⟩⟩

variable {A n}

/-- **Check of `IsFullyDualizable`**: in a commutative monoid, viewed as a symmetric monoidal (∞,n)-category with
`0 < n`, the fully dualizable objects are the invertible elements. -/
theorem isFullyDualizable_ofMonoid_iff (hn : 0 < n) (x : Fin 1 → A) :
    IsFullyDualizable (ofMonoid A n).X x ↔ ∃ y : A, x 0 + y = 0 := by
  constructor
  · rintro ⟨S, hx, hS⟩
    obtain ⟨⟨g, -, B, -⟩, -⟩ := hS 0 hn x hx
    have h0 : (B.unit : Fin 1 → A) = ![0] :=
      (vt_tensorGrid (n := n) (SimplexCategory.δ (1 : Fin 2)) B.unit).symm.trans
        (B.unit_source.trans (degen₀_eq (hz (b := 0) (tensorGrid A n) (SimplexCategory.δ (1 : Fin 2))
          (toArrow (k := 0) (monoidPresheaf A n) x))))
    have h1 : (B.unit : Fin 1 → A) = ![coord₂ B.s 0 + coord₂ B.s 1] :=
      (vt_tensorGrid (n := n) (SimplexCategory.δ (0 : Fin 2)) B.unit).symm.trans
        (B.unit_target.trans (face₂_one B.s))
    have h2 : ![x 0] = ![coord₂ B.s 0] :=
      (toArrow_zero (n := n) x).symm.trans (B.s_fst.symm.trans (face₂_two B.s))
    have h3 : ![coord₁ g] = ![coord₂ B.s 1] :=
      (toArrow_zero (n := n) g).symm.trans (B.s_snd.symm.trans (face₂_zero B.s))
    refine ⟨coord₁ g, ?_⟩
    have e2 : x 0 = coord₂ B.s 0 := congrFun h2 0
    have e3 : coord₁ g = coord₂ B.s 1 := congrFun h3 0
    have e1 : coord₂ B.s 0 + coord₂ B.s 1 = 0 :=
      congrFun (h1.symm.trans h0) 0
    rw [e2, e3]
    exact e1
  · intro h
    exact ⟨invertibleFamily A n, h, invertibleFamily_closed A n⟩

end Monoid

end GroupApproximation.Cobordism
