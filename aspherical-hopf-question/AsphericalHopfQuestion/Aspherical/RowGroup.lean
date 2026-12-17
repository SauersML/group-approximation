/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.FreeAction
public import AsphericalHopfQuestion.Aspherical.MatchHNN
public import AsphericalHopfQuestion.Aspherical.RowDef

/-!
# A row of groups exists

The groups of the row, as three HNN extensions over infinite cyclic groups, one on top of the other:

* `D = ⟨u, z | z u z⁻¹ = u²⟩`,
* `A = ⟨D, t | t z t⁻¹ = u⟩`; with `x = t⁻¹` and `y = u` this is `⟨x, y | y₁ y y₁⁻¹ = y²⟩`, `y₁ = x y x⁻¹`,
* `Gam = ⟨A, s | s x s⁻¹ = u⟩`, with `l : Gam → ℤ`, `l A = 0`, `l s = 1`.

The group `A` is Baumslag's one-relator group, also called the Baumslag-Gersten group: G. Baumslag, *A
non-cyclic one-relator group all of whose finite quotients are cyclic*, J. Austral. Math. Soc. 10 (1969),
497-498.

`isRow` says that `Gam`, `l` and the copy of `A` form a row, in the sense of `RowDef.lean`.

The homology comes from `MatchHNN.lean`.  That enough of `A` survives when `⁅A, A⁆` is killed in the
kernel of `l` is shown by an action of `Gam` on `ℤ × (A × ℕ)`: on the level `k` the group `A` acts
freely for `k < 0`, through `A → ℤ` for `k = 0`, and trivially for `k > 0`, and `s` lowers the level
by one.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical.RowGroup

open CategoryTheory CategoryTheory.Limits PermHomology HNNTree Match FreeAction
open Subgroup (zpowers mem_zpowers)
open scoped commutatorElement

noncomputable section

/-! ## 1. Isomorphisms of infinite cyclic subgroups -/

section Cyclic

variable {G : Type} [Group G]

/-- No power of `a` is trivial. -/
def Inf (a : G) : Prop := ∀ n : ℤ, a ^ n = 1 → n = 0

theorem Inf.of_hom {H : Type} [Group H] (f : G →* H) {a : G} (h : Inf (f a)) : Inf a := fun n hn ↦
  h n (by rw [← map_zpow, hn, map_one])

theorem Inf.map {H : Type} [Group H] {f : G →* H} (hf : Function.Injective f) {a : G} (h : Inf a) :
    Inf (f a) := fun n hn ↦ h n (hf (by rw [map_zpow, hn, map_one]))

theorem inf_ofAdd_one : Inf (Multiplicative.ofAdd (1 : ℤ)) := fun n hn ↦ by
  rw [← ofAdd_zsmul, smul_eq_mul, mul_one] at hn
  exact ofAdd_eq_one.1 hn

/-- `ℤ → ⟨a⟩`. -/
def cycHom (a : G) : Multiplicative ℤ →* zpowers a :=
  (zpowersHom G a).codRestrict (zpowers a) fun n ↦ ⟨Multiplicative.toAdd n, rfl⟩

theorem cycHom_bijective {a : G} (h : Inf a) : Function.Bijective (cycHom a) := by
  constructor
  · refine (injective_iff_map_eq_one _).2 fun n hn ↦ ?_
    have h1 : a ^ Multiplicative.toAdd n = 1 := congrArg Subtype.val hn
    exact Multiplicative.toAdd.injective (h _ h1)
  · rintro ⟨_, ⟨n, rfl⟩⟩
    exact ⟨Multiplicative.ofAdd n, Subtype.ext rfl⟩

/-- The generator of `⟨a⟩`. -/
def gen (a : G) : zpowers a := ⟨a, mem_zpowers a⟩

theorem cycHom_one (a : G) : cycHom a (Multiplicative.ofAdd 1) = gen a :=
  Subtype.ext (zpow_one a)

theorem gen_zpow (a : G) (w : zpowers a) : ∃ n : ℤ, gen a ^ n = w := by
  obtain ⟨_, ⟨n, rfl⟩⟩ := w
  exact ⟨n, Subtype.ext rfl⟩

/-- `⟨a⟩ → ⟨b⟩`, `a ↦ b`. -/
def cycIso {a b : G} (ha : Inf a) (hb : Inf b) : zpowers a ≃* zpowers b :=
  (MulEquiv.ofBijective _ (cycHom_bijective ha)).symm.trans
    (MulEquiv.ofBijective _ (cycHom_bijective hb))

theorem cycIso_gen {a b : G} (ha : Inf a) (hb : Inf b) : cycIso ha hb (gen a) = gen b := by
  have h : (MulEquiv.ofBijective _ (cycHom_bijective ha)).symm (gen a) = Multiplicative.ofAdd 1 :=
    (MulEquiv.symm_apply_eq _).2 (cycHom_one a).symm
  change MulEquiv.ofBijective _ (cycHom_bijective hb)
    ((MulEquiv.ofBijective _ (cycHom_bijective ha)).symm (gen a)) = _
  rw [h]
  exact cycHom_one b

/-- The HNN extension `⟨G, t | t a t⁻¹ = b⟩`. -/
abbrev Hnn {a b : G} (ha : Inf a) (hb : Inf b) : Type :=
  HNNExtension G (zpowers a) (zpowers b) (cycIso ha hb)

variable {a b : G} (ha : Inf a) (hb : Inf b)

theorem hnn_rel : (HNNExtension.t * HNNExtension.of a * HNNExtension.t⁻¹ : Hnn ha hb) =
    HNNExtension.of b := by
  have h := HNNExtension.equiv_eq_conj (φ := cycIso ha hb) (gen a)
  rw [cycIso_gen] at h
  exact h.symm

/-- Homomorphisms out of `⟨G, t | t a t⁻¹ = b⟩`. -/
def hnnLift {H : Type} [Group H] (f : G →* H) (x : H) (h : x * f a = f b * x) : Hnn ha hb →* H :=
  HNNExtension.lift f x fun w ↦ by
    obtain ⟨n, rfl⟩ := gen_zpow a w
    have h1 : SemiconjBy x (f a) (f b) := h
    have h2 := (h1.zpow_right n).eq
    rw [map_zpow, cycIso_gen]
    change x * f (a ^ n) = f (b ^ n) * x
    rw [map_zpow, map_zpow]
    exact h2

theorem hnnLift_of {H : Type} [Group H] (f : G →* H) (x : H) (h : x * f a = f b * x) (g : G) :
    hnnLift ha hb f x h (HNNExtension.of g) = f g := HNNExtension.lift_of ..

theorem hnnLift_t {H : Type} [Group H] (f : G →* H) (x : H) (h : x * f a = f b * x) :
    hnnLift ha hb f x h HNNExtension.t = x := HNNExtension.lift_t ..

end Cyclic

/-! ## 2. The three groups -/

/-- The generator of `ℤ`, written multiplicatively. -/
abbrev one' : Multiplicative ℤ := Multiplicative.ofAdd 1

theorem inf_two : Inf (Multiplicative.ofAdd (2 : ℤ)) := fun n hn ↦ by
  rw [← ofAdd_zsmul, smul_eq_mul] at hn
  have := ofAdd_eq_one.1 hn
  omega

/-- `D = ⟨u, z | z u z⁻¹ = u²⟩`. -/
abbrev D : Type := Hnn inf_ofAdd_one inf_two

/-- `u` in `D`. -/
def u : D := HNNExtension.of one'

/-- `z` in `D`. -/
def z : D := HNNExtension.t

theorem z_u : z * u * z⁻¹ = u * u := by
  refine (hnn_rel inf_ofAdd_one inf_two).trans ?_
  rw [u, ← map_mul]
  rfl

theorem inf_u : Inf u := inf_ofAdd_one.map (HNNExtension.of_injective _)

/-- `D → ℤ`, `u ↦ 0`, `z ↦ 1`. -/
def chiD : D →* Multiplicative ℤ := hnnLift _ _ 1 one' (by simp)

theorem chiD_u : chiD u = 1 := hnnLift_of ..

theorem chiD_z : chiD z = one' := hnnLift_t ..

theorem inf_z : Inf z := Inf.of_hom chiD (by rw [chiD_z]; exact inf_ofAdd_one)

/-- `A = ⟨D, t | t z t⁻¹ = u⟩`. -/
abbrev A : Type := Hnn inf_z inf_u

/-- `D → A`. -/
def inD : D →* A := HNNExtension.of

/-- `x = t⁻¹` in `A`. -/
def x : A := HNNExtension.t⁻¹

/-- `y` in `A`. -/
def y : A := inD u

theorem x_y : x * y * x⁻¹ = inD z := by
  have h : (HNNExtension.t * HNNExtension.of z * HNNExtension.t⁻¹ : A) = HNNExtension.of u :=
    hnn_rel inf_z inf_u
  change (HNNExtension.t⁻¹ * HNNExtension.of u * HNNExtension.t⁻¹⁻¹ : A) = HNNExtension.of z
  rw [← h]
  group

/-- `A → ℤ`, `x ↦ 1`, `y ↦ 0`. -/
def chiA : A →* Multiplicative ℤ := hnnLift _ _ 1 one'⁻¹ (by simp)

theorem chiA_inD (d : D) : chiA (inD d) = 1 := hnnLift_of ..

theorem chiA_x : chiA x = one' := by
  have h : chiA HNNExtension.t = one'⁻¹ := hnnLift_t ..
  rw [x, map_inv, h, inv_inv]

theorem chiA_y : chiA y = 1 := chiA_inD u

theorem inf_x : Inf x := Inf.of_hom chiA (by rw [chiA_x]; exact inf_ofAdd_one)

theorem inf_y : Inf y := inf_u.map (HNNExtension.of_injective _)

/-- `Gam = ⟨A, s | s x s⁻¹ = y⟩`. -/
abbrev Gam : Type := Hnn inf_x inf_y

/-- `A → Gam`. -/
def inA : A →* Gam := HNNExtension.of

/-- `s` in `Gam`. -/
def s : Gam := HNNExtension.t

theorem s_x : s * inA x * s⁻¹ = inA y := hnn_rel inf_x inf_y

theorem inA_injective : Function.Injective inA := HNNExtension.of_injective _

/-- `l : Gam → ℤ`, zero on `A`, one on `s`. -/
def l : Gam →* Multiplicative ℤ := hnnLift _ _ 1 one' (by simp)

theorem l_inA (a : A) : l (inA a) = 1 := hnnLift_of ..

theorem l_s : l s = one' := hnnLift_t ..

/-! ## 3. Perfect groups -/

theorem commutator_eq_top_of_eq {G : Type} [Group G] {H : Subgroup G} (h : ⁅H, H⁆ = H) :
    _root_.commutator H = ⊤ := by
  refine Subgroup.map_injective H.subtype_injective ?_
  rw [Subgroup.map_subtype_commutator, h, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

/-- A normal subgroup of `A` that contains `y` contains the kernel of `A → ℤ`. -/
theorem ker_chiA_le {R : Subgroup A} [R.Normal] (hy : y ∈ R) : chiA.ker ≤ R := by
  let q : A →* A ⧸ R := QuotientGroup.mk' R
  have hq : ∀ a, q a = 1 ↔ a ∈ R := fun a ↦ QuotientGroup.eq_one_iff a
  have hz : q (inD z) = 1 := by
    rw [← x_y, map_mul, map_mul, (hq y).2 hy, mul_one, map_inv, mul_inv_cancel]
  have hD : q.comp inD = 1 := by
    refine HNNExtension.hom_ext (MonoidHom.ext_mint ?_) ?_
    · exact (hq y).2 hy
    · exact hz
  have h : q = (zpowersHom (A ⧸ R) (q x)).comp chiA := by
    refine HNNExtension.hom_ext (MonoidHom.ext fun d ↦ ?_) ?_
    · have h1 : q (inD d) = 1 := DFunLike.congr_fun hD d
      have h2 : zpowersHom (A ⧸ R) (q x) (chiA (inD d)) = 1 :=
        (congrArg (zpowersHom (A ⧸ R) (q x)) (chiA_inD d)).trans (map_one (zpowersHom (A ⧸ R) (q x)))
      exact h1.trans h2.symm
    · have h1 : chiA HNNExtension.t = one'⁻¹ := hnnLift_t ..
      have h2 : zpowersHom (A ⧸ R) (q x) one' = q x :=
        (zpowersHom_apply (A ⧸ R) (q x) one').trans (zpow_one (q x))
      change q HNNExtension.t = zpowersHom (A ⧸ R) (q x) (chiA HNNExtension.t)
      rw [h1, map_inv, h2, ← map_inv, x, inv_inv]
  intro a ha
  rw [← hq, h, MonoidHom.comp_apply, MonoidHom.mem_ker.1 ha]
  exact map_one (zpowersHom (A ⧸ R) (q x))

/-- The kernel of `A → ℤ` is perfect. -/
theorem commutator_ker_chiA : ⁅chiA.ker, chiA.ker⁆ = chiA.ker := by
  refine le_antisymm (Subgroup.commutator_le_right _ _) (ker_chiA_le ?_)
  have h : y = ⁅inD z, y⁆ := by
    rw [commutatorElement_def, y, ← map_mul, ← map_inv, ← map_mul, z_u, ← map_inv, ← map_mul,
      mul_inv_cancel_right]
  rw [h]
  exact Subgroup.commutator_mem_commutator (MonoidHom.mem_ker.2 (chiA_inD z))
    (MonoidHom.mem_ker.2 chiA_y)

/-- The kernel of `A → ℤ` is the commutator subgroup. -/
theorem commutator_top_A : ⁅(⊤ : Subgroup A), (⊤ : Subgroup A)⁆ = chiA.ker := by
  refine le_antisymm (Group.Abelianization.commutator_le_ker chiA) ?_
  rw [← commutator_ker_chiA]
  exact Subgroup.commutator_mono le_top le_top

/-! ## 4. Homology of `D` and `A` -/

/-- The homology vanishes in degree two and more. -/
def Dim1 (G : Type) [Group G] : Prop :=
  ∀ n : ℕ, IsZero (groupHomology (Rep.trivial ℤ G ℤ) (n + 2))

theorem Dim1.of_top {G : Type} [Group G] (h : Dim1 (⊤ : Subgroup G)) : Dim1 G := fun n ↦
  isZero_of_mulEquiv Subgroup.topEquiv (n + 2) (h n)

theorem Dim1.of_eq_top {G : Type} [Group G] {H : Subgroup G} (hH : H = ⊤) (h : Dim1 G) : Dim1 H := by
  subst hH
  exact fun n ↦ isZero_of_mulEquiv Subgroup.topEquiv.symm (n + 2) (h n)

theorem dim1_D : Dim1 D := by
  refine Dim1.of_top fun n ↦ isZero_add_two (p := gen one') (cycIso inf_ofAdd_one inf_two) ⊤
    (θ := MonoidHom.id _) rfl (gen_zpow _) (fun g k ↦ isZero_of_injective_int
      (trace HNNExtension.of ⊤ g).subtype Subtype.val_injective k) ?_ n
  refine mono_edgeMap_top (m := 2) (p := gen one') (cycIso inf_ofAdd_one inf_two)
    (θ := MonoidHom.id _) rfl (gen_zpow _) ?_ (by decide)
  rw [cycIso_gen]
  rfl

theorem chiD_gen : chiD (cycIso inf_z inf_u (gen z) : D) = 1 := by
  rw [cycIso_gen]
  exact chiD_u

/-- A normal subgroup of `A` that contains `D` has no homology in degree two and more. -/
theorem dim1_of_inD_le (Q : Subgroup A) [Q.Normal] (hQ : ∀ d, inD d ∈ Q) : Dim1 Q := by
  have hc : ∀ (g : A) (d : D), g * inD d * g⁻¹ ∈ Q := fun g d ↦
    (inferInstance : Q.Normal).conj_mem _ (hQ d) g
  refine fun n ↦ isZero_add_two (p := gen z) (cycIso inf_z inf_u) Q (θ := chiD) chiD_z (gen_zpow _)
    (fun g ↦ Dim1.of_eq_top (eq_top_iff.2 fun d _ ↦ hc g d) dim1_D) ?_ n
  exact mono_edgeMap (p := gen z) (cycIso inf_z inf_u) Q (θ := chiD) chiD_z (gen_zpow _) chiD_gen
    fun g ↦ Or.inl fun k ↦ hc g k.1

theorem dim1_A : Dim1 A := Dim1.of_top (dim1_of_inD_le ⊤ fun _ ↦ Subgroup.mem_top _)

theorem isAcyclic_ker_chiA : IsAcyclicGroup chiA.ker := fun n ↦ by
  cases n with
  | zero => exact isZero_one_of_perfect (commutator_eq_top_of_eq commutator_ker_chiA)
  | succ k => exact dim1_of_inD_le chiA.ker (fun d ↦ MonoidHom.mem_ker.2 (chiA_inD d)) k

/-! ## 5. An action that keeps enough of `A` alive -/

section Action

theorem countable_hnn {G : Type} [Group G] [Countable G] {a b : G} (ha : Inf a) (hb : Inf b) :
    Countable (Hnn ha hb) := by
  haveI : Countable (Monoid.Coprod G (Multiplicative ℤ)) := by
    have hsurj : Function.Surjective (Monoid.Coprod.mk : FreeMonoid (G ⊕ Multiplicative ℤ) →* _) :=
      Monoid.Coprod.mk_surjective
    haveI : Countable (FreeMonoid (G ⊕ Multiplicative ℤ)) :=
      Function.Injective.countable (f := FreeMonoid.toList (α := G ⊕ Multiplicative ℤ))
        fun _ _ h ↦ congrArg FreeMonoid.ofList h
    exact hsurj.countable
  exact (Con.mk'_surjective
    (c := HNNExtension.con G (zpowers a) (zpowers b) (cycIso ha hb))).countable

instance : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)

instance : Countable D := countable_hnn _ _

instance : Countable A := countable_hnn _ _

/-- Left multiplication by the powers of `a`. -/
def mulPow (a : A) : Multiplicative ℤ →* Equiv.Perm A :=
  (MulAction.toPermHom A A).comp (zpowersHom A a)

theorem mulPow_isFree {a : A} (h : Inf a) : IsFree (mulPow a) := fun n b hb ↦ by
  have h1 : a ^ Multiplicative.toAdd n * b = b := hb
  exact Multiplicative.toAdd.injective (h _ (mul_eq_right.1 h1))

/-- A permutation of `A × ℕ` that carries multiplication by `x` to multiplication by `y`. -/
theorem exists_tau : ∃ τ : A × ℕ ≃ A × ℕ, ∀ w, τ (x * w.1, w.2) = (y * (τ w).1, (τ w).2) := by
  obtain ⟨τ, hτ⟩ := exists_equivariant (mulPow x) (mulPow y) (mulPow_isFree inf_x)
    (mulPow_isFree inf_y)
  refine ⟨τ, fun w ↦ ?_⟩
  have h1 : ∀ a b : A, mulPow a one' b = a * b := fun a b ↦ congrArg (· * b) (zpow_one a)
  have := hτ one' w
  rwa [h1, h1] at this

/-- The permutation of `exists_tau`. -/
def tau : A × ℕ ≃ A × ℕ := exists_tau.choose

theorem tau_x (w : A × ℕ) : tau (x * w.1, w.2) = (y * (tau w).1, (tau w).2) :=
  exists_tau.choose_spec w

/-- How `A` acts on the level `k`: freely below zero, through `ℤ` on level zero, trivially above. -/
def rho (k : ℤ) : A →* A :=
  if k < 0 then MonoidHom.id A else if k = 0 then (zpowersHom A x).comp chiA else 1

theorem rho_neg {k : ℤ} (h : k < 0) (a : A) : rho k a = a := by rw [rho, if_pos h, MonoidHom.id_apply]

theorem rho_zero (a : A) : rho 0 a = x ^ Multiplicative.toAdd (chiA a) := by
  rw [rho, if_neg (lt_irrefl _), if_pos rfl]
  rfl

theorem rho_pos {k : ℤ} (h : 0 < k) (a : A) : rho k a = 1 := by
  rw [rho, if_neg (by omega), if_neg (by omega), MonoidHom.one_apply]

/-- The set on which `Gam` acts. -/
abbrev Om : Type := ℤ × (A × ℕ)

/-- `A` acts on each level. -/
def actA : A →* Equiv.Perm Om where
  toFun a :=
    { toFun := fun w ↦ (w.1, (rho w.1 a * w.2.1, w.2.2))
      invFun := fun w ↦ (w.1, (rho w.1 a⁻¹ * w.2.1, w.2.2))
      left_inv := fun w ↦ by simp
      right_inv := fun w ↦ by simp }
  map_one' := Equiv.ext fun w ↦ by
    have h : rho w.1 1 * w.2.1 = w.2.1 := by rw [MonoidHom.map_one (rho w.1), one_mul]
    exact Prod.ext rfl (Prod.ext h rfl)
  map_mul' a b := Equiv.ext fun w ↦ by
    change ((w.1, (rho w.1 (a * b) * w.2.1, w.2.2)) : Om) =
      (w.1, (rho w.1 a * (rho w.1 b * w.2.1), w.2.2))
    rw [map_mul, mul_assoc]

theorem actA_apply (a : A) (w : Om) : actA a w = (w.1, (rho w.1 a * w.2.1, w.2.2)) := rfl

/-- What `s` does on the way from level `k` to level `k - 1`. -/
def down (k : ℤ) : A × ℕ ≃ A × ℕ := if 0 < k then Equiv.refl _ else tau

theorem down_x (k : ℤ) (w : A × ℕ) :
    down k (rho k x * w.1, w.2) = (rho (k - 1) y * (down k w).1, (down k w).2) := by
  rcases lt_trichotomy k 0 with h | h | h
  · rw [down, if_neg (by omega), rho_neg h, rho_neg (by omega), tau_x]
  · subst h
    rw [down, if_neg (lt_irrefl _), rho_zero, rho_neg (by omega), chiA_x, toAdd_ofAdd, zpow_one,
      tau_x]
  · have h1 : rho (k - 1) y = 1 := by
      rcases eq_or_lt_of_le (show 0 ≤ k - 1 by omega) with h0 | h0
      · rw [← h0, rho_zero, chiA_y, toAdd_one, zpow_zero]
      · exact rho_pos h0 y
    rw [down, if_pos h, rho_pos h, h1, one_mul, one_mul]

/-- The letter `s` lowers the level by one. -/
def actS : Equiv.Perm Om where
  toFun w := (w.1 - 1, down w.1 w.2)
  invFun w := (w.1 + 1, (down (w.1 + 1)).symm w.2)
  left_inv w := by
    refine Prod.ext (sub_add_cancel w.1 1) ?_
    change (down (w.1 - 1 + 1)).symm (down w.1 w.2) = w.2
    rw [sub_add_cancel, Equiv.symm_apply_apply]
  right_inv w := by
    refine Prod.ext (add_sub_cancel_right w.1 1) ?_
    change down (w.1 + 1) ((down (w.1 + 1)).symm w.2) = w.2
    rw [Equiv.apply_symm_apply]

/-- `Gam` acts on the levels. -/
def act : Gam →* Equiv.Perm Om :=
  hnnLift _ _ actA actS (Equiv.ext fun w ↦ by
    change ((w.1 - 1, down w.1 (rho w.1 x * w.2.1, w.2.2)) : Om) =
      (w.1 - 1, (rho (w.1 - 1) y * (down w.1 w.2).1, (down w.1 w.2).2))
    rw [down_x])

theorem act_inA (a : A) : act (inA a) = actA a := hnnLift_of ..

theorem act_s : act s = actS := hnnLift_t ..

/-- The level goes down by the height. -/
theorem act_level (g : Gam) : ∀ w, (act g w).1 = w.1 - Multiplicative.toAdd (l g) := by
  induction g using HNNExtension.induction_on with
  | of a =>
    intro w
    have h1 : act (HNNExtension.of a) = actA a := act_inA a
    have h2 : l (HNNExtension.of a) = 1 := l_inA a
    rw [h1, h2, toAdd_one, sub_zero, actA_apply]
  | t =>
    intro w
    have h1 : act HNNExtension.t = actS := act_s
    have h2 : l HNNExtension.t = one' := l_s
    rw [h1, h2, toAdd_ofAdd]
    rfl
  | mul a b ha hb =>
    intro w
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, ha, hb, toAdd_mul]
    ring
  | inv a ha =>
    intro w
    have h := ha (act a⁻¹ w)
    rw [map_inv, perm_apply_inv] at h
    rw [map_inv, map_inv, toAdd_inv, h]
    ring

end Action

/-! ## 6. What dies when the commutator subgroup of `A` is killed in the kernel of `l` -/

/-- The copy of `A` in `Gam`. -/
abbrev rA : Subgroup Gam := inA.range

/-- The commutator subgroup of the copy of `A`. -/
theorem commutator_rA : (⁅rA, rA⁆ : Subgroup Gam) = chiA.ker.map inA := by
  rw [← commutator_top_A, Subgroup.map_commutator, ← MonoidHom.range_eq_map]

/-- What dies, as a subgroup of `Gam`. -/
def dead : Subgroup Gam := (closureIn l.ker ⁅rA, rA⁆).map l.ker.subtype

theorem mem_dead (n : l.ker) : (n : Gam) ∈ dead ↔ n ∈ closureIn l.ker ⁅rA, rA⁆ := by
  constructor
  · rintro ⟨m, hm, h⟩
    have : m = n := Subtype.ext h
    exact this ▸ hm
  · exact fun h ↦ ⟨n, h, rfl⟩

theorem conj_mem_dead {d n : Gam} (hd : d ∈ dead) (hn : l n = 1) : n * d * n⁻¹ ∈ dead := by
  obtain ⟨m, hm, rfl⟩ := hd
  have h : (⟨n, hn⟩ : l.ker) * m * (⟨n, hn⟩ : l.ker)⁻¹ ∈ closureIn l.ker ⁅rA, rA⁆ :=
    (Subgroup.normalClosure_normal (s := {n : l.ker | (n : Gam) ∈ (⁅rA, rA⁆ : Subgroup Gam)})).conj_mem
      m hm _
  exact ⟨_, h, rfl⟩

theorem inA_mem_dead {a : A} (ha : chiA a = 1) : inA a ∈ dead := by
  have h : inA a ∈ (⁅rA, rA⁆ : Subgroup Gam) := by
    rw [commutator_rA]
    exact ⟨a, MonoidHom.mem_ker.2 ha, rfl⟩
  exact ⟨⟨inA a, l_inA a⟩, Subgroup.subset_normalClosure h, rfl⟩

/-- To show that everything dead has a property, show it for a subgroup that contains the commutator
subgroup of `A` and is invariant under the kernel of `l`. -/
theorem dead_induction {R : Subgroup Gam} (h1 : ∀ a, chiA a = 1 → inA a ∈ R)
    (h2 : ∀ n d, l n = 1 → d ∈ R → n * d * n⁻¹ ∈ R) : dead ≤ R := by
  rintro _ ⟨m, hm, rfl⟩
  let R' : Subgroup l.ker := R.comap l.ker.subtype
  haveI : R'.Normal := ⟨fun d hd n ↦ h2 n d n.2 hd⟩
  have h3 : closureIn l.ker ⁅rA, rA⁆ ≤ R' := Subgroup.normalClosure_le_normal fun n hn ↦ by
    have hn' : (n : Gam) ∈ (⁅rA, rA⁆ : Subgroup Gam) := hn
    rw [commutator_rA] at hn'
    obtain ⟨a, ha, han⟩ := hn'
    change (n : Gam) ∈ R
    rw [← han]
    exact h1 a (MonoidHom.mem_ker.1 ha)
  exact h3 hm

theorem conj_conj {G : Type} [Group G] (s b a : G) :
    s * b * s⁻¹ * (s * a * s⁻¹) * (s * b * s⁻¹)⁻¹ = s * (b * a * b⁻¹) * s⁻¹ := by group

theorem comm_form {G : Type} [Group G] (x y : G) : x * y * x⁻¹ * y⁻¹ = x * (y * x⁻¹ * y⁻¹) := by group

/-- A normal subgroup of `A` that contains `x` contains `y`: modulo `x` the relations say `z = u` and `u = 1`. -/
theorem y_mem_of_x {R : Subgroup A} [hR : R.Normal] (hx : x ∈ R) : y ∈ R := by
  have hz : inD z * y⁻¹ ∈ R := by
    have h1 : inD z * y⁻¹ = x * (y * x⁻¹ * y⁻¹) := (congrArg (· * y⁻¹) x_y.symm).trans (comm_form x y)
    rw [h1]
    exact mul_mem hx (hR.conj_mem _ (inv_mem hx) y)
  let q : A →* A ⧸ R := QuotientGroup.mk' R
  have hq : ∀ a, q a = 1 ↔ a ∈ R := fun a ↦ QuotientGroup.eq_one_iff a
  have h1 : q (inD z) = q y := by
    have := (hq _).2 hz
    rwa [map_mul, map_inv, mul_inv_eq_one] at this
  have h2 : z * u = u * u * z := mul_inv_eq_iff_eq_mul.1 z_u
  have h3 : inD z * y = y * y * inD z := (inD.map_mul z u).symm.trans ((congrArg inD h2).trans
    ((inD.map_mul (u * u) z).trans (congrArg (· * inD z) (inD.map_mul u u))))
  have h4 : q (inD z) * q y = q y * q y * q (inD z) := (q.map_mul (inD z) y).symm.trans ((congrArg q h3).trans
    ((q.map_mul (y * y) (inD z)).trans (congrArg (· * q (inD z)) (q.map_mul y y))))
  rw [h1] at h4
  exact (hq y).1 (mul_eq_left.1 h4.symm)

/-- A normal subgroup of `A` that contains `x` is everything: it contains the kernel of `A → ℤ` because of `y`, and
the rest because of `x`. -/
theorem mem_of_x {R : Subgroup A} [R.Normal] (hx : x ∈ R) (a : A) : a ∈ R := by
  have h4 : a * x ^ (-Multiplicative.toAdd (chiA a)) ∈ R := ker_chiA_le (y_mem_of_x hx) (by
    rw [MonoidHom.mem_ker, map_mul, map_zpow, chiA_x, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_neg,
      ofAdd_toAdd, mul_inv_cancel])
  have h5 := mul_mem h4 (zpow_mem hx (Multiplicative.toAdd (chiA a)))
  rwa [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one] at h5

/-- The elements of `A` whose conjugate by `s` dies. -/
def dies : Subgroup A := dead.comap ((MulAut.conj s).toMonoidHom.comp inA)

theorem mem_dies (a : A) : a ∈ dies ↔ s * inA a * s⁻¹ ∈ dead := Iff.rfl

theorem normal_dies : dies.Normal := ⟨fun a ha b ↦ by
  have h := conj_mem_dead ((mem_dies a).1 ha) (n := s * inA b * s⁻¹) (by
    rw [map_mul, map_mul, map_inv, l_inA, mul_one, mul_inv_cancel])
  have e : inA (b * a * b⁻¹) = inA b * inA a * (inA b)⁻¹ := by rw [map_mul, map_mul, map_inv]
  rw [conj_conj s (inA b) (inA a), ← e] at h
  exact (mem_dies _).2 h⟩

/-- The next copy of `A` dies: first for `s` itself. -/
theorem s_conj_mem_dead (a : A) : s * inA a * s⁻¹ ∈ dead := by
  haveI := normal_dies
  have hx : x ∈ dies := (mem_dies x).2 (by
    rw [s_x]
    exact inA_mem_dead chiA_y)
  exact (mem_dies a).1 (mem_of_x hx a)

/-- `s` carries dead elements to dead elements. -/
theorem s_dead {d : Gam} (hd : d ∈ dead) : s * d * s⁻¹ ∈ dead := by
  have h : dead ≤ dead.comap (MulAut.conj s).toMonoidHom := by
    refine dead_induction (fun a _ ↦ s_conj_mem_dead a) fun n e hn he ↦ ?_
    have he' : s * e * s⁻¹ ∈ dead := he
    have h1 := conj_mem_dead he' (n := s * n * s⁻¹) (by
      rw [map_mul, map_mul, map_inv, hn, mul_one, mul_inv_cancel])
    rw [conj_conj s n e] at h1
    exact h1
  exact h hd

/-- **The copies of `A` at positive height die completely.** -/
theorem conj_mem_dead_of_pos (k : ℕ) (g : Gam) (hg : l g = Multiplicative.ofAdd ((k : ℤ) + 1))
    (a : A) : g * inA a * g⁻¹ ∈ dead := by
  have h1 : ∀ k : ℕ, s ^ (k + 1) * inA a * (s ^ (k + 1))⁻¹ ∈ dead := fun k ↦ by
    induction k with
    | zero =>
      rw [zero_add, pow_one]
      exact s_conj_mem_dead a
    | succ k hk =>
      have h := s_dead hk
      have e : s * (s ^ (k + 1) * inA a * (s ^ (k + 1))⁻¹) * s⁻¹ =
          s ^ (k + 1 + 1) * inA a * (s ^ (k + 1 + 1))⁻¹ := by
        rw [pow_succ' s (k + 1), mul_inv_rev]
        simp only [mul_assoc]
      rwa [e] at h
  have h2 := conj_mem_dead (h1 k) (n := g * (s ^ (k + 1))⁻¹) (by
    rw [map_mul, map_inv, map_pow, l_s, hg, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, mul_inv_eq_one]
    exact congrArg Multiplicative.ofAdd (Nat.cast_succ k).symm)
  have e : ∀ S : Gam, g * S⁻¹ * (S * inA a * S⁻¹) * (g * S⁻¹)⁻¹ = g * inA a * g⁻¹ := fun S ↦ by group
  rwa [e] at h2

/-- Dead elements fix level zero. -/
theorem dead_fixes {d : Gam} (hd : d ∈ dead) (w : A × ℕ) : act d (0, w) = (0, w) := by
  let R : Subgroup Gam :=
    { carrier := {g | ∀ w : A × ℕ, act g (0, w) = (0, w)}
      one_mem' := fun w ↦ by rw [map_one, Equiv.Perm.one_apply]
      mul_mem' := fun {a b} ha hb w ↦ by rw [map_mul, Equiv.Perm.mul_apply, hb w, ha w]
      inv_mem' := fun {a} ha w ↦ by rw [map_inv, Equiv.Perm.inv_eq_iff_eq, ha w] }
  have h : dead ≤ R := by
    refine dead_induction (fun a ha w ↦ ?_) fun n e hn he w ↦ ?_
    · rw [act_inA, actA_apply]
      change ((0, (rho 0 a * w.1, w.2)) : Om) = (0, w)
      rw [rho_zero, ha, toAdd_one, zpow_zero, one_mul]
    · have h0 : (act n⁻¹ (0, w)).1 = 0 := by
        rw [act_level, map_inv, hn, inv_one, toAdd_one, sub_zero]
      have h1 : act n⁻¹ (0, w) = (0, (act n⁻¹ (0, w)).2) := Prod.ext h0 rfl
      have he' : ∀ w : A × ℕ, act e (0, w) = (0, w) := he
      change act (n * e * n⁻¹) (0, w) = (0, w)
      rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1, he', ← h1, map_inv,
        perm_apply_inv]
  exact h hd w

/-- If a conjugate of `a` dies, then `a` acts trivially on the level that belongs to the height. -/
theorem rho_eq_one {g : Gam} {a : A} (h : g * inA a * g⁻¹ ∈ dead) :
    rho (Multiplicative.toAdd (l g)) a = 1 := by
  have h1 := dead_fixes h (1, 0)
  rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at h1
  have h2 : act (inA a) (act g⁻¹ (0, (1, 0))) = act g⁻¹ (0, (1, 0)) := by
    apply (act g).injective
    rw [h1, map_inv, perm_apply_inv]
  have h3 : (act g⁻¹ (0, (1, 0))).1 = Multiplicative.toAdd (l g) := by
    rw [act_level, map_inv, toAdd_inv]
    simp
  rw [act_inA, actA_apply, h3] at h2
  have h4 := congrArg (fun w : Om ↦ w.2.1) h2
  exact mul_eq_right.1 h4

/-- **At height zero only the commutator subgroup dies.** -/
theorem chiA_eq_one {g : Gam} {a : A} (hg : l g = 1) (h : g * inA a * g⁻¹ ∈ dead) : chiA a = 1 := by
  have h1 := rho_eq_one h
  rw [hg, toAdd_one, rho_zero] at h1
  exact Multiplicative.toAdd.injective (inf_x _ h1)

/-- **At negative height nothing dies.** -/
theorem eq_one_of_neg {g : Gam} {a : A} (hg : Multiplicative.toAdd (l g) < 0)
    (h : g * inA a * g⁻¹ ∈ dead) : a = 1 := by
  have h1 := rho_eq_one h
  rwa [rho_neg hg] at h1

/-! ## 7. What dies is acyclic -/

theorem commutator_dead : ⁅dead, dead⁆ = dead := by
  refine le_antisymm (Subgroup.commutator_le.2 fun a ha b hb ↦ ?_) (dead_induction (fun a ha ↦ ?_) ?_)
  · rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
  · have h1 : a ∈ (⁅chiA.ker, chiA.ker⁆ : Subgroup A) := by
      rw [commutator_ker_chiA]
      exact MonoidHom.mem_ker.2 ha
    have h2 : inA a ∈ (⁅chiA.ker, chiA.ker⁆ : Subgroup A).map inA := ⟨a, h1, rfl⟩
    rw [Subgroup.map_commutator] at h2
    have h3 : chiA.ker.map inA ≤ dead := by
      rintro _ ⟨b, hb, rfl⟩
      exact inA_mem_dead (MonoidHom.mem_ker.1 hb)
    exact Subgroup.commutator_mono h3 h3 h2
  · intro n d hn hd
    have h1 : n * d * n⁻¹ ∈ (⁅dead, dead⁆ : Subgroup Gam).map (MulAut.conj n).toMonoidHom :=
      ⟨d, hd, rfl⟩
    rw [Subgroup.map_commutator] at h1
    have h3 : dead.map (MulAut.conj n).toMonoidHom ≤ dead := by
      rintro _ ⟨b, hb, rfl⟩
      exact conj_mem_dead hb hn
    exact Subgroup.commutator_mono h3 h3 h1

/-- The three cases for the height of `g`. -/
theorem height_cases (g : Gam) : (∃ k : ℕ, l g = Multiplicative.ofAdd ((k : ℤ) + 1)) ∨ l g = 1 ∨
    Multiplicative.toAdd (l g) < 0 := by
  rcases lt_trichotomy (Multiplicative.toAdd (l g)) 0 with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl (Multiplicative.toAdd.injective h))
  · refine Or.inl ⟨(Multiplicative.toAdd (l g) - 1).toNat, Multiplicative.toAdd.injective ?_⟩
    rw [toAdd_ofAdd]
    omega

theorem dim1_trace (g : Gam) : Dim1 (trace inA dead g) := by
  rcases height_cases g with ⟨k, hk⟩ | hg | hg
  · exact Dim1.of_eq_top (eq_top_iff.2 fun a _ ↦ conj_mem_dead_of_pos k g hk a) dim1_A
  · have h : trace inA dead g = chiA.ker := by
      refine le_antisymm (fun a ha ↦ MonoidHom.mem_ker.2 (chiA_eq_one hg ha)) fun a ha ↦ ?_
      exact conj_mem_dead (inA_mem_dead (MonoidHom.mem_ker.1 ha)) hg
    rw [h]
    exact fun n ↦ isAcyclic_ker_chiA (n + 1)
  · haveI : Subsingleton (trace inA dead g) :=
      ⟨fun a b ↦ Subtype.ext ((eq_one_of_neg hg a.2).trans (eq_one_of_neg hg b.2).symm)⟩
    exact fun n ↦ isZero_groupHomology_succ_of_subsingleton _ (n + 1)

theorem chiA_gen : chiA (cycIso inf_x inf_y (gen x) : A) = 1 := by
  rw [cycIso_gen]
  exact chiA_y

theorem dim1_dead : Dim1 dead := by
  refine fun n ↦ isZero_add_two (p := gen x) (cycIso inf_x inf_y) dead (θ := chiA) chiA_x (gen_zpow _)
    dim1_trace ?_ n
  refine mono_edgeMap (p := gen x) (cycIso inf_x inf_y) dead (θ := chiA) chiA_x (gen_zpow _) chiA_gen
    fun g ↦ ?_
  rcases height_cases g with ⟨k, hk⟩ | hg | hg
  · exact Or.inl fun a ↦ conj_mem_dead_of_pos k g hk a
  · exact Or.inl fun a ↦ conj_mem_dead (inA_mem_dead (MonoidHom.mem_ker.1 a.2)) hg
  · refine Or.inr fun n hn ↦ inf_x n (eq_one_of_neg hg (a := x ^ n) ?_)
    have e : inA (x ^ n) = ofA (cycIso inf_x inf_y) (gen x) ^ n := by
      rw [map_zpow]
      rfl
    rw [e]
    exact hn

theorem isAcyclic_dead : IsAcyclicGroup dead := fun n ↦ by
  cases n with
  | zero => exact isZero_one_of_perfect (commutator_eq_top_of_eq commutator_dead)
  | succ k => exact dim1_dead k

/-! ## 8. The row -/

theorem IsAcyclicGroup.of_mulEquiv {H K : Type} [Group H] [Group K] (e : H ≃* K)
    (h : IsAcyclicGroup H) : IsAcyclicGroup K := fun n ↦ isZero_of_mulEquiv e (n + 1) (h n)

/-- **A row of groups exists.** -/
theorem isRow : IsRow l rA where
  le := by
    rintro _ ⟨a, rfl⟩
    exact l_inA a
  onto := ⟨s, l_s⟩
  derived := by
    rw [commutator_rA]
    exact IsAcyclicGroup.of_mulEquiv (chiA.ker.equivMapOfInjective inA inA_injective)
      isAcyclic_ker_chiA
  cyclic := by
    let e : A ≃* rA := MonoidHom.ofInjective inA_injective
    refine ⟨chiA.comp e.symm.toMonoidHom, fun n ↦ ?_, fun a ↦ ?_⟩
    · refine ⟨e (x ^ Multiplicative.toAdd n), ?_⟩
      change chiA (e.symm (e (x ^ Multiplicative.toAdd n))) = n
      rw [MulEquiv.symm_apply_apply, map_zpow, chiA_x, ← ofAdd_zsmul, smul_eq_mul, mul_one,
        ofAdd_toAdd]
    · obtain ⟨b, rfl⟩ := e.surjective a
      change chiA (e.symm (e b)) = 1 ↔ inA b ∈ (⁅rA, rA⁆ : Subgroup Gam)
      rw [MulEquiv.symm_apply_apply, commutator_rA, Subgroup.mem_map_iff_mem inA_injective,
        MonoidHom.mem_ker]
  dead := IsAcyclicGroup.of_mulEquiv
    ((closureIn l.ker ⁅rA, rA⁆).equivMapOfInjective l.ker.subtype l.ker.subtype_injective).symm
    isAcyclic_dead
  meet := by
    rintro n hn ⟨a, ha⟩
    have h1 : 1 * inA a * 1⁻¹ ∈ dead := by
      rw [one_mul, inv_one, mul_one, ha]
      exact (mem_dead n).2 hn
    rw [← ha, commutator_rA]
    exact ⟨a, MonoidHom.mem_ker.2 (chiA_eq_one (map_one l) h1), rfl⟩
  next := by
    rintro g hg _ ⟨a, rfl⟩ n hn
    rw [← mem_dead, hn]
    exact conj_mem_dead_of_pos 0 g (hg.trans rfl) a

end

end AsphericalHopfQuestion.Aspherical.RowGroup
