import GroupApproximation.TwoTapes.Orders.Tame
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Order.Group.Int
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The switch

Let `Γ` be a tame group (that is, left-orderable and locally indicable), `w : L →* Γ` a homomorphism, and `z` an element of `Γ` that commutes with all `w l`. If
only the trivial power of `z` is a value of `w`, then `Γ` lies in a tame group `G` with an element `x` that commutes
with all `w l` and for which the commutator of `z` and `x` is a central element `c ≠ 1` (`exists_switch`).

*Proof.* `G` is the semidirect product of the group of all functions from `Γ` to the integers with `Γ`, which acts by
translation. The central element `c` is the constant function `1`. For `x` we need a function `φ` on `Γ` that does not change
when its argument is multiplied from the left by `w l`, and that becomes smaller by `1` when it is multiplied by `z`
(`exists_height`). On each right coset of the group of all `w l * z ^ n` choose a point `r`, and let
`φ (w l * z ^ n * r) = -n`.

The same works with functions to any tame commutative group `M` in place of the integers, for instance to the rational numbers
(`exists_switch_over`).  Then the constant functions are a group of central elements that is isomorphic to `M`, and each automorphism
of `M` acts on the values of all functions, so it extends to an automorphism of the whole group.
-/

set_option autoImplicit false

namespace GroupApproximation.TwoTapes.Orders

open SemidirectProduct

section Height

variable {Γ L : Type} [Group Γ] [Group L]

/-- The group of all products `w l * z ^ n`. -/
def switchGroup (w : L →* Γ) (z : Γ) (hz : ∀ l, Commute (w l) z) : Subgroup Γ where
  carrier := {k | ∃ (l : L) (n : ℤ), w l * z ^ n = k}
  one_mem' := ⟨1, 0, by rw [map_one, zpow_zero, mul_one]⟩
  mul_mem' := by
    rintro _ _ ⟨l, n, rfl⟩ ⟨l', n', rfl⟩
    refine ⟨l * l', n + n', ?_⟩
    rw [map_mul, zpow_add]
    exact ((hz l').zpow_right n).mul_mul_mul_comm _ _
  inv_mem' := by
    rintro _ ⟨l, n, rfl⟩
    refine ⟨l⁻¹, -n, ?_⟩
    rw [map_inv, zpow_neg, mul_inv_rev]
    exact ((hz l).zpow_right n).inv_inv.eq

/-- A function on `Γ` that `w l` does not change and that `z` makes smaller by `1`. -/
theorem exists_height (w : L →* Γ) (z : Γ) (hz : ∀ l, Commute (w l) z) (hfree : ∀ (l : L) (n : ℤ), w l = z ^ n → n = 0) :
    ∃ φ : Γ → ℤ, (∀ l y, φ (w l * y) = φ y) ∧ ∀ y, φ (z * y) = φ y - 1 := by
  -- the exponent of `z` is determined by the product
  have uniq : ∀ (l l' : L) (n n' : ℤ), w l * z ^ n = w l' * z ^ n' → n = n' := by
    intro l l' n n' h
    have h1 : w (l'⁻¹ * l) = z ^ (n' - n) := by
      rw [map_mul, map_inv, zpow_sub, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]
    have h2 := hfree _ _ h1
    omega
  -- the chosen point of each coset
  obtain ⟨r, hr⟩ : ∃ r : Γ → Γ, r = fun y => (Quotient.mk (QuotientGroup.rightRel (switchGroup w z hz)) y).out := ⟨_, rfl⟩
  have hout : ∀ y, ∃ (l : L) (n : ℤ), w l * z ^ n = y * (r y)⁻¹ := by
    intro y
    have h : QuotientGroup.rightRel (switchGroup w z hz) (r y) y := by
      rw [hr]; exact Quotient.exact (Quotient.out_eq _)
    exact QuotientGroup.rightRel_apply.1 h
  have hsame : ∀ k ∈ switchGroup w z hz, ∀ y, r (k * y) = r y := by
    intro k hk y
    rw [hr]
    refine congrArg Quotient.out (Quotient.sound (QuotientGroup.rightRel_apply.2 ?_))
    rw [mul_inv_rev, mul_inv_cancel_left]
    exact Subgroup.inv_mem _ hk
  choose l n hn using hout
  refine ⟨fun y => -n y, fun l₀ y => ?_, fun y => ?_⟩
  · have h1 : r (w l₀ * y) = r y := hsame _ ⟨l₀, 0, by rw [zpow_zero, mul_one]⟩ y
    have h2 : w (l (w l₀ * y)) * z ^ n (w l₀ * y) = w (l₀ * l y) * z ^ n y := by
      rw [hn (w l₀ * y), h1, map_mul, mul_assoc (w l₀) (w (l y)), hn y, mul_assoc]
    exact congrArg Neg.neg (uniq _ _ _ _ h2)
  · have h1 : r (z * y) = r y := hsame _ ⟨1, 1, by rw [map_one, one_mul, zpow_one]⟩ y
    have h2 : w (l (z * y)) * z ^ n (z * y) = w (l y) * z ^ (1 + n y) := by
      rw [hn (z * y), h1, mul_assoc, ← hn y, ← mul_assoc, ← (hz (l y)).eq, mul_assoc, zpow_one_add]
    have h3 := uniq _ _ _ _ h2
    show -n (z * y) = -n y - 1
    omega

end Height

/-- The group acts on the functions by translation. -/
def shift (Γ M : Type) [Group Γ] [Group M] : Γ →* MulAut (Γ → M) where
  toFun γ :=
    { toFun := fun f y => f (γ⁻¹ * y)
      invFun := fun f y => f (γ * y)
      left_inv := fun f => funext fun y => congrArg f (inv_mul_cancel_left γ y)
      right_inv := fun f => funext fun y => congrArg f (mul_inv_cancel_left γ y)
      map_mul' := fun _ _ => rfl }
  map_one' := MulEquiv.ext fun f => funext fun y => congrArg f (by rw [inv_one, one_mul] : (1 : Γ)⁻¹ * y = y)
  map_mul' a b := MulEquiv.ext fun f => funext fun y =>
    congrArg f (by rw [mul_inv_rev, mul_assoc] : (a * b)⁻¹ * y = b⁻¹ * (a⁻¹ * y))

theorem leftOrderable_int : LeftOrderable (Multiplicative ℤ) :=
  ⟨inferInstance, fun a b c h =>
    show Multiplicative.toAdd a + Multiplicative.toAdd b ≤ Multiplicative.toAdd a + Multiplicative.toAdd c from
      Int.add_le_add_left h _⟩

theorem tame_int : Tame (Multiplicative ℤ) := ⟨leftOrderable_int, locallyIndicable_int⟩

section Functions

variable {Γ M : Type} [Group Γ]

theorem relTame_inl [Group M] (hΓ : Tame Γ) : RelTame (inl : (Γ → M) →* (Γ → M) ⋊[shift Γ M] Γ).range := by
  rw [range_inl_eq_ker_rightHom]
  exact relTame_ker hΓ _

/-- Extensions of tame groups, in the form of a semidirect product with functions. -/
theorem tame_shift [Group M] (hΓ : Tame Γ) (hM : Tame M) : Tame ((Γ → M) ⋊[shift Γ M] Γ) :=
  hM.pi.of_range (f := (inl : (Γ → M) →* (Γ → M) ⋊[shift Γ M] Γ)) inl_injective (relTame_inl hΓ)

/-- An automorphism of `M` acts on the values of the functions, and this commutes with the translations. -/
def onValues [Group M] (θ : M ≃* M) : (Γ → M) ⋊[shift Γ M] Γ ≃* (Γ → M) ⋊[shift Γ M] Γ :=
  SemidirectProduct.congr (MulEquiv.piCongrRight fun _ : Γ => θ) (MulEquiv.refl Γ) fun _ => MulEquiv.ext fun _ => rfl

end Functions

/-- **The switch, with values in a tame commutative group `M`.**  The group `G` contains `M` as a group of central elements, the
commutator of `z` and `x` is a given element `e` of `M`, and each automorphism of `M` extends to `G`. -/
theorem exists_switch_over {Γ L M : Type} [Group Γ] [Group L] [CommGroup M] (hΓ : Tame Γ) (hM : Tame M) (e : M) (w : L →* Γ)
    (z : Γ) (hz : ∀ l, Commute (w l) z) (hfree : ∀ (l : L) (n : ℤ), w l = z ^ n → n = 0) :
    ∃ (G : Type) (_ : Group G) (i : Γ →* G) (k : M →* G) (x : G), Function.Injective i ∧ Function.Injective k ∧ Tame G ∧
      (∀ θ : M ≃* M, ∃ Θ : G ≃* G, ∀ m, Θ (k m) = k (θ m)) ∧ (∀ m g, Commute (k m) g) ∧ (∀ l, Commute (i (w l)) x) ∧
        i z * x = k e * x * i z := by
  obtain ⟨φ, hφw, hφz⟩ := exists_height w z hz hfree
  -- a function moves past an element of `Γ`
  have hact : ∀ (γ : Γ) (v : Γ → M), (inr γ * inl v : (Γ → M) ⋊[shift Γ M] Γ) = inl (shift Γ M γ v) * inr γ := by
    intro γ v
    rw [inl_aut, map_inv, inv_mul_cancel_right]
  obtain ⟨f, hf⟩ : ∃ f : Γ → M, f = fun y => e ^ φ y := ⟨_, rfl⟩
  have hfw : ∀ l, shift Γ M (w l) f = f := by
    intro l
    rw [hf]
    funext y
    have h1 := hφw l ((w l)⁻¹ * y)
    rw [mul_inv_cancel_left] at h1
    exact congrArg (fun n : ℤ => e ^ n) h1.symm
  have hfz : shift Γ M z f = Pi.constMonoidHom Γ M e * f := by
    rw [hf]
    funext y
    have h1 := hφz (z⁻¹ * y)
    rw [mul_inv_cancel_left] at h1
    have h2 : φ (z⁻¹ * y) = 1 + φ y := by omega
    exact (congrArg (fun n : ℤ => e ^ n) h2).trans (zpow_one_add e (φ y))
  have hconst : ∀ γ m, shift Γ M γ (Pi.constMonoidHom Γ M m) = Pi.constMonoidHom Γ M m := fun _ _ => rfl
  refine ⟨(Γ → M) ⋊[shift Γ M] Γ, inferInstance, inr, (inl : (Γ → M) →* (Γ → M) ⋊[shift Γ M] Γ).comp (Pi.constMonoidHom Γ M),
    inl f, inr_injective, ?_, tame_shift hΓ hM, ?_, ?_, ?_, ?_⟩
  · intro a b h
    have h1 : (inl (Pi.constMonoidHom Γ M a) : (Γ → M) ⋊[shift Γ M] Γ) = inl (Pi.constMonoidHom Γ M b) := h
    exact congrFun (inl_injective h1) 1
  · exact fun θ => ⟨onValues θ, fun _ => rfl⟩
  · intro m g
    rw [← inl_left_mul_inr_right g]
    refine Commute.mul_right ((Commute.all (Pi.constMonoidHom Γ M m) g.left).map inl) ?_
    show inl (Pi.constMonoidHom Γ M m) * inr g.right = inr g.right * inl (Pi.constMonoidHom Γ M m)
    rw [hact, hconst]
  · intro l
    show inr (w l) * inl f = inl f * inr (w l)
    rw [hact, hfw]
  · show inr z * inl f = inl (Pi.constMonoidHom Γ M e) * inl f * inr z
    rw [hact, hfz, map_mul]

/-- **The switch.** -/
theorem exists_switch {Γ L : Type} [Group Γ] [Group L] (hΓ : Tame Γ) (w : L →* Γ) (z : Γ)
    (hz : ∀ l, Commute (w l) z) (hfree : ∀ (l : L) (n : ℤ), w l = z ^ n → n = 0) :
    ∃ (G : Type) (_ : Group G) (i : Γ →* G) (x c : G), Function.Injective i ∧ Tame G ∧ c ≠ 1 ∧
      (∀ g, Commute c g) ∧ (∀ l, Commute (i (w l)) x) ∧ i z * x = c * x * i z := by
  obtain ⟨G, _, i, k, x, hi, hk, hG, _, hcen, hx, hzx⟩ := exists_switch_over hΓ tame_int (Multiplicative.ofAdd 1) w z hz hfree
  refine ⟨G, inferInstance, i, x, k (Multiplicative.ofAdd 1), hi, hG, fun h => ?_, hcen _, hx, hzx⟩
  have h1 : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd (hk (h.trans (map_one k).symm))
  exact one_ne_zero h1

end GroupApproximation.TwoTapes.Orders
