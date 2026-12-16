import GroupApproximation.TwoTapes.Orders.Tame
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Commute.Hom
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
def shift (Γ : Type) [Group Γ] : Γ →* MulAut (Γ → Multiplicative ℤ) where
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

/-- Extensions of tame groups, in the form of a semidirect product with functions to the integers. -/
theorem tame_shift {Γ : Type} [Group Γ] (hΓ : Tame Γ) :
    Tame ((Γ → Multiplicative ℤ) ⋊[shift Γ] Γ) := by
  have h1 : Tame (Γ → Multiplicative ℤ) := (show Tame (Multiplicative ℤ) from ⟨leftOrderable_int, locallyIndicable_int⟩).pi
  refine h1.of_range (f := (inl : (Γ → Multiplicative ℤ) →* (Γ → Multiplicative ℤ) ⋊[shift Γ] Γ)) inl_injective ?_
  rw [range_inl_eq_ker_rightHom]
  exact relTame_ker hΓ _

/-- **The switch.** -/
theorem exists_switch {Γ L : Type} [Group Γ] [Group L] (hΓ : Tame Γ) (w : L →* Γ) (z : Γ)
    (hz : ∀ l, Commute (w l) z) (hfree : ∀ (l : L) (n : ℤ), w l = z ^ n → n = 0) :
    ∃ (G : Type) (_ : Group G) (i : Γ →* G) (x c : G), Function.Injective i ∧ Tame G ∧ c ≠ 1 ∧
      (∀ g, Commute c g) ∧ (∀ l, Commute (i (w l)) x) ∧ i z * x = c * x * i z := by
  obtain ⟨φ, hφw, hφz⟩ := exists_height w z hz hfree
  -- a function moves past an element of `Γ`
  have hact : ∀ (γ : Γ) (v : Γ → Multiplicative ℤ),
      (inr γ * inl v : (Γ → Multiplicative ℤ) ⋊[shift Γ] Γ) = inl (shift Γ γ v) * inr γ := by
    intro γ v
    rw [inl_aut, map_inv, inv_mul_cancel_right]
  obtain ⟨f, hf⟩ : ∃ f : Γ → Multiplicative ℤ, f = fun y => Multiplicative.ofAdd (φ y) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Γ → Multiplicative ℤ, u = fun _ => Multiplicative.ofAdd 1 := ⟨_, rfl⟩
  have hfw : ∀ l, shift Γ (w l) f = f := by
    intro l
    rw [hf]
    funext y
    have h1 := hφw l ((w l)⁻¹ * y)
    rw [mul_inv_cancel_left] at h1
    exact congrArg Multiplicative.ofAdd h1.symm
  have hfz : shift Γ z f = u * f := by
    rw [hf, hu]
    funext y
    have h1 := hφz (z⁻¹ * y)
    rw [mul_inv_cancel_left] at h1
    have h2 : φ (z⁻¹ * y) = 1 + φ y := by omega
    exact congrArg Multiplicative.ofAdd h2
  have huγ : ∀ γ, shift Γ γ u = u := by
    intro γ
    rw [hu]
    rfl
  refine ⟨(Γ → Multiplicative ℤ) ⋊[shift Γ] Γ, inferInstance, inr, inl f, inl u, inr_injective, tame_shift hΓ,
    ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 : u = 1 := inl_injective (h.trans (map_one inl).symm)
    rw [hu] at h1
    have h2 : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd (congrFun h1 1)
    exact one_ne_zero h2
  · intro g
    rw [← inl_left_mul_inr_right g]
    refine Commute.mul_right ((Commute.all u g.left).map inl) ?_
    show inl u * inr g.right = inr g.right * inl u
    rw [hact, huγ]
  · intro l
    show inr (w l) * inl f = inl f * inr (w l)
    rw [hact, hfw]
  · rw [hact, hfz, map_mul]

end GroupApproximation.TwoTapes.Orders
