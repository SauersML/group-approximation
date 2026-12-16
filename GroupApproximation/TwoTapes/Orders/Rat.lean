import GroupApproximation.TwoTapes.Orders.Tame
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Monoid.Unbundled.TypeTags
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# The rational numbers are left-orderable and locally indicable

A finitely generated group of rational numbers becomes a group of integers after multiplication by a common denominator.
-/

namespace GroupApproximation.TwoTapes.Orders

theorem leftOrderable_rat : LeftOrderable (Multiplicative ℚ) :=
  ⟨inferInstance, fun a b c h =>
    show Multiplicative.toAdd a + Multiplicative.toAdd b ≤ Multiplicative.toAdd a + Multiplicative.toAdd c from
      add_le_add le_rfl h⟩

theorem locallyIndicable_rat : LocallyIndicable (Multiplicative ℚ) := by
  intro H hH hne
  obtain ⟨F, hF⟩ := hH
  -- a common denominator
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∏ q ∈ F, (Multiplicative.toAdd q).den := ⟨_, rfl⟩
  have hN0 : (N : ℚ) ≠ 0 := by
    rw [hN]
    exact Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun q _ => (Multiplicative.toAdd q).den_nz)
  let m : Multiplicative ℚ →* Multiplicative ℚ := AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft (N : ℚ))
  let ι : Multiplicative ℤ →* Multiplicative ℚ := AddMonoidHom.toMultiplicative (Int.castAddHom ℚ)
  have hm : Function.Injective m := fun a b h => by
    have h1 : (N : ℚ) * Multiplicative.toAdd a = N * Multiplicative.toAdd b := congrArg Multiplicative.toAdd h
    exact Multiplicative.toAdd.injective (mul_left_cancel₀ hN0 h1)
  have hι : Function.Injective ι := fun a b h => by
    have h1 : ((Multiplicative.toAdd a : ℤ) : ℚ) = (Multiplicative.toAdd b : ℤ) := congrArg Multiplicative.toAdd h
    exact Multiplicative.toAdd.injective (Int.cast_injective h1)
  have h1 : H ≤ ι.range.comap m := by
    rw [← hF, Subgroup.closure_le]
    intro q hq
    show m q ∈ ι.range
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun q : Multiplicative ℚ => (Multiplicative.toAdd q).den) (Finset.mem_coe.1 hq)
    have h2 : (N : ℚ) = (Multiplicative.toAdd q).den * k := by
      rw [hN, hk]
      exact Nat.cast_mul _ _
    refine ⟨Multiplicative.ofAdd ((k : ℤ) * (Multiplicative.toAdd q).num), Multiplicative.toAdd.injective ?_⟩
    show (((k : ℤ) * (Multiplicative.toAdd q).num : ℤ) : ℚ) = N * Multiplicative.toAdd q
    rw [h2]
    push_cast
    linear_combination (-(k : ℚ)) * Rat.mul_den_eq_num (Multiplicative.toAdd q)
  let e : ι.range ≃* Multiplicative ℤ := (MonoidHom.ofInjective hι).symm
  let ψ : H →* ι.range := (m.comp H.subtype).codRestrict ι.range fun a => h1 a.2
  refine ⟨e.toMonoidHom.comp ψ, fun h => hne ((Subgroup.eq_bot_iff_forall H).2 fun a ha => ?_)⟩
  have h2 : e (ψ ⟨a, ha⟩) = 1 := DFunLike.congr_fun h ⟨a, ha⟩
  have h3 : ψ ⟨a, ha⟩ = 1 := e.injective (h2.trans (map_one e).symm)
  have h4 : m a = 1 := congrArg Subtype.val h3
  exact hm (h4.trans (map_one m).symm)

theorem tame_rat : Tame (Multiplicative ℚ) := ⟨leftOrderable_rat, locallyIndicable_rat⟩

end GroupApproximation.TwoTapes.Orders
