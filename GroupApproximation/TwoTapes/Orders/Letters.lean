import GroupApproximation.TwoTapes.Orders.HNN
import Mathlib.Algebra.Group.PUnit
import Mathlib.GroupTheory.Perm.Basic

/-!
# Any permutations are the letters of a left-orderable group

A left-orderable group can act on a set in any way at all, for instance by permutations of finite order.  Given permutations
`s 0`, `s 1`, … of `X` and a number `n`, there is a left-orderable group with elements `q 0`, `q 1`, … that acts on `X`, such that
`q i` acts as `s i` for `i < n` (`exists_letters`).  It is a free group: the letters are added one by one, by HNN extensions with
trivial edge groups.

`exists_letter` is the general step: one letter that carries the image of one homomorphism to the image of another one.
-/

namespace GroupApproximation.TwoTapes.Orders

/-- **One more letter.**  Two injective homomorphisms `i`, `j` from `K` to a left-orderable group `B` have images that are relatively
convex.  Then `B` lies in a left-orderable group with an element `t` that carries `i k` to `j k` for all `k`; and `B` is relatively
convex there. -/
theorem exists_letter {B K : Type} [Group B] [Group K] (hB : LeftOrderable B) {i j : K →* B} (hi : Function.Injective i)
    (hj : Function.Injective j) (ri : RelConvex i.range) (rj : RelConvex j.range) :
    ∃ (L : Type) (_ : Group L) (f : B →* L) (t : L), Function.Injective f ∧ LeftOrderable L ∧ RelConvex f.range ∧
      ∀ k, t * f (i k) * t⁻¹ = f (j k) := by
  let φ : i.range ≃* j.range := (MonoidHom.ofInjective hi).symm.trans (MonoidHom.ofInjective hj)
  refine ⟨HNNExtension B i.range j.range φ, inferInstance, HNNExtension.of, HNNExtension.t, HNNExtension.of_injective φ,
    leftOrderable_hnn hB ri rj, relConvex_range_of ri rj, fun k => ?_⟩
  have h1 : φ (MonoidHom.ofInjective hi k) = MonoidHom.ofInjective hj k := by
    show MonoidHom.ofInjective hj ((MonoidHom.ofInjective hi).symm (MonoidHom.ofInjective hi k)) = _
    rw [MulEquiv.symm_apply_apply]
  have h2 := HNNExtension.equiv_eq_conj (φ := φ) (MonoidHom.ofInjective hi k)
  rw [h1] at h2
  exact h2.symm

theorem exists_letters {X : Type} (s : ℕ → Equiv.Perm X) (n : ℕ) :
    ∃ (Q : Type) (_ : Group Q) (ρ : Q →* Equiv.Perm X) (q : ℕ → Q), LeftOrderable Q ∧ ∀ i < n, ρ (q i) = s i := by
  induction n with
  | zero => exact ⟨PUnit, inferInstance, 1, fun _ => 1, leftOrderable_of_subsingleton, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨Q, _, ρ, q, hQ, hq⟩ := ih
    have h0 := leftOrderable_iff.1 hQ
    refine ⟨HNNExtension Q ⊥ ⊥ (MulEquiv.refl _), inferInstance, HNNExtension.lift ρ (s n) ?_,
      fun i => if i = n then HNNExtension.t else HNNExtension.of (q i), leftOrderable_hnn hQ h0 h0, fun i hi => ?_⟩
    · intro a
      rw [MulEquiv.refl_apply, Subgroup.mem_bot.1 a.2, map_one, mul_one, one_mul]
    · dsimp only
      split_ifs with h1
      · rw [HNNExtension.lift_t, h1]
      · rw [HNNExtension.lift_of, hq i (by omega)]

end GroupApproximation.TwoTapes.Orders
