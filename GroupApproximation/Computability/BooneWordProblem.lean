import GroupApproximation.Computability.BooneGroupGoodness

/-!
# From halting to an equation in Simpson's group

Simpson's Theorem 8 (`BooneGroupGoodness.conj_k_finalTw_eq_iff`) is a
biconditional between a word in the generators of `G_M` and a fact about the
machine `M`:

    `k⁻¹ t(α,β) k = t(α,β)`   in   `G_M`    ↔    `(α,β)` halts.

So if no algorithm decides which configurations of `M` halt, then no algorithm
decides for which `(α,β)` this equation holds.  That is the theorem below.

The elements in it are explicit, and this matters.  Until 2026-12-16 this file
stated only that there is a group with a sequence `g : ℕ → G` such that `g m = 1` is
not computable.  That says nothing about the word problem, because nothing asks for
`g` to be computable; it holds in the group with two elements.  The word problem
itself, on words and for
one finite presentation, is in `Computability.NovikovBoone`.
-/

namespace GroupApproximation
namespace BooneGroup

/-- **Halting is an equation in `G_M`.**  If no algorithm decides which
configurations of the machine halt, then no algorithm decides for which
configurations `(α,β)` the element `k⁻¹ t(α,β) k t(α,β)⁻¹` of `G_M` is trivial. -/
theorem not_computablePred_conj_k_finalTw (mm : ModularMachine)
    (hM : (mm.size : ℤ) ≠ 0)
    (h : ¬ ComputablePred fun p : ℕ × ℕ => mm.Halts p) :
    ¬ ComputablePred fun p : ℕ × ℕ =>
      ((HNNExtension.t⁻¹ * finalTw mm hM ((p.1 : ℤ), (p.2 : ℤ)) * HNNExtension.t) *
        (finalTw mm hM ((p.1 : ℤ), (p.2 : ℤ)))⁻¹ : FinalGroup mm hM) = 1 :=
  fun hcomp => h (hcomp.of_eq fun p => by
    rw [mul_inv_eq_one]
    exact conj_k_finalTw_eq_iff mm hM p)

end BooneGroup
end GroupApproximation
