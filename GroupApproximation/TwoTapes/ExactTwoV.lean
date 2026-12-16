import GroupApproximation.TwoTapes.Exact
import GroupApproximation.TwoTapes.Normal
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# `2V` has no nontrivial representation of finite dimension

Every homomorphism from `2V` to the invertible matrices of one size over a field is trivial, and the same holds
over every commutative Noetherian ring.

*Proof.*  The half `[0]` is conjugate to the quarter `[00]` inside it.  The programs in the quarter `[01]` commute
with those in `[00]`.  By `commute_of_conj_subset` their matrices commute with those of the whole half `[0]`, in
particular with those of the quarter `[01]` itself.  So a commutator of two switches in this quarter becomes trivial.
This commutator normally generates `2V`, which is proved in `Normal.lean` (`normalClosure_inside_switches`).

This is the argument of the main theorem without errors.  The statement itself is not new: a finitely generated group
of matrices over a field, or over any commutative ring, is residually finite (Malcev), and an infinite simple group
is not.
-/

namespace GroupApproximation.TwoTapes

/-- Every homomorphism from `2V` to an algebra that is Noetherian as a module is trivial. -/
theorem brinTwoV_hom_eq_one (R : Type*) {E : Type*} [CommRing R] [Ring E] [Algebra R E] [IsNoetherian R E]
    (f : brinTwoV →* E) (g : brinTwoV) : f g = 1 := by
  have h1 : ∀ s t : brinTwoV, Commute (f (behind [false, true] s)) (f (behind [false, true] t)) := by
    intro s t
    refine commute_of_conj_subset R f (V := Set.range (behind [false, false]))
      (U := Set.range (behind [false])) ?_ (g := magnifier) ?_ ?_ _
      ⟨behind [true] t, (behind_append [false] [true] t).symm⟩
    · rintro _ ⟨k, rfl⟩
      exact ⟨behind [false] k, (behind_append [false] [false] k).symm⟩
    · rintro _ ⟨k, rfl⟩
      exact ⟨k, (conj_behind magnifier_zero k).symm⟩
    · rintro _ ⟨k, rfl⟩
      exact (behind_commute (i := [false, true]) (j := [false, false]) rfl (by decide) s k).map f
  have h2 : f (groupComm (inside [false, true] [] switchA) (inside [false, true] [] switchB)) = 1 :=
    map_commutator_eq_one (h1 switchA switchB)
  have h3 : f.ker = ⊤ := by
    rw [eq_top_iff, ← normalClosure_inside_switches [false, true] []]
    exact Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 (MonoidHom.mem_ker.2 h2))
  have h4 : g ∈ f.ker := by rw [h3]; exact Subgroup.mem_top g
  exact MonoidHom.mem_ker.1 h4

/-- **`2V` has no nontrivial representation of finite dimension**, over any field or
commutative Noetherian ring. -/
theorem brinTwoV_hom_generalLinearGroup (K : Type*) [CommRing K] [IsNoetherianRing K] {d : ℕ}
    (ρ : brinTwoV →* Matrix.GeneralLinearGroup (Fin d) K) : ρ = 1 :=
  MonoidHom.ext fun g => Units.ext
    (brinTwoV_hom_eq_one K ((Units.coeHom (Matrix (Fin d) (Fin d) K)).comp ρ) g)

end GroupApproximation.TwoTapes
