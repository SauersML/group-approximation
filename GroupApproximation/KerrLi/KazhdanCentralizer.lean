import GroupApproximation.KerrLi.FlexibleStability
import GroupApproximation.KerrLi.KazhdanCentralizerCore

/-!
# The theorem of Alekseev and Thom on centralizers, with sequences

`nonempty_centralizerModel`: for a sofic approximation of an infinite countable group with
property (T), finite permutation groups on slightly larger sets describe all permutations that
commute with a finite generating set up to a prescribed vanishing error (Alekseev and Thom,
arXiv:2608.05362v1, Theorem 3.1).  The proof is in `KazhdanCentralizerCore`; here the flexible
stability of finite groups, `flexiblyStable_of_finite`, is put in.
-/

open GroupApproximation

namespace KerrLi

/-- **The centralizer of a Kazhdan group is given by finite permutation groups.** -/
theorem nonempty_centralizerModel {B : Type} [Group B] [Countable B] [Infinite B]
    (hT : HasKazhdanPropertyT.{0, 0} B) (A : SoficApproximation B) (S : Finset B)
    (hone : 1 ∈ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set B) = ⊤)
    (ρ : ℕ → ℝ) (hρ0 : ∀ n, 0 ≤ ρ n) (hρ : Vanishing ρ) : Nonempty (CentralizerModel A S ρ) :=
  nonempty_centralizerModel_of_stability
    (by intro H _ _ X _ _ f D hf; exact flexiblyStable_of_finite f hf)
    hT A S hone hsymm hgen ρ hρ0 hρ

end KerrLi
