import GroupApproximation.TwoTapes.Lamps.Usual
import GroupApproximation.TwoTapes.Unseen.Price
import GroupApproximation.TwoTapes.Unseen.Seen
import GroupApproximation.TwoTapes.Unseen.Words
import GroupApproximation.TwoTapes.Unseen.Worst

/-!
# The group of the ten moves is not MF

The first half of the main theorem of the paper, for the ruler `‖ ‖`.  Nothing is assumed.

* `flipSign_unseen_worst`: no imitation of the group whose errors are small in the operator norm sees the move `c` that flips the
  sign, although `c ≠ 1`;
* `paperGroup_not_mf`: so the group is not MF.  This holds for the definition of the paper (`Paper.MF`), where the imitation may
  depend on the element that it sees; for one imitation that sees all elements (`Text.MF`); and for the usual definition by
  Carrión, Dadarlat and Eckhardt (`IsCDEOperatorMF`);
* `price_worst`: one constant and finitely many relations, for ten unitary matrices of any size in place of the ten moves.

They hold for every choice of the bijection `β`, which is given by `e` (see `Words.lean`).
-/

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace GroupApproximation.TwoTapes.Unseen

open Thirteen (Extra)

/-- **No imitation whose errors are small in the operator norm sees the move that flips the sign.** -/
theorem flipSign_unseen_worst (e : ℕ × ℕ ≃ ℕ) (φ : Text.Seq (PaperGroup e)) (hφ : φ.IsOpModel) :
    Tendsto (fun n => ‖(φ.map n (flipSign e) : Mat (φ.d n)) - 1‖) atTop (𝓝 0) :=
  worstCase Seven (PaperGroup e) (paperRules e) φ hφ

/-- **The group of the ten moves is not MF,** for the definition of the paper and for the usual ones. -/
theorem paperGroup_not_mf (e : ℕ × ℕ ≃ ℕ) :
    ¬ Paper.MF (PaperGroup e) ∧ ¬ Text.MF (PaperGroup e) ∧ ¬ IsCDEOperatorMF (PaperGroup e) := by
  have h1 : ¬ Paper.MF (PaperGroup e) := Paper.not_mf (flipSign_ne_one e) (flipSign_unseen_worst e)
  have h2 : ¬ Text.MF (PaperGroup e) := fun h => h1 (Paper.MF.of_text h)
  exact ⟨h1, h2, fun h => h2 (Text.MF.of_isCDEOperatorMF h)⟩

/-- **One constant and finitely many relations, for the worst case.**  Let `w` be a product of the ten moves and their inverses
that is equal to the move `c`.  There are finitely many products `r` that do nothing in the hotel, and a number `C`, such that for
any ten unitary matrices of any size `‖ŵ - 1‖` is at most `C` times one of the numbers `‖r̂ - 1‖`. -/
theorem price_worst (e : ℕ × ℕ ≃ ℕ) {w : FreeGroup (Seven ⊕ Extra)}
    (hw : FreeGroup.lift (paperMove e) w = flipSign e) :
    ∃ (R : Finset (FreeGroup (Seven ⊕ Extra))) (C : ℝ), 0 ≤ C ∧ (∀ r ∈ R, FreeGroup.lift (paperMove e) r = 1) ∧
      ∀ (d : ℕ) (u : Seven ⊕ Extra → UMat d), ∃ r ∈ R,
        ‖((FreeGroup.lift u w : UMat d) : Mat d) - 1‖ ≤ C * ‖((FreeGroup.lift u r : UMat d) : Mat d) - 1‖ :=
  price_op (closure_paperMove e) ((paperRules e).awayOp ⟨.f⟩) hw

end GroupApproximation.TwoTapes.Unseen
