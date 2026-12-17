import GroupApproximation.TwoTapes.Lamps.Usual
import GroupApproximation.TwoTapes.Unseen.Words
import GroupApproximation.TwoTapes.Unseen.Worst

/-!
# The group of the ten moves is not MF

The first half of the main theorem of the paper, for the ruler `‖ ‖`.  Nothing is assumed.

* `flipSign_unseen_worst`: no imitation of the group whose errors are small in the operator norm sees the move `c` that flips the
  sign, although `c ≠ 1`;
* `paperGroup_not_mf`: so the group is not MF, for the definition of the paper (`Text.MF`) and for the usual one
  (`IsCDEOperatorMF`, by Carrión, Dadarlat and Eckhardt).

They hold for every choice of the bijection `β`, which is given by `e` (see `Words.lean`).
-/

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace GroupApproximation.TwoTapes.Unseen

/-- **No imitation whose errors are small in the operator norm sees the move that flips the sign.** -/
theorem flipSign_unseen_worst (e : ℕ × ℕ ≃ ℕ) (φ : Text.Seq (PaperGroup e)) (hφ : φ.IsOpModel) :
    Tendsto (fun n => ‖(φ.map n (flipSign e) : Mat (φ.d n)) - 1‖) atTop (𝓝 0) :=
  worstCase Seven (PaperGroup e) (paperRules e) φ hφ

/-- **The group of the ten moves is not MF.** -/
theorem paperGroup_not_mf (e : ℕ × ℕ ≃ ℕ) : ¬ Text.MF (PaperGroup e) ∧ ¬ IsCDEOperatorMF (PaperGroup e) := by
  have h : ¬ Text.MF (PaperGroup e) := fun ⟨φ, h1, h2⟩ => h2 (flipSign e) (flipSign_ne_one e) (flipSign_unseen_worst e φ h1)
  exact ⟨h, fun h' => h (Text.MF.of_isCDEOperatorMF h')⟩

end GroupApproximation.TwoTapes.Unseen
