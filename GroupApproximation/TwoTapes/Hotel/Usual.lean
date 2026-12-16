import GroupApproximation.TwoTapes.Hotel.PaperGroup
import GroupApproximation.TwoTapes.Lamps.Usual

/-!
# Theorem 1 of the text, for the usual definitions

`PaperGroup.lean` proves that the group `G` of the text is not sofic, not hyperlinear and not MF, for the definitions
in Detail B of the text.  `Lamps/Usual.lean` proves the first part of Detail B: a countable group that has one of the
properties in the usual sense has it in the sense of the text.  Together they give the theorem for the usual
definitions, as they are quoted in Detail B.

* `IsSoficWeak G δ`: for every finite set `F` of elements and every error there are permutations of a finite set,
  one for every element, that respect products in `F` up to this error, such that those of two different elements of
  `F` differ in at least the part `δ` of all places;
* `IsHyperlinearWeak G δ`: the same with unitary matrices.  Here the error and `δ` bound squares of distances, so the
  distance `1/4` of the text is `δ = 1/16`;
* `IsCDEOperatorMF G`: `G` embeds in the unitary group of the bounded sequences of matrices of growing sizes, modulo
  those that tend to `0` in the operator norm.

`Thirteen.paperGroup_not_approximable` says the same for the definitions of this repository, by a direct proof.
-/

namespace GroupApproximation.TwoTapes.Thirteen

/-- **Theorem 1 of the text, for the usual definitions**, by way of those in Detail B.  The number `δ` may be as small
as one likes; the text quotes a distance of `1/4`, which is `δ = 1/4` for sofic and `δ = 1/16` for hyperlinear
groups. -/
theorem paperGroup_usual :
    (∀ δ : ℝ, 0 < δ → ¬ IsSoficWeak PaperGroup δ) ∧ (∀ δ : ℝ, 0 < δ → ¬ IsHyperlinearWeak PaperGroup δ) ∧
      ¬ IsCDEOperatorMF PaperGroup :=
  ⟨fun _ hδ h => paperGroup_text.1 (Text.Sofic.of_isSoficWeak hδ h),
    fun _ hδ h => paperGroup_text.2.1 (Text.Hyperlinear.of_isHyperlinearWeak hδ h),
    fun h => paperGroup_text.2.2 (Text.MF.of_isCDEOperatorMF h)⟩

end GroupApproximation.TwoTapes.Thirteen
