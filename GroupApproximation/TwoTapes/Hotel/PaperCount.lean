import GroupApproximation.TwoTapes.Hotel.QuietSpaces

/-!
# The first proof for the group of the paper, as in the text

These are Sections 3 and 4 of the paper `notes/short-proof/lamps.tex` (version 14), for its group `G` with ten
programs and thirteen moves.

| in the text | in Lean |
|---|---|
| the lemma "Copies are free", parts (i) and (ii), with `K = 1450` | `paperGroup_copies_forget` |
| the group `G` is not MF: the first proof, with `n = 20000` rooms | `paperGroup_not_mf_as_in_text` |

The value of `n` stands in the proof of the last theorem, not in its statement.  The steps are in `Forget.lean` and
`QuietSpaces.lean`, for every group as in `Hotel`.

In the text each factor of a product acts through its own matrix, and part (i) of the lemma holds at every term of a
model.  In Lean each product is one element of `A` and acts through the matrix of this element, and part (i) holds in
every model that is good enough.  This is all that the proof needs.
-/

namespace GroupApproximation.TwoTapes.Thirteen

open Filter Hotel

noncomputable section

/-- **Copies are free in `G`: the lemma of the text, with both of its parts.**  For every number `n` of rooms and every
`δ > 0` there are averages `Λ_i`, `i < n`, of finitely many elements of `A`, such that in every model that is good
enough in operator norm, for all matrices `v`:

* (i) every program `s`, run in a room `k ≠ i`, moves `Λ_i v` by at most `δ |v|`;
* (ii) the squares of the energies `E_i (Λ_i v)` add up to at most `1450 E(v) ^ 2 + ε |v| ^ 2`, for every `ε > 0`. -/
theorem paperGroup_copies_forget (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ Λ : Fin n → MonoidAlgebra ℝ PaperGroup,
    (∀ i, IsAverage paperHotel.A (Λ i)) ∧
    (∀ᶠ M in lateOp PaperGroup, ∀ i k : Fin n, k ≠ i → ∀ (s : Bool × Five) (v : Mat M.1),
      mnorm (conjLin (M.2 (paperHotel.copy k (paperHotel.s s))) (avgLin M.2 (Λ i) v) - avgLin M.2 (Λ i) v)
        ≤ δ * mnorm v) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ M in lateOp PaperGroup, ∀ v : Mat M.1,
      ∑ i : Fin n, esqOne (Lamps.fam M fun t => paperHotel.copy i (paperHotel.s t)) (avgLin M.2 (Λ i) v)
        ≤ 1450 * esqOne (Lamps.fam M paperHotel.s) v + ε * msq v := by
  obtain ⟨q, h1, h2, _⟩ := paperHotel.copies_forget ⟨(false, Five.z)⟩ paperGroup_twelve n hδ
  rw [number_K] at h2
  exact ⟨fun i => paperHotel.Lam q i, fun i => paperHotel.isAverage_Lam ⟨(false, Five.z)⟩ q i, h1, h2⟩

/-- **The group `G` is not MF: the first proof of the text,** with `n = 20000 > 12 K` rooms. -/
theorem paperGroup_not_mf_as_in_text : ¬ Text.MF PaperGroup := by
  obtain ⟨q, h1, h2, _⟩ := paperHotel.copies_forget ⟨(false, Five.z)⟩ paperGroup_twelve 20000
    (by norm_num : (0 : ℝ) < 1 / 20)
  rw [number_K] at h2
  exact Text.not_mf (paperHotel.awayOp_of_forget ⟨(false, Five.z)⟩ (t₀ := (false, Five.z)) rfl (by norm_num) h1 h2
    (by norm_num) (by norm_num)) paperHotel_c_ne_one

end

end GroupApproximation.TwoTapes.Thirteen
