import GroupApproximation.TwoTapes.Hotel.NineNumbers
import GroupApproximation.TwoTapes.Hotel.QuietSpaces

/-!
# The first proof for the group with nine generators, as in the text

**This is a second group, not the group of the paper.**  The paper `notes/short-proof/lamps.tex` (version 14) has ten
programs and thirteen moves; its group is in `PaperGroup.lean`.  Here six programs and nine moves do the same.  In
this file "the text" is a variant of the paper with these six programs, which was not published.

| in the text | in Lean |
|---|---|
| the lemma "Copies are free", parts (i) and (ii), with `K = 264606` | `nineGroup_copies_forget` |
| the group `G` is not MF: the first proof, with `n = 4 · 10⁶` rooms | `nineGroup_not_mf_as_in_text` |

The value of `n` stands in the proof of the last theorem, not in its statement.

In the text each factor of a product acts through its own matrix, and part (i) of the lemma holds at every term of a
model.  In Lean each product is one element of `A` and acts through the matrix of this element, and part (i) holds in
every model that is good enough.  This is all that the proof needs.
-/

namespace GroupApproximation.TwoTapes.Nine

open Filter Hotel

noncomputable section

/-- **Copies are free in `G`: the lemma of the text, with both of its parts.**  For every number `n` of rooms and every
`δ > 0` there are averages `Λ_i`, `i < n`, of finitely many elements of `A`, such that in every model that is good
enough in operator norm, for all matrices `v`:

* (i) every program `s`, run in a room `k ≠ i`, moves `Λ_i v` by at most `δ |v|`;
* (ii) the squares of the energies `E_i (Λ_i v)` add up to at most `264606 E(v) ^ 2 + ε |v| ^ 2`, for every `ε > 0`. -/
theorem nineGroup_copies_forget (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ Λ : Fin n → MonoidAlgebra ℝ NineGroup,
    (∀ i, IsAverage nineHotel.A (Λ i)) ∧
    (∀ᶠ M in lateOp NineGroup, ∀ i k : Fin n, k ≠ i → ∀ (s : Six) (v : Mat M.1),
      mnorm (conjLin (M.2 (nineHotel.copy k (nineHotel.s s))) (avgLin M.2 (Λ i) v) - avgLin M.2 (Λ i) v)
        ≤ δ * mnorm v) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ M in lateOp NineGroup, ∀ v : Mat M.1,
      ∑ i : Fin n, esqOne (Lamps.fam M fun t => nineHotel.copy i (nineHotel.s t)) (avgLin M.2 (Λ i) v)
        ≤ 264606 * esqOne (Lamps.fam M nineHotel.s) v + ε * msq v := by
  obtain ⟨q, h1, h2, _⟩ := nineHotel.copies_forget ⟨.z⟩ nineGroup_factors n hδ
  rw [number_K] at h2
  exact ⟨fun i => nineHotel.Lam q i, fun i => nineHotel.isAverage_Lam ⟨.z⟩ q i, h1, h2⟩

/-- **The group `G` is not MF: the first proof of the text,** with `n = 4 · 10⁶ > 12 K` rooms. -/
theorem nineGroup_not_mf_as_in_text : ¬ Text.MF NineGroup := by
  obtain ⟨q, h1, h2, _⟩ := nineHotel.copies_forget ⟨.z⟩ nineGroup_factors 4000000
    (by norm_num : (0 : ℝ) < 1 / 20)
  rw [number_K] at h2
  exact Text.not_mf (nineHotel.awayOp_of_forget ⟨.z⟩ (t₀ := .z) rfl (by norm_num) h1 h2 (by norm_num) (by norm_num))
    nineHotel_c_ne_one

end

end GroupApproximation.TwoTapes.Nine
