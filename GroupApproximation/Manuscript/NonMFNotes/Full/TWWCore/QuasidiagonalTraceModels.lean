import GroupApproximation.Analysis.QuasidiagonalTrace
import GroupApproximation.Analysis.UCPContractiveMatrix
import GroupApproximation.Analysis.ReducedGroupCStarSpan
import GroupApproximation.Analysis.TwoSidedRegularCommutant
import GroupApproximation.Manuscript.NonMFNotes.Full.TWW.SubgroupRegularModels

/-!
# A quasidiagonal canonical trace gives regular-character models on `⊤`

Lane TWWCore (work order WO-NN03c-2).  The target of the lane is

> `isModelled_top_of_isAmenable : IsAmenable G → TWW.IsModelled ⊤`,

the step of `thm:fixed-radical-membership` (`non_mf_group_notes.tex`,
l.1376--1378) where the reduced algebra of an amenable group is declared
quasidiagonal by Tikuisis--White--Winter.  This file is the *group-side* half
of that step, proved here unconditionally:

> if the canonical trace of `C⋆_λ(G)` is quasidiagonal, then `IsModelled ⊤`.

Given a quasidiagonal model `φₙ : C⋆_λ(G) → M_{kₙ}` of the canonical trace
(`Quasidiagonal.QuasidiagonalTraceModel`) and a finite test set `F`, the
matrices `φₙ(λ_g)` for one large `n` form a
`MFTraceRecognition.RegularCharacterModel` with bound `1`:

* contractivity is `Quasidiagonal.ucpContractive` together with `‖λ_g‖ ≤ 1`;
* star-compatibility is exact, since a unital completely positive map is
  self-adjoint (`Quasidiagonal.ucp_map_star`) and `λ_{g⁻¹} = λ_g⋆`;
* multiplicativity and trace-correctness on `F` are the model's two limits
  at the finitely many pairs and points of `F`;
* the canonical trace takes the value `δ_{g,1}` at `λ_g`, and at `g = 1` the
  trace clause is exact because `φₙ` is unital;
* the model space is nonempty, since otherwise the normalized trace of
  `φₙ(1)` would be `0` while the canonical trace of `1` is `1`.

The remaining, operator-algebraic, half (quasidiagonality of the canonical
trace for countable amenable `G`: Tikuisis--White--Winter, Ann. Math. 185
(2017), Cor. 6.1, via Schafhauser, Crelle 759 (2020), and Tu's UCT theorem)
is decomposed into work orders WO-TWWCore-1/2/3, see
`$FK/status/TWWCore.md`.
-/

namespace GroupApproximation.Full.TWWCore

open Filter ReducedGroupCStarTrace
open scoped Matrix
open scoped Matrix.Norms.L2Operator

section Translations

variable (G : Type) [Group G]

/-- The translation `λ_g`, as an element of the reduced group C⋆-algebra. -/
noncomputable def reducedTranslate (g : G) : ReducedGroupCStar G :=
  ⟨leftRegularOperator G g, leftRegularOperator_mem_reduced G g⟩

theorem reducedTranslate_mul (g h : G) :
    reducedTranslate G (g * h) = reducedTranslate G g * reducedTranslate G h :=
  Subtype.ext (leftRegularOperator_mul G g h).symm

theorem reducedTranslate_one : reducedTranslate G 1 = 1 :=
  Subtype.ext (leftRegularOperator_one G)

theorem reducedTranslate_inv (g : G) :
    reducedTranslate G g⁻¹ = star (reducedTranslate G g) :=
  Subtype.ext (GroupVonNeumann.star_leftRegularOperator G g).symm

theorem norm_reducedTranslate_le_one (g : G) : ‖reducedTranslate G g‖ ≤ 1 :=
  norm_leftRegularOperator_le_one G g

/-- The canonical trace vanishes at a nontrivial translation. -/
theorem canonicalFaithfulTracialState_reducedTranslate_of_ne {g : G}
    (hg : g ≠ 1) :
    canonicalFaithfulTracialState G (reducedTranslate G g) = 0 := by
  change (leftRegularOperator G g (deltaOne G)) 1 = 0
  rw [leftRegularOperator_apply, mul_one]
  exact TwoSidedRegularCommutant.deltaOne_apply_ne G (inv_ne_one.mpr hg)

end Translations

section ModelLemmas

/-- A matrix model whose normalized trace is within `1 / 2` of `1` is nonempty. -/
theorem card_pos_of_norm_sub_normTrace_lt {Y : FiniteModel} {A : Matrix Y Y ℂ} {z : ℂ}
    (hz : z = 1) (h : ‖z - normTrace Y A‖ < 1 / 2) : 0 < Fintype.card Y := by
  rcases Nat.eq_zero_or_pos (Fintype.card Y) with h0 | hpos
  · exfalso
    have ht : normTrace Y A = 0 := by
      rw [normTrace, h0, Nat.cast_zero, div_zero]
    rw [hz, ht, sub_zero, norm_one] at h
    linarith
  · exact hpos

/-- The normalized trace is small when it is close to `0`. -/
theorem norm_trace_div_le_of_norm_sub_normTrace_lt {Y : FiniteModel} {A : Matrix Y Y ℂ}
    {z : ℂ} {ε : ℝ} (hz : z = 0) (h : ‖z - normTrace Y A‖ < ε) :
    ‖Matrix.trace A / (Fintype.card Y : ℂ)‖ ≤ ε := by
  rw [hz, zero_sub, norm_neg] at h
  exact h.le

/-- The normalized trace of the unit matrix is exactly `1`. -/
theorem norm_trace_div_sub_one_le {Y : FiniteModel} {A : Matrix Y Y ℂ} {ε : ℝ} (hε : 0 < ε)
    (hY : 0 < Fintype.card Y) (hA : A = 1) :
    ‖Matrix.trace A / (Fintype.card Y : ℂ) - 1‖ ≤ ε := by
  have hcardC : (Fintype.card Y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hY.ne'
  rw [hA, Matrix.trace_one, div_self hcardC, sub_self, norm_zero]
  exact hε.le

variable {G : Type} [Group G]
  (M : Quasidiagonal.QuasidiagonalTraceModel
    (fun T : ReducedGroupCStar G ↦ canonicalFaithfulTracialState G T))

/-- One model of the sequence is good enough on a finite test set. -/
theorem exists_good_index (F : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ,
      (∀ g ∈ F, ∀ k ∈ F,
        ‖M.map n (reducedTranslate G g * reducedTranslate G k)
          - M.map n (reducedTranslate G g) * M.map n (reducedTranslate G k)‖ < ε) ∧
      (∀ g ∈ F,
        ‖canonicalFaithfulTracialState G (reducedTranslate G g)
          - normTrace (M.space n) (M.map n (reducedTranslate G g))‖ < ε) ∧
      ‖canonicalFaithfulTracialState G (1 : ReducedGroupCStar G)
        - normTrace (M.space n) (M.map n 1)‖ < 1 / 2 := by
  have hE1 : ∀ᶠ n in atTop, ∀ g ∈ F, ∀ k ∈ F,
      ‖M.map n (reducedTranslate G g * reducedTranslate G k)
        - M.map n (reducedTranslate G g) * M.map n (reducedTranslate G k)‖ < ε := by
    refine (Filter.eventually_all_finset F).2 fun g _ ↦ ?_
    refine (Filter.eventually_all_finset F).2 fun k _ ↦ ?_
    exact (tendsto_order.1
      (M.tendsto_mul (reducedTranslate G g) (reducedTranslate G k))).2 ε hε
  have hE2 : ∀ᶠ n in atTop, ∀ g ∈ F,
      ‖canonicalFaithfulTracialState G (reducedTranslate G g)
        - normTrace (M.space n) (M.map n (reducedTranslate G g))‖ < ε := by
    refine (Filter.eventually_all_finset F).2 fun g _ ↦ ?_
    exact (tendsto_order.1 (M.tendsto_trace (reducedTranslate G g))).2 ε hε
  have hE3 : ∀ᶠ n in atTop,
      ‖canonicalFaithfulTracialState G (1 : ReducedGroupCStar G)
        - normTrace (M.space n) (M.map n 1)‖ < 1 / 2 :=
    (tendsto_order.1 (M.tendsto_trace 1)).2 (1 / 2) (by norm_num)
  exact (hE1.and (hE2.and hE3)).exists

/-- The models are contractive at the translations. -/
theorem norm_map_reducedTranslate_le_one (n : ℕ) (g : G) :
    ‖M.map n (reducedTranslate G g)‖ ≤ 1 :=
  le_trans
    (Quasidiagonal.ucpContractive.norm_le (ReducedGroupCStar G) inferInstance
      (M.space n) (M.map n) (M.map_one n) (M.completelyPositive n)
      (reducedTranslate G g))
    (norm_reducedTranslate_le_one G g)

/-- The models are exactly compatible with inverses at the translations. -/
theorem map_reducedTranslate_inv (n : ℕ) (g : G) :
    M.map n (reducedTranslate G g⁻¹) = (M.map n (reducedTranslate G g))ᴴ :=
  (congrArg (M.map n) (reducedTranslate_inv G g)).trans
    (Quasidiagonal.ucp_map_star (M.map n) (M.map_one n) (M.completelyPositive n)
      (reducedTranslate G g))

/-- Multiplicativity at one pair of translations. -/
theorem norm_map_reducedTranslate_mul_sub_le {n : ℕ} {g k : G} {ε : ℝ}
    (h : ‖M.map n (reducedTranslate G g * reducedTranslate G k)
      - M.map n (reducedTranslate G g) * M.map n (reducedTranslate G k)‖ < ε) :
    ‖M.map n (reducedTranslate G (g * k))
      - M.map n (reducedTranslate G g) * M.map n (reducedTranslate G k)‖ ≤ ε :=
  (congrArg (fun z : ReducedGroupCStar G ↦
    ‖M.map n z - M.map n (reducedTranslate G g) * M.map n (reducedTranslate G k)‖)
    (reducedTranslate_mul G g k)).trans_le h.le

/-- Compatibility with the inverse of one translation. -/
theorem norm_map_reducedTranslate_inv_sub_le (n : ℕ) (g : G) {ε : ℝ} (hε : 0 < ε) :
    ‖M.map n (reducedTranslate G g⁻¹) - (M.map n (reducedTranslate G g))ᴴ‖ ≤ ε :=
  ((congrArg (fun z : Matrix (M.space n) (M.space n) ℂ ↦ ‖z‖)
    (sub_eq_zero.mpr (map_reducedTranslate_inv M n g))).trans norm_zero).trans_le hε.le

/-- The models are exactly unital at the trivial translation. -/
theorem map_reducedTranslate_one (n : ℕ) : M.map n (reducedTranslate G 1) = 1 :=
  (congrArg (M.map n) (reducedTranslate_one G)).trans (M.map_one n)

/-- The model space of a good index is nonempty. -/
theorem card_pos_of_good_index {n : ℕ}
    (h : ‖canonicalFaithfulTracialState G (1 : ReducedGroupCStar G)
      - normTrace (M.space n) (M.map n 1)‖ < 1 / 2) : 0 < Fintype.card (M.space n) :=
  card_pos_of_norm_sub_normTrace_lt
    (z := canonicalFaithfulTracialState G (1 : ReducedGroupCStar G))
    (canonicalFaithfulTracialState G).map_one h

/-- A good index gives a contractive regular-character model on the test set. -/
theorem nonempty_regularCharacterModel_of_good_index {F : Finset G} {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn1 : ∀ g ∈ F, ∀ k ∈ F,
      ‖M.map n (reducedTranslate G g * reducedTranslate G k)
        - M.map n (reducedTranslate G g) * M.map n (reducedTranslate G k)‖ < ε)
    (hn2 : ∀ g ∈ F,
      ‖canonicalFaithfulTracialState G (reducedTranslate G g)
        - normTrace (M.space n) (M.map n (reducedTranslate G g))‖ < ε)
    (hcard : 0 < Fintype.card (M.space n)) :
    Nonempty (MFTraceRecognition.RegularCharacterModel G F ε fun _ : G ↦ (1 : ℝ)) :=
  ⟨{
    carrier := M.space n
    nonempty := hcard
    map := fun g ↦ M.map n (reducedTranslate G g)
    bounded := fun g _ ↦ norm_map_reducedTranslate_le_one M n g
    multiplicative := fun g hg k hk ↦ norm_map_reducedTranslate_mul_sub_le M (hn1 g hg k hk)
    star_compatible := fun g _ ↦ norm_map_reducedTranslate_inv_sub_le M n g hε
    trace_correct_one := fun _ ↦
      norm_trace_div_sub_one_le hε hcard (map_reducedTranslate_one M n)
    trace_correct_ne := fun g hg hg1 ↦ norm_trace_div_le_of_norm_sub_normTrace_lt
      (canonicalFaithfulTracialState_reducedTranslate_of_ne G hg1) (hn2 g hg) }⟩

end ModelLemmas

/-- **Quasidiagonal canonical trace ⇒ regular-character models on `⊤`.**

The group-side half of the Tikuisis--White--Winter step in
`thm:fixed-radical-membership` (`non_mf_group_notes.tex`, l.1376--1378):
matrix models of the canonical trace of `C⋆_λ(G)`, evaluated at the
translations, are contractive regular-character models on every finite
test set. -/
theorem isModelled_top_of_isQuasidiagonalTrace {G : Type} [Group G]
    (hqd : Quasidiagonal.IsQuasidiagonalTrace
      (fun T : ReducedGroupCStar G ↦ canonicalFaithfulTracialState G T)) :
    Full.TWW.IsModelled (⊤ : Subgroup G) := by
  obtain ⟨M⟩ := hqd
  intro F _ ε hε
  obtain ⟨n, hn1, hn2, hn3⟩ := exists_good_index M F hε
  exact nonempty_regularCharacterModel_of_good_index M hε hn1 hn2 (card_pos_of_good_index M hn3)

end GroupApproximation.Full.TWWCore
