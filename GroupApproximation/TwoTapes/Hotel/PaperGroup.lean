import GroupApproximation.TwoTapes.Hotel.Counting
import GroupApproximation.TwoTapes.Hotel.End
import GroupApproximation.TwoTapes.Hotel.WarmUp
import GroupApproximation.TwoTapes.Hotel.Words
import GroupApproximation.TwoTapes.Lamps.FinitePart
import GroupApproximation.TwoTapes.Lamps.Text
import GroupApproximation.TwoTapes.Lamps.TwoGenerators

/-!
# The theorem of the text, for the group of the text

This is the file to open first.  It joins the parts: the definitions as they are printed, the group `G` of
Section 1, and the theorem that `G` is not sofic, not hyperlinear and not MF (`paperGroup_theorem`).  No theorem
here has an unproved assumption.

All names are in the namespace `GroupApproximation.TwoTapes`, and the files in the folder with this name.  The
room `k + 1` of the text has the number `k` in Lean.

## What is said

| in the text | in Lean | file |
|---|---|---|
| the length of a matrix, `abs m` | `mnorm`, `Text.mnorm_eq` | `Lists`, here |
| a model; a strict model | `Text.Seq.IsModel`; `Text.Seq.IsOpModel` | `Lamps/Text` |
| hyperlinear, sofic, MF (Detail B) | `Text.Hyperlinear`, `Text.Sofic`, `Text.MF` | `Lamps/Text` |
| the same three, written out | `Text.hyperlinear_iff`, `Text.sofic_iff`, `Text.mf_iff` | here |
| `G` has none of the three properties | `Thirteen.paperGroup_theorem` | here |
| the same for the definitions of the repository | `Thirteen.paperGroup_not_approximable` | here |
| `G` has no model with `c = -1` throughout | `Thirteen.paperGroup_no_model` | here |
| companion text: `G` in a group with two generators | `Thirteen.paperGroup_two_generators` | here |
| companion text: a finitely presented example | `Thirteen.paperGroup_finitely_presented` | here |

## The group

| in the text | in Lean | file |
|---|---|---|
| infinite sequences of positive integers, `kt` | `Thirteen.words`, `Thirteen.push` | `Hotel/Words` |
| a state: a finite set of lit lamps, and a sign | `Lamps.State` | `Lamps/Signed` |
| what a program or a swap does to a state | `Lamps.move_apply` | `Lamps/Signed` |
| what `x` and `c` do to a state | `Lamps.switch_apply`, `Lamps.central_apply` | `Lamps/Signed` |
| `σ` swaps `0t` and `t` | `Thirteen.swapHalves_false`, `Thirteen.swapHalves_true` | `Hotel/Thirteen` |
| `p_k` swaps `0t` and `kt` | `Thirteen.swp_zero`, `Thirteen.swp_same` | `Hotel/Thirteen` |
| the copies `b_k`, `b_∞` and `b_ev` of a program | `Lamps.Letters.part` | `Lamps/Programs` |
| (1), (2) | `Thirteen.run_copy`, `Thirteen.swp_comm` | `Hotel/Thirteen` |
| (3), (4), for every group as in `Hotel` | `Hotel.x_comm`, `Hotel.check_sw`, `Hotel.check_comm_sw` | `Hotel/Rooms` |
| (5): `c` commutes with all moves, and `c ≠ 1` | `Thirteen.c_central`, `Thirteen.hotel_c_ne_one` | `Hotel/Thirteen` |
| (5): `c² = 1`, for every group as in `Hotel` | `Hotel.c_sq` | `Hotel/Rooms` |
| the ten programs of Detail A | `Thirteen.five`, `Thirteen.ten` | `Hotel/Ten` |
| the example `2p ∘ 2q` of Detail A | `Thirteen.pairing_spec` | `Hotel/Words` |
| `A` contains the swap `W_ij` of any two rooms | `Thirteen.swap_mem'` | `Hotel/Ten` |
| `A` contains `b_k` for `b ∈ A`, and `s_∞` for `s ∈ S` | `Thirteen.room_mem`, `Thirteen.all_mem` | `Hotel/Ten` |
| the group `G` | `Thirteen.PaperGroup` | `Hotel/Words` |
| its thirteen moves | `Thirteen.paperMove`, `Thirteen.closure_paperMove` | here |
| all that the proofs use about `G`, as conditions | the structure `Hotel` | `Hotel/Rooms` |
| `G` satisfies them | `Thirteen.paperHotel` | `Hotel/Words` |
| the warm-up, no errors | `Thirteen.paperGroup_warm_up` | here |

## The proofs

| in the text | in Lean | file |
|---|---|---|
| Copies are free, for a strict model | `Hotel.op_copies_free` | `Hotel/CopiesModels` |
| Copies are free, for lists in every model | `Hotel.late_copies_free` | `Hotel/Copies` |
| First proof: counting quiet matrices | `Hotel.awayOp` | `Hotel/Counting` |
| its count, from the four steps | `Hotel.counting` | `Hotel/Counting` |
| its Step 1 | `Hotel.exists_room` | `Hotel/Counting` |
| its Step 2 | `Hotel.op_perp`, `Hotel.op_double` | `Hotel/CountDouble` |
| its Steps 3 and 4 | `Hotel.op_doubled_quiet`, `Hotel.op_look` | `Hotel/CountQuiet` |
| `G` is not MF, by this proof | `Thirteen.paperGroup_not_mf_by_counting` | here |
| Pieces, Detail C, for full symmetric lists | `exists_orth` | `OrthRep` |
| Filling up | `Hotel.esq_fill_le`, `Hotel.lnorm_fill_sub_le` | `Hotel/Fill` |
| The score: (a), (b), for lists of pieces | `sc_lconj`, `sc_recip` | `Reciprocity` |
| The score: (c), for equal weights | `Hotel.avg_le_sc_lavg`, `Hotel.sc_lavg_le_avg` | `Hotel/View` |
| The score: (d), (e) | `Hotel.sc_lip'`, `Hotel.finely_cut_le` | `Hotel/Notice` |
| Detail D | `score_lip` | `Lipschitz` |
| Hidden switches are noticed | `Hotel.notice` | `Hotel/Notice` |
| its Step 1 | `Hotel.five_eighths_le` | `Hotel/Paths` |
| its Step 2 | `Hotel.hidden_sub_cutList_le`, `Hotel.cutList_fine` | `Hotel/Notice` |
| A list that no quiet list beats | `Hotel.exists_unbeaten`, `Hotel.exists_quiet_winner` | `Hotel/Winner` |
| The view is quiet: the estimate | `Hotel.HotelRooms.esq_view_le` | `Hotel/Painting` |
| The view is quiet, so it does not beat `X` | `Hotel.HotelRooms.exists_winner_view` | `Hotel/Winner` |
| The view is finer: the score in the average room | `Hotel.HotelRooms.painting_end` | `Hotel/Painting` |
| The end of the proof | `Hotel.away` | `Hotel/End` |
| Detail B: the cut, with `c` near `-1` | `Lamps.Cut.exists_model` | `Lamps/Corner` |
| the same for strict models | `Lamps.Cut.exists_model_op` | `Lamps/CornerOp` |

## Where Lean goes another way

* *Copies are free.*  The text carries the errors `o(1)` through the proof.  Lean proves the statement for
  actions without errors, and then a limit gives it for all good enough models (`Hotel/Copies`, `Transfer`).
* *A list that no quiet list beats.*  The argument is that of the text.  But Lean speaks of lists up to
  rotation, as points of a compact convex set (`CovSet`), and "who beats `X` also beats all quiet lists near
  `X`" comes from the semicontinuity of the score and not from (d).
* *Detail D.*  In place of a speed, Lean divides the segment into many short steps.
* *Detail B.*  After the cut the text has `c = -1`.  Lean has `c` near `-1`, which is enough, since `Hotel.away` and
  `Hotel.awayOp` keep it away from `-1`.
* The errors `o(1)` are explicit numbers in Lean, and some constants differ a little: in "The view is quiet" Lean has
  `50` where the text has `36 + o(1)`.  The numbers `η = 10⁻⁶` and `N = 100`, and `n ≥ 100 K / η`, are those of
  the text.
* The score `sc` is `d` times the score of the text.  So `d / 2` is written where the text has `1/2`.

## The usual definitions

The text shows in Detail B that the usual definitions of the three properties give at least what is written here.
This step is proved in `Lamps/Usual`, and `Thirteen.paperGroup_usual` in `Hotel/Usual` is the theorem for the usual
definitions.  `Thirteen.paperGroup_not_approximable` is for the definitions of this repository, by a direct proof.  See
also `isSofic_iff_weak_quarter` (`Sofic/SoficAmplification`) and `isCDEOperatorMF_iff_isOperatorMF`
(`Sofic/CDEOperatorMF`).
-/

namespace GroupApproximation.TwoTapes.Text

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

/-! ### The definitions, as they are printed -/

/-- The length of a `d × d` matrix: the root of the sum of all `|entry|²`, divided by `d`. -/
theorem mnorm_eq {d : ℕ} (m : Matrix (Fin d) (Fin d) ℂ) : mnorm m = √((∑ a, ∑ b, ‖m a b‖ ^ 2) / d) := rfl

variable {G : Type} [Group G]

/-- A group is hyperlinear if there are unitary matrices `u n g` of some sizes `d n` such that `g ↦ u n g` respects
products better and better, and for no `g ≠ 1` they tend to `1`. -/
theorem hyperlinear_iff : Hyperlinear G ↔
    ∃ (d : ℕ → ℕ) (u : ∀ n, G → unitaryGroup (Fin (d n)) ℂ), (∀ n, 0 < d n) ∧
      (∀ g k, Tendsto (fun n => mnorm ((u n g).1 * (u n k).1 - (u n (g * k)).1)) atTop (𝓝 0)) ∧
      ∀ g, g ≠ 1 → ¬ Tendsto (fun n => mnorm ((u n g).1 - 1)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨φ, h1, h2⟩
    exact ⟨φ.d, φ.map, φ.pos, h1, h2⟩
  · rintro ⟨d, u, h0, h1, h2⟩
    exact ⟨⟨d, h0, u⟩, h1, h2⟩

/-- It is sofic if, moreover, all these matrices are permutation matrices. -/
theorem sofic_iff : Sofic G ↔
    ∃ (d : ℕ → ℕ) (u : ∀ n, G → unitaryGroup (Fin (d n)) ℂ), (∀ n, 0 < d n) ∧
      (∀ g k, Tendsto (fun n => mnorm ((u n g).1 * (u n k).1 - (u n (g * k)).1)) atTop (𝓝 0)) ∧
      (∀ n g, ∃ π : Equiv.Perm (Fin (d n)), (u n g).1 = π.permMatrix ℂ) ∧
      ∀ g, g ≠ 1 → ¬ Tendsto (fun n => mnorm ((u n g).1 - 1)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨φ, h1, h2, h3⟩
    exact ⟨φ.d, φ.map, φ.pos, h1, h2, h3⟩
  · rintro ⟨d, u, h0, h1, h2, h3⟩
    exact ⟨⟨d, h0, u⟩, h1, h2, h3⟩

/-- For MF the errors are measured in the operator norm `‖m‖`, the largest factor by which `m` stretches a
vector. -/
theorem mf_iff : MF G ↔
    ∃ (d : ℕ → ℕ) (u : ∀ n, G → unitaryGroup (Fin (d n)) ℂ), (∀ n, 0 < d n) ∧
      (∀ g k, Tendsto (fun n => ‖(u n g).1 * (u n k).1 - (u n (g * k)).1‖) atTop (𝓝 0)) ∧
      ∀ g, g ≠ 1 → ¬ Tendsto (fun n => ‖(u n g).1 - 1‖) atTop (𝓝 0) := by
  constructor
  · rintro ⟨φ, h1, h2⟩
    exact ⟨φ.d, φ.map, φ.pos, h1, h2⟩
  · rintro ⟨d, u, h0, h1, h2⟩
    exact ⟨⟨d, h0, u⟩, h1, h2⟩

/-! ### The three properties pass to subgroups -/

variable {H : Type} [Group H]

/-- Restrict the matrices to a subgroup. -/
def Seq.comp (φ : Seq H) (ι : G →* H) : Seq G := ⟨φ.d, φ.pos, fun n g => φ.map n (ι g)⟩

theorem Seq.IsModel.comp {φ : Seq H} (h : φ.IsModel) (ι : G →* H) : (φ.comp ι).IsModel := fun g k => by
  have h1 := h (ι g) (ι k)
  rw [← ι.map_mul] at h1
  exact h1

theorem Seq.IsOpModel.comp {φ : Seq H} (h : φ.IsOpModel) (ι : G →* H) : (φ.comp ι).IsOpModel := fun g k => by
  have h1 := h (ι g) (ι k)
  rw [← ι.map_mul] at h1
  exact h1

theorem ne_one_of_injective {ι : G →* H} (hι : Function.Injective ι) {g : G} (hg : g ≠ 1) : ι g ≠ 1 :=
  fun h => hg (hι (h.trans ι.map_one.symm))

theorem Hyperlinear.of_injective (h : Hyperlinear H) {ι : G →* H} (hι : Function.Injective ι) : Hyperlinear G := by
  obtain ⟨φ, h1, h2⟩ := h
  exact ⟨φ.comp ι, h1.comp ι, fun g hg => h2 (ι g) (ne_one_of_injective hι hg)⟩

theorem Sofic.of_injective (h : Sofic H) {ι : G →* H} (hι : Function.Injective ι) : Sofic G := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  exact ⟨φ.comp ι, h1.comp ι, fun n g => h2 n (ι g), fun g hg => h3 (ι g) (ne_one_of_injective hι hg)⟩

theorem MF.of_injective (h : MF H) {ι : G →* H} (hι : Function.Injective ι) : MF G := by
  obtain ⟨φ, h1, h2⟩ := h
  exact ⟨φ.comp ι, h1.comp ι, fun g hg => h2 (ι g) (ne_one_of_injective hι hg)⟩

end GroupApproximation.TwoTapes.Text

namespace GroupApproximation.TwoTapes.Thirteen

attribute [local instance] Classical.decEq

/-! ### The group of the text -/

/-- The thirteen moves, as elements of `G`: the ten programs, `σ`, `p₁` and `x`. -/
noncomputable def paperMove (i : (Bool × Five) ⊕ Extra) : PaperGroup :=
  ⟨thirteen words pairing i, thirteen_mem words pairing i⟩

/-- Each of the thirteen moves undoes itself. -/
theorem paperMove_sq (i : (Bool × Five) ⊕ Extra) : paperMove i * paperMove i = 1 :=
  Subtype.ext (thirteen_sq words pairing i)

/-- The thirteen moves generate `G`. -/
theorem closure_paperMove : Subgroup.closure (Set.range paperMove) = ⊤ := closure_thirteen words pairing

/-- **The warm-up.**  If matrices of one size multiply exactly as the elements of `G` do, then `c` goes to `1`. -/
theorem paperGroup_warm_up {d : ℕ} (f : PaperGroup →* Matrix (Fin d) (Fin d) ℂ) : f paperHotel.c = 1 :=
  paperHotel.map_c_eq_one ℂ f

/-! ### The theorem -/

/-- In every good enough model of `G` the matrix of `c` keeps a fixed distance from `-1`. -/
theorem paperGroup_away : Lamps.AwayFromMinusOne paperHotel.c := paperHotel.away

/-- **`G` has no model with `c = -1` throughout.** -/
theorem paperGroup_no_model : ¬ ∃ φ : Text.Seq PaperGroup, φ.IsModel ∧
    ∀ n, (φ.map n paperHotel.c : Mat (φ.d n)) = -1 := by
  rintro ⟨φ, h1, h2⟩
  exact Text.no_model paperGroup_away h1 h2

/-- The group `G` of the text is not sofic, not hyperlinear and not MF, in the sense of the repository. -/
theorem paperGroup_not_approximable :
    ¬ IsSofic PaperGroup ∧ ¬ IsHyperlinear PaperGroup ∧ ¬ IsOperatorMF PaperGroup := by
  obtain ⟨h1, h2, h3⟩ := paperHotel.not_approximable paperHotel_c_ne_one
  exact ⟨h2, h1, h3⟩

/-- The same for the definitions of the text, by sequences of matrices.  For a countable group, which `G` is, the
property in the sense of the repository gives the one in the sense of the text.  This is not proved in this file, and
both are excluded separately. -/
theorem paperGroup_text : ¬ Text.Sofic PaperGroup ∧ ¬ Text.Hyperlinear PaperGroup ∧ ¬ Text.MF PaperGroup :=
  ⟨Text.not_sofic paperGroup_away paperHotel_c_ne_one, Text.not_hyperlinear paperGroup_away paperHotel_c_ne_one,
    Text.not_mf paperGroup_away.awayOp paperHotel_c_ne_one⟩

/-- **The first proof of the text**: `G` is not MF, by counting quiet matrices.  (`paperGroup_text` has it from the
second proof, which weighs them.) -/
theorem paperGroup_not_mf_by_counting : ¬ Text.MF PaperGroup :=
  Text.not_mf (paperHotel.awayOp ⟨(false, Five.z)⟩) paperHotel_c_ne_one

/-- **The theorem of the text.**  The group `G`, generated by thirteen moves each of which undoes itself, is not
sofic, not hyperlinear and not MF. -/
theorem paperGroup_theorem :
    (∃ m : Fin 13 → PaperGroup, (∀ i, m i * m i = 1) ∧ Subgroup.closure (Set.range m) = ⊤) ∧
      ¬ Text.Sofic PaperGroup ∧ ¬ Text.Hyperlinear PaperGroup ∧ ¬ Text.MF PaperGroup := by
  refine ⟨⟨paperMove ∘ (Fintype.equivFinOfCardEq card_thirteen).symm, fun i => paperMove_sq _, ?_⟩,
    paperGroup_text⟩
  rw [(Fintype.equivFinOfCardEq card_thirteen).symm.surjective.range_comp paperMove]
  exact closure_paperMove

/-! ### Two generators, or finitely many relations -/

/-- **Two generators.**  `G` is a subgroup of a group with two generators, and this group is not sofic, not
hyperlinear and not MF either. -/
theorem paperGroup_two_generators : ∃ (H : Type) (_ : Group H) (ι : PaperGroup →* H) (a b : H),
    Function.Injective ι ∧ Subgroup.closure {a, b} = ⊤ ∧
      ¬ Text.Sofic H ∧ ¬ Text.Hyperlinear H ∧ ¬ Text.MF H := by
  obtain ⟨H, _, ι, a, b, hι, hab⟩ := Lamps.exists_two_generator PaperGroup
  obtain ⟨h1, h2, h3⟩ := paperGroup_text
  exact ⟨H, inferInstance, ι, a, b, hι, hab, fun h => h1 (h.of_injective hι), fun h => h2 (h.of_injective hι),
    fun h => h3 (h.of_injective hι)⟩

/-- **Finitely many relations.**  Finitely many products of `G` give a finitely presented group that is not sofic,
not hyperlinear and not MF. -/
theorem paperGroup_finitely_presented : ∃ (T : Type) (_ : Group T), Group.IsFinitelyPresented T ∧
    ¬ Text.Sofic T ∧ ¬ Text.Hyperlinear T ∧ ¬ Text.MF T := by
  obtain ⟨T, _, c, hT, A, hc⟩ := paperGroup_away.exists_finitely_presented paperHotel_c_ne_one
  exact ⟨T, inferInstance, hT, Text.not_sofic A hc, Text.not_hyperlinear A hc, Text.not_mf A.awayOp hc⟩

end GroupApproximation.TwoTapes.Thirteen
