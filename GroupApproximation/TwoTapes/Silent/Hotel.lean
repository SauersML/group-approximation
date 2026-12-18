import GroupApproximation.TwoTapes.Silent.End
import GroupApproximation.TwoTapes.Unseen.Linear
import GroupApproximation.TwoTapes.Unseen.Seen

/-!
# The group of the hotel: no imitation sees the move that turns the coin

That there are groups which are not sofic, not hyperlinear and not MF is a theorem of R. Sauer and E. Schesler, with an
appendix by F. Fournier-Facio (*Higher Brin-Thompson groups are Kazhdan*, arXiv:2610.09524, Theorem 1.4).  Here are
another group and another proof.

`Unseen.PaperGroup e` is the group of the ten moves of the hotel in `Unseen/Words.lean`: the seven programs `f`, `f'`, `ι`, `f_+`,
`f'_+`, `ι_+`, `z_+`, the swaps `σ` and `p₀`, and the switch `x` of the lamp `000…` in room `0`.  The move `c = Unseen.flipSign e`
turns the coin.

* `ManyRooms.unseen`: in every group with 64 rooms, no imitation sees `c`, for either ruler;
* `hotelRooms`: the hotel has the rooms `1, …, n`, for every `n`;
* `hotel_theorem`: `c ≠ 1`, but no imitation of the group of the hotel sees `c`, for either ruler.  So this group is not MF, not
  hyperlinear and not sofic, for the definitions in `Unseen/Seen.lean`, where the imitation may depend on the element that it
  sees;
* `hotel_usual`: the same for the usual definitions.

They hold for every choice of the bijection `β` between the pairs of integers `k, l ≥ 0` and the negative integers, which is given
by `e`.

An imitation is a sequence `φ : Text.Seq G` with `φ.IsOpModel` or `φ.IsModel`, see `Lamps/Text.lean`.  It does not see `g` if the
matrices of `g` tend to `1`, for the same ruler.

The statements about this group are also in `Unseen/Theorem.lean`, with another proof.  Here they follow from `ManyRooms.away`.

**Two switches.**  In `TenLetters.lean` the letter `x` is the switch of a lamp in room `*`.  In this group it is `p₀ x p₀`: the
sequence `0 0 0 …` is `000…` again, so the lamp is `* 000…`.  The seven programs, `σ` and `p₀` are the same moves in both files.
-/

set_option autoImplicit false

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace GroupApproximation.TwoTapes.Silent

noncomputable section

/-! ### No imitation sees `c` -/

/-- If the matrix of `c` stays away from `-1` in every good enough model, then no imitation sees `c`, for the average norm. -/
theorem tendsto_of_away {G : Type} [Group G] {c : G} (A : Lamps.AwayFromMinusOne c) {φ : Text.Seq G} (hφ : φ.IsModel) :
    Tendsto (fun n => mnorm ((φ.map n c : Mat (φ.d n)) - 1)) atTop (𝓝 0) := by
  obtain ⟨F, C, hC, h⟩ := Unseen.linear_hs A
  refine Text.tendsto_zero_of_le (fun n => mnorm_nonneg _) fun ε hε => ?_
  have hC1 : 0 < C + 1 := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ε ^ 2 / (C + 1) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact div_pos (pow_pos hε 2) hC1
  have ht1 : C * t ≤ ε ^ 2 := by
    have h1 : t * (C + 1) = ε ^ 2 := by rw [ht, div_mul_cancel₀ _ hC1.ne']
    linarith
  have hev : ∀ᶠ n in atTop, ∀ a ∈ F, ∀ b ∈ F,
      mnorm ((φ.map n a : Mat (φ.d n)) * (φ.map n b : Mat (φ.d n)) - (φ.map n (a * b) : Mat (φ.d n))) ≤ √t :=
    (eventually_all_finset _).2 fun a _ => (eventually_all_finset _).2 fun b _ =>
      Text.le_of_tendsto_zero (hφ a b) (Real.sqrt_pos.2 ht0)
  filter_upwards [hev] with n hn
  have h1 := h (φ.map n) (t * φ.d n) fun a ha b hb => by
    have h2 := Text.fsq_le_of_mnorm (φ.pos n) (hn a ha b hb)
    rw [Real.sq_sqrt ht0.le, fsq_sub_comm] at h2
    exact h2
  refine Lamps.mnorm_le_of_fsq (φ.pos n) hε.le (h1.trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht1 (Nat.cast_nonneg _)

/-- **No imitation of a group with 64 rooms sees `c`,** for either ruler. -/
theorem ManyRooms.unseen {S G : Type} [Fintype S] [Nonempty S] [Group G] (D : ManyRooms S G 64) :
    (∀ φ : Text.Seq G, φ.IsOpModel → Tendsto (fun n => ‖(φ.map n D.c : Mat (φ.d n)) - 1‖) atTop (𝓝 0)) ∧
      ∀ φ : Text.Seq G, φ.IsModel → Tendsto (fun n => mnorm ((φ.map n D.c : Mat (φ.d n)) - 1)) atTop (𝓝 0) :=
  ⟨fun _ hφ => Unseen.tendsto_of_awayOp D.away.awayOp hφ, fun _ hφ => tendsto_of_away D.away hφ⟩

/-! ### The hotel has the rooms -/

section Hotel

open Equiv Lamps Lamps.SPerm
open Eleven (words)
open Thirteen (swp swp_same swp_sq ofPerm_sq move_sq)
open Unseen (Seven PaperGroup paperMove paperMove_sq closure_paperMove flipSign flipSign_ne_one zero_lamp)

attribute [local instance] Eleven.decSeq

/-- The swap `p₀` carries the switch of the lamp `000…` in room `0` to the switch of the lamp `* 000…`. -/
theorem swap_switch : move (ofPerm (swp words 1)) * switch (false, words.cons (1, words.o)) * move (ofPerm (swp words 1))
    = switch (true, words.cons (1, words.o)) := by
  have h1 : (ofPerm (swp words 1)).perm (false, words.cons (1, words.o)) = (true, words.o) := swp_same words 1 words.o
  have h2 : (true, words.o) = (true, words.cons (1, words.o)) := congrArg (Prod.mk true) zero_lamp.symm
  rw [move_switch_of_pos (ofPerm_sgn _ _), h1, h2, mul_assoc, move_sq (ofPerm_sq (swp_sq words 1)), mul_one]

variable (e : ℕ × ℕ ≃ ℕ)

/-- The ten letters of `TenLetters.lean` as elements of the group of the hotel.  The letter `x` is `p₀ x p₀`. -/
def hotelLetter : Ten.Letter → PaperGroup e
  | .inl i => paperMove e (.inl i)
  | .inr .σ => paperMove e (.inr .σ)
  | .inr .p => paperMove e (.inr .p)
  | .inr .x => paperMove e (.inr .p) * paperMove e (.inr .x) * paperMove e (.inr .p)

theorem hotelLetter_val : ∀ l, (hotelLetter e l : Perm (State (Bool × (ℕ → ℤ)))) = Ten.moves words e l
  | .inl _ => rfl
  | .inr .σ => rfl
  | .inr .p => rfl
  | .inr .x => by
    show (paperMove e (.inr .p) : Perm (State (Bool × (ℕ → ℤ)))) * (paperMove e (.inr .x) : Perm (State (Bool × (ℕ → ℤ))))
      * (paperMove e (.inr .p) : Perm (State (Bool × (ℕ → ℤ)))) = Ten.moves words e (.inr .x)
    exact swap_switch

theorem subtype_hotelLetter : (fun l => (Unseen.hotelGroup words e).subtype (hotelLetter e l)) = Ten.moves words e :=
  funext (hotelLetter_val e)

/-- The relations hold in the group of the hotel, because they hold for the moves. -/
theorem relator_hotelLetter {n : ℕ} (r : Ten.Rule n) : Ten.relator (hotelLetter e) r = 1 :=
  Subtype.ext (((Ten.map_relator (hotelLetter e) (Unseen.hotelGroup words e).subtype r).trans
    (congrArg (fun a => Ten.relator a r) (subtype_hotelLetter e))).trans (Ten.relator_hotel words e r))

/-- The letters generate the group of the hotel. -/
theorem closure_hotelLetter : Subgroup.closure (Set.range (hotelLetter e)) = ⊤ := by
  have h : ∀ l, hotelLetter e l ∈ Subgroup.closure (Set.range (hotelLetter e)) := fun l => Subgroup.subset_closure ⟨l, rfl⟩
  have hx : paperMove e (.inr .x) = hotelLetter e (.inr .p) * hotelLetter e (.inr .x) * hotelLetter e (.inr .p) := by
    show paperMove e (.inr .x) = paperMove e (.inr .p) * (paperMove e (.inr .p) * paperMove e (.inr .x) * paperMove e (.inr .p))
      * paperMove e (.inr .p)
    have h1 := paperMove_sq e (.inr .p)
    simp only [mul_assoc, Ten.mul_cancel_of_sq h1, h1, mul_one]
  rw [eq_top_iff, ← closure_paperMove e, Subgroup.closure_le]
  rintro _ ⟨l, rfl⟩
  match l with
  | .inl i => exact h (.inl i)
  | .inr .σ => exact h (.inr .σ)
  | .inr .p => exact h (.inr .p)
  | .inr .x =>
    show paperMove e (.inr .x) ∈ Subgroup.closure (Set.range (hotelLetter e))
    rw [hx]
    exact mul_mem (mul_mem (h _) (h _)) (h _)

/-- **The hotel has the rooms `1, …, n`,** for every `n`. -/
def hotelRooms (n : ℕ) : ManyRooms Seven (PaperGroup e) n :=
  Ten.manyRooms (a := hotelLetter e) (relator_hotelLetter e) (closure_hotelLetter e)

/-- The element `c` of these rooms is the move that turns the coin. -/
theorem hotelRooms_c (n : ℕ) : (hotelRooms e n).c = flipSign e :=
  Subtype.ext (((Ten.map_signOf (hotelLetter e) (Unseen.hotelGroup words e).subtype).trans
    (congrArg Ten.signOf (subtype_hotelLetter e))).trans (Ten.sign_hotel words e))

/-! ### The theorem -/

/-- No imitation of the group of the hotel sees the move that turns the coin, for either ruler. -/
theorem hotel_unseen :
    (∀ φ : Text.Seq (PaperGroup e), φ.IsOpModel →
        Tendsto (fun n => ‖(φ.map n (flipSign e) : Mat (φ.d n)) - 1‖) atTop (𝓝 0)) ∧
      ∀ φ : Text.Seq (PaperGroup e), φ.IsModel →
        Tendsto (fun n => mnorm ((φ.map n (flipSign e) : Mat (φ.d n)) - 1)) atTop (𝓝 0) := by
  have h := (hotelRooms e 64).unseen
  rwa [hotelRooms_c] at h

/-- **The theorem.**  Let `G` be the group of the hotel, and let `c` be the move that turns the coin.  Then `c ≠ 1`, but no
imitation of `G` sees `c`, for either ruler.  So `G` is not MF, not hyperlinear and not sofic. -/
theorem hotel_theorem : flipSign e ≠ 1 ∧
    ((∀ φ : Text.Seq (PaperGroup e), φ.IsOpModel →
        Tendsto (fun n => ‖(φ.map n (flipSign e) : Mat (φ.d n)) - 1‖) atTop (𝓝 0)) ∧
      ∀ φ : Text.Seq (PaperGroup e), φ.IsModel →
        Tendsto (fun n => mnorm ((φ.map n (flipSign e) : Mat (φ.d n)) - 1)) atTop (𝓝 0)) ∧
    ¬ Unseen.Paper.MF (PaperGroup e) ∧ ¬ Unseen.Paper.Hyperlinear (PaperGroup e) ∧ ¬ Unseen.Paper.Sofic (PaperGroup e) :=
  ⟨flipSign_ne_one e, hotel_unseen e, Unseen.Paper.not_mf (flipSign_ne_one e) (hotel_unseen e).1,
    Unseen.Paper.not_hyperlinear (flipSign_ne_one e) (hotel_unseen e).2,
    Unseen.Paper.not_sofic (flipSign_ne_one e) (hotel_unseen e).2⟩

/-- **The same for the usual definitions.** -/
theorem hotel_usual : ¬ IsCDEOperatorMF (PaperGroup e) ∧ (∀ δ : ℝ, 0 < δ → ¬ IsHyperlinearWeak (PaperGroup e) δ) ∧
    ∀ δ : ℝ, 0 < δ → ¬ IsSoficWeak (PaperGroup e) δ :=
  ⟨fun h => (hotel_theorem e).2.2.1 (Unseen.Paper.MF.of_text (Text.MF.of_isCDEOperatorMF h)),
    fun _ hδ h => (hotel_theorem e).2.2.2.1 (Unseen.Paper.Hyperlinear.of_text (Text.Hyperlinear.of_isHyperlinearWeak hδ h)),
    fun _ hδ h => (hotel_theorem e).2.2.2.2 (Unseen.Paper.Sofic.of_text (Text.Sofic.of_isSoficWeak hδ h))⟩

end Hotel

end

end GroupApproximation.TwoTapes.Silent
