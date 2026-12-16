import GroupApproximation.TwoTapes.Hide
import GroupApproximation.TwoTapes.Lamps.Leave

/-!
# Step 1: the test list does not beat the mixture

The proof of `TwoTapes.hide`, for the data `LampRooms`.  Average the winner of `pick_side` over the rooms.
Each room is invisible to the test list without that room, which is close to a good list of the other half.
-/

namespace GroupApproximation.TwoTapes.Lamps

open Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

variable {d m : ℕ} {ε : ℝ}

/-- One room: drop it from the test list, go back to its own coordinates, and compare with a good
list of the other half. -/
theorem sc_room_le (R : LampRooms d m ε) (hm : 2 ≤ m) {s : Bool} {ι : Type} [Fintype ι]
    {x : ι → Mat d} {a : ι → ℝ} (hx : IsOrth x a) (hxG : Good (R.gen s) R.α x)
    (hwin : ∀ (μ : Type) [Fintype μ] (D : μ → Mat d), Good (R.gen (!s)) R.α D →
      sc x a (cov D) ≤ d / 2) (j : Fin m) :
    sc (lconj (R.p s j) x) a (cov (testList (lavg fun k => lconj (R.p s k) x) (R.B s)))
      ≤ d / 2 + d * (6 * √(2 / m) + 2 * ε) := by
  have hX : ∀ k, Full (lconj (R.p s k) x) := fun k => hx.full.lconj _
  have hcard : 1 < Fintype.card (Fin m) := by rw [Fintype.card_fin]; omega
  haveI : Nonempty (Fin m) := ⟨j⟩
  haveI : Nonempty {k : Fin m // k ≠ j} := by
    obtain ⟨k, hk⟩ := Fintype.exists_ne_of_one_lt_card hcard j
    exact ⟨⟨k, hk⟩⟩
  have hYf : Full (lavg fun k : {k : Fin m // k ≠ j} => lconj (R.p s k) x) :=
    Full.lavg fun k => hX k.1
  have hYs : LSym (lavg fun k : {k : Fin m // k ≠ j} => lconj (R.p s k) x) :=
    LSym.lavg fun k => hxG.1.lconj _
  -- drop the room
  have h1 := sc_lip (hx.lconj (R.p s j)) ((Full.lavg hX).testList (R.B s))
    ((full_drop hX j hcard).testList (R.B s))
  have h2 := drop_close hX (R.B s) j hcard
  have h3 : cov (testList (wcat (dropAmp j) fun k => lconj (R.p s k) x) (R.B s))
      = cov (testList (lavg fun k : {k : Fin m // k ≠ j} => lconj (R.p s k) x) (R.B s)) :=
    cov_testList_congr (cov_drop (fun k => lconj (R.p s k) x) j) (R.B s)
  -- go back to the coordinates of the room
  obtain ⟨μ, iμ, E, D, hE, hD, hED⟩ := R.leave s x hxG j
  obtain ⟨ν, iν, w, c, hw, hwY⟩ := exists_orth (hYs.testList (R.B s)) (hYf.testList (R.B s))
  have h4 : sc (lconj (R.p s j) x) a
      (cov (testList (lavg fun k : {k : Fin m // k ≠ j} => lconj (R.p s k) x) (R.B s)))
        = sc x a (cov E) := by
    have h5 := sc_lconj (hx.lconj (R.p s j)) hw (R.p s j)⁻¹
    rw [lconj_inv_lconj, cov_lconj_congr _ hwY, hwY] at h5
    rw [hE]
    exact h5.symm
  -- compare with the good list of the other half
  have hEf : Full E := by
    have h5 := (hYf.testList (R.B s)).lconj (R.p s j)⁻¹
    exact ⟨(gramR_congr hE).trans h5.1, (gramL_congr hE).trans h5.2⟩
  have h6 := sc_lip hx hEf hD.2.1
  have h7 := hwin μ D hD
  have hd : (0 : ℝ) ≤ 2 * d := mul_nonneg zero_le_two (Nat.cast_nonneg d)
  have h8 := mul_le_mul_of_nonneg_left h2 hd
  have h9 := mul_le_mul_of_nonneg_left hED hd
  rw [h3, h4] at h1
  rw [Fintype.card_fin] at h8
  linarith

/-- The mixture `v` of the rooms nearly commutes with `H`, and the test list does not beat it. -/
theorem hide (R : LampRooms d m ε) (hm : 2 ≤ m) :
    ∃ s : Bool, ∃ (ι : Type) (_ : Fintype ι) (v : ι → Mat d) (a : ι → ℝ), IsOrth v a ∧
      ∑ i, fsq ((R.H s : Mat d) * v i - v i * (R.H s : Mat d)) ≤ ε ^ 2 * d ∧
      sc v a (cov (testList v (R.B s))) ≤ d / 2 + d * (6 * √(2 / m) + 2 * ε) := by
  obtain ⟨s, ι, iι, x, a, hx, hxG, hwin⟩ := pick_side R.gen R.hα
  have j₀ : Fin m := ⟨0, by omega⟩
  haveI : Nonempty (Fin m) := ⟨j₀⟩
  have hX : ∀ k, IsOrth (lconj (R.p s k) x) a := fun k => hx.lconj _
  have hYs : LSym (lavg fun k => lconj (R.p s k) x) := LSym.lavg fun k => hxG.1.lconj _
  have hYf : Full (lavg fun k => lconj (R.p s k) x) := Full.lavg fun k => (hX k).full
  have hε : 0 ≤ ε := (lnorm_nonneg _).trans (R.commH s x hxG j₀)
  obtain ⟨ν, iν, v, b, hv, hvY⟩ := exists_orth hYs hYf
  obtain ⟨τ, iτ, w, c, hw, hwY⟩ := exists_orth (hYs.testList (R.B s)) (hYf.testList (R.B s))
  refine ⟨s, ν, iν, v, b, hv, ?_, ?_⟩
  · exact sum_comm_le hvY _ (lnorm_comm_lavg_le _ hε fun k => R.commH s x hxG k)
  · rw [cov_testList_congr hvY (R.B s), ← hwY]
    refine sc_lavg_le hX hv hvY hw fun k => ?_
    rw [hwY]
    exact sc_room_le R hm hx hxG (fun μ _ D hD => hwin D hD) k

end

end GroupApproximation.TwoTapes.Lamps
