import GroupApproximation.TwoTapes.Silent.Room
import GroupApproximation.TwoTapes.Unseen.Worst

/-!
# One room is silent: no matrices see the sign

`LampHotel S G` is a corridor with a lamp in room `0` and a move that carries the whole hotel to room `1`.

`LampHotel.awayOp`: in a group with such a hotel, no unitary matrices that respect enough products well enough in the
operator norm have a matrix near `-1` for the sign `c`.  `LampHotel.not_mf`: so the group is not MF if `c ≠ 1`.

The proof.  Among the lists of matrices of length `1` that the programs hardly move, take one with nearly the least weight.
The average `Λ` of `Room.lean` makes it a list `Y` that room `1` hardly moves at all.  The lamp `x` turns `Y` into a second list,
the move `h` tells the two apart, and room `1` hardly moves the second one either.  The two together have twice the size at the
same weight.  Then `m⁻¹` carries them back to the whole hotel: a list with half the least weight, and that cannot be.  This last
part is `no_twice`, here for one room.
-/

set_option autoImplicit false

open Filter Matrix Topology
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace GroupApproximation.TwoTapes.Silent

open Hotel Unseen Labels

set_option linter.unusedSectionVars false

/-- The noise of an image, for one family by the noise for another one, in every good enough model. -/
theorem energy_act_le {G σ : Type} [Group G] [Fintype σ] (T : Approx G) (u u' : σ → G) (a : MonoidAlgebra ℝ G) {r : ℝ}
    (hr : 0 ≤ r)
    (h : ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
      (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v, Lamps.en u' Φ (Φ a v) ≤ r ^ 2 * Lamps.en u Φ v)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in T.F, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
      energy (Lamps.fam M u') (act M.2 Z a) ≤ r * energy (Lamps.fam M u) Z + ε := by
  filter_upwards [T.of_exact u (Lamps.fdisp u' a) hr
    (fun H _ _ Φ hΦ v => by rw [Lamps.en_eq]; exact h H Φ hΦ v) (half_pos hε),
    T.energy_act u' a (half_pos hε)] with M h1 h2 ι _ Z hZ
  have h3 := lnorm_le_add (edisp (Lamps.fam M u') (act M.2 Z a)) (lcat fun x => act M.2 Z (Lamps.fdisp u' a x))
  rw [energy_eq]
  linarith [h1 ι Z hZ, h2 ι Z hZ]

/-- A corridor of rooms, a lamp `x` in room `0` and a move `h` that notices it, the move `m` that carries the whole hotel to
room `1`, and the sign `c`. -/
structure LampHotel (S G : Type) [Group G] extends Corridor S G where
  /-- a move that notices the lamp `x` -/
  h : G
  /-- the switch of the lamp -/
  x : G
  /-- it carries the whole hotel to room `1` -/
  m : G
  /-- the change of the sign -/
  c : G
  h_mem : h ∈ Subgroup.closure (Set.range s)
  h_sq : h * h = 1
  /-- room `1` is not room `0` -/
  room_comm_x : ∀ t, Commute (corr t * (τ * corr t * τ⁻¹)) x
  room_comm_h : ∀ t, Commute (corr t * (τ * corr t * τ⁻¹)) h
  /-- the lamp is noticed -/
  notice : h * x = c * (x * h)
  /-- from the whole hotel to room `1` -/
  carry : ∀ t, m * s t = corr t * (τ * corr t * τ⁻¹) * m
  c_sq : c * c = 1
  c_comm : ∀ g, Commute c g

namespace LampHotel

variable {S G : Type} [Fintype S] [Group G]

/-- **In a good enough model for the operator norm, the matrix of `c` is not near `-1`.** -/
theorem awayOp (R : LampHotel S G) (hS : Nonempty S) : Lamps.AwayOp R.c := by
  -- the average that makes room `1` silent
  obtain ⟨Λ, hΛ, ⟨C, hC, hnear⟩, hsilent⟩ := R.exists_silent hS (η := (1 / 2) ^ 2) (by norm_num)
  obtain ⟨C', hC', hctl⟩ := Lamps.exists_ctl R.h_mem
  -- how quiet the lists are, and how good the model
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 / (200 * (C + C' + 1)) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have haC : (C + C' + 1) * a = 1 / 200 := by
    have h1 : C + C' + 1 ≠ 0 := by positivity
    rw [ha]
    field_simp
  have hCa : C * a ≤ 1 / 200 := by
    have h1 : 0 ≤ C' * a := mul_nonneg hC' ha0.le
    linarith
  have hCa' : C' * a ≤ 1 / 200 := by
    have h1 : 0 ≤ C * a := mul_nonneg hC ha0.le
    linarith
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = a ^ 2 := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; positivity
  have hsqrt : √l = a := by rw [hl, Real.sqrt_sq ha0.le]
  obtain ⟨ε, hε0, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ a / 20 ∧ ε ≤ 1 / 400 :=
    ⟨min (a / 20) (1 / 400), lt_min (by positivity) (by norm_num), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨κ, hκ0, hκ1, hκl⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 300 ∧ 34 * Fintype.card S * κ ≤ l := by
    have hc : (0 : ℝ) < 34 * Fintype.card S + 1 := by positivity
    have h1 := (le_div_iff₀ hc).1 (min_le_right (1 / 300 : ℝ) (l / (34 * Fintype.card S + 1)))
    have h3 : (0 : ℝ) < min (1 / 300) (l / (34 * Fintype.card S + 1)) := lt_min (by norm_num) (div_pos hl0 hc)
    exact ⟨_, h3, min_le_left _ _, by linarith⟩
  have hκ8 : 0 < κ / 8 := by positivity
  refine awayOp_of_lateOp R.c_sq (fun g => (R.c_comm g).eq) hκ8 ?_
  -- what holds in a good model
  have e1 := (eventually_all (ι := S)).2 fun t =>
    lateOp_eq (show R.room t * R.x = R.x * R.room t from (R.room_comm_x t).eq) hκ8
  have e2 := (eventually_all (ι := S)).2 fun t =>
    lateOp_eq (show R.room t * R.h = R.h * R.room t from (R.room_comm_h t).eq) hκ8
  have e3 := (eventually_all (ι := S)).2 fun t =>
    lateOp_eq (show R.s t * R.m⁻¹ = R.m⁻¹ * R.room t from
      mul_inv_eq_of_eq_mul (by rw [mul_assoc, eq_inv_mul_iff_mul_eq]; exact R.carry t)) hκ8
  filter_upwards [energy_act_le (allLists G) R.s R.room Λ (by norm_num) hsilent hε0, (allLists G).near_le hC hnear hε0,
    (allLists G).ctl hC' hctl hε0, exists_check R.h_sq hκ8, lateOp_mul R.h R.x hκ8, lateOp_mul R.c (R.x * R.h) hκ8,
    lateOp_mul R.x R.h hκ8, e1, e2, e3] with M h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hd hc
  obtain ⟨w, hw, hwh⟩ := h4
  have henergy : ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), esq (Lamps.fam M R.s) Z ≤ l →
      energy (Lamps.fam M R.s) Z ≤ a := fun ι _ Z hZ => by
    rw [← hsqrt]
    exact Real.sqrt_le_sqrt hZ
  refine no_twice hd Nat.one_pos (s := Lamps.fam M R.s) (r := fun _ : Fin 1 => Lamps.fam M R.room)
    (Λ := fun _ => avgLin M.2 Λ) (x := M.2 R.x) (w := w) (y := fun _ => M.2 R.m⁻¹) hl0 hκ0.le hκ1 hκl hw
    ?_ (fun _ t => ?_) (fun _ t => ?_) (fun _ t => ?_) (fun _ ι _ Z W hW hZ => ?_) (fun _ ι _ Z => ?_)
    (fun ι _ Z hZ hsZ => ?_) (fun _ ι _ Z hZ hsZ => ?_) fun ι _ Z hZ hsZ => ?_
  · -- the move `h` notices the switch
    have h11 := norm_notice_le (M.2 R.h) (M.2 R.x) (M.2 R.c) (M.2 (R.h * R.x) : Mat M.1) (M.2 (R.x * R.h) : Mat M.1)
    have h12 := norm_anticomm_le (M.2 R.x) (w : Mat M.1) (M.2 R.h : Mat M.1)
    rw [← R.notice] at h6
    linarith
  · -- room `1` commutes with the switch
    exact (h8 t).trans (by linarith)
  · -- and with the check
    have h11 := norm_comm_le (M.2 (R.room t)) (w : Mat M.1) (M.2 R.h : Mat M.1)
    have h12 : ‖(M.2 (R.room t) : Mat M.1) * (M.2 R.h : Mat M.1) - (M.2 R.h : Mat M.1) * (M.2 (R.room t) : Mat M.1)‖
        ≤ κ / 8 := h9 t
    exact h11.trans (by linarith)
  · -- the way from room `1` to the whole hotel
    exact (h10 t).trans (by linarith)
  · have h11 := honest_act hΛ M.2 (fun _ => hW) hZ
    rwa [act_eq] at h11
  · have h11 := lnorm_act_avg_le M.2 Z hΛ
    rwa [act_eq] at h11
  · -- room `1` is silent
    have h11 := h1 ι Z hZ
    rw [act_eq] at h11
    have h12 : energy (Lamps.fam M R.room) (fun j => avgLin M.2 Λ (Z j)) ≤ 11 / 20 * a := by
      linarith [henergy ι Z hsZ]
    have h13 := pow_le_pow_left₀ (energy_nonneg _ _) h12 2
    have h14 : (11 / 20 * a) ^ 2 = 121 / 400 * l := by rw [hl]; ring
    rw [energy_sq, h14] at h13
    rw [Fin.sum_univ_one, Nat.cast_one, one_mul]
    exact h13.trans (by linarith)
  · -- the average hardly changes a quiet list
    have h11 := h2 ι Z hZ
    rw [act_eq] at h11
    have h12 := mul_le_mul_of_nonneg_left (henergy ι Z hsZ) hC
    linarith
  · -- the check hardly changes a quiet list
    have h11 := h3 ι Z hZ
    have h12 := mul_le_mul_of_nonneg_left (henergy ι Z hsZ) hC'
    have h13 := lnorm_lconj_sub_le_norm w (M.2 R.h) Z
    have h14 := mul_le_mul hwh hZ (lnorm_nonneg Z) hκ8.le
    have h15 := lnorm_sub_le (lconj w Z) (lconj (M.2 R.h) Z) Z
    linarith

/-- **A group with such a hotel is not MF, if its sign `c` is not `1`.** -/
theorem not_mf (R : LampHotel S G) (hS : Nonempty S) (hc : R.c ≠ 1) : ¬ Text.MF G := fun ⟨_, h1, h2⟩ =>
  h2 R.c hc (tendsto_of_awayOp (R.awayOp hS) h1)

end LampHotel

end GroupApproximation.TwoTapes.Silent
