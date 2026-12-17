import GroupApproximation.TwoTapes.Unseen.Copies

/-!
# One room is silent: one average for all actions

`Corridor S G` is what the proof uses about the group: finitely many programs `s t`, for each of them an element `plus t`, the
step `τ` along the corridor, and the rules (1) to (4).  Three products are made of them:

* `corr t = τ * plus t * τ⁻¹`, which runs `s t` in the rooms `1, 2, 3, …`;
* `rest t = τ * corr t * τ⁻¹`, which runs it in the rooms `2, 3, 4, …`;
* `room t = corr t * rest t`, which runs it in room `1` alone.

The noise of a family `u` at a vector `v` is `Lamps.en u Φ v`, the sum of all `‖Φ (u t) v - v‖ ^ 2`.

`Corridor.exists_silent`: for every `η > 0` there is one average `Λ` of group elements such that, in every action by isometries
and for every vector `v`, the noise of room `1` at `Λ v` is at most `η` times the noise of the programs at `v`.

The proof goes in rounds.

* `exists_round`: from a vector `w` one gets two others by averaging.  One hardly hears the rest, the other hardly hears
  room `1`.  The noise of room `1` at the first and the noise of the rest at the second are together at most the noise of
  the corridor at `w`, up to a small error.  This is Pythagoras, `Crew.sum_rooms_le`, for two rooms;
* `en_carry`: the step `τ⁻¹` carries the noise of the rest to the noise of the corridor.  So the next round begins there;
* `exists_rounds`: after `J` rounds, `J` noises of room `1` are together at most the noise of the corridor at the start.

So the mean of the `J` averages does it.  The number of rounds and all the averages are chosen before the action.
-/

set_option autoImplicit false

namespace GroupApproximation.TwoTapes.Silent

open Hotel Unseen

set_option linter.unusedSectionVars false

noncomputable section

/-- A corridor of rooms: the programs `s t`, the elements `plus t`, the step `τ`, a lamp `x` in room `0` and a move `h` that
notices it, the move `m` that carries the whole hotel to room `1`, and the sign `c`, with the rules (1) to (4). -/
structure Corridor (S G : Type) [Group G] where
  /-- the programs -/
  s : S → G
  /-- the program in the rooms `0, 1, 2, …` -/
  plus : S → G
  /-- the step along the corridor -/
  τ : G
  /-- a move that notices the lamp `x` -/
  h : G
  /-- the switch of the lamp -/
  x : G
  /-- it carries the whole hotel to room `1` -/
  m : G
  /-- the change of the sign -/
  c : G
  plus_mem : ∀ t, plus t ∈ Subgroup.closure (Set.range s)
  τ_mem : τ ∈ Subgroup.closure (Set.range s)
  h_mem : h ∈ Subgroup.closure (Set.range s)
  /-- (1) twice is nothing -/
  plus_sq : ∀ t, plus t * plus t = 1
  /-- (1) what runs in room `1` commutes with what runs in the rooms `2, 3, 4, …` -/
  room_comm : ∀ t t', Commute (τ * plus t * τ⁻¹ * (τ * (τ * plus t * τ⁻¹) * τ⁻¹)) (τ * (τ * plus t' * τ⁻¹) * τ⁻¹)
  /-- (2) room `1` is not room `0` -/
  room_comm_x : ∀ t, Commute (τ * plus t * τ⁻¹ * (τ * (τ * plus t * τ⁻¹) * τ⁻¹)) x
  room_comm_h : ∀ t, Commute (τ * plus t * τ⁻¹ * (τ * (τ * plus t * τ⁻¹) * τ⁻¹)) h
  h_sq : h * h = 1
  /-- (2) the lamp is noticed -/
  notice : h * x = c * (x * h)
  /-- (3) from the whole hotel to room `1` -/
  carry : ∀ t, m * s t = τ * plus t * τ⁻¹ * (τ * (τ * plus t * τ⁻¹) * τ⁻¹) * m
  /-- (4) the sign -/
  c_sq : c * c = 1
  c_comm : ∀ g, Commute c g

namespace Corridor

variable {S G : Type} [Group G] (R : Corridor S G)

/-- The program in the rooms `1, 2, 3, …`. -/
def corr (t : S) : G := R.τ * R.plus t * R.τ⁻¹

/-- The program in the rooms `2, 3, 4, …`. -/
def rest (t : S) : G := R.τ * R.corr t * R.τ⁻¹

/-- The program in room `1` alone. -/
def room (t : S) : G := R.corr t * R.rest t

/-! ### The rules of the rooms -/

theorem conj_sq {g b : G} (h : b * b = 1) : g * b * g⁻¹ * (g * b * g⁻¹) = 1 := by
  have h1 : g * b * g⁻¹ * (g * b * g⁻¹) = g * (b * b) * g⁻¹ := by simp only [mul_assoc, inv_mul_cancel_left]
  rw [h1, h, mul_one, mul_inv_cancel]

theorem corr_sq (t : S) : R.corr t * R.corr t = 1 := conj_sq (R.plus_sq t)

theorem rest_sq (t : S) : R.rest t * R.rest t = 1 := conj_sq (R.corr_sq t)

theorem room_comm_rest (t t' : S) : Commute (R.room t) (R.rest t') := R.room_comm t t'

theorem corr_comm_rest (t : S) : Commute (R.corr t) (R.rest t) := by
  have h1 : R.corr t = R.room t * R.rest t := by rw [room, mul_assoc, R.rest_sq, mul_one]
  rw [h1]
  exact (R.room_comm_rest t t).mul_left (Commute.refl _)

theorem room_sq (t : S) : R.room t * R.room t = 1 := by
  have h1 : R.rest t * R.corr t = R.corr t * R.rest t := (R.corr_comm_rest t).symm.eq
  calc R.room t * R.room t = R.corr t * (R.rest t * R.corr t) * R.rest t := by simp only [room, mul_assoc]
    _ = R.corr t * R.corr t * (R.rest t * R.rest t) := by rw [h1]; simp only [mul_assoc]
    _ = 1 := by rw [R.corr_sq, R.rest_sq, mul_one]

theorem corr_mul_room (t : S) : R.corr t * R.room t = R.rest t := by rw [room, ← mul_assoc, R.corr_sq, one_mul]

theorem corr_mem (t : S) : R.corr t ∈ Subgroup.closure (Set.range R.s) :=
  mul_mem (mul_mem R.τ_mem (R.plus_mem t)) (inv_mem R.τ_mem)

theorem rest_mem (t : S) : R.rest t ∈ Subgroup.closure (Set.range R.s) :=
  mul_mem (mul_mem R.τ_mem (R.corr_mem t)) (inv_mem R.τ_mem)

theorem room_mem (t : S) : R.room t ∈ Subgroup.closure (Set.range R.s) := mul_mem (R.corr_mem t) (R.rest_mem t)

/-- Room `1` is the first of two rooms, and the rest of the corridor is the second. -/
def two : Fin 2 → S → G
  | 0 => R.room
  | 1 => R.rest

/-- Room `1` and the rest of the corridor, as a crew with two rooms. -/
def crew : Crew S G 2 where
  s := R.s
  copy := R.two
  plus := R.corr
  copy_sq := Fin.forall_fin_two.2 ⟨R.room_sq, R.rest_sq⟩
  plus_sq := R.corr_sq
  copy_mem := Fin.forall_fin_two.2 ⟨R.room_mem, R.rest_mem⟩
  plus_mem := R.corr_mem
  copy_comm := Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun _ => R.room_comm_rest⟩,
    Fin.forall_fin_two.2 ⟨fun _ t t' => (R.room_comm_rest t' t).symm, fun h => absurd rfl h⟩⟩
  copy_comm_rest := Fin.forall_fin_two.2 ⟨fun t t' => by
    show Commute (R.room t) (R.corr t' * R.room t')
    rw [R.corr_mul_room]
    exact R.room_comm_rest t t', fun t t' => (R.room_comm_rest t' t).symm⟩

/-! ### Noises -/

section Noise

variable [Fintype S] {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
  {Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H}

/-- The step `τ⁻¹` carries the noise of the rest to the noise of the corridor. -/
theorem en_carry (hΦ : IsIso Φ) (w : H) : Lamps.en R.corr Φ (Φ (gl R.τ⁻¹) w) = Lamps.en R.rest Φ w := by
  unfold Lamps.en
  refine Finset.sum_congr rfl fun t _ => ?_
  have e : R.corr t * R.τ⁻¹ = R.τ⁻¹ * R.rest t := by
    rw [rest, mul_assoc R.τ, inv_mul_cancel_left]
  rw [gl_apply_mul, e, ← gl_apply_mul, ← map_sub, hΦ R.τ⁻¹]

/-- The noise at a mean is at most the mean of the noises. -/
theorem en_uavg_le (u : S → G) {κ : Type} [Fintype κ] [Nonempty κ] (f : κ → MonoidAlgebra ℝ G) (v : H) :
    Fintype.card κ * Lamps.en u Φ (Φ (uavg f) v) ≤ ∑ k, Lamps.en u Φ (Φ (f k) v) := by
  have hc : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  unfold Lamps.en
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  have e1 : Φ (gl (u t)) (Φ (uavg f) v) = uavg fun k => Φ (gl (u t)) (Φ (f k) v) := by
    rw [← Module.End.mul_apply, ← map_mul, mul_uavg, map_uavg, uavg_apply]
    simp only [map_mul, Module.End.mul_apply]
  rw [e1, map_uavg, uavg_apply, uavg_sub]
  refine (mul_le_mul_of_nonneg_left (norm_sq_uavg_le _) hc.le).trans_eq ?_
  rw [mul_inv_cancel_left₀ hc.ne']

end Noise

/-! ### Rounds -/

variable [Fintype S]

/-- **One round.**  The average `V` is known, and the accuracy `δ` is given.  Then there is a number `q` for the two averages
that begin with `V`. -/
theorem exists_round {V : MonoidAlgebra ℝ G} {C : ℝ} (hC : 0 ≤ C) (hV : Lamps.Ctl R.s V C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℕ, ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
      (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v,
        Lamps.en R.room Φ (Φ (R.crew.Lam q 0) (Φ V v)) + Lamps.en R.rest Φ (Φ (R.crew.Lam q 1) (Φ V v))
          ≤ Lamps.en R.corr Φ (Φ V v) + δ * Lamps.en R.s Φ v := by
  obtain ⟨c, hc, hcc⟩ := exists_unif (κ := S × Fin 2) (P := fun k C => Lamps.Ctl R.s (gl (R.crew.copy k.2 k.1)) C)
    (fun _ _ _ hC h => h.weaken hC) fun k => Lamps.exists_ctl (R.crew.copy_mem k.2 k.1)
  obtain ⟨c', _, hcc'⟩ := exists_unif (κ := S × Fin 2) (P := fun k C => Lamps.Ctl R.s (gl (R.crew.rest k.2 k.1)) C)
    (fun _ _ _ hC h => h.weaken hC) fun k => Lamps.exists_ctl (R.crew.rest_mem k.2 k.1)
  obtain ⟨B, hB⟩ : ∃ B, B = max c c' + 2 * C := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    have h1 := hc.trans (le_max_left c c')
    rw [hB]
    linarith
  obtain ⟨q, hq⟩ := exists_power (Fintype.card (S × Fin 2)) (Fintype.card S * 8 * B ^ 2 / δ) (by positivity)
  refine ⟨q, fun H _ _ Φ hΦ v => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = √((Fintype.card (S × Fin 2) : ℝ) / (2 * q + 1)) := ⟨_, rfl⟩
  rw [← hr] at hq
  obtain ⟨E, hE⟩ : ∃ E, E = Lamps.en R.s Φ v := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; exact Lamps.en_nonneg _ Φ v
  rw [← hE]
  -- a fixed element moves the vector `V v` by at most a multiple of the noise at `v`
  have hmove : ∀ (g : G) (C' : ℝ), Lamps.Ctl R.s (gl g) C' → ‖Φ (gl g) (Φ V v) - Φ V v‖ ≤ (C' + 2 * C) * √E := by
    intro g C' hg
    have h1 := ((hg.comp hV) H Φ hΦ v).2
    have h2 := (hV H Φ hΦ v).2
    rw [map_mul, Module.End.mul_apply, ← hE] at h1
    rw [← hE] at h2
    have h3 : Φ (gl g) (Φ V v) - Φ V v = (Φ (gl g) (Φ V v) - v) - (Φ V v - v) := by abel
    rw [h3]
    linarith [norm_sub_le (Φ (gl g) (Φ V v) - v) (Φ V v - v)]
  -- one program
  have h8 : ((2 : ℕ) : ℝ) ^ 2 + 2 * ((2 : ℕ) : ℝ) = 8 := by norm_num
  have hone : ∀ t, ‖Φ (gl (R.room t)) (Φ (R.crew.Lam q 0) (Φ V v)) - Φ (R.crew.Lam q 0) (Φ V v)‖ ^ 2
      + ‖Φ (gl (R.rest t)) (Φ (R.crew.Lam q 1) (Φ V v)) - Φ (R.crew.Lam q 1) (Φ V v)‖ ^ 2
        ≤ ‖Φ (gl (R.corr t)) (Φ V v) - Φ V v‖ ^ 2 + 8 * (r * (B * √E) ^ 2) := by
    intro t
    have h1 := R.crew.sum_rooms_le hΦ q t (Φ V v) (c := B * √E)
      (fun i => by rw [hB]; exact hmove _ _ ((hcc (t, i)).weaken (le_max_left c c')))
      (fun i => by rw [hB]; exact hmove _ _ ((hcc' (t, i)).weaken (le_max_right c c')))
    rw [Fin.sum_univ_two, ← hr, h8] at h1
    exact h1
  -- all programs
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hone t
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hR : (Fintype.card S : ℝ) * (8 * (r * (B * √E) ^ 2)) ≤ δ * E := by
    have h4 := mul_le_mul_of_nonneg_right hq (mul_nonneg hδ.le hE0)
    rw [one_mul] at h4
    refine le_trans (le_of_eq ?_) h4
    rw [mul_pow, Real.sq_sqrt hE0]
    have h5 : δ⁻¹ * δ = 1 := inv_mul_cancel₀ hδ.ne'
    linear_combination (-(Fintype.card S * 8 * B ^ 2 * r * E)) * h5
  exact hsum.trans (add_le_add le_rfl hR)

/-- **`J` rounds.**  The averages `U i` come from the rounds, and `V` is where the next round would begin. -/
theorem exists_rounds (hS : Nonempty S) {δ : ℝ} (hδ : 0 < δ) (J : ℕ) :
    ∃ (U : ℕ → MonoidAlgebra ℝ G) (V : MonoidAlgebra ℝ G),
      (∀ i, IsAvg (U i) ∧ ∃ C, 0 ≤ C ∧ Lamps.Ctl R.s (U i) C) ∧ (IsAvg V ∧ ∃ C, 0 ≤ C ∧ Lamps.Ctl R.s V C) ∧
        ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
          (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v,
            ∑ i ∈ Finset.range J, Lamps.en R.room Φ (Φ (U i) v) + Lamps.en R.corr Φ (Φ V v)
              ≤ Lamps.en R.corr Φ v + J * δ * Lamps.en R.s Φ v := by
  have h1avg : IsAvg (1 : MonoidAlgebra ℝ G) := IsAvg.single 1
  induction J with
  | zero =>
    refine ⟨fun _ => 1, 1, fun _ => ⟨h1avg, 0, le_rfl, Lamps.ctl_one⟩, ⟨h1avg, 0, le_rfl, Lamps.ctl_one⟩,
      fun H _ _ Φ _ v => ?_⟩
    refine le_of_eq ?_
    rw [Finset.sum_range_zero, map_one, Module.End.one_apply, Nat.cast_zero, zero_mul, zero_mul, zero_add, add_zero]
  | succ J ih =>
    obtain ⟨U, V, hU, ⟨hVa, C, hC, hV⟩, h⟩ := ih
    obtain ⟨q, hq⟩ := R.exists_round hC hV hδ
    obtain ⟨C₁, hC₁, hL⟩ := R.crew.exists_ctl_Lam q hS
    obtain ⟨C₂, hC₂, hτ⟩ := Lamps.exists_ctl (inv_mem R.τ_mem)
    obtain ⟨W, hW⟩ : ∃ W, W = R.crew.Lam q 0 * V := ⟨_, rfl⟩
    have hWa : IsAvg W := by rw [hW]; exact (R.crew.isAvg_Lam q 0 hS).mul hVa
    have hWc : Lamps.Ctl R.s W (C₁ + C) := by rw [hW]; exact (hL 0).comp hV
    obtain ⟨U', hU'⟩ : ∃ U' : ℕ → MonoidAlgebra ℝ G, ∀ i, U' i = if i < J then U i else W := ⟨_, fun _ => rfl⟩
    refine ⟨U', gl R.τ⁻¹ * (R.crew.Lam q 1 * V), fun i => ?_,
      ⟨(IsAvg.single _).mul ((R.crew.isAvg_Lam q 1 hS).mul hVa), C₂ + (C₁ + C),
        add_nonneg hC₂ (add_nonneg hC₁ hC), hτ.comp ((hL 1).comp hV)⟩, fun H _ _ Φ hΦ v => ?_⟩
    · rw [hU']
      split_ifs
      · exact hU i
      · exact ⟨hWa, C₁ + C, add_nonneg hC₁ hC, hWc⟩
    · have h1 := h H Φ hΦ v
      have h2 := hq H Φ hΦ v
      have e1 : ∑ i ∈ Finset.range J, Lamps.en R.room Φ (Φ (U' i) v)
          = ∑ i ∈ Finset.range J, Lamps.en R.room Φ (Φ (U i) v) :=
        Finset.sum_congr rfl fun i hi => by rw [hU', if_pos (Finset.mem_range.1 hi)]
      have e2 : Φ (U' J) v = Φ (R.crew.Lam q 0) (Φ V v) := by
        rw [hU', if_neg (lt_irrefl J), hW, map_mul, Module.End.mul_apply]
      have e3 : Lamps.en R.corr Φ (Φ (gl R.τ⁻¹ * (R.crew.Lam q 1 * V)) v)
          = Lamps.en R.rest Φ (Φ (R.crew.Lam q 1) (Φ V v)) := by
        rw [map_mul, Module.End.mul_apply, R.en_carry hΦ, map_mul, Module.End.mul_apply]
      rw [Finset.sum_range_succ, e1, e2, e3, Nat.cast_add, Nat.cast_one]
      linarith

/-- **Room `1` is silent.**  One average `Λ` serves all actions by isometries. -/
theorem exists_silent (hS : Nonempty S) {η : ℝ} (hη : 0 < η) :
    ∃ Λ : MonoidAlgebra ℝ G, IsAvg Λ ∧ (∃ C, 0 ≤ C ∧ Lamps.Ctl R.s Λ C) ∧
      ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
        (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v,
          Lamps.en R.room Φ (Φ Λ v) ≤ η * Lamps.en R.s Φ v := by
  obtain ⟨c, _, hcc⟩ := exists_unif (κ := S) (P := fun t C => Lamps.Ctl R.s (gl (R.corr t)) C)
    (fun _ _ _ hC h => h.weaken hC) fun t => Lamps.exists_ctl (R.corr_mem t)
  -- the number of rounds
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * (Fintype.card S * c ^ 2) / η)
  have hJ0 : (0 : ℝ) < J := lt_of_le_of_lt (by positivity) hJ
  haveI : Nonempty (Fin J) := ⟨⟨0, Nat.cast_pos.1 hJ0⟩⟩
  obtain ⟨U, V, hU, -, h⟩ := R.exists_rounds hS (half_pos hη) J
  obtain ⟨D, hD, hDc⟩ := exists_unif (κ := Fin J) (P := fun i C => Lamps.Ctl R.s (U i) C)
    (fun _ _ _ hC h => h.weaken hC) fun i => (hU i).2
  refine ⟨uavg fun i : Fin J => U i, IsAvg.uavg fun i => (hU i).1, ⟨D, hD, Lamps.ctl_avg hDc⟩, fun H _ _ Φ hΦ v => ?_⟩
  have hE := Lamps.en_nonneg R.s Φ v
  have h1 := h H Φ hΦ v
  have h2 : Lamps.en R.corr Φ v ≤ Fintype.card S * c ^ 2 * Lamps.en R.s Φ v := by
    show ∑ t, ‖Φ (gl (R.corr t)) v - v‖ ^ 2 ≤ _
    refine (Finset.sum_le_sum fun t _ => (hcc t).sq_le Φ hΦ v).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  have h3 : (J : ℝ) * Lamps.en R.room Φ (Φ (uavg fun i : Fin J => U i) v)
      ≤ ∑ i ∈ Finset.range J, Lamps.en R.room Φ (Φ (U i) v) := by
    have h7 := en_uavg_le (Φ := Φ) R.room (fun i : Fin J => U i) v
    rw [Fintype.card_fin] at h7
    exact h7.trans_eq (Fin.sum_univ_eq_sum_range (fun i => Lamps.en R.room Φ (Φ (U i) v)) J)
  have h4 := Lamps.en_nonneg R.corr Φ (Φ V v)
  have h5 : Fintype.card S * c ^ 2 ≤ J * (η / 2) := by
    have h6 := (div_lt_iff₀ hη).1 hJ
    linarith
  have h6 := mul_le_mul_of_nonneg_right h5 hE
  refine le_of_mul_le_mul_left ?_ hJ0
  linarith

end Corridor

end

end GroupApproximation.TwoTapes.Silent
