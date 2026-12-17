import GroupApproximation.TwoTapes.Hotel.LatePatterns
import GroupApproximation.TwoTapes.Labels.Rooms

/-!
# Good models have the rooms, and no good model exists

`Rooms.lean` has the end of the proof for one model with rooms as in `LabelRooms`.  Here we show that every good enough
model of the group has them, if it sends `c` close to `-1`.  So `c` stays away from `-1` in all good enough models.

| in the text | in Lean |
|---|---|
| averages keep the labels honest | the field `L_honest`, from `honest_act` |
| `s_i` commutes with the four checks | the field `still`, from `copy_comm_check` |
| the numbers `n`, `C` and `λ = α ^ 2`, with `C α ≤ 10⁻⁵` | `away_of_labels`, with `exists_small` for `η = 1 / 5000` |
| "`G` has no model" | `away_of_labels` |

The rooms `0, …, n - 1` of Lean are the rooms `1, …, n` of the text; the four switches are in the rooms `n, …, n + 3`.
-/

open Filter Matrix
open scoped Matrix ComplexOrder

namespace GroupApproximation.TwoTapes.Labels

open Hotel

set_option linter.unusedSectionVars false

noncomputable section

variable {S G : Type} [Group G] (D : Hotel S G)

/-- What runs in the room `i` commutes with the check of another room. -/
theorem copy_comm_check {i k : ℕ} (h : i ≠ k) (t : S) : Commute (D.copy i (D.s t)) (D.check k) :=
  D.copy_comm h (D.s_mem t) D.z_mem

/-- **The rooms.**  If copies are free for `n` rooms with the number `K`, then every good enough model with `c` near
`-1` has `n` rooms for the copies and rooms with hidden switches, as the proof needs them. -/
theorem exists_labelRooms [Fintype S] (hS : Nonempty S) (hsw : ∀ j k, Commute (D.sw j) (D.sw k)) {K : ℝ} {n q : ℕ}
    (hq : D.FreeLists K n q) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ M in late G,
      mnorm ((M.2 D.c : Mat M.1) + 1) ≤ ε / 2 → Nonempty (LabelRooms S M.1 n K C ε) := by
  obtain ⟨C₁, hC₁, hnear⟩ := D.late_near_Lam hS n q
  obtain ⟨C₂, hC₂, hctl⟩ := exists_unif (κ := Fin 5) (P := fun k C => Lamps.Ctl D.s (gl (D.check (n + k))) C)
    (fun _ _ _ h1 h2 => h2.weaken h1) fun k => Lamps.exists_ctl (D.check_mem (n + k))
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun ε hε => ?_⟩
  have hroom : ∀ (i : Fin n) (α : Fin 5), (i : ℕ) ≠ n + (α : ℕ) := fun i α => by
    have := i.isLt; omega
  have e1 := (eventually_all (ι := {m : Fin n × Fin n // (m.2 : ℕ) ≠ (m.1 : ℕ)} × S)).2 fun m =>
    D.late_hang_one m.1.2 m.2 hε
  have e2 := (eventually_all (ι := Fin n × S × (Fin 5 → Bool))).2 fun m =>
    D.late_blind_of (D.pattern_sq hsw n m.2.2) (D.copy_comm_pattern m.1.isLt (D.s_mem m.2.1) m.2.2) hε
  have e3 := (eventually_all (ι := Fin 5 × Fin n)).2 fun m => D.late_check (hroom m.2 m.1) hC₂ (hctl m.1) hε
  have e4 := (eventually_all (ι := {m : Fin 5 × (Fin 5 → Bool) // m.2 m.1 = true})).2 fun m =>
    D.late_turn (D.check_sq (n + m.1.1)) (D.pattern_sq hsw n m.1.2) (D.check_pattern_of_true n m.2) hε
  have e5 := (eventually_all (ι := {m : Fin 5 × (Fin 5 → Bool) // m.2 m.1 = false})).2 fun m =>
    late_keep (D.check_sq (n + m.1.1)) (D.pattern_sq hsw n m.1.2) (D.check_pattern_of_false n m.2) hε
  have e6 := (eventually_all (ι := Fin n × S × Fin 5)).2 fun m =>
    D.late_blind_of (D.check_sq (n + m.2.2)) (copy_comm_check D (hroom m.1 m.2.2) m.2.1) hε
  filter_upwards [hq ε hε, hnear ε hε, e1, e2, e3, e4, e5, e6] with M h1 h2 h3 h4 h5 h6 h7 h9 hc
  exact ⟨{
    g := Lamps.fam M D.s
    u := hermU D.σ M
    r := fun i => hermU (D.p i) M
    c := fun i => Lamps.fam M fun t => D.copy i (D.s t)
    x := fun b => hermU (D.pattern n b) M
    w := fun α => hermU (D.check (n + α)) M
    L := fun i => avgLin M.2 (D.Lam q i)
    u_sq := hermU_sq _ M
    r_sq := fun i => hermU_sq _ M
    x_herm := fun b => hermU_herm _ M
    w_herm := fun α => hermU_herm _ M
    L_star := fun i m => avgLin_star M.2 (D.Lam q i) m
    L_bdd := fun i ι _ Z hZ => by
      have h8 := (D.isAvg_Lam q i hS).bdd M.2 hZ
      rwa [act_eq] at h8
    near := fun i ι _ Z hZ => by
      have h8 := h2 i ι Z hZ
      rw [act_eq] at h8
      exact h8.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (energy_nonneg _ _)) le_rfl)
    free := fun ι _ Z hZ => by
      have h8 := h1 ι Z hZ
      simp only [act_eq] at h8
      exact h8
    hang := fun i j hj t ι _ Z hZ => h3 (⟨(i, j), fun h => hj (Fin.ext h)⟩, t) ι Z hZ
    blind := fun i t b => h4 (i, t, b)
    check := fun α i ι _ Z hZ => (h5 (α, i) ι Z hZ).trans
      (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (energy_nonneg _ _)) le_rfl)
    minus := fun α b h => h6 ⟨(α, b), h⟩ hc
    plus := fun α b h => h7 ⟨(α, b), h⟩
    L_honest := fun i ι _ Z v hv hZ => by
      have h8 := honest_act (D.isAvg_Lam q i hS) M.2 hv hZ
      rwa [act_eq] at h8
    still := fun i t α => h9 (i, t, α) }⟩

/-- **No model sends `c` to `-1`,** for every group with the conditions of `Hotel` in which switches commute.  If copies
are free for `n` rooms with the number `K`, where `36 K < n / 5000` and `√(2 / n) ≤ 1 / 1000`, then the matrix of `c`
keeps a fixed distance from `-1` in every good enough model. -/
theorem away_of_labels [Fintype S] (hS : Nonempty S) (hsw : ∀ j k, Commute (D.sw j) (D.sw k)) {K : ℝ} (hK : 0 ≤ K)
    {n q : ℕ} (h : D.FreeLists K n q) (hn2 : 2 ≤ n) (hn : 36 * K < 1 / 5000 * n) (hn1 : √(2 / n) ≤ 1 / 1000) :
    Lamps.AwayFromMinusOne D.c := by
  obtain ⟨C, hC, hlate⟩ := exists_labelRooms D hS hsw h
  -- `C α ≤ 10⁻⁵` and `ε ≤ 10⁻⁵`
  obtain ⟨α, ε, hα, hε, hεη, hq, hnum⟩ :=
    exists_small (η := 1 / 5000) (2 * Fintype.card S) hC (by norm_num) (by omega) hn
  have hcard : (0 : ℝ) ≤ Fintype.card S * ε := mul_nonneg (Nat.cast_nonneg _) hε.le
  have hnum' : 36 * (K * α ^ 2 + ε) / n + 385 * Fintype.card S * ε ≤ 1 / 128 * α ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat] at hnum
    have h1 : 217 * (2 * (Fintype.card S : ℝ)) * ε = 434 * (Fintype.card S * ε) := by ring
    have h2 : 385 * (Fintype.card S : ℝ) * ε = 385 * (Fintype.card S * ε) := by ring
    rw [h1] at hnum
    rw [h2]
    linarith [sq_nonneg α]
  refine ⟨D.c_sq, fun g => (D.c_comm g).eq, ε / 2, half_pos hε, ?_⟩
  filter_upwards [hlate ε hε] with M hM hd
  by_contra hc
  obtain ⟨R⟩ := hM (not_lt.1 hc)
  exact R.no_rooms hn2 (Nat.pos_of_ne_zero hd) hα.le hK hC hε.le (by linarith) (by linarith) hnum'

end

end GroupApproximation.TwoTapes.Labels
