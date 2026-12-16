/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LocallyIndicableNonsofic.Hotel.AvgLin
public import LocallyIndicableNonsofic.Hotel.Tools
public import LocallyIndicableNonsofic.Perfect.Copies
public import LocallyIndicableNonsofic.Perfect.Winner
public import Mathlib

/-!
# The central element stays away from every scalar but `1`

If a model of the group is good enough and sends `c` close to a scalar `ω` with `|ω| = 1` and `ω ≠ 1`, then its matrices are data
as in `Rooms`: the rooms `0, …, n - 1` are for the copies, and the rooms `n, …, n + N - 1` have the hidden switches.  But such
rooms do not exist (`Rooms.contradiction`).

* `Copying.near_seen`: seen from the room `i`, in either direction, a program is close to its copy in the room `i`;
* `Copying.exists_rooms`: all fields of `Rooms` at once.  The order of the choices is that of the text: `K`, then the
  number of rooms, then `C`, then the quality of the model;
* `Copying.away`: so `c` stays away from `ω`, by a distance that depends only on the group and on `ω`.
-/

@[expose] public section

open Filter Matrix
open scoped Matrix ComplexOrder

namespace LocallyIndicableNonsofic.Perfect

open Hotel

set_option linter.unusedSectionVars false

noncomputable section

namespace Copying

variable {S G : Type} [Group G] (D : Copying S G)

/-! ### A program, seen from a room -/

theorem near_side (e : Bool) : Near (fun M : Model G => side (M.2 D.σ) e) (D.mir e) := by
  cases e
  · have h1 : D.mir false = D.σ⁻¹ := ite_eq_right Bool.false_ne_true
    have h2 : (fun M : Model G => side (M.2 D.σ) false) = fun M => (M.2 D.σ)⁻¹ := funext fun M => side_false _
    rw [h1, h2]
    exact (Near.of D.σ).inv
  · have h1 : D.mir true = D.σ := ite_eq_left rfl
    have h2 : (fun M : Model G => side (M.2 D.σ) true) = fun M => M.2 D.σ := funext fun M => side_true _
    rw [h1, h2]
    exact Near.of D.σ

theorem near_look (e : Bool) (i : ℕ) :
    Near (fun M : Model G => look (M.2 D.σ) (M.2 (D.p i)) e) (D.p i * D.mir e)⁻¹ :=
  ((Near.of (D.p i)).mul (D.near_side e)).inv

/-- The program `s t`, seen from the room `i`. -/
def seen (e : Bool) (i : ℕ) (t : S) (M : Model G) : UMat M.1 :=
  (look (M.2 D.σ) (M.2 (D.p i)) e)⁻¹ * M.2 (D.s t) * look (M.2 D.σ) (M.2 (D.p i)) e

theorem near_seen (e : Bool) (i : ℕ) (t : S) : Near (D.seen e i t) (D.copy i (D.s t)) := by
  have h1 := D.near_look e i
  have h2 := (h1.inv.mul (Near.of (D.s t))).mul h1
  have h3 : ((D.p i * D.mir e)⁻¹)⁻¹ * D.s t * (D.p i * D.mir e)⁻¹ = D.copy i (D.s t) := by
    rw [inv_inv, D.view e i (D.s_mem t)]
  rw [h3] at h2
  exact h2

/-- What hangs in the room `j` feels the program as its copy in the room `i`. -/
theorem late_hang [Fintype S] (e : Bool) {i j : ℕ} (h : j ≠ i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      energy (fun t => D.seen e i t M) (lconj (M.2 (D.p j)) Z)
        ≤ energy (Lamps.fam M fun t => D.copy i (D.s t)) Z + ε := by
  have hc : (0 : ℝ) < Fintype.card S + 1 := by positivity
  have h1 : ∀ t, ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lconj ((M.2 (D.p j))⁻¹ * D.seen e i t M * M.2 (D.p j)) Z
        - lconj (M.2 (D.copy i (D.s t))) Z) ≤ ε / (Fintype.card S + 1) := by
    intro t
    have hp := Near.of (D.p j)
    have h2 := (hp.inv.mul (D.near_seen e i t)).mul hp
    have h3 : (D.p j)⁻¹ * D.copy i (D.s t) * D.p j = D.copy i (D.s t) := by
      rw [mul_assoc, ← (D.p_comm' h (D.s_mem t)).eq, inv_mul_cancel_left]
    rw [h3] at h2
    exact h2.lconj_sub (Near.of _) (div_pos hε hc)
  filter_upwards [(eventually_all (ι := S)).2 h1] with M hM ι _ Z hZ
  rw [energy_carry]
  refine (energy_family_le _ (Lamps.fam M fun t => D.copy i (D.s t)) Z fun t => hM t ι Z hZ).trans ?_
  have h3 : Fintype.card S * (ε / (Fintype.card S + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hc]
    nlinarith
  linarith

/-! ### Switches and checks -/

/-- A program, seen from the room `i`, does not feel the switch of another room. -/
theorem late_blind (e : Bool) {i k : ℕ} (h : k ≠ i) (t : S) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in late G,
    mnorm (((D.seen e i t M * M.2 (D.sw k) * (D.seen e i t M)⁻¹ : UMat M.1) : Mat M.1)
      - (M.2 (D.sw k) : Mat M.1)) ≤ ε := by
  have h1 := ((D.near_seen e i t).mul (Near.of (D.sw k))).mul (D.near_seen e i t).inv
  have h2 : D.copy i (D.s t) * D.sw k * (D.copy i (D.s t))⁻¹ = D.sw k := by
    rw [(D.copy_comm_sw h (D.s_mem t)).eq, mul_inv_cancel_right]
  rw [h2] at h1
  exact near_close h1 (Near.of (D.sw k)) hε

/-- The check of the room `k` moves what hangs in another room as it moves the list itself. -/
theorem late_check [Fintype S] {i k : ℕ} (h : i ≠ k) {C : ℝ} (hC : 0 ≤ C)
    (hctl : Lamps.Ctl D.s (gl (D.check k)) C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lconj (M.2 (D.check k)) (lconj (M.2 (D.p i)) Z) - lconj (M.2 (D.p i)) Z)
        ≤ C * energy (Lamps.fam M D.s) Z + ε := by
  have hp := Near.of (D.p i)
  have h1 := (hp.inv.mul (Near.of (D.check k))).mul hp
  have hcomm : Commute (D.p i) (D.check k) := D.p_comm' h D.z_mem
  have h2 : (D.p i)⁻¹ * D.check k * D.p i = D.check k := by
    rw [mul_assoc, ← hcomm.eq, inv_mul_cancel_left]
  rw [h2] at h1
  filter_upwards [h1.lconj_sub (Near.of (D.check k)) (half_pos hε), Lamps.late_ctl hC hctl (half_pos hε)]
    with M h2 h3 ι _ Z hZ
  rw [lnorm_carry]
  linarith [h2 ι Z hZ, h3 ι Z hZ, lnorm_sub_le
    (lconj ((M.2 (D.p i))⁻¹ * M.2 (D.check k) * M.2 (D.p i)) Z) (lconj (M.2 (D.check k)) Z) Z]

/-- The check of a room sees the switch of this room: it multiplies it by `ω`. -/
theorem late_self (k : ℕ) (ω : ℂ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in late G,
    mnorm ((M.2 D.c : Mat M.1) - ω • (1 : Mat M.1)) ≤ ε / 2 →
      mnorm (((M.2 (D.check k) * M.2 (D.sw k) * (M.2 (D.check k))⁻¹ : UMat M.1) : Mat M.1)
        - ω • (M.2 (D.sw k) : Mat M.1)) ≤ ε := by
  have h1 := ((Near.of (D.check k)).mul (Near.of (D.sw k))).mul (Near.of (D.check k)).inv
  have h2 := (Near.of D.c).mul (Near.of (D.sw k))
  have h3 : D.check k * D.sw k * (D.check k)⁻¹ = D.c * D.sw k := by
    rw [D.check_sw, mul_assoc, mul_inv_cancel_right]
  rw [h3] at h1
  filter_upwards [near_close h1 h2 (half_pos hε)] with M h4 hc
  have e1 : ((M.2 D.c * M.2 (D.sw k) : UMat M.1) : Mat M.1) - ω • (M.2 (D.sw k) : Mat M.1)
      = ((M.2 D.c : Mat M.1) - ω • (1 : Mat M.1)) * (M.2 (D.sw k) : Mat M.1) := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
    rfl
  have h5 := mnorm_sub_le ((M.2 (D.check k) * M.2 (D.sw k) * (M.2 (D.check k))⁻¹ : UMat M.1) : Mat M.1)
    ((M.2 D.c * M.2 (D.sw k) : UMat M.1) : Mat M.1) (ω • (M.2 (D.sw k) : Mat M.1))
  rw [e1, mnorm_mul_unitary] at h5
  linarith

/-- And it sees no other switch. -/
theorem late_other {j k : ℕ} (h : j ≠ k) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in late G,
    mnorm (((M.2 (D.check k) * M.2 (D.sw j) * (M.2 (D.check k))⁻¹ : UMat M.1) : Mat M.1)
      - (M.2 (D.sw j) : Mat M.1)) ≤ ε := by
  have h1 := ((Near.of (D.check k)).mul (Near.of (D.sw j))).mul (Near.of (D.check k)).inv
  have h2 : D.check k * D.sw j * (D.check k)⁻¹ = D.sw j := by
    rw [(D.check_comm_sw h).eq, mul_inv_cancel_right]
  rw [h2] at h1
  exact near_close h1 (Near.of (D.sw j)) hε

/-! ### All together -/

/-- **The rooms.** -/
theorem exists_rooms [Fintype S] : ∃ K : ℝ, 0 ≤ K ∧ ∀ n N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ω : ℂ) (ε : ℝ), 0 < ε → ∀ᶠ M in late G, mnorm ((M.2 D.c : Mat M.1) - ω • (1 : Mat M.1)) ≤ ε / 2 →
      Nonempty (Rooms S M.1 n N K C ε ω) := by
  obtain ⟨m⟩ := D.exists_moves
  obtain ⟨K, hK, hfree⟩ := m.late_copies_free
  refine ⟨K, hK, fun n N => ?_⟩
  obtain ⟨q, hq⟩ := hfree n
  obtain ⟨C₁, hC₁, hnear⟩ := m.late_near_Lam n q
  obtain ⟨C₂, hC₂, hctl⟩ := exists_unif (κ := Fin N) (P := fun k C => Lamps.Ctl D.s (gl (D.check (n + k))) C)
    (fun _ _ _ h1 h2 => h2.weaken h1) fun k => Lamps.exists_ctl (D.mem_closure (D.check_mem (n + k)))
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun ω ε hε => ?_⟩
  have hroom : ∀ (i : Fin n) (k : Fin N), n + (k : ℕ) ≠ (i : ℕ) := fun i k => by
    have := i.isLt; omega
  have e1 := (eventually_all (ι := Bool × {m : Fin n × Fin n // (m.2 : ℕ) ≠ (m.1 : ℕ)})).2 fun m =>
    D.late_hang m.1 m.2.2 hε
  have e2 := (eventually_all (ι := (Bool × Fin n) × S × Fin N)).2 fun m =>
    D.late_blind m.1.1 (hroom m.1.2 m.2.2) m.2.1 hε
  have e3 := (eventually_all (ι := Fin N × Fin n)).2 fun m =>
    D.late_check (hroom m.2 m.1).symm hC₂ (hctl m.1) hε
  have e4 := (eventually_all (ι := Fin N)).2 fun k => D.late_self (n + k) ω hε
  have e5 := (eventually_all (ι := {m : Fin N × Fin N // n + (m.2 : ℕ) ≠ n + (m.1 : ℕ)})).2 fun m =>
    D.late_other m.2 hε
  filter_upwards [hq ε hε, hnear ε hε, e1, e2, e3, e4, e5] with M h1 h2 h3 h4 h5 h6 h7 hc
  exact ⟨{
    g := Lamps.fam M D.s
    u := M.2 D.σ
    r := fun i => M.2 (D.p i)
    c := fun i => Lamps.fam M fun t => D.copy i (D.s t)
    x := fun k => M.2 (D.sw (n + k))
    w := fun k => M.2 (D.check (n + k))
    L := fun i => avgLin M.2 (m.Lam q i)
    L_star := fun i A => avgLin_star M.2 (m.Lam q i) A
    L_bdd := fun i ι _ Z hZ => by
      have h8 := (m.isAvg_Lam q i).bdd M.2 hZ
      rwa [act_eq] at h8
    near := fun i ι _ Z hZ => by
      have h8 := h2 i ι Z hZ
      rw [act_eq] at h8
      exact h8.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (energy_nonneg _ _)) le_rfl)
    free := fun ι _ Z hZ => by
      have h8 := h1 ι Z hZ
      simp only [act_eq] at h8
      exact h8
    hang := fun e i j hj ι _ Z hZ => h3 (e, ⟨(i, j), fun h => hj (Fin.ext h)⟩) ι Z hZ
    blind := fun e i t k => h4 ((e, i), t, k)
    check := fun k i ι _ Z hZ => (h5 (k, i) ι Z hZ).trans
      (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (energy_nonneg _ _)) le_rfl)
    self := fun k => h6 k hc
    other := fun k l hkl => h7 ⟨(k, l), fun h => hkl (Fin.ext (Nat.add_left_cancel h))⟩ }⟩

/-- **The central element stays away from every scalar `ω ≠ 1` of absolute value one.** -/
theorem away [Fintype S] {ω : ℂ} (hω : ‖ω‖ = 1) (hω1 : ω ≠ 1) : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ M in late G, M.1 ≠ 0 →
    ε < mnorm ((M.2 D.c : Mat M.1) - ω • (1 : Mat M.1)) := by
  obtain ⟨K, hK, hrooms⟩ := D.exists_rooms
  obtain ⟨t, ht⟩ : ∃ t, t = ‖1 - ω‖ := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hω1))
  -- the number of hidden switches
  obtain ⟨N, hN⟩ := exists_nat_ge (1200 / t ^ 2 + 1)
  have ht2 : 0 < t ^ 2 := pow_pos ht0 2
  have hN1 : (1 : ℝ) ≤ N := le_trans (by linarith [div_pos (show (0 : ℝ) < 1200 by norm_num) ht2]) hN
  have hN0 : 0 < N := by exact_mod_cast lt_of_lt_of_le one_pos hN1
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have hκ : 12 / (N * t ^ 2) ≤ 1 / 100 := by
    have h1 : 1200 / t ^ 2 ≤ N := by linarith
    rw [div_le_iff₀ ht2] at h1
    rw [div_le_iff₀ (mul_pos hN' ht2)]
    linarith
  -- the size of the errors
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (1 / 10 ^ 6) (t / (7000 * N)) := ⟨_, rfl⟩
  have h0 : 0 < η := by rw [hη]; exact lt_min (by norm_num) (by positivity)
  have hη6 : η ≤ 1 / 10 ^ 6 := by rw [hη]; exact min_le_left _ _
  have hηt : η * (7000 * N) ≤ t := by
    rw [← le_div_iff₀ (by positivity), hη]
    exact min_le_right _ _
  have h4 : η ≤ 1 / 4 := hη6.trans (by norm_num)
  have hδ : 7 * N * η / t ≤ 1 / 1000 := by
    rw [div_le_iff₀ ht0]
    linarith
  -- the number of rooms
  obtain ⟨n, hn⟩ := exists_nat_ge (10 ^ 6 + 100 * K / η + 1 / η)
  have p1 : 0 ≤ 100 * K / η := by positivity
  have p2 : 0 ≤ 1 / η := by positivity
  have hn1 : (10 : ℝ) ^ 6 ≤ n := le_trans (by linarith) hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by norm_num) hn1
  have hn2 : 2 ≤ n := by
    have h2 : ((2 : ℕ) : ℝ) ≤ n := le_trans (by norm_num) hn1
    exact_mod_cast h2
  have hn3 : 100 * K ≤ n * η := by rw [← div_le_iff₀ h0]; linarith [show (0 : ℝ) ≤ 10 ^ 6 by norm_num]
  have hn4 : 1 ≤ n * η := by rw [← div_le_iff₀ h0]; linarith [show (0 : ℝ) ≤ 10 ^ 6 by norm_num]
  -- how quiet the list is, and how good the model
  obtain ⟨C, hC, hlate⟩ := hrooms n N
  obtain ⟨α, ε, hα, hε, -, hq, hnum⟩ := exists_quality hC h0 (h4.trans (by norm_num)) (Fintype.card S) hn4
  refine ⟨ε / 2, half_pos hε, ?_⟩
  filter_upwards [hlate ω ε hε] with M hM hd
  by_contra hc
  obtain ⟨R⟩ := hM (not_lt.1 hc)
  -- the losses
  have h5 : √(2 / (n : ℝ)) ≤ 2 / 10 ^ 3 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ hn0]
    linarith
  have h6 : √η ≤ 1 / 10 ^ 3 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, hη6.trans (by norm_num)⟩
  exact R.contradiction h0 h4 hn2 hN0 hd hω hω1 hε.le hC hα.le hn3 hnum hq
    (by rw [← ht]; linarith) (by rw [← ht]; linarith)

end Copying

end

end LocallyIndicableNonsofic.Perfect
