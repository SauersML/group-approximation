import GroupApproximation.TwoTapes.Hotel.AvgLin
import GroupApproximation.TwoTapes.Hotel.Copies
import GroupApproximation.TwoTapes.Hotel.Painting
import GroupApproximation.TwoTapes.Lamps.Reflection

/-!
# Good models have the rooms

If a model of the group is good enough and sends `c` close to `-1`, then its matrices are data as in
`HotelRooms`: the rooms `0, …, n - 1` are for the copies, and the rooms `n, …, n + N - 1` have the hidden switches.

* `exists_herm_near`: a unitary matrix is as close to a Hermitian one as its square is to `1`.  So we may take
  Hermitian unitary matrices for `σ`, the swaps, the switches and the checks;
* `late_hang`, `late_blind`, `late_check`, `late_anti`, `late_comm`: one field of `HotelRooms` each;
* `exists_hotelRooms`: all fields at once.  The order of the choices is that of the text: `K`, then the number of
  rooms, then `C`, then the quality of the model.
-/

open Filter Matrix
open scoped Matrix ComplexOrder

namespace GroupApproximation.TwoTapes.Hotel

set_option linter.unusedSectionVars false

noncomputable section

/-! ### Involutions -/

/-- A unitary matrix is as close to a Hermitian unitary matrix as its square is to `1`. -/
theorem exists_herm_near {d : ℕ} (U : UMat d) : ∃ V : UMat d, (V : Mat d)ᴴ = (V : Mat d) ∧
    mnorm ((V : Mat d) - (U : Mat d)) ≤ mnorm ((U : Mat d) * (U : Mat d) - 1) := by
  obtain ⟨k, J, hJ, h⟩ := Lamps.exists_reflection U
  obtain ⟨V, hV⟩ : ∃ V : Mat d, V = 1 - J * Jᴴ - J * Jᴴ := ⟨_, rfl⟩
  have hVh : Vᴴ = V := by
    rw [hV]
    simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
  have hP : J * Jᴴ * (J * Jᴴ) = J * Jᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul]
  have hVV : V * V = 1 := by
    rw [hV]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP]
    abel
  refine ⟨⟨V, ?_⟩, hVh, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, hVh, hVV]
  · have h1 := h (1 : Mat d)
    rw [← hV, Matrix.mul_one, Matrix.mul_one] at h1
    refine Real.sqrt_le_sqrt ?_
    rw [msq_eq_fsq, msq_eq_fsq]
    exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg d)

/-- The matrix of `g` in the model, made Hermitian. -/
def hermU {G : Type} (g : G) (M : Model G) : UMat M.1 := (exists_herm_near (M.2 g)).choose

theorem hermU_herm {G : Type} (g : G) (M : Model G) : (hermU g M : Mat M.1)ᴴ = (hermU g M : Mat M.1) :=
  (exists_herm_near (M.2 g)).choose_spec.1

theorem hermU_sq {G : Type} (g : G) (M : Model G) : hermU g M * hermU g M = 1 := by
  refine Subtype.ext ?_
  have h := coe_mul_conjTranspose (hermU g M)
  rw [hermU_herm] at h
  exact h

variable {S G : Type} [Group G]

theorem near_hermU {g : G} (hg : g * g = 1) : Near (hermU g) g := by
  intro ε hε
  filter_upwards [late_mul g g (half_pos hε), late_one (G := G) (half_pos hε)] with M h1 h2
  rw [hg, mnorm_sub_rev] at h1
  have h3 : mnorm ((hermU g M : Mat M.1) - (M.2 g : Mat M.1)) ≤ mnorm ((M.2 g : Mat M.1) * (M.2 g : Mat M.1) - 1) :=
    (exists_herm_near (M.2 g)).choose_spec.2
  linarith [mnorm_sub_le ((M.2 g : Mat M.1) * (M.2 g : Mat M.1)) (M.2 (1 : G) : Mat M.1) 1]

/-- Two approximations of the same element are close to each other. -/
theorem near_close {u v : ∀ M : Model G, UMat M.1} {g : G} (hu : Near u g) (hv : Near v g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, mnorm ((u M : Mat M.1) - (v M : Mat M.1)) ≤ ε := by
  filter_upwards [hu _ (half_pos hε), hv _ (half_pos hε)] with M h1 h2
  rw [mnorm_sub_rev] at h2
  linarith [mnorm_sub_le (u M : Mat M.1) (M.2 g : Mat M.1) (v M : Mat M.1)]

variable (D : Hotel S G)

theorem σ_inv : D.σ⁻¹ = D.σ := inv_eq_of_mul_eq_one_left D.σ_sq

theorem p_inv (k : ℕ) : (D.p k)⁻¹ = D.p k := inv_eq_of_mul_eq_one_left (D.p_sq k)

/-! ### A program, seen from a room -/

/-- The program `s t`, seen from the room `i`. -/
def seen (i : ℕ) (t : S) (M : Model G) : UMat M.1 :=
  (hermU D.σ M * hermU (D.p i) M)⁻¹ * M.2 (D.s t) * (hermU D.σ M * hermU (D.p i) M)

theorem near_seen (i : ℕ) (t : S) : Near (D.seen i t) (D.copy i (D.s t)) := by
  have h1 := (near_hermU D.σ_sq).mul (near_hermU (D.p_sq i))
  have h2 := (h1.inv.mul (Near.of (D.s t))).mul h1
  have e : (D.σ * D.p i)⁻¹ * D.s t * (D.σ * D.p i) = D.copy i (D.s t) := by
    rw [_root_.mul_inv_rev, σ_inv, p_inv]
    simp only [copy, mul_assoc]
  rw [e] at h2
  exact h2

/-- What hangs in the room `j` feels the program as its copy in the room `i`. -/
theorem late_hang [Fintype S] {i j : ℕ} (h : j ≠ i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      energy (fun t => D.seen i t M) (lconj (hermU (D.p j) M) Z)
        ≤ energy (Lamps.fam M fun t => D.copy i (D.s t)) Z + ε := by
  have hc : (0 : ℝ) < Fintype.card S + 1 := by positivity
  have h1 : ∀ t, ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lconj ((hermU (D.p j) M)⁻¹ * D.seen i t M * hermU (D.p j) M) Z
        - lconj (M.2 (D.copy i (D.s t))) Z) ≤ ε / (Fintype.card S + 1) := by
    intro t
    have hp := near_hermU (D.p_sq j)
    have h2 := (hp.inv.mul (D.near_seen i t)).mul hp
    have e : (D.p j)⁻¹ * D.copy i (D.s t) * D.p j = D.copy i (D.s t) := by
      rw [mul_assoc, ← (D.p_comm' h (D.s_mem t)).eq, inv_mul_cancel_left]
    rw [e] at h2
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
theorem late_blind {i k : ℕ} (h : k ≠ i) (t : S) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in late G,
    mnorm (((D.seen i t M * hermU (D.sw k) M * (D.seen i t M)⁻¹ : UMat M.1) : Mat M.1)
      - (hermU (D.sw k) M : Mat M.1)) ≤ ε := by
  have h1 := ((D.near_seen i t).mul (near_hermU (D.sw_sq k))).mul (D.near_seen i t).inv
  have e : D.copy i (D.s t) * D.sw k * (D.copy i (D.s t))⁻¹ = D.sw k := by
    rw [(D.copy_comm_sw h (D.s_mem t)).eq, mul_inv_cancel_right]
  rw [e] at h1
  exact near_close h1 (near_hermU (D.sw_sq k)) hε

/-- The check of the room `k` moves what hangs in another room as it moves the list itself. -/
theorem late_check [Fintype S] {i k : ℕ} (h : i ≠ k) {C : ℝ} (hC : 0 ≤ C)
    (hctl : Lamps.Ctl D.s (gl (D.check k)) C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lconj (hermU (D.check k) M) (lconj (hermU (D.p i) M) Z) - lconj (hermU (D.p i) M) Z)
        ≤ C * energy (Lamps.fam M D.s) Z + ε := by
  have hp := near_hermU (D.p_sq i)
  have h1 := (hp.inv.mul (near_hermU (D.check_sq k))).mul hp
  have hcomm : Commute (D.p i) (D.check k) := D.p_comm' h D.z_mem
  have e : (D.p i)⁻¹ * D.check k * D.p i = D.check k := by
    rw [mul_assoc, ← hcomm.eq, inv_mul_cancel_left]
  rw [e] at h1
  filter_upwards [h1.lconj_sub (Near.of (D.check k)) (half_pos hε), Lamps.late_ctl hC hctl (half_pos hε)]
    with M h2 h3 ι _ Z hZ
  rw [lnorm_carry]
  linarith [h2 ι Z hZ, h3 ι Z hZ, lnorm_sub_le
    (lconj ((hermU (D.p i) M)⁻¹ * hermU (D.check k) M * hermU (D.p i) M) Z) (lconj (M.2 (D.check k)) Z) Z]

/-- The check of a room sees the switch of this room. -/
theorem late_anti (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in late G, mnorm ((M.2 D.c : Mat M.1) + 1) ≤ ε / 2 →
    mnorm ((hermU (D.check k) M : Mat M.1) * (hermU (D.sw k) M : Mat M.1)
      + (hermU (D.sw k) M : Mat M.1) * (hermU (D.check k) M : Mat M.1)) ≤ ε := by
  have hs := near_hermU (D.sw_sq k)
  have hw := near_hermU (D.check_sq k)
  have h1 := hw.mul hs
  have h2 := (Near.of D.c).mul (hs.mul hw)
  rw [D.check_sw] at h1
  filter_upwards [near_close h1 h2 (half_pos hε)] with M h3 hc
  obtain ⟨W, hW⟩ : ∃ W : UMat M.1, W = hermU (D.check k) M := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : UMat M.1, X = hermU (D.sw k) M := ⟨_, rfl⟩
  rw [← hW, ← hX] at h3 ⊢
  have e : (W : Mat M.1) * (X : Mat M.1) + (X : Mat M.1) * (W : Mat M.1)
      = (((W * X : UMat M.1) : Mat M.1) - ((M.2 D.c * (X * W) : UMat M.1) : Mat M.1))
        + ((M.2 D.c : Mat M.1) + 1) * ((X * W : UMat M.1) : Mat M.1) := by
    change _ = ((W : Mat M.1) * (X : Mat M.1) - (M.2 D.c : Mat M.1) * ((X : Mat M.1) * (W : Mat M.1)))
        + ((M.2 D.c : Mat M.1) + 1) * ((X : Mat M.1) * (W : Mat M.1))
    rw [Matrix.add_mul, Matrix.one_mul]; abel
  rw [e]
  refine (mnorm_add_le _ _).trans ?_
  rw [mnorm_mul_unitary]
  linarith

/-- And no other switch. -/
theorem late_comm {j k : ℕ} (h : j ≠ k) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in late G,
    mnorm ((hermU (D.check k) M : Mat M.1) * (hermU (D.sw j) M : Mat M.1)
      - (hermU (D.sw j) M : Mat M.1) * (hermU (D.check k) M : Mat M.1)) ≤ ε := by
  have hs := near_hermU (D.sw_sq j)
  have hw := near_hermU (D.check_sq k)
  have h1 := hw.mul hs
  have h2 := hs.mul hw
  rw [(D.check_comm_sw h).eq] at h1
  exact near_close h1 h2 hε

/-! ### All together -/

/-- **The rooms.** -/
theorem exists_hotelRooms [Fintype S] (hS : Nonempty S) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ M in late G, mnorm ((M.2 D.c : Mat M.1) + 1) ≤ ε / 2 →
      Nonempty (HotelRooms S M.1 n N K C ε) := by
  obtain ⟨K, hK, hfree⟩ := D.late_copies_free hS
  refine ⟨K, hK, fun n N => ?_⟩
  obtain ⟨q, hq⟩ := hfree n
  obtain ⟨C₁, hC₁, hnear⟩ := D.late_near_Lam hS n q
  obtain ⟨C₂, hC₂, hctl⟩ := exists_unif (κ := Fin N) (P := fun k C => Lamps.Ctl D.s (gl (D.check (n + k))) C)
    (fun _ _ _ h1 h2 => h2.weaken h1) fun k => Lamps.exists_ctl (D.check_mem (n + k))
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun ε hε => ?_⟩
  have hroom : ∀ (i : Fin n) (k : Fin N), n + (k : ℕ) ≠ (i : ℕ) := fun i k => by
    have := i.isLt; omega
  have e1 := (eventually_all (ι := {m : Fin n × Fin n // (m.2 : ℕ) ≠ (m.1 : ℕ)})).2 fun m => D.late_hang m.2 hε
  have e2 := (eventually_all (ι := Fin n × S × Fin N)).2 fun m => D.late_blind (hroom m.1 m.2.2) m.2.1 hε
  have e3 := (eventually_all (ι := Fin N × Fin n)).2 fun m =>
    D.late_check (hroom m.2 m.1).symm hC₂ (hctl m.1) hε
  have e4 := (eventually_all (ι := Fin N)).2 fun k => D.late_anti (n + k) hε
  have e5 := (eventually_all (ι := {m : Fin N × Fin N // n + (m.2 : ℕ) ≠ n + (m.1 : ℕ)})).2 fun m =>
    D.late_comm m.2 hε
  filter_upwards [hq ε hε, hnear ε hε, e1, e2, e3, e4, e5] with M h1 h2 h3 h4 h5 h6 h7 hc
  exact ⟨{
    g := Lamps.fam M D.s
    u := hermU D.σ M
    r := fun i => hermU (D.p i) M
    c := fun i => Lamps.fam M fun t => D.copy i (D.s t)
    x := fun k => hermU (D.sw (n + k)) M
    w := fun k => hermU (D.check (n + k)) M
    L := fun i => avgLin M.2 (D.Lam q i)
    u_sq := hermU_sq _ M
    r_sq := fun i => hermU_sq _ M
    x_herm := fun k => hermU_herm _ M
    w_herm := fun k => hermU_herm _ M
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
    hang := fun i j hj ι _ Z hZ => h3 ⟨(i, j), fun h => hj (Fin.ext h)⟩ ι Z hZ
    blind := fun i t k => h4 (i, t, k)
    check := fun k i ι _ Z hZ => (h5 (k, i) ι Z hZ).trans
      (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (energy_nonneg _ _)) le_rfl)
    anti := fun k => h6 k hc
    comm := fun k l hkl => h7 ⟨(k, l), fun h => hkl (Fin.ext (Nat.add_left_cancel h).symm)⟩ }⟩

end

end GroupApproximation.TwoTapes.Hotel
