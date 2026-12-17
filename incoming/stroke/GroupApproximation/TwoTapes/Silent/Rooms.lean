import GroupApproximation.TwoTapes.Crew.Cheap
import GroupApproximation.TwoTapes.Silent.Room
import GroupApproximation.TwoTapes.Silent.Statement

/-!
# Every good model has the silent rooms

`ManyRooms S G n` is what the proof uses about the group.  `SilentRooms S d n η C ε` is what one model of size `d` delivers.
Here we show `ManyRooms.exists_silentRooms`: for every `η > 0` there is a number `C` such that, for every `ε > 0`, every good
enough model that sends `c` near `-1` has silent rooms with the numbers `η`, `C` and `ε`.

* `ManyRooms.corridor`: the rooms `i + 1, i + 2, …` are a corridor whose first room is room `i + 1`;
* `ManyRooms.exists_average`: so one average makes this room silent, in all actions by isometries;
* `late_notice`: if `z x = c x z` and `c` is near `-1`, then `z` turns `x` nearly into `-x`;
* the fields `hang`, `blind_w`, `blind_x` and `check` are `Crew.late_hang`, `Crew.late_blind` and `Crew.late_still`.

The averages and the number `C` are chosen before `ε` and before the model.
-/

set_option autoImplicit false

open Filter
open scoped Matrix ComplexOrder

namespace GroupApproximation.TwoTapes.Silent

open Hotel Labels

noncomputable section

/-! ### The lamp in a good model -/

/-- If `A` is near `C X` and `C` is near `-1`, then `A` is near `-X`. -/
theorem mnorm_add_le_of_near {d : ℕ} (A C X : UMat d) {a b : ℝ}
    (h1 : mnorm ((A : Mat d) - ((C * X : UMat d) : Mat d)) ≤ a) (h2 : mnorm ((C : Mat d) + 1) ≤ b) :
    mnorm ((A : Mat d) + (X : Mat d)) ≤ a + b := by
  have e1 : ((C * X : UMat d) : Mat d) = (C : Mat d) * (X : Mat d) := rfl
  have e2 : (A : Mat d) + (X : Mat d)
      = ((A : Mat d) - ((C * X : UMat d) : Mat d)) + ((C : Mat d) + 1) * (X : Mat d) := by
    rw [e1, Matrix.add_mul, Matrix.one_mul]
    abel
  rw [e2]
  refine (mnorm_add_le _ _).trans ?_
  rw [mnorm_mul_unitary]
  exact add_le_add h1 h2

/-- **The check notices the lamp.**  If `z x = c x z`, then `z` turns `x` nearly into `-x`, as soon as `c` is near `-1`. -/
theorem late_notice {G : Type} [Group G] {z x c : G} (hz : z * z = 1) (hx : x * x = 1) (h : z * x = c * (x * z)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ M in TwoTapes.late G, mnorm ((M.2 c : Mat M.1) + 1) ≤ ε / 2 →
      mnorm (((hermU z M * hermU x M * (hermU z M)⁻¹ : UMat M.1) : Mat M.1) + (hermU x M : Mat M.1)) ≤ ε := by
  have h1 := ((near_hermU hz).mul (near_hermU hx)).mul (near_hermU hz).inv
  have h2 := (Near.of c).mul (near_hermU hx)
  have e : z * x * z⁻¹ = c * x := by rw [h, ← mul_assoc, mul_inv_cancel_right]
  rw [e] at h1
  filter_upwards [near_close h1 h2 (half_pos hε)] with M h3 hc
  exact (mnorm_add_le_of_near (hermU z M * hermU x M * (hermU z M)⁻¹) (M.2 c) (hermU x M) h3 hc).trans_eq (add_halves ε)

namespace ManyRooms

variable {S G : Type} [Group G] {n : ℕ} (D : ManyRooms S G n)

/-! ### One average for each room -/

/-- One room further on. -/
theorem corr_next (i : Fin n) (t : S) :
    D.τ * D.corr ((i : ℕ) + 1) t * D.τ⁻¹ = D.corr ((i : ℕ) + 2) t := (D.corr_succ ((i : ℕ) + 1) t).symm

/-- The rooms `i + 1, i + 2, …` are a corridor. -/
def corridor (i : Fin n) : Corridor S G where
  s := D.s
  corr := D.corr ((i : ℕ) + 1)
  τ := D.τ
  corr_mem := D.corr_mem _
  τ_mem := D.τ_mem
  corr_sq := D.corr_sq _
  room_comm := fun t t' => by
    show Commute (D.corr ((i : ℕ) + 1) t * (D.τ * D.corr ((i : ℕ) + 1) t * D.τ⁻¹))
      (D.τ * D.corr ((i : ℕ) + 1) t' * D.τ⁻¹)
    rw [D.corr_next i t, D.corr_next i t', D.corr_mul i t]
    exact D.room_comm i t t'

/-- Its first room is room `i + 1`. -/
theorem corridor_room (i : Fin n) : (D.corridor i).room = fun t => Unseen.copyBy D.σ (D.p i) (D.s t) := by
  funext t
  show D.corr ((i : ℕ) + 1) t * (D.τ * D.corr ((i : ℕ) + 1) t * D.τ⁻¹) = _
  rw [D.corr_next i t, D.corr_mul i t]

variable [Fintype S]

/-- **One average makes room `i + 1` silent**, in all actions by isometries. -/
theorem exists_average (i : Fin n) (hS : Nonempty S) {η : ℝ} (hη : 0 < η) :
    ∃ Λ : MonoidAlgebra ℝ G, IsAvg Λ ∧ (∃ C, 0 ≤ C ∧ Lamps.Ctl D.s Λ C) ∧
      ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
        (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v,
          Lamps.en (fun t => Unseen.copyBy D.σ (D.p i) (D.s t)) Φ (Φ Λ v) ≤ η ^ 2 * Lamps.en D.s Φ v := by
  have h := (D.corridor i).exists_silent hS (pow_pos hη 2)
  rw [D.corridor_room i] at h
  exact h

end ManyRooms

/-! ### All together -/

/-- **Every good model has the silent rooms**, if it sends `c` near `-1`.  The number `C` does not depend on `ε`. -/
theorem ManyRooms.exists_silentRooms {S G : Type} [Fintype S] [Group G] {n : ℕ} (D : ManyRooms S G n) (hS : Nonempty S)
    {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ M in TwoTapes.late G,
      mnorm ((M.2 D.c : Mat M.1) + 1) ≤ ε / 2 → Nonempty (SilentRooms S M.1 n η C ε) := by
  -- the averages, and one constant for all of them
  choose Λ hΛ hctl hsilent using fun i => D.exists_average i hS hη
  obtain ⟨C₁, hC₁, hnear⟩ := exists_unif (κ := Fin n) (P := fun i C => Lamps.Ctl D.s (Λ i) C)
    (fun _ _ _ hC h => h.weaken hC) hctl
  obtain ⟨C₂, hC₂, hz⟩ := Lamps.exists_ctl D.z_mem
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun ε hε => ?_⟩
  -- what holds in a good model
  have e0 : ∀ᶠ M in TwoTapes.late G, ∀ (i : Fin n) (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm ((fun j => avgLin M.2 (Λ i) (Z j)) - Z) ≤ C₁ * energy (Lamps.fam M D.s) Z + ε := by
    refine eventually_all.2 fun i => ?_
    filter_upwards [(boundedLists G).near_le hC₁ (hnear i) hε] with M h ι _ Z hZ
    have h1 := h ι Z hZ
    rwa [act_eq] at h1
  have e1 : ∀ᶠ M in TwoTapes.late G, ∀ (i : Fin n) (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      energy (Lamps.fam M fun t => Unseen.copyBy D.σ (D.p i) (D.s t)) (fun j => avgLin M.2 (Λ i) (Z j))
        ≤ η * energy (Lamps.fam M D.s) Z + ε := by
    refine eventually_all.2 fun i => ?_
    filter_upwards [Lamps.late_energy_le D.s (fun t => Unseen.copyBy D.σ (D.p i) (D.s t)) (Λ i) hη.le (hsilent i) hε]
      with M h ι _ Z hZ
    have h1 := h ι Z hZ
    rwa [act_eq] at h1
  have e2 : ∀ᶠ M in TwoTapes.late G, ∀ (i j : Fin n) (t : S), j ≠ i → ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lconj (Crew.seen D.σ (D.p i) (D.s t) M) (lconj (hermU (D.p j) M) Z) - lconj (hermU (D.p j) M) Z)
        ≤ lnorm (lconj (M.2 (Unseen.copyBy D.σ (D.p i) (D.s t))) Z - Z) + ε := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun t => ?_
    rcases eq_or_ne j i with hij | hij
    · exact Eventually.of_forall fun M h => absurd hij h
    · filter_upwards [Crew.late_hang D.σ_sq (D.p_sq i) (D.p_sq j) (D.room_comm_p i j hij.symm t).symm hε] with M h _ using h
  have e3 : ∀ᶠ M in TwoTapes.late G, ∀ (i : Fin n) (t : S),
      mnorm (((Crew.seen D.σ (D.p i) (D.s t) M * hermU D.z M * (Crew.seen D.σ (D.p i) (D.s t) M)⁻¹ : UMat M.1) : Mat M.1)
        - (hermU D.z M : Mat M.1)) ≤ ε :=
    eventually_all.2 fun i => eventually_all.2 fun t =>
      Crew.late_blind D.σ_sq (D.p_sq i) D.z_sq (D.room_comm_z i t) hε
  have e4 : ∀ᶠ M in TwoTapes.late G, ∀ (i : Fin n) (t : S),
      mnorm (((Crew.seen D.σ (D.p i) (D.s t) M * hermU D.x M * (Crew.seen D.σ (D.p i) (D.s t) M)⁻¹ : UMat M.1) : Mat M.1)
        - (hermU D.x M : Mat M.1)) ≤ ε :=
    eventually_all.2 fun i => eventually_all.2 fun t =>
      Crew.late_blind D.σ_sq (D.p_sq i) D.x_sq (D.room_comm_x i t) hε
  have e5 : ∀ᶠ M in TwoTapes.late G, ∀ (i : Fin n) (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lconj (hermU D.z M) (lconj (hermU (D.p i) M) Z) - lconj (hermU (D.p i) M) Z)
        ≤ C₂ * energy (Lamps.fam M D.s) Z + ε :=
    eventually_all.2 fun i => Crew.late_still (D.p_sq i) D.z_sq (D.z_comm_p i).symm hC₂ hz hε
  filter_upwards [e0, e1, e2, e3, e4, e5, late_notice D.z_sq D.x_sq D.notice hε] with M h0 h1 h2 h3 h4 h5 h6 hc
  have hle₁ : C₁ ≤ C₁ + C₂ := le_add_of_nonneg_right hC₂
  have hle₂ : C₂ ≤ C₁ + C₂ := le_add_of_nonneg_left hC₁
  exact ⟨{
    g := Lamps.fam M D.s
    u := hermU D.σ M
    r := fun i => hermU (D.p i) M
    c := fun i => Lamps.fam M fun t => Unseen.copyBy D.σ (D.p i) (D.s t)
    w := hermU D.z M
    x := hermU D.x M
    L := fun i => avgLin M.2 (Λ i)
    u_sq := hermU_sq _ M
    r_sq := fun i => hermU_sq _ M
    w_sq := hermU_sq _ M
    x_sq := hermU_sq _ M
    L_star := fun i m => avgLin_star M.2 _ m
    L_bdd := fun i ι _ Z hZ => by
      have h8 := (hΛ i).bdd M.2 hZ
      rwa [act_eq] at h8
    L_honest := fun i ι _ Z v hv hZ => by
      have h8 := honest_act (hΛ i) M.2 hv hZ
      rwa [act_eq] at h8
    near := fun i ι _ Z hZ => (h0 i ι Z hZ).trans
      (add_le_add (mul_le_mul_of_nonneg_right hle₁ (energy_nonneg _ _)) le_rfl)
    silent := fun i ι _ Z hZ => h1 i ι Z hZ
    hang := fun i j hj t ι _ Z hZ => h2 i j t hj ι Z hZ
    blind_w := fun i t => h3 i t
    blind_x := fun i t => h4 i t
    check := fun i ι _ Z hZ => (h5 i ι Z hZ).trans
      (add_le_add (mul_le_mul_of_nonneg_right hle₂ (energy_nonneg _ _)) le_rfl)
    notice := h6 hc }⟩

end

end GroupApproximation.TwoTapes.Silent
