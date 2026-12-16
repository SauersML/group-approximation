import GroupApproximation.TwoTapes.Lamps.Late
import GroupApproximation.TwoTapes.Lamps.Smooth

/-!
# Lemma 6: leave one room out

`LampRooms` states what one good model with `c` near `-1` delivers, and what the contradiction consumes;
no group is mentioned.  It differs from the structure `Rooms` of the proof for `2V` in one point: the two
unitaries `H` and `B` nearly anticommute, and nothing is asked about `B` and the lists in the rooms.

* `leave_core`: the estimate, for one matrix size;
* `exists_lampRooms`: every good enough model in which `c` is close enough to `-1` carries `LampRooms`.
-/

open Filter Matrix
open scoped Matrix ComplexOrder

namespace GroupApproximation.TwoTapes.Lamps

set_option linter.unusedSectionVars false

noncomputable section

/-- Data for both halves: `m` rooms and the tolerance `ε`. -/
structure LampRooms (d m : ℕ) (ε : ℝ) where
  /-- labels of the programs -/
  σ : Type
  [fσ : Fintype σ]
  /-- the programs of the half `s` -/
  gen : Bool → σ → UMat d
  /-- the allowed energy, common to both halves -/
  α : ℝ
  hα : 0 ≤ α
  /-- the doors -/
  p : Bool → Fin m → UMat d
  /-- the change of all signs of a half, behind the door `0` -/
  H : Bool → UMat d
  /-- the switch, behind the door `0` -/
  B : Bool → UMat d
  /-- they nearly anticommute -/
  anti : ∀ s, mnorm ((H s : Mat d) * (B s : Mat d) + (B s : Mat d) * (H s : Mat d)) ≤ ε
  /-- `H` nearly commutes with every good list placed in another room -/
  commH : ∀ s {ι : Type} [Fintype ι] (X : ι → Mat d), Good (gen s) α X → ∀ j,
    lnorm (fun i => (H s : Mat d) * lconj (p s j) X i - lconj (p s j) X i * (H s : Mat d)) ≤ ε
  /-- the test list without room `i`, seen from room `i`, is close to a good list of the other half -/
  leave : ∀ s {ι : Type} [Fintype ι] (X : ι → Mat d), Good (gen s) α X → ∀ i : Fin m,
    ∃ (μ : Type) (_ : Fintype μ) (E D : μ → Mat d),
      cov E = cov (lconj (p s i)⁻¹
        (testList (lavg fun j : {j : Fin m // j ≠ i} => lconj (p s j) X) (B s))) ∧
      Good (gen (!s)) α D ∧ lnorm (E - D) ≤ ε

attribute [instance] LampRooms.fσ

/-- **Leave one room out**, for one matrix size.  The operation `O t` first makes a list calm and then
moves it from the room `t` to the omitted room; `v t` are the unitaries of the model for the same move. -/
theorem leave_core {d : ℕ} {σ ι κ τ : Type} [Fintype σ] [Fintype ι] [Fintype κ] [Fintype τ] [Nonempty τ]
    (hd : d ≠ 0) (uA uD : σ → UMat d) (O : Option τ → ListOp d) (v : Option τ → UMat d)
    {r ε₁ C₂ η α : ℝ} (hr : 0 ≤ r) (hε₁ : 0 ≤ ε₁) (hC₂ : 0 ≤ C₂) (h0 : 0 < η) (h1 : η ≤ 1) (hα : 0 ≤ α)
    (hO : ∀ t (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → Bdd (O t ι Z))
    (hE : ∀ t (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → energy uD (O t ι Z) ≤ r * energy uA Z + ε₁)
    (hV : ∀ t (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z →
      lnorm (lconj (v t) Z - O t ι Z) ≤ C₂ * energy uA Z + ε₁)
    (hnum1 : 3 * (r * α + ε₁) ≤ √η * α) (hnum2 : 3 * (C₂ * α + ε₁) ≤ η)
    {X : ι → Mat d} (hX : Good uA α X) {Q : κ → Mat d} (hQ : Good uA α Q) :
    ∃ (μ : Type) (_ : Fintype μ) (E W : μ → Mat d),
      cov E = cov (mixT (lavg fun t : τ => lconj (v (some t)) X) (lconj (v none) Q)) ∧
        Good uD α W ∧ lnorm (E - W) ≤ η + 2 * √η := by
  have he₁ : 0 ≤ r * α + ε₁ := by positivity
  have he₂ : 0 ≤ C₂ * α + ε₁ := by positivity
  -- one factor
  have hone : ∀ {ν : Type} [Fintype ν] {Z : ν → Mat d}, Good uA α Z → ∀ t,
      Bdd (O t ν Z) ∧ energy uD (O t ν Z) ≤ r * α + ε₁ ∧ lnorm (lconj (v t) Z - O t ν Z) ≤ C₂ * α + ε₁ := by
    intro ν _ Z hZ t
    have hZb := hZ.2.1.bdd
    exact ⟨hO t ν Z hZb, (hE t ν Z hZb).trans (by gcongr; exact hZ.2.2),
      (hV t ν Z hZb).trans (by gcongr; exact hZ.2.2)⟩
  -- the two inner lists
  have hY₀F : Full (lavg fun t : τ => lconj (v (some t)) X) := Full.lavg fun t => hX.2.1.lconj _
  have hQ₀F : Full (lconj (v none) Q) := hQ.2.1.lconj _
  have hY₁B : Bdd (lavg fun t : τ => O (some t) ι X) := Bdd.lavg fun t => (hone hX (some t)).1
  have hQ₁B : Bdd (O none κ Q) := (hone hQ none).1
  have hTe := energy_mixT_le uD hY₁B hQ₁B (energy_lavg_le uD he₁ fun t => (hone hX (some t)).2.1)
    (hone hQ none).2.1
  have hTd := lnorm_mixT_sub_le hY₀F.bdd hY₁B hQ₀F.bdd hQ₁B
    (lnorm_lavg_sub_le he₂ fun t => (hone hX (some t)).2.2) (hone hQ none).2.2
  obtain ⟨E, W, hE', hW, hEW⟩ := exists_good_near hd uD (hY₀F.mixT hQ₀F)
    ((LSym.lavg fun t => hX.1.lconj _).mixT (hQ.1.lconj _)) (hY₁B.mixT hQ₁B) h0 h1 hα (hTd.trans hnum2)
    (hTe.trans hnum1)
  exact ⟨_, inferInstance, E, W, hE', hW, hEW⟩

/-- The choice of the allowed energy and of the error, after all constants are known. -/
theorem exists_params {C₂ C₃ η ε : ℝ} (h₂ : 0 ≤ C₂) (h₃ : 0 ≤ C₃) (hη0 : 0 < η) (hη1 : η ≤ 1) (hε : 0 < ε) :
    ∃ α ε₁ : ℝ, 0 < α ∧ 0 < ε₁ ∧ 3 * (√η / 6 * α + ε₁) ≤ √η * α ∧ 3 * (C₂ * α + ε₁) ≤ η ∧
      C₃ * α + 2 * ε₁ ≤ ε := by
  have hq0 : 0 < √η := Real.sqrt_pos.2 hη0
  have hq1 : √η ≤ 1 := Real.sqrt_le_one.2 hη1
  obtain ⟨α, hα⟩ : ∃ α, α = min (η / (6 * (C₂ + 1))) (ε / (2 * (C₃ + 1))) := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; exact lt_min (by positivity) (by positivity)
  have h4 : α * (6 * (C₂ + 1)) ≤ η := (le_div_iff₀ (by positivity)).1 (hα ▸ min_le_left _ _)
  have h5 : α * (2 * (C₃ + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (hα ▸ min_le_right _ _)
  have h6 : √η * α ≤ α := mul_le_of_le_one_left hα0.le hq1
  have h7 : 0 ≤ C₂ * α := mul_nonneg h₂ hα0.le
  have h8 : 0 ≤ C₃ * α := mul_nonneg h₃ hα0.le
  exact ⟨α, √η * α / 6, hα0, by positivity, by linarith, by linarith, by linarith⟩

variable {P G : Type} [Group P] [Group G] (D : LampData P G) {σ : Type} [Fintype σ] (s : σ → P)

/-- `g` turns small displacement by the copies in the half `b` into small displacement by the half `!b`. -/
def DoorBound (b : Bool) (g : G) (C : ℝ) : Prop :=
  ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ →
      ∀ v, en (pr D s (!b)) Φ (Φ (gl g) v) ≤ C * en (cop D s b) Φ v

variable {D s} in
theorem DoorBound.weaken {b : Bool} {g : G} {C C' : ℝ} (h : DoorBound D s b g C) (hC : C ≤ C') :
    DoorBound D s b g C' := fun H _ _ Φ hΦ v =>
  (h H Φ hΦ v).trans (mul_le_mul_of_nonneg_right hC (en_nonneg _ Φ v))

variable {s} in
theorem exists_doorBound (hgen : Subgroup.closure (Set.range s) = ⊤) (b : Bool) (g : G)
    (hg : ∀ a, ∃ a', D.half (!b) a * g = g * D.half b (D.zero a')) :
    ∃ C, 0 ≤ C ∧ DoorBound D s b g C := by
  choose a' ha' using hg
  obtain ⟨C, _, h⟩ := exists_unif (κ := σ)
    (P := fun x C => Ctl (cop D s b) (gl (D.half b (D.zero (a' (s x))))) C)
    (fun _ _ _ hC h => h.weaken hC)
    fun x => exists_ctl (mem_closure_range hgen ((D.half b).comp D.zero) (a' (s x)))
  refine ⟨Fintype.card σ * C ^ 2, by positivity, fun H _ _ Φ hΦ v => ?_⟩
  have h1 : ∀ x, ‖Φ (gl (pr D s (!b) x)) (Φ (gl g) v) - Φ (gl g) v‖ ^ 2 ≤ C ^ 2 * en (cop D s b) Φ v := by
    intro x
    have h2 : Φ (gl (pr D s (!b) x)) (Φ (gl g) v) - Φ (gl g) v
        = Φ (gl g) (Φ (gl (D.half b (D.zero (a' (s x))))) v - v) := by
      rw [map_sub, gl_apply_mul, gl_apply_mul, pr, ha']
    rw [h2, hΦ]
    exact (h x).sq_le Φ hΦ v
  refine (Finset.sum_le_sum fun x _ => h1 x).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

variable [Nonempty σ] (hs : ∀ x, s x * s x = 1)

theorem isAvg_smoothL (b : Bool) (N p : ℕ) : IsAvg (smoothL D s hs b (N + 1) p) :=
  IsAvg.uavg fun _ => (IsAvg.single _).mul
    (IsAvg.uavg fun _ => (IsAvg.uavg fun _ => IsAvg.uavg fun _ => IsAvg.single _).pow _)

/-- The switch is a good list for the half with which it commutes, once the model is good enough. -/
theorem late_good_pairQ (b : Bool) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ M in late G, Good (fam M (pr D s b)) α (pairQ (M.2 (D.y b))) := by
  have hc : (0 : ℝ) < Fintype.card σ := Nat.cast_pos.2 Fintype.card_pos
  filter_upwards [(eventually_all (ι := σ)).2 fun x => late_commute (D.y_comm b (s x)) (div_pos hα hc)]
    with M hM
  refine ⟨LSym.lsymm _, Full.pairQ _, ?_⟩
  rw [pairQ, energy_lsymm]
  refine (energy_unit_le (fam M (pr D s b)) (M.2 (D.y b)) (r := α / Fintype.card σ) fun x => hM x).trans_eq ?_
  field_simp

/-- If `c` is near `-1`, the change of all signs and the switch nearly anticommute. -/
theorem late_anti (b : Bool) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in late G,
    mnorm ((M.2 D.c : Mat M.1) + 1) ≤ ε / 2 →
      mnorm ((M.2 (D.half (!b) D.z) : Mat M.1) * (M.2 (D.y b) : Mat M.1)
        + (M.2 (D.y b) : Mat M.1) * (M.2 (D.half (!b) D.z) : Mat M.1)) ≤ ε := by
  have h4 : 0 < ε / 4 := by positivity
  filter_upwards [((Near.of (D.half (!b) D.z)).mul (Near.of (D.y b))) _ h4,
    ((Near.of D.c).mul ((Near.of (D.y b)).mul (Near.of (D.half (!b) D.z)))) _ h4] with M h1 h2 hc
  rw [D.sign b] at h1
  rw [mnorm_sub_rev] at h2
  set Z : UMat M.1 := M.2 (D.half (!b) D.z) with hZ
  set Y : UMat M.1 := M.2 (D.y b) with hY
  have e : (Z : Mat M.1) * (Y : Mat M.1) + (Y : Mat M.1) * (Z : Mat M.1)
      = (((Z * Y : UMat M.1) : Mat M.1) - ((M.2 D.c * (Y * Z) : UMat M.1) : Mat M.1))
        + ((M.2 D.c : Mat M.1) + 1) * ((Y * Z : UMat M.1) : Mat M.1) := by
    change _ = ((Z : Mat M.1) * (Y : Mat M.1) - (M.2 D.c : Mat M.1) * ((Y : Mat M.1) * (Z : Mat M.1)))
        + ((M.2 D.c : Mat M.1) + 1) * ((Y : Mat M.1) * (Z : Mat M.1))
    rw [Matrix.add_mul, Matrix.one_mul]; abel
  rw [e]
  refine (mnorm_add_le _ _).trans ?_
  rw [mnorm_mul_unitary]
  have h3 := mnorm_sub_le ((Z * Y : UMat M.1) : Mat M.1) (M.2 (D.c * (D.y b * D.half (!b) D.z)) : Mat M.1)
    ((M.2 D.c * (Y * Z) : UMat M.1) : Mat M.1)
  linarith

set_option maxHeartbeats 4000000 in
include hs in
/-- **Leave one room out**, in the form consumed by the linear algebra. -/
theorem exists_lampRooms (hgen : Subgroup.closure (Set.range s) = ⊤) {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, M.1 ≠ 0 → mnorm ((M.2 D.c : Mat M.1) + 1) ≤ ε / 2 → Nonempty (LampRooms M.1 n ε) := by
  classical
  -- from the room `t` to the room `i`
  let ch : Bool → Fin n → Option (Fin n) → G := fun b i t =>
    (D.door b (roomIdx (some i)))⁻¹ * D.door b (roomIdx t)
  obtain ⟨C₁, hC₁, h₁⟩ := exists_unif (κ := {q : Bool × Fin n × Option (Fin n) // q.2.2 ≠ some q.2.1})
    (P := fun q C => DoorBound D s q.1.1 (ch q.1.1 q.1.2.1 q.1.2.2) C) (fun _ _ _ hCC hq => hq.weaken hCC)
    (fun q => exists_doorBound D hgen q.1.1 _ (D.door_spec q.1.1 _ _ (roomIdx_ne q.2)))
  -- the tolerance of the completion and the contraction
  obtain ⟨η, hη⟩ : ∃ η, η = min 1 ((ε / 3) ^ 2) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := by rw [hη]; exact min_le_left _ _
  have hq0 : 0 < √η := Real.sqrt_pos.2 hη0
  have hqε : √η ≤ ε / 3 := Real.sqrt_le_iff.2 ⟨by positivity, by rw [hη]; exact min_le_right _ _⟩
  have hηq : η ≤ √η := Real.le_sqrt_of_sq_le (by nlinarith)
  have hρ0 : 0 < (√η / 6) ^ 2 / (C₁ + 1) := by positivity
  -- copies are free
  obtain ⟨N, p, hsm⟩ := exists_smooth D hs hgen hρ0
  obtain ⟨C₂, hC₂, hdr⟩ := ctl_smoothL D hs hgen N p
  let L : Bool → MonoidAlgebra ℝ G := fun b => smoothL D s hs b (N + 1) p
  -- the change of signs, seen from another room
  have hroom : ∀ q : Bool × Fin n, ∃ w, (D.door q.1 (roomIdx (some q.2)))⁻¹
      * (D.door q.1 (roomIdx (none : Option (Fin n))) * D.half (!q.1) D.z
        * (D.door q.1 (roomIdx (none : Option (Fin n))))⁻¹) * D.door q.1 (roomIdx (some q.2)) = D.half q.1 w := by
    rintro ⟨b, j⟩
    obtain ⟨a', ha⟩ := D.door_spec b (roomIdx (none : Option (Fin n))) (roomIdx (some j))
      (roomIdx_ne (i := j) (t := none) (by simp)).symm D.z
    refine ⟨D.zero a', ?_⟩
    have e : D.half (!b) D.z = (D.door b (roomIdx (none : Option (Fin n))))⁻¹ * D.door b (roomIdx (some j))
        * D.half b (D.zero a')
        * ((D.door b (roomIdx (none : Option (Fin n))))⁻¹ * D.door b (roomIdx (some j)))⁻¹ := by
      rw [← ha, mul_inv_cancel_right]
    show (D.door b (roomIdx (some j)))⁻¹ * (D.door b (roomIdx (none : Option (Fin n))) * D.half (!b) D.z
      * (D.door b (roomIdx (none : Option (Fin n))))⁻¹) * D.door b (roomIdx (some j)) = D.half b (D.zero a')
    rw [e]; group
  choose w hw using hroom
  obtain ⟨C₃, hC₃, h₃⟩ := exists_unif (κ := Bool × Fin n)
    (P := fun q C => Ctl (pr D s q.1) (gl (D.half q.1 (w q))) C)
    (fun _ _ _ hCC hq => hq.weaken hCC) (fun q => exists_ctl (mem_closure_range hgen (D.half q.1) (w q)))
  -- the allowed energy and the error
  obtain ⟨α, ε₁, hα, hε₁, hnum1, hnum2, hnum3⟩ := exists_params hC₂ hC₃ hη0 hη1 hε
  -- the unitaries of the rooms
  let U : ∀ M : Model G, Bool → Option (Fin n) → UMat M.1 := fun M b t => M.2 (D.door b (roomIdx t))
  let R : ∀ M : Model G, Bool → G → UMat M.1 := fun M b y => U M b none * M.2 y * (U M b none)⁻¹
  -- finitely many conditions on the model
  have ev1 := (eventually_all (ι := {q : Bool × Fin n × Option (Fin n) // q.2.2 ≠ some q.2.1})).2 fun q =>
    late_energy_le (pr D s q.1.1) (pr D s (!q.1.1)) (gl (ch q.1.1 q.1.2.1 q.1.2.2) * L q.1.1)
      (r := √η / 6) (by positivity) (fun H _ _ Φ hΦ v => by
        rw [map_mul, Module.End.mul_apply]
        refine (h₁ q H Φ hΦ _).trans ?_
        have hE0 := en_nonneg (pr D s q.1.1) Φ v
        calc C₁ * en (cop D s q.1.1) Φ (Φ (L q.1.1) v)
            ≤ C₁ * ((√η / 6) ^ 2 / (C₁ + 1) * en (pr D s q.1.1) Φ v) := by
              gcongr; exact hsm q.1.1 H Φ hΦ v
          _ = C₁ / (C₁ + 1) * ((√η / 6) ^ 2 * en (pr D s q.1.1) Φ v) := by ring
          _ ≤ 1 * ((√η / 6) ^ 2 * en (pr D s q.1.1) Φ v) := by
              gcongr
              exact (div_le_one (by positivity)).2 (by linarith)
          _ = _ := one_mul _) hε₁
  have ev2 := (eventually_all (ι := Bool × Fin n × Option (Fin n))).2 fun q =>
    late_near_le (pr D s q.1) (gl (ch q.1 q.2.1 q.2.2) * L q.1) (ch q.1 q.2.1 q.2.2) hC₂
      (fun H _ _ Φ hΦ v => by
        rw [map_mul, Module.End.mul_apply, ← map_sub, hΦ]
        exact (hdr q.1).sq_le Φ hΦ v) (half_pos hε₁)
  have ev3 := (eventually_all (ι := Bool × Fin n)).2 fun q => late_ctl hC₃ (h₃ q) hε₁
  have ev4 := (eventually_all (ι := Bool)).2 fun b => late_good_pairQ D s b hα
  have ev5 := (eventually_all (ι := Bool × Fin n × Option (Fin n))).2 fun q =>
    Near.lconj_sub (u := fun M => (U M q.1 (some q.2.1))⁻¹ * U M q.1 q.2.2)
      (v := fun M => M.2 (ch q.1 q.2.1 q.2.2)) (g := ch q.1 q.2.1 q.2.2)
      ((Near.of _).inv.mul (Near.of _)) (Near.of _) (half_pos hε₁)
  have ev6 := (eventually_all (ι := Bool × Fin n)).2 fun q =>
    Near.lconj_sub (u := fun M => (U M q.1 (some q.2))⁻¹ * R M q.1 (D.half (!q.1) D.z) * U M q.1 (some q.2))
      (v := fun M => M.2 (D.half q.1 (w q))) (g := D.half q.1 (w q))
      (by
        rw [← hw q]
        exact ((Near.of _).inv.mul (((Near.of _).mul (Near.of _)).mul (Near.of _).inv)).mul (Near.of _))
      (Near.of _) hε₁
  have ev7 := (eventually_all (ι := Bool)).2 fun b => late_anti D b hε
  filter_upwards [ev1, ev2, ev3, ev4, ev5, ev6, ev7] with M e1 e2 e3 e4 e5 e6 e7 hd hc
  refine ⟨{ σ := σ, gen := fun b => fam M (pr D s b), α := α, hα := hα.le, p := fun b j => U M b (some j),
            H := fun b => R M b (D.half (!b) D.z), B := fun b => R M b (D.y b),
            anti := ?_, commH := ?_, leave := ?_ }⟩
  · intro b
    refine le_of_eq_of_le ?_ (e7 b hc)
    have h1 : ∀ y z : G, (R M b y : Mat M.1) * (R M b z : Mat M.1)
        = (U M b none : Mat M.1) * ((M.2 y : Mat M.1) * (M.2 z : Mat M.1)) * (U M b none : Mat M.1)ᴴ := by
      intro y z
      change (((R M b y) * (R M b z) : UMat M.1) : Mat M.1)
        = ((U M b none * (M.2 y * M.2 z) * (U M b none)⁻¹ : UMat M.1) : Mat M.1)
      congr 1; simp only [R]; group
    show mnorm ((R M b (D.half (!b) D.z) : Mat M.1) * (R M b (D.y b) : Mat M.1)
      + (R M b (D.y b) : Mat M.1) * (R M b (D.half (!b) D.z) : Mat M.1)) = _
    rw [h1, h1, ← Matrix.add_mul, ← Matrix.mul_add, mnorm, msq_conj, mnorm]
  · intro b ι _ X hX j
    show lnorm (fun i => (R M b (D.half (!b) D.z) : Mat M.1) * lconj (U M b (some j)) X i
      - lconj (U M b (some j)) X i * (R M b (D.half (!b) D.z) : Mat M.1)) ≤ ε
    rw [lnorm_comm_room]
    have h1 := e6 (b, j) ι X hX.2.1.bdd
    have h2 := e3 (b, j) ι X hX.2.1.bdd
    have h3 : C₃ * energy (fam M (pr D s b)) X ≤ C₃ * α := by gcongr; exact hX.2.2
    dsimp only at h1 h2
    linarith [lnorm_sub_le (lconj ((U M b (some j))⁻¹ * R M b (D.half (!b) D.z) * U M b (some j)) X)
      (lconj (M.2 (D.half b (w (b, j)))) X) X]
  · intro b ι _ X hX i
    haveI : Nonempty {j : Fin n // j ≠ i} := by
      haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
      obtain ⟨j, hj⟩ := exists_ne i; exact ⟨⟨j, hj⟩⟩
    -- the rooms that are used
    let lab : Option {j : Fin n // j ≠ i} → Option (Fin n) := fun t => t.map Subtype.val
    have hlab : ∀ t, lab t ≠ some i := by
      rintro (_ | ⟨j, hj⟩)
      · simp [lab]
      · simpa [lab] using hj
    obtain ⟨μ, iμ, E, W, hE, hW, hEW⟩ := leave_core hd (fam M (pr D s b)) (fam M (pr D s (!b)))
      (fun t ι _ Z => TwoTapes.act M.2 Z (gl (ch b i (lab t)) * L b)) (fun t => (U M b (some i))⁻¹ * U M b (lab t))
      (r := √η / 6) (by positivity) hε₁.le hC₂ hη0 hη1 hα.le
      (fun t ι _ Z hZ => ((IsAvg.single _).mul (isAvg_smoothL D s hs b N p)).bdd M.2 hZ)
      (fun t ι _ Z hZ => e1 ⟨(b, i, lab t), hlab t⟩ ι Z hZ)
      (fun t ι _ Z hZ => by
        have h1 := e2 (b, i, lab t) ι Z hZ
        have h2 := e5 (b, i, lab t) ι Z hZ
        rw [lnorm_sub_rev] at h1
        dsimp only at h1 h2
        linarith [lnorm_sub_le (lconj ((U M b (some i))⁻¹ * U M b (lab t)) Z) (lconj (M.2 (ch b i (lab t))) Z)
          (TwoTapes.act M.2 Z (gl (ch b i (lab t)) * L b))])
      hnum1 hnum2 hX (e4 b)
    refine ⟨μ, iμ, E, W, ?_, hW, hEW.trans (by linarith)⟩
    rw [hE]
    refine congrArg cov ?_
    have hR : R M b (D.y b) = U M b none * M.2 (D.y b) * (U M b none)⁻¹ := rfl
    rw [testList_eq, lconj_mixT, lconj_lavg, hR, pairQ_conj, ← lconj_mul]
    simp only [← lconj_mul]
    rfl

end

end GroupApproximation.TwoTapes.Lamps
