import GroupApproximation.TwoTapes.Interface
import GroupApproximation.TwoTapes.LeaveCore
import GroupApproximation.TwoTapes.ModelSmooth
import GroupApproximation.TwoTapes.Near

/-!
# Leave one room out

`exists_rooms`: for every number of rooms `n ≥ 2`, tolerance `ε` and separation `κ`, every good enough model of the group in which a fixed pair of
elements, placed in either half, has commutator of norm at least `κ`, carries the data `Rooms`.
Order of choices: the charts give `C₁`; then `η` and `ρ`; then `m` and `p`, which give `C₂` and `C₃`; then `α` and the error `ε₁`; then the model.
-/

open Filter Matrix
open scoped Matrix ComplexOrder

namespace GroupApproximation.TwoTapes

set_option linter.unusedSectionVars false

noncomputable section

/-- The choice of the allowed energy and of the error, after all constants are known. -/
theorem exists_params {C₁ C₂ C₃ ρ η ε : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (h₃ : 0 ≤ C₃) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hρ : 3 * C₁ * ρ ≤ √η / 2) (hη0 : 0 < η) (hη1 : η ≤ 1) (hε : 0 < ε) : ∃ α ε₁ : ℝ, 0 < α ∧ 0 < ε₁ ∧
      3 * ρ * (C₁ * (ρ * α + ε₁) + ε₁) + ε₁ ≤ √η * α ∧
      3 * (C₂ * α + 2 * ε₁) + (C₂ * (3 * (C₁ * (ρ * α + ε₁) + ε₁)) + ε₁) ≤ η ∧ C₃ * α + 2 * ε₁ ≤ ε := by
  set S := 3 * C₁ + 3 * C₂ + 3 * (C₂ * C₁) + C₃ + 7 with hS
  have h12 : 0 ≤ C₂ * C₁ := mul_nonneg h₂ h₁
  have hS0 : 0 < S := by positivity
  have hq0 : 0 < √η := Real.sqrt_pos.2 hη0
  have hq1 : √η ≤ 1 := Real.sqrt_le_one.2 hη1
  set a := min η ε / (2 * S) with ha
  have ha0 : 0 < a := div_pos (lt_min hη0 hε) (by positivity)
  have haS : 2 * S * a = min η ε := by rw [ha]; field_simp
  set e := √η * a / (2 * S) with he
  have he0 : 0 < e := by positivity
  have heS : 2 * S * e = √η * a := by rw [he]; field_simp
  have hea : e ≤ a := by
    have : 2 * S * e ≤ 2 * S * a := by rw [heS]; nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  have hSa : S * a ≤ min η ε / 2 := by linarith
  have hSe : S * e ≤ min η ε / 2 := (mul_le_mul_of_nonneg_left hea hS0.le).trans hSa
  have hm1 := min_le_left η ε
  have hm2 := min_le_right η ε
  have p1 := mul_nonneg h₁ he0.le
  have p2 := mul_nonneg h₂ he0.le
  have p3 := mul_nonneg h₃ he0.le
  have p12 := mul_nonneg h12 he0.le
  have q1 := mul_nonneg h₁ ha0.le
  have q2 := mul_nonneg h₂ ha0.le
  have q3 := mul_nonneg h₃ ha0.le
  have q12 := mul_nonneg h12 ha0.le
  have hSe' : S * e = 3 * (C₁ * e) + 3 * (C₂ * e) + 3 * (C₂ * C₁ * e) + C₃ * e + 7 * e := by rw [hS]; ring
  have hSa' : S * a = 3 * (C₁ * a) + 3 * (C₂ * a) + 3 * (C₂ * C₁ * a) + C₃ * a + 7 * a := by rw [hS]; ring
  refine ⟨a, e, ha0, he0, ?_, ?_, by linarith⟩
  · have r1 : 3 * C₁ * ρ * (ρ * a) ≤ √η / 2 * a := by
      calc 3 * C₁ * ρ * (ρ * a) ≤ √η / 2 * (1 * a) := by gcongr
        _ = √η / 2 * a := by ring
    have r2 : ρ * (C₁ * e) ≤ C₁ * e := mul_le_of_le_one_left p1 hρ1
    have r3 : ρ * e ≤ e := mul_le_of_le_one_left he0.le hρ1
    have r4 : 3 * ρ * (C₁ * (ρ * a + e) + e) + e = 3 * C₁ * ρ * (ρ * a) + 3 * (ρ * (C₁ * e)) + 3 * (ρ * e) + e := by ring
    rw [r4]; linarith
  · have r1 : ρ * (C₂ * C₁ * a) ≤ C₂ * C₁ * a := mul_le_of_le_one_left q12 hρ1
    have r2 : 3 * (C₂ * a + 2 * e) + (C₂ * (3 * (C₁ * (ρ * a + e) + e)) + e)
        = 3 * (C₂ * a) + 7 * e + 3 * (ρ * (C₂ * C₁ * a)) + 3 * (C₂ * C₁ * e) + 3 * (C₂ * e) := by ring
    rw [r2]; linarith

variable {G : Type} [Group G]

/-- Rooms are numbered from one; room zero is reserved. -/
def roomIdx {n : ℕ} (t : Option (Fin n)) : ℕ := t.elim 0 fun j => (j : ℕ) + 1

theorem roomIdx_ne {n : ℕ} {i : Fin n} {t : Option (Fin n)} (h : t ≠ some i) : roomIdx (some i) ≠ roomIdx t := by
  cases t with
  | none => simp [roomIdx]
  | some j => simp only [roomIdx, Option.elim, ne_eq, Nat.add_right_cancel_iff, ← Fin.ext_iff]; exact fun e => h (by rw [e])

theorem lconj_unit {d : ℕ} (u v : UMat d) : lconj u (fun _ : Unit => (v : Mat d)) = fun _ => ((u * v * u⁻¹ : UMat d) : Mat d) := rfl

theorem pairQ_conj {d : ℕ} (u v : UMat d) : pairQ (u * v * u⁻¹) = lconj u (pairQ v) := by
  rw [pairQ, pairQ, lconj_lsymm, lconj_unit]

/-- Commuting with a unitary is the same as being fixed by its conjugation. -/
theorem lnorm_comm_eq {d : ℕ} {ι : Type*} [Fintype ι] (u : UMat d) (X : ι → Mat d) :
    lnorm (fun i => (u : Mat d) * X i - X i * (u : Mat d)) = lnorm (lconj u X - X) := by
  rw [lnorm, lnorm, lsq, lsq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← msq_mul_unitary ((lconj u X - X) i) u]
  congr 1
  simp only [lconj, Pi.sub_apply, Matrix.sub_mul, Matrix.mul_assoc, coe_conjTranspose_mul, Matrix.mul_one]

/-- The conjugate of an element of the opposite half, seen from another room, moves lists of small energy little. -/
theorem lnorm_comm_room {d : ℕ} {ι : Type*} [Fintype ι] (u v : UMat d) (X : ι → Mat d) :
    lnorm (fun i => (u : Mat d) * lconj v X i - lconj v X i * (u : Mat d)) = lnorm (lconj (v⁻¹ * u * v) X - X) := by
  rw [lnorm_comm_eq, ← lnorm_lconj v⁻¹, lconj_sub, lconj_inv_lconj, ← lconj_mul, ← lconj_mul, mul_assoc]

/-- A unitary that nearly commutes with every generator is a one-entry list of small energy. -/
theorem energy_unit_le {d : ℕ} {σ : Type*} [Fintype σ] (u : σ → UMat d) (v : UMat d) {r : ℝ}
    (h : ∀ x, mnorm ((u x : Mat d) * (v : Mat d) - (v : Mat d) * (u x : Mat d)) ≤ r) :
    energy u (fun _ : Unit => (v : Mat d)) ≤ Fintype.card σ * r := by
  rw [energy_eq, edisp]
  refine (lnorm_lcat_le _).trans ?_
  calc ∑ x, lnorm (lconj (u x) (fun _ : Unit => (v : Mat d)) - fun _ : Unit => (v : Mat d)) ≤ ∑ _x : σ, r :=
        Finset.sum_le_sum fun x _ => by
          have h1 := h x
          rw [← lnorm_unit] at h1
          rw [← lnorm_comm_eq]
          exact h1
    _ = Fintype.card σ * r := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable (D : HalfData G) {σ : Type} [Fintype σ] [Nonempty σ] (s : σ → G) (hs : ∀ x, s x * s x = 1)

/-- The pair in room zero is a good list for the opposite half, once the model is good enough. -/
theorem late_good_pairQ (b : Bool) (k : G) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ M in late G, Good (genU D s M b) α (pairQ (M.2 (D.half (!b) k))) := by
  have hc : (0 : ℝ) < Fintype.card σ := Nat.cast_pos.2 Fintype.card_pos
  have hcomm : ∀ x, Commute (D.half b (s x)) (D.half (!b) k) := fun x => by
    cases b
    · exact D.half_comm _ _
    · exact (D.half_comm _ _).symm
  filter_upwards [(eventually_all (ι := σ)).2 fun x => late_commute (hcomm x) (div_pos hα hc)] with M hM
  refine ⟨LSym.lsymm _, Full.pairQ _, ?_⟩
  rw [pairQ, energy_lsymm]
  refine (energy_unit_le (genU D s M b) (M.2 (D.half (!b) k)) (r := α / Fintype.card σ) fun x => hM x).trans_eq ?_
  field_simp

/-- The group element that carries the fixed room to room `t`. -/
def roomElt (b : Bool) (m : ℕ) {n : ℕ} (t : Option (Fin n)) : G := D.chart b (roomIdx t) * D.mag b m

/-- `g` turns small `b`-energy into small `!b`-energy, with constant `C`, in late models. -/
def ChartBound (b : Bool) (g : G) (C : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ᶠ M : Model G in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
    energy (genU D s M (!b)) (lconj (M.2 g) Z) ≤ C * energy (genU D s M b) Z + e

/-- The element `g` of the half `b` moves lists by at most `C` times their `b`-energy, in late models. -/
def HalfBound (b : Bool) (g : G) (C : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ᶠ M : Model G in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
    lnorm (lconj (M.2 (D.half b g)) Z - Z) ≤ C * energy (genU D s M b) Z + e

variable {D s} in
theorem ChartBound.mono {b : Bool} {g : G} {C C' : ℝ} (h : ChartBound D s b g C) (hC : C ≤ C') : ChartBound D s b g C' := by
  intro e he
  filter_upwards [h e he] with M hM ι _ Z hZ
  have h1 := mul_le_mul_of_nonneg_right hC (energy_nonneg (genU D s M b) Z)
  linarith [hM ι Z hZ]

variable {D s} in
theorem HalfBound.mono {b : Bool} {g : G} {C C' : ℝ} (h : HalfBound D s b g C) (hC : C ≤ C') : HalfBound D s b g C' := by
  intro e he
  filter_upwards [h e he] with M hM ι _ Z hZ
  have h1 := mul_le_mul_of_nonneg_right hC (energy_nonneg (genU D s M b) Z)
  linarith [hM ι Z hZ]

/-! ### Steps of the theorem -/

/-- The tolerance of the completion and the factor of the contraction. -/
theorem exists_tolerance {C₁ ε : ℝ} (hC₁ : 0 ≤ C₁) (hε : 0 < ε) : ∃ η ρ : ℝ, 0 < η ∧ η ≤ 1 ∧ √η ≤ ε / 3 ∧ η ≤ √η ∧
    0 < ρ ∧ ρ ≤ 1 ∧ 3 * C₁ * ρ ≤ √η / 2 := by
  obtain ⟨η, hη⟩ : ∃ η, η = min 1 ((ε / 3) ^ 2) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := by rw [hη]; exact min_le_left _ _
  have hq0 : 0 < √η := Real.sqrt_pos.2 hη0
  have hqε : √η ≤ ε / 3 := Real.sqrt_le_iff.2 ⟨by positivity, by rw [hη]; exact min_le_right _ _⟩
  refine ⟨η, min 1 (√η / (6 * C₁ + 1)), hη0, hη1, hqε, Real.le_sqrt_of_sq_le (by nlinarith),
    lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  calc 3 * C₁ * min 1 (√η / (6 * C₁ + 1)) ≤ 3 * C₁ * (√η / (6 * C₁ + 1)) := by gcongr; exact min_le_right _ _
    _ = (6 * C₁) * (√η / (6 * C₁ + 1)) / 2 := by ring
    _ ≤ (6 * C₁ + 1) * (√η / (6 * C₁ + 1)) / 2 := by gcongr; linarith
    _ = √η / 2 := by field_simp

/-- From room `i` to room `t`. -/
theorem roomElt_quot (b : Bool) (m : ℕ) {n : ℕ} (i : Fin n) (t : Option (Fin n)) :
    (roomElt D b m (some i))⁻¹ * roomElt D b m t
      = D.mag (!b) m * ((D.chart b (roomIdx (some i)))⁻¹ * D.chart b (roomIdx t)) * D.mag b m := by
  rw [D.mag_not]; simp only [roomElt]; group

/-- What happens in room zero lies, seen from room `j`, in the half `b`. -/
theorem exists_half_elt (b : Bool) (m : ℕ) {n : ℕ} (j : Fin n) (y : G) : ∃ g', (roomElt D b m (some j))⁻¹
    * (roomElt D b m (none : Option (Fin n)) * D.half (!b) y * (roomElt D b m (none : Option (Fin n)))⁻¹)
    * roomElt D b m (some j) = D.half b g' := by
  obtain ⟨g', hg'⟩ := D.room_conj b m (roomIdx_ne (i := j) (t := none) (by simp)) y
  refine ⟨g', ?_⟩
  rw [← hg']; simp only [roomElt]; group

theorem size_ne_zero {d : ℕ} {x : Mat d} {κ : ℝ} (hκ : 0 < κ) (h : κ ≤ mnorm x) : d ≠ 0 := by
  rintro rfl
  rw [mnorm, msq, Nat.cast_zero, div_zero, Real.sqrt_zero] at h
  linarith

/-- Conjugation keeps the size of a commutator. -/
theorem mnorm_comm_conj {d : ℕ} (p y z : UMat d) :
    mnorm (((p * y * p⁻¹ : UMat d) : Mat d) * ((p * z * p⁻¹ : UMat d) : Mat d)
        - ((p * z * p⁻¹ : UMat d) : Mat d) * ((p * y * p⁻¹ : UMat d) : Mat d))
      = mnorm ((y : Mat d) * (z : Mat d) - (z : Mat d) * (y : Mat d)) := by
  have e1 : ∀ y z : UMat d, ((p * y * p⁻¹ : UMat d) : Mat d) * ((p * z * p⁻¹ : UMat d) : Mat d)
      = (p : Mat d) * ((y : Mat d) * (z : Mat d)) * (p : Mat d)ᴴ := by
    intro y z
    change (((p * y * p⁻¹) * (p * z * p⁻¹) : UMat d) : Mat d) = ((p * (y * z) * p⁻¹ : UMat d) : Mat d)
    congr 1; group
  rw [e1, e1, ← Matrix.sub_mul, ← Matrix.mul_sub, mnorm, mnorm, msq_conj]

include hs in
/-- **Leave one room out**, in the form consumed by the linear algebra. -/
theorem exists_rooms (hgen : Subgroup.closure (Set.range s) = ⊤) (h k : G) {n : ℕ} (hn : 2 ≤ n) {ε κ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) :
    ∀ᶠ M in late G, (∀ b, κ ≤ mnorm ((M.2 (D.half b h) : Mat M.1) * (M.2 (D.half b k) : Mat M.1)
      - (M.2 (D.half b k) : Mat M.1) * (M.2 (D.half b h) : Mat M.1))) → Nonempty (Rooms M.1 n ε κ) := by
  classical
  -- the charts
  let ch : Bool → Fin n → Option (Fin n) → G := fun b i t => (D.chart b (roomIdx (some i)))⁻¹ * D.chart b (roomIdx t)
  obtain ⟨C₁, hC₁, h₁⟩ := exists_unif (κ := {q : Bool × Fin n × Option (Fin n) // q.2.2 ≠ some q.2.1})
    (P := fun q C => ChartBound D s q.1.1 (ch q.1.1 q.1.2.1 q.1.2.2) C) (fun _ _ _ hCC hq => hq.mono hCC)
    (fun q => late_chart D s hgen q.1.1 _ (D.chart_spec q.1.1 _ _ (roomIdx_ne q.2)))
  -- the tolerance of the completion and the contraction
  obtain ⟨η, ρ, hη0, hη1, hqε, hηq, hρ0, hρ1, hρC⟩ := exists_tolerance hC₁ hε
  -- smoothing and drift
  obtain ⟨m, p, hsm⟩ := late_smooth D s hs hgen hρ0
  obtain ⟨C₂, hC₂, hdr⟩ := late_drift D s hs hgen m p
  -- commutation with room zero
  choose w hw using fun q : Bool × Fin n × Bool => exists_half_elt D q.1 m q.2.1 (if q.2.2 then h else k)
  obtain ⟨C₃, hC₃, h₃⟩ := exists_unif (κ := Bool × Fin n × Bool) (P := fun q C => HalfBound D s q.1 (w q) C)
    (fun _ _ _ hCC hq => hq.mono hCC) (fun q => late_half D s hgen q.1 (w q))
  -- the allowed energy and the error
  obtain ⟨α, ε₁, hα, hε₁, hnum1, hnum2, hnum3⟩ := exists_params hC₁ hC₂ hC₃ hρ0 hρ1 hρC hη0 hη1 hε
  -- the literal unitaries of the rooms
  let P : ∀ M : Model G, Bool → Option (Fin n) → UMat M.1 := fun M b t => M.2 (roomElt D b m t)
  let R : ∀ M : Model G, Bool → G → UMat M.1 := fun M b y => P M b none * M.2 (D.half (!b) y) * (P M b none)⁻¹
  -- finitely many conditions on the model
  have ev1 := (eventually_all (ι := {q : Bool × Fin n × Option (Fin n) // q.2.2 ≠ some q.2.1})).2 fun q => h₁ q ε₁ hε₁
  have ev2 := (eventually_all (ι := Bool)).2 fun b => hsm b ε₁ hε₁
  have ev3 := (eventually_all (ι := Bool)).2 fun b => hdr b ε₁ hε₁
  have ev4 := (eventually_all (ι := Bool × Fin n × Bool)).2 fun q => h₃ q ε₁ hε₁
  have ev5 := (eventually_all (ι := Bool)).2 fun b => late_good_pairQ D s b k hα
  have ev6 := (eventually_all (ι := Bool × Fin n × Option (Fin n))).2 fun q =>
    Near.lconj_sub (u := fun M => (P M q.1 (some q.2.1))⁻¹ * P M q.1 q.2.2)
      (v := fun M => M.2 (D.mag (!q.1) m) * M.2 (ch q.1 q.2.1 q.2.2) * M.2 (D.mag q.1 m))
      (g := (roomElt D q.1 m (some q.2.1))⁻¹ * roomElt D q.1 m q.2.2)
      ((Near.of _).inv.mul (Near.of _))
      (by rw [roomElt_quot]; exact ((Near.of _).mul (Near.of _)).mul (Near.of _)) hε₁
  have ev7 := (eventually_all (ι := Bool × Fin n × Bool)).2 fun q =>
    Near.lconj_sub (u := fun M => (P M q.1 (some q.2.1))⁻¹ * R M q.1 (if q.2.2 then h else k) * P M q.1 (some q.2.1))
      (v := fun M => M.2 (D.half q.1 (w q))) (g := D.half q.1 (w q))
      (by
        rw [← hw q]
        exact ((Near.of _).inv.mul (((Near.of _).mul (Near.of _)).mul (Near.of _).inv)).mul (Near.of _)) (Near.of _) hε₁
  filter_upwards [ev1, ev2, ev3, ev4, ev5, ev6, ev7] with M e1 e2 e3 e4 e5 e6 e7 hsep
  have hd : M.1 ≠ 0 := size_ne_zero hκ (hsep false)
  have hcomm : ∀ (b : Bool) (y : Bool) {ι : Type} [Fintype ι] (X : ι → Mat M.1), Good (genU D s M b) α X → ∀ j : Fin n,
      lnorm (fun i => (R M b (if y then h else k) : Mat M.1) * lconj (P M b (some j)) X i
        - lconj (P M b (some j)) X i * (R M b (if y then h else k) : Mat M.1)) ≤ ε := by
    intro b y ι _ X hX j
    rw [lnorm_comm_room]
    have h1 := e7 (b, j, y) ι X hX.2.1.bdd
    have h2 := e4 (b, j, y) ι X hX.2.1.bdd
    have h3 : C₃ * energy (genU D s M b) X ≤ C₃ * α := by gcongr; exact hX.2.2
    dsimp only at h1 h2
    linarith [lnorm_sub_le (lconj ((P M b (some j))⁻¹ * R M b (if y then h else k) * P M b (some j)) X)
      (lconj (M.2 (D.half b (w (b, j, y)))) X) X]
  refine ⟨{ σ := σ, gen := genU D s M, α := α, hα := hα.le, p := fun b j => P M b (some j), H := fun b => R M b h, B := fun b => R M b k,
            sep := ?_, commH := fun b _ _ X hX j => hcomm b true X hX j,
            commB := fun b _ _ X hX j => hcomm b false X hX j, leave := ?_ }⟩
  · intro b
    exact (hsep (!b)).trans_eq (mnorm_comm_conj (P M b none) (M.2 (D.half (!b) h)) (M.2 (D.half (!b) k))).symm
  · intro b ι _ X hX i
    haveI : Nonempty {j : Fin n // j ≠ i} := by
      haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
      obtain ⟨j, hj⟩ := exists_ne i; exact ⟨⟨j, hj⟩⟩
    -- labels of the rooms that are used
    let lab : Option {j : Fin n // j ≠ i} → Option (Fin n) := fun t => t.map Subtype.val
    have hlab : ∀ t, lab t ≠ some i := by
      rintro (_ | ⟨j, hj⟩)
      · simp [lab]
      · simpa [lab] using hj
    obtain ⟨μ, iμ, E, W, hE, hW, hEW⟩ := leave_core hd (genU D s M b) (genU D s M (!b))
      (fun ι _ Z => act M.2 Z (smoothL D hs b m p)) (fun ι _ Z => act M.2 Z (smoothL D hs (!b) m p))
      (M.2 (D.mag b m)) (M.2 (D.mag (!b) m)) (fun t => M.2 (ch b i (lab t))) (fun t => (P M b (some i))⁻¹ * P M b (lab t))
      hρ0.le hε₁.le hC₁ hC₂ hη0 hη1 hα.le
      (fun ι _ Z hZ => (isAvg_smoothL D s hs b m p).bdd M.2 hZ) (fun ι _ Z hZ => (isAvg_smoothL D s hs (!b) m p).bdd M.2 hZ)
      (fun ι _ Z hZ => e2 b ι Z hZ) (fun ι _ Z hZ => e2 (!b) ι Z hZ)
      (fun ι _ Z hZ => e3 b ι Z hZ) (fun ι _ Z hZ => e3 (!b) ι Z hZ)
      (fun t ι _ Z hZ => e1 ⟨(b, i, lab t), hlab t⟩ ι Z hZ)
      (fun t ι _ Z hZ => by simpa only [lconj_mul] using e6 (b, i, lab t) ι Z hZ)
      hnum1 hnum2 hX (e5 b)
    refine ⟨μ, iμ, E, W, ?_, hW, hEW.trans (by linarith)⟩
    rw [hE]
    refine congrArg cov ?_
    have hR : R M b k = P M b none * M.2 (D.half (!b) k) * (P M b none)⁻¹ := rfl
    rw [testList_eq, lconj_mixT, lconj_lavg, hR, pairQ_conj, ← lconj_mul]
    simp only [← lconj_mul]
    rfl

end

end GroupApproximation.TwoTapes
