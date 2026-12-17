import GroupApproximation.JewettKrieger.Fixed
import GroupApproximation.JewettKrieger.Generators

/-!
# A short example on the circle

The free group on two generators acts on the circle `ℝ/ℤ` with its Haar measure. The second
generator is a rotation by an irrational angle, so the action is ergodic. The first generator is the
half turn on a set `moved` of positive measure, and it fixes all other points. The set `moved`
misses arbitrarily long pieces of orbits of the rotation. The sets `piece n`, made of such pieces,
are asymptotically invariant, and the first generator fixes all their points. An action with a
uniquely ergodic model cannot have such sets, unless the first generator acts trivially.

* `not_hasCompactModel`: the action has no uniquely ergodic model on a compact Hausdorff space.
* `not_everyErgodicActionHasModel`: not every ergodic action of the free group on two generators has
  a uniquely ergodic topological model.

This action is **not** essentially free, see `not_essentiallyFree`: the square of the first
generator acts trivially. An essentially free example is in `Main.lean`.

Only the angle `√2` is treated here; the argument works for every irrational angle. Nothing is
stated about factors of the action.
-/

open MeasureTheory Filter Topology
open scoped Pointwise symmDiff ENNReal

noncomputable section

namespace JewettKrieger.Circle

universe v

/-! ### The irrational angle and the half turn -/

/-- An irrational angle. -/
def theta : UnitAddCircle := ((√2 : ℝ) : UnitAddCircle)

theorem addOrderOf_theta : addOrderOf theta = 0 := by
  rw [addOrderOf_eq_zero_iff]
  intro h
  have h1 : IsOfFinAddOrder ((√2 : ℝ) : AddCircle (1 : ℝ)) := h
  obtain ⟨q, hq⟩ := AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.mp h1
  exact irrational_sqrt_two ⟨q, by rw [hq, div_one]⟩

theorem norm_nsmul_theta_pos (m : ℕ) (hm : 1 ≤ m) : 0 < ‖m • theta‖ :=
  norm_pos_iff.mpr (addOrderOf_eq_zero_iff'.mp addOrderOf_theta m hm)

/-- Half of a full turn. -/
def halfTurn : UnitAddCircle := (((1 : ℝ) / ((2 : ℕ) : ℝ) : ℝ) : UnitAddCircle)

theorem addOrderOf_halfTurn : addOrderOf halfTurn = 2 :=
  AddCircle.addOrderOf_period_div (p := (1 : ℝ)) Nat.two_pos

theorem halfTurn_add_halfTurn : halfTurn + halfTurn = 0 := by
  have h := addOrderOf_nsmul_eq_zero halfTurn
  rwa [addOrderOf_halfTurn, two_nsmul] at h

theorem norm_halfTurn_pos : 0 < ‖halfTurn‖ := by
  refine norm_pos_iff.mpr fun h => ?_
  have h2 := addOrderOf_halfTurn
  rw [h, addOrderOf_zero] at h2
  exact absurd h2 (by norm_num)

theorem add_half_add_half (x : UnitAddCircle) : x + halfTurn + halfTurn = x := by
  rw [add_assoc, halfTurn_add_halfTurn, add_zero]

/-! ### Radii -/

/-- The first multiples of the angle stay away from zero. -/
theorem exists_gap (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ m, 1 ≤ m → m ≤ n → δ ≤ ‖m • theta‖ := by
  induction n with
  | zero => exact ⟨1, one_pos, fun _ h1 h2 => absurd (h1.trans h2) (Nat.not_succ_le_zero 0)⟩
  | succ n ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    refine ⟨min δ ‖(n + 1) • theta‖,
      lt_min hδ (norm_nsmul_theta_pos (n + 1) (Nat.le_add_left 1 n)), fun m h1 h2 => ?_⟩
    rcases Nat.lt_or_ge n m with h3 | h3
    · have h4 : m = n + 1 := by omega
      rw [h4]
      exact min_le_right _ _
    · exact (min_le_left _ _).trans (h m h1 h3)

theorem exists_radius (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ (∀ m, 1 ≤ m → m ≤ n → r + r < ‖m • theta‖) ∧
      ((n : ℝ) + 1) * (2 * r) ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := exists_gap n
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hq : 0 < ε / (2 * ((n : ℝ) + 1)) := by positivity
  refine ⟨min (δ / 3) (ε / (2 * ((n : ℝ) + 1))), lt_min (by positivity) hq, fun m h1 h2 => ?_, ?_⟩
  · have h3 := min_le_left (δ / 3) (ε / (2 * ((n : ℝ) + 1)))
    have h4 := h m h1 h2
    linarith
  · have h3 := min_le_right (δ / 3) (ε / (2 * ((n : ℝ) + 1)))
    calc ((n : ℝ) + 1) * (2 * min (δ / 3) (ε / (2 * ((n : ℝ) + 1))))
        ≤ ((n : ℝ) + 1) * (2 * (ε / (2 * ((n : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 zero_le_two) hn.le
      _ = ε := by field_simp

theorem exists_radii : ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧
    (∀ n m, 1 ≤ m → m ≤ n → r n + r n < ‖m • theta‖) ∧
      ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) * (2 * r n)) < 2⁻¹ := by
  obtain ⟨ε, hε, hsum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ε := (2 : ℝ≥0∞)⁻¹) (by simp) ℕ
  choose r h0 h1 h2 using fun n : ℕ => exists_radius n (ε n) (NNReal.coe_pos.mpr (hε n))
  refine ⟨r, h0, h1, lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_) hsum⟩
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (h2 n)

/-- The radius of the arcs in the set `piece n`. -/
def radius : ℕ → ℝ := exists_radii.choose

theorem radius_pos (n : ℕ) : 0 < radius n := exists_radii.choose_spec.1 n

theorem radius_gap (n m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ n) :
    radius n + radius n < ‖m • theta‖ := exists_radii.choose_spec.2.1 n m h1 h2

theorem tsum_radius : ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) * (2 * radius n)) < 2⁻¹ :=
  exists_radii.choose_spec.2.2

/-! ### Long pieces of orbits of the rotation -/

/-- The union of `n + 1` short arcs; the rotation moves each of them to the next one. -/
def piece (n : ℕ) : Set UnitAddCircle :=
  ⋃ k ∈ Finset.range (n + 1), Metric.closedBall (k • theta) (radius n)

theorem mem_piece {n : ℕ} {x : UnitAddCircle} :
    x ∈ piece n ↔ ∃ k < n + 1, dist x (k • theta) ≤ radius n := by
  simp only [piece, Set.mem_iUnion, Finset.mem_range, Metric.mem_closedBall, exists_prop]

theorem measurableSet_piece (n : ℕ) : MeasurableSet (piece n) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_closedBall

/-- The measure of one arc of the set `piece n`. -/
def size (n : ℕ) : ℝ := min 1 (2 * radius n)

theorem size_pos (n : ℕ) : 0 < size n := lt_min one_pos (mul_pos two_pos (radius_pos n))

theorem real_ball (n : ℕ) (x : UnitAddCircle) :
    volume.real (Metric.closedBall x (radius n)) = size n := by
  rw [measureReal_def, AddCircle.volume_closedBall]
  exact ENNReal.toReal_ofReal (size_pos n).le

theorem disjoint_balls {n j k : ℕ} (hjk : j < k) (hk : k ≤ n) :
    Disjoint (Metric.closedBall (j • theta) (radius n))
      (Metric.closedBall (k • theta) (radius n)) := by
  refine Metric.closedBall_disjoint_closedBall ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hjk
  have e : dist (j • theta) ((j + m + 1) • theta) = ‖(m + 1) • theta‖ := by
    rw [dist_comm, dist_eq_norm, add_assoc, add_nsmul, add_sub_cancel_left]
  rw [e]
  exact radius_gap n (m + 1) (Nat.le_add_left 1 m) (by omega)

theorem real_piece (n : ℕ) : volume.real (piece n) = ((n : ℝ) + 1) * size n := by
  have hd : Set.PairwiseDisjoint (↑(Finset.range (n + 1)) : Set ℕ)
      fun k : ℕ => Metric.closedBall (k • theta) (radius n) := by
    intro j hj k hk hne
    rw [Finset.mem_coe, Finset.mem_range] at hj hk
    rcases lt_or_gt_of_ne hne with h | h
    · exact disjoint_balls h (Nat.lt_succ_iff.mp hk)
    · exact (disjoint_balls h (Nat.lt_succ_iff.mp hj)).symm
  have hs : ∑ k ∈ Finset.range (n + 1), volume.real (Metric.closedBall (k • theta) (radius n))
      = ((n : ℝ) + 1) * size n := by
    simp only [real_ball, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
  exact (measureReal_biUnion_finset hd fun _ _ => measurableSet_closedBall).trans hs

theorem volume_piece_le (n : ℕ) :
    volume (piece n) ≤ ENNReal.ofReal (((n : ℝ) + 1) * (2 * radius n)) := by
  have h : volume (piece n) = ENNReal.ofReal (volume.real (piece n)) :=
    (ofReal_measureReal (measure_ne_top _ _)).symm
  rw [h, real_piece]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))

theorem volume_piece_ne_zero (n : ℕ) : volume (piece n) ≠ 0 := by
  intro h
  have h1 := real_piece n
  rw [measureReal_def, h, ENNReal.toReal_zero] at h1
  have h2 : 0 < ((n : ℝ) + 1) * size n := mul_pos (by positivity) (size_pos n)
  exact h2.ne h1

/-! ### The set where the first generator acts -/

/-- The union of all the pieces. -/
def pieces : Set UnitAddCircle := ⋃ n, piece n

/-- The points that the first generator moves. -/
def moved : Set UnitAddCircle := {x | x ∉ pieces ∧ x + halfTurn ∉ pieces}

theorem measurableSet_pieces : MeasurableSet pieces := MeasurableSet.iUnion measurableSet_piece

theorem measurableSet_moved : MeasurableSet moved :=
  measurableSet_pieces.compl.inter ((measurable_add_const halfTurn) measurableSet_pieces).compl

theorem measurePreserving_add (c : UnitAddCircle) :
    MeasurePreserving (fun x : UnitAddCircle => x + c) volume volume :=
  measurePreserving_add_right volume c

theorem volume_pieces_lt : volume pieces < 2⁻¹ :=
  lt_of_le_of_lt (measure_iUnion_le _)
    (lt_of_le_of_lt (ENNReal.tsum_le_tsum volume_piece_le) tsum_radius)

theorem volume_moved_ne_zero : volume moved ≠ 0 := by
  intro h
  have h1 : (Set.univ : Set UnitAddCircle) ⊆
      moved ∪ (pieces ∪ (fun x : UnitAddCircle => x + halfTurn) ⁻¹' pieces) := by
    intro x _
    by_cases hx : x ∈ pieces
    · exact Or.inr (Or.inl hx)
    · by_cases hx' : x + halfTurn ∈ pieces
      · exact Or.inr (Or.inr hx')
      · exact Or.inl ⟨hx, hx'⟩
  have h2 : volume ((fun x : UnitAddCircle => x + halfTurn) ⁻¹' pieces) = volume pieces :=
    (measurePreserving_add halfTurn).measure_preimage measurableSet_pieces.nullMeasurableSet
  have h3 : (1 : ℝ≥0∞) < 1 := by
    calc (1 : ℝ≥0∞) = volume (Set.univ : Set UnitAddCircle) := UnitAddCircle.measure_univ.symm
      _ ≤ volume (moved ∪ (pieces ∪ (fun x : UnitAddCircle => x + halfTurn) ⁻¹' pieces)) :=
          measure_mono h1
      _ ≤ volume moved
          + (volume pieces + volume ((fun x : UnitAddCircle => x + halfTurn) ⁻¹' pieces)) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ = volume pieces + volume pieces := by rw [h, zero_add, h2]
      _ < 2⁻¹ + 2⁻¹ := ENNReal.add_lt_add volume_pieces_lt volume_pieces_lt
      _ = 1 := ENNReal.inv_two_add_inv_two
  exact lt_irrefl _ h3

theorem add_half_mem (x : UnitAddCircle) : x + halfTurn ∈ moved ↔ x ∈ moved := by
  change (x + halfTurn ∉ pieces ∧ x + halfTurn + halfTurn ∉ pieces) ↔
    (x ∉ pieces ∧ x + halfTurn ∉ pieces)
  rw [add_half_add_half]
  exact and_comm

/-! ### The first generator -/

open Classical in
/-- The half turn on the set `moved`; all other points are fixed. -/
def turn (x : UnitAddCircle) : UnitAddCircle := if x ∈ moved then x + halfTurn else x

theorem turn_of_mem {x : UnitAddCircle} (h : x ∈ moved) : turn x = x + halfTurn := if_pos h

theorem turn_of_notMem {x : UnitAddCircle} (h : x ∉ moved) : turn x = x := if_neg h

theorem turn_turn (x : UnitAddCircle) : turn (turn x) = x := by
  by_cases h : x ∈ moved
  · rw [turn_of_mem h, turn_of_mem ((add_half_mem x).mpr h), add_half_add_half]
  · rw [turn_of_notMem h, turn_of_notMem h]

theorem measurable_turn : Measurable turn :=
  Measurable.ite measurableSet_moved (measurable_add_const halfTurn) measurable_id

theorem measurePreserving_turn : MeasurePreserving turn volume volume := by
  refine ⟨measurable_turn, Measure.ext fun B hB => ?_⟩
  rw [Measure.map_apply measurable_turn hB]
  have h1 : turn ⁻¹' B ∩ moved = (fun x : UnitAddCircle => x + halfTurn) ⁻¹' (B ∩ moved) := by
    ext x
    constructor
    · rintro ⟨h3, h4⟩
      have h5 : turn x ∈ B := h3
      rw [turn_of_mem h4] at h5
      exact ⟨h5, (add_half_mem x).mpr h4⟩
    · rintro ⟨h3, h4⟩
      have h5 : x ∈ moved := (add_half_mem x).mp h4
      refine ⟨?_, h5⟩
      change turn x ∈ B
      rw [turn_of_mem h5]
      exact h3
  have h2 : turn ⁻¹' B \ moved = B \ moved := by
    ext x
    constructor
    · rintro ⟨h3, h4⟩
      have h5 : turn x ∈ B := h3
      rw [turn_of_notMem h4] at h5
      exact ⟨h5, h4⟩
    · rintro ⟨h3, h4⟩
      refine ⟨?_, h4⟩
      change turn x ∈ B
      rw [turn_of_notMem h4]
      exact h3
  calc volume (turn ⁻¹' B)
      = volume (turn ⁻¹' B ∩ moved) + volume (turn ⁻¹' B \ moved) :=
        (measure_inter_add_sdiff _ measurableSet_moved).symm
    _ = volume (B ∩ moved) + volume (B \ moved) := by
        rw [h1, h2, (measurePreserving_add halfTurn).measure_preimage
          (hB.inter measurableSet_moved).nullMeasurableSet]
    _ = volume B := measure_inter_add_sdiff _ measurableSet_moved

/-! ### The action -/

/-- The first generator as a permutation of the circle. -/
def permTurn : Equiv.Perm UnitAddCircle := ⟨turn, turn, turn_turn, turn_turn⟩

/-- The second generator as a permutation of the circle: the rotation by the angle `theta`. -/
def permRotation : Equiv.Perm UnitAddCircle :=
  ⟨fun x => x + theta, fun x => x - theta, fun x => add_sub_cancel_right x theta,
    fun x => sub_add_cancel x theta⟩

/-- **The action of the free group on the circle.** -/
local instance circleAction : MulAction F2 UnitAddCircle := actionOfPerms permTurn permRotation

theorem first_smul (x : UnitAddCircle) : (FreeGroup.of 0 : F2) • x = turn x :=
  DFunLike.congr_fun (permHom_zero permTurn permRotation) x

theorem second_smul (x : UnitAddCircle) : (FreeGroup.of 1 : F2) • x = x + theta :=
  DFunLike.congr_fun (permHom_one permTurn permRotation) x

theorem first_inv_smul (x : UnitAddCircle) : (FreeGroup.of 0 : F2)⁻¹ • x = turn x :=
  inv_smul_eq_iff.mpr (by rw [first_smul, turn_turn])

theorem second_inv_smul (x : UnitAddCircle) : (FreeGroup.of 1 : F2)⁻¹ • x = x + -theta :=
  inv_smul_eq_iff.mpr (by rw [second_smul, neg_add_cancel_right])

/-- The square of the first generator acts trivially. -/
theorem first_mul_first_smul (x : UnitAddCircle) :
    (FreeGroup.of 0 * FreeGroup.of 0 : F2) • x = x := by
  rw [mul_smul, first_smul, first_smul, turn_turn]

theorem measurePreserving_circle (g : F2) :
    MeasurePreserving (fun x : UnitAddCircle => g • x) volume volume := by
  have e0 : (fun x : UnitAddCircle => (FreeGroup.of 0 : F2) • x) = turn := funext first_smul
  have e0' : (fun x : UnitAddCircle => (FreeGroup.of 0 : F2)⁻¹ • x) = turn :=
    funext first_inv_smul
  have e1 : (fun x : UnitAddCircle => (FreeGroup.of 1 : F2) • x) = fun x => x + theta :=
    funext second_smul
  have e1' : (fun x : UnitAddCircle => (FreeGroup.of 1 : F2)⁻¹ • x) = fun x => x + -theta :=
    funext second_inv_smul
  refine measurePreserving_of_generators ?_ ?_ ?_ ?_ g
  · rw [e0]
    exact measurePreserving_turn
  · rw [e0']
    exact measurePreserving_turn
  · rw [e1]
    exact measurePreserving_add theta
  · rw [e1']
    exact measurePreserving_add (-theta)

local instance measurableConstSMul_circle : MeasurableConstSMul F2 UnitAddCircle :=
  ⟨fun g => (measurePreserving_circle g).measurable⟩

local instance smulInvariantMeasure_circle :
    SMulInvariantMeasure F2 UnitAddCircle (volume : Measure UnitAddCircle) :=
  ⟨fun g _ hs => (measurePreserving_circle g).measure_preimage hs.nullMeasurableSet⟩

local instance isProbabilityMeasure_circle :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- **The action is ergodic**, because the irrational rotation is. -/
theorem ergodic_circle : ErgodicSMul F2 UnitAddCircle (volume : Measure UnitAddCircle) := by
  have e1 : (fun x : UnitAddCircle => (FreeGroup.of 1 : F2) • x) = fun x => x + theta :=
    funext second_smul
  refine ergodicSMul_of_ergodic (g := (FreeGroup.of 1 : F2)) ?_
  rw [e1]
  exact AddCircle.ergodic_add_right.mpr addOrderOf_theta

/-- **The action is not essentially free**: the square of the first generator is not `1`, and it
acts trivially. -/
theorem not_essentiallyFree : ¬ EssentiallyFree F2 (volume : Measure UnitAddCircle) := by
  intro h
  have hne : (FreeGroup.of 0 * FreeGroup.of 0 : F2) ≠ 1 := by
    intro h1
    let f : F2 →* Multiplicative ℤ := FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ℤ)
    have h2 : f (FreeGroup.of 0) * f (FreeGroup.of 0) = 1 :=
      (map_mul f _ _).symm.trans ((congrArg f h1).trans (map_one f))
    have h3 : f (FreeGroup.of 0) = Multiplicative.ofAdd (1 : ℤ) := FreeGroup.lift_apply_of
    rw [h3] at h2
    have h4 := congrArg Multiplicative.toAdd h2
    rw [toAdd_mul, toAdd_ofAdd, toAdd_one] at h4
    exact absurd h4 (by norm_num)
  obtain ⟨x, hx⟩ := (h _ hne).exists
  exact hx (first_mul_first_smul x)

/-! ### The pieces are asymptotically invariant -/

/-- The first generator fixes every point of every piece. -/
theorem first_smul_piece (n : ℕ) (x : UnitAddCircle) (hx : x ∈ piece n) :
    (FreeGroup.of 0 : F2) • x = x := by
  have h : x ∉ moved := fun h => h.1 (Set.mem_iUnion.mpr ⟨n, hx⟩)
  rw [first_smul, turn_of_notMem h]

/-- The rotation changes a piece only in its first and its last arc. -/
theorem second_smul_piece (n : ℕ) : ((FreeGroup.of 1 : F2) • piece n) ∆ piece n ⊆
    Metric.closedBall ((n + 1) • theta) (radius n) ∪
      Metric.closedBall ((0 : ℕ) • theta) (radius n) := by
  intro y hy
  rcases Set.mem_symmDiff.mp hy with ⟨⟨x, hx, rfl⟩, h⟩ | ⟨h, h'⟩
  · obtain ⟨k, hk, hd⟩ := mem_piece.mp hx
    have e : dist ((FreeGroup.of 1 : F2) • x) ((k + 1) • theta) = dist x (k • theta) := by
      rw [second_smul, succ_nsmul, dist_add_right]
    have hk' : k = n := by
      by_contra hne
      exact h (mem_piece.mpr ⟨k + 1, by omega, e.trans_le hd⟩)
    rw [hk'] at e hd
    exact Or.inl (Metric.mem_closedBall.mpr (e.trans_le hd))
  · obtain ⟨k, hk, hd⟩ := mem_piece.mp h
    cases k with
    | zero => exact Or.inr (Metric.mem_closedBall.mpr hd)
    | succ j =>
      have e : dist (y - theta) (j • theta) = dist y ((j + 1) • theta) := by
        rw [← dist_add_right (y - theta) (j • theta) theta, sub_add_cancel, succ_nsmul]
      refine absurd ⟨y - theta, mem_piece.mpr ⟨j, by omega, e.trans_le hd⟩, ?_⟩ h'
      change (FreeGroup.of 1 : F2) • (y - theta) = y
      rw [second_smul, sub_add_cancel]

theorem asymptoticallyInvariant_piece :
    AsymptoticallyInvariant F2 (volume : Measure UnitAddCircle) piece := by
  refine asymptoticallyInvariant_of_generators measurableSet_piece volume_piece_ne_zero ?_ ?_
  · have e : ∀ n, volume.real (((FreeGroup.of 0 : F2) • piece n) ∆ piece n)
        / volume.real (piece n) = 0 := by
      intro n
      have h1 : (FreeGroup.of 0 : F2) • piece n = piece n := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          change (FreeGroup.of 0 : F2) • x ∈ piece n
          rw [first_smul_piece n x hx]
          exact hx
        · exact fun hy => ⟨y, hy, first_smul_piece n y hy⟩
      rw [h1, symmDiff_self, Set.bot_eq_empty, measureReal_empty, zero_div]
    simp only [e]
    exact tendsto_const_nhds
  · have h1 : ∀ n : ℕ, volume.real (((FreeGroup.of 1 : F2) • piece n) ∆ piece n)
        / volume.real (piece n) ≤ 2 * (1 / ((n : ℝ) + 1)) := by
      intro n
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : volume.real (((FreeGroup.of 1 : F2) • piece n) ∆ piece n)
          ≤ size n + size n := by
        refine (measureReal_mono (second_smul_piece n)).trans
          ((measureReal_union_le _ _).trans (le_of_eq ?_))
        rw [real_ball, real_ball]
      rw [real_piece, div_le_iff₀ (mul_pos (by positivity) (size_pos n))]
      refine h2.trans (le_of_eq ?_)
      rw [← mul_assoc, mul_assoc 2, one_div_mul_cancel hn, mul_one, two_mul]
    have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    rw [mul_zero] at h3
    exact squeeze_zero (fun _ => div_nonneg measureReal_nonneg measureReal_nonneg) h1 h3

/-! ### There is no model -/

/-- The first generator does not act trivially. -/
theorem exists_changed_set : ∃ S : Set UnitAddCircle, MeasurableSet S ∧
    volume.real (((fun x : UnitAddCircle => (FreeGroup.of 0 : F2) • x) ⁻¹' S) ∆ S) ≠ 0 := by
  obtain ⟨x, -, hx⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure volume_moved_ne_zero
  have h0 : 0 < ‖halfTurn‖ / 2 := half_pos norm_halfTurn_pos
  have h1 := hx _ (inter_mem_nhdsWithin moved (Metric.ball_mem_nhds x h0))
  refine ⟨moved ∩ Metric.ball x (‖halfTurn‖ / 2), measurableSet_moved.inter measurableSet_ball,
    fun h => ?_⟩
  have h2 : moved ∩ Metric.ball x (‖halfTurn‖ / 2) ⊆
      ((fun x : UnitAddCircle => (FreeGroup.of 0 : F2) • x) ⁻¹'
        (moved ∩ Metric.ball x (‖halfTurn‖ / 2))) ∆ (moved ∩ Metric.ball x (‖halfTurn‖ / 2)) := by
    intro y hy
    refine Set.mem_symmDiff.mpr (Or.inr ⟨hy, fun h3 => ?_⟩)
    have h4 : (FreeGroup.of 0 : F2) • y ∈ moved ∩ Metric.ball x (‖halfTurn‖ / 2) := h3
    rw [first_smul, turn_of_mem hy.1] at h4
    have h5 : dist (y + halfTurn) x < ‖halfTurn‖ / 2 := h4.2
    have h6 : dist y x < ‖halfTurn‖ / 2 := hy.2
    have h7 : dist (y + halfTurn) y = ‖halfTurn‖ := by rw [dist_eq_norm, add_sub_cancel_left]
    have h8 := dist_triangle_right (y + halfTurn) y x
    linarith
  exact h1.ne' (measure_mono_null h2 ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h))

/-- **The action on the circle has no uniquely ergodic model**, not even on a compact Hausdorff
space that is not metrizable, with isomorphisms that are measurable point maps in both directions;
see `HasUniquelyErgodicCompactModel`. -/
theorem not_hasCompactModel :
    ¬ HasUniquelyErgodicCompactModel.{0, v, 0} F2 (volume : Measure UnitAddCircle) := by
  intro h
  obtain ⟨S, hS, h1⟩ := exists_changed_set
  exact h1 (h.measure_change_eq_zero_of_fixed asymptoticallyInvariant_piece first_smul_piece hS)

/-- **Not every ergodic action of the free group on two generators has a uniquely ergodic
topological model.** -/
theorem not_everyErgodicActionHasModel :
    ¬ EveryErgodicActionHasModel.{0, v} (FreeGroup (Fin 2)) := fun h =>
  not_hasCompactModel.{v} (h UnitAddCircle volume ergodic_circle).compact

end JewettKrieger.Circle
