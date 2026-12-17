import GroupApproximation.Dye.FolnerTowerLimit

/-!
# Walks through the orbits of the odometer

Two points of `ℤ_[2]` are in the same *block* of level `i` if their digits agree from the place
`h i` on.  A block of level `i` has `2 ^ h i` points.  A *walk* visits the points of each block one
after the other: `p i z` is the number of points of the block of level `i` that are visited before
`z`.  The block of level `i + 1` is visited block by block, and the order inside a block of level
`i` is that of level `i` (`Walk.p_mod`, `Walk.div_eq`, `Walk.agree`).

`w.Rel n z z'` says that the walk comes from `z` to `z'` in `n` steps.  Almost every point has
exactly one partner for each `n`, so the first step of the walk is an ergodic transformation with
the orbits of the odometer (`Walk.exists_follows`).  The odometer itself follows the walk
`p i z = pos (h i) z` (`follows_odometer`).
-/

open Filter Finset MeasureTheory
open scoped Topology

namespace NoQuantitativeDye

/-! ## Points whose digits agree from some place on -/

namespace AgreeFrom

variable {m n : ℕ} {x y z : ℤ_[2]}

theorem refl (m : ℕ) (x : ℤ_[2]) : AgreeFrom m x x := fun _ _ ↦ rfl

theorem symm (h : AgreeFrom m x y) : AgreeFrom m y x := fun i hi ↦ (h i hi).symm

theorem trans (h : AgreeFrom m x y) (h' : AgreeFrom m y z) : AgreeFrom m x z :=
  fun i hi ↦ (h i hi).trans (h' i hi)

theorem mono (hmn : m ≤ n) (h : AgreeFrom m x y) : AgreeFrom n x y :=
  fun i hi ↦ h i (hmn.trans hi)

theorem eq_of_pos_eq (h : AgreeFrom m x y) (h' : pos m x = pos m y) : x = y :=
  digit_injective <| funext fun i ↦ by
    rcases lt_or_ge i m with hi | hi
    · exact pos_eq_iff.1 h' i hi
    · exact h i hi

/-- The digits agree from a lower place on if they do so below `n`. -/
theorem of_div_eq (h : AgreeFrom n x y) (hd : pos n x / 2 ^ m = pos n y / 2 ^ m) :
    AgreeFrom m x y := by
  intro k hk
  rcases lt_or_ge k n with h1 | h1
  · have h2 := congrArg (fun v ↦ v.testBit (k - m)) hd
    simp only [Nat.testBit_div_two_pow, Nat.sub_add_cancel hk] at h2
    rwa [testBit_pos h1, testBit_pos h1] at h2
  · exact h k h1

theorem sameTail (h : AgreeFrom m x y) : SameTail (digit x) (digit y) :=
  (Set.finite_lt_nat m).subset fun i hi ↦ by
    by_contra hcon
    exact hi (h i (not_lt.1 hcon))

end AgreeFrom

theorem agreeFrom_add {n q : ℕ} {x : ℤ_[2]} (h : pos n x + q < 2 ^ n) :
    AgreeFrom n x (x + (q : ℕ)) := by
  intro i hi
  have h1 := win_add (i := 1) (pos_add_lt_of_le hi h)
  unfold win at h1
  unfold digit
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, h1]

theorem agreeFrom_base (n : ℕ) (x : ℤ_[2]) {q : ℕ} (hq : q < 2 ^ n) :
    AgreeFrom n x (base n x + (q : ℕ)) := by
  have h1 : ∀ q < 2 ^ n, AgreeFrom n (base n x) (base n x + (q : ℕ)) := fun q hq ↦
    agreeFrom_add (by rwa [pos_base, zero_add])
  have h2 := h1 _ (pos_lt n x)
  rw [base_add_pos] at h2
  exact h2.symm.trans (h1 q hq)

/-- The points of the block of `x` are those of its tile. -/
theorem AgreeFrom.eq_base_add {n : ℕ} {x y : ℤ_[2]} (h : AgreeFrom n x y) :
    y = base n x + (pos n y : ℕ) := by
  refine (h.symm.trans (agreeFrom_base n x (pos_lt n y))).eq_of_pos_eq ?_
  rw [pos_add_of_base (pos_base n x) (pos_lt n y)]

theorem exists_agreeFrom_of_sameTail {x y : ℤ_[2]} (h : SameTail (digit x) (digit y)) :
    ∃ m, AgreeFrom m x y := by
  obtain ⟨m, hm⟩ := Set.Finite.bddAbove h
  refine ⟨m + 1, fun i hi ↦ ?_⟩
  by_contra hcon
  have h1 : i ≤ m := hm hcon
  omega

theorem measurableSet_agreeFrom (m : ℕ) {f g : ℤ_[2] → ℤ_[2]} (hf : Measurable f)
    (hg : Measurable g) : MeasurableSet {x | AgreeFrom m (f x) (g x)} := by
  have h1 : ∀ i, Measurable fun x : ℤ_[2] ↦ digit x i := fun i ↦
    ((continuous_apply i).comp continuous_digit).measurable
  have h2 : {x | AgreeFrom m (f x) (g x)} =
      ⋂ i, ⋂ (_ : m ≤ i), {x | digit (f x) i = digit (g x) i} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    exact Iff.rfl
  rw [h2]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_eq_fun ((h1 i).comp hf) ((h1 i).comp hg)

/-- At most `|a|` of the numbers below `n` leave the range if one adds `a`. -/
theorem card_leave_le (n : ℕ) (a : ℤ) :
    #{v ∈ range n | ¬ (0 ≤ ((v : ℕ) : ℤ) + a ∧ ((v : ℕ) : ℤ) + a < n)} ≤ a.natAbs := by
  rcases le_total 0 a with ha | ha
  · refine (card_le_card (t := Ico (n - a.natAbs) n) fun v hv ↦ ?_).trans ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 hv
      have h3 := mem_range.1 h1
      rw [mem_Ico]
      omega
    · rw [Nat.card_Ico]
      omega
  · refine (card_le_card (t := range a.natAbs) fun v hv ↦ ?_).trans_eq (card_range _)
    obtain ⟨h1, h2⟩ := mem_filter.1 hv
    have h3 := mem_range.1 h1
    rw [mem_range]
    omega

/-! ## Walks -/

/-- A walk through the orbits of the odometer, with blocks of the lengths `2 ^ h i`. -/
structure Walk (h : ℕ → ℕ) where
  h_zero : h 0 = 0
  strictMono_h : StrictMono h
  /-- the number of points of the block of level `i` that are visited before `z` -/
  p : ℕ → ℤ_[2] → ℕ
  measurable_p : ∀ i, Measurable (p i)
  p_lt : ∀ i z, p i z < 2 ^ h i
  p_mod : ∀ i z, p (i + 1) z % 2 ^ h i = p i z
  div_eq : ∀ i z z', AgreeFrom (h i) z z' → p (i + 1) z / 2 ^ h i = p (i + 1) z' / 2 ^ h i
  agree : ∀ i z z', AgreeFrom (h (i + 1)) z z' →
    p (i + 1) z / 2 ^ h i = p (i + 1) z' / 2 ^ h i → AgreeFrom (h i) z z'

namespace Walk

variable {h : ℕ → ℕ} (w : Walk h)

theorem p_mod_of_le {i j : ℕ} (hij : i ≤ j) (z : ℤ_[2]) : w.p j z % 2 ^ h i = w.p i z := by
  induction j, hij using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (w.p_lt i z)
  | succ j hj ih =>
    rw [← ih, ← w.p_mod j z,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (w.strictMono_h.monotone hj))]

/-- Two points of a block are different if they are visited at the same time. -/
theorem eq_of_p_eq {i : ℕ} {z z' : ℤ_[2]} (ha : AgreeFrom (h i) z z') (hp : w.p i z = w.p i z') :
    z = z' := by
  induction i with
  | zero =>
    rw [w.h_zero] at ha
    exact ha.eq_of_pos_eq (by
      have h1 := pos_lt 0 z
      have h2 := pos_lt 0 z'
      omega)
  | succ i ih =>
    exact ih (w.agree i z z' ha (by rw [hp])) (by rw [← w.p_mod, ← w.p_mod i z', hp])

/-- The number of steps from `z` to `z'` is the same at all levels. -/
theorem p_sub {i j : ℕ} (hij : i ≤ j) {z z' : ℤ_[2]} (ha : AgreeFrom (h i) z z') :
    (w.p j z' : ℤ) - w.p j z = w.p i z' - w.p i z := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have h1 := Nat.div_add_mod (w.p (j + 1) z) (2 ^ h j)
    have h2 := Nat.div_add_mod (w.p (j + 1) z') (2 ^ h j)
    rw [w.p_mod] at h1 h2
    rw [← w.div_eq j z z' (ha.mono (w.strictMono_h.monotone hj))] at h2
    omega

/-- Every place in a block belongs to a point. -/
theorem exists_p_eq (i : ℕ) (z : ℤ_[2]) {v : ℕ} (hv : v < 2 ^ h i) :
    ∃ z', AgreeFrom (h i) z z' ∧ w.p i z' = v := by
  let f : Fin (2 ^ h i) → Fin (2 ^ h i) := fun q ↦
    ⟨w.p i (base (h i) z + ((q : ℕ) : ℤ_[2])), w.p_lt i _⟩
  have hf : Function.Injective f := by
    intro q q' hq
    have h1 := w.eq_of_p_eq ((agreeFrom_base _ z q.2).symm.trans (agreeFrom_base _ z q'.2))
      (Fin.ext_iff.1 hq)
    have h2 := congrArg (pos (h i)) h1
    rw [pos_add_of_base (pos_base _ z) q.2, pos_add_of_base (pos_base _ z) q'.2] at h2
    exact Fin.ext h2
  obtain ⟨q, hq⟩ := Finite.injective_iff_surjective.1 hf ⟨v, hv⟩
  exact ⟨_, agreeFrom_base _ z q.2, Fin.ext_iff.1 hq⟩

/-- The places are uniformly distributed. -/
theorem measureReal_p_mem_le (i : ℕ) (A : Finset ℕ) :
    haar.real {z | w.p i z ∈ A} ≤ #A * (1 / 2) ^ h i := by
  classical
  have h1 := haar_le_of_tiles (h i) (E := {z | w.p i z ∈ A}) (E' := Set.univ)
    (w.measurable_p i (MeasurableSet.of_discrete (s := {v : ℕ | v ∈ A}))) MeasurableSet.univ
    (c := #A * (1 / 2) ^ h i) (by positivity) (Eventually.of_forall fun z hz ↦ ?_)
  · rwa [probReal_univ, mul_one] at h1
  have h2 : cnt (2 ^ h i) (fun q ↦ z + (q : ℕ) ∈ (Set.univ : Set ℤ_[2])) = 2 ^ h i :=
    cnt_of_forall fun _ _ ↦ Set.mem_univ _
  have h3 : cnt (2 ^ h i) (fun q ↦ z + (q : ℕ) ∈ {z | w.p i z ∈ A}) ≤ #A := by
    rw [cnt_eq_card]
    have hb : base (h i) z = z := by
      unfold base
      rw [hz, Nat.cast_zero, sub_zero]
    refine card_le_card_of_injOn (fun q ↦ w.p i (z + (q : ℕ))) (fun q hq ↦ ?_) ?_
    · exact (mem_filter.1 hq).2
    · intro q hq q' hq' hqq
      have hq1 := mem_range.1 (mem_filter.1 hq).1
      have hq2 := mem_range.1 (mem_filter.1 hq').1
      have h4 := agreeFrom_base _ z hq1
      have h5 := agreeFrom_base _ z hq2
      rw [hb] at h4 h5
      have h6 := congrArg (pos (h i)) (w.eq_of_p_eq (h4.symm.trans h5) hqq)
      rwa [pos_add_of_base hz hq1, pos_add_of_base hz hq2] at h6
  rw [h2]
  push_cast
  rw [mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ (two_ne_zero' ℝ), one_pow, mul_one]
  exact_mod_cast h3

/-- The next place is divisible by `2 ^ e` with probability `1 / 2 ^ e`. -/
theorem measureReal_dvd_le {i e : ℕ} (he : e ≤ h i) :
    haar.real {z | 2 ^ e ∣ w.p i z + 1} ≤ (1 / 2) ^ e := by
  have h1 := w.measureReal_p_mem_le i {v ∈ range (2 ^ h i) | 2 ^ e ∣ v + 1}
  have h2 : {z | w.p i z ∈ {v ∈ range (2 ^ h i) | 2 ^ e ∣ v + 1}} = {z | 2 ^ e ∣ w.p i z + 1} := by
    ext z
    simp only [Set.mem_setOf_eq, mem_filter, mem_range, w.p_lt i z, true_and]
  rw [h2, Nat.card_multiples, Nat.pow_div he Nat.zero_lt_two] at h1
  refine h1.trans_eq ?_
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le he
  rw [hc, Nat.add_sub_cancel_left, pow_add]
  push_cast
  rw [mul_left_comm, ← mul_pow, mul_one_div_cancel (two_ne_zero' ℝ), one_pow, mul_one]

theorem dvd_iff {i j e : ℕ} (hij : i ≤ j) (he : e ≤ h i) (z : ℤ_[2]) :
    2 ^ e ∣ w.p j z + 1 ↔ 2 ^ e ∣ w.p i z + 1 := by
  have h1 : w.p i z + 1 ≡ w.p j z + 1 [MOD 2 ^ e] := by
    rw [← w.p_mod_of_le hij z]
    exact ((Nat.mod_modEq _ _).of_dvd (pow_dvd_pow 2 he)).add_right 1
  exact (h1.dvd_iff dvd_rfl).symm

/-! ## Steps along the walk -/

/-- The walk comes from `z` to `z'` in `n` steps. -/
def Rel (n : ℤ) (z z' : ℤ_[2]) : Prop :=
  ∃ i, AgreeFrom (h i) z z' ∧ (w.p i z' : ℤ) = w.p i z + n

variable {w}

theorem Rel.at_level {n : ℤ} {z z' : ℤ_[2]} (hr : w.Rel n z z') {j : ℕ}
    (ha : AgreeFrom (h j) z z') : (w.p j z' : ℤ) = w.p j z + n := by
  obtain ⟨i, h1, h2⟩ := hr
  rcases le_total i j with hij | hij
  · have h3 := w.p_sub hij h1
    omega
  · have h3 := w.p_sub hij ha
    omega

theorem Rel.exists_agree {n : ℤ} {z z' : ℤ_[2]} (hr : w.Rel n z z') : ∃ i, ∀ j ≥ i,
    AgreeFrom (h j) z z' := by
  obtain ⟨i, h1, -⟩ := hr
  exact ⟨i, fun j hj ↦ h1.mono (w.strictMono_h.monotone hj)⟩

theorem rel_of_agree {i : ℕ} {z z' : ℤ_[2]} (ha : AgreeFrom (h i) z z') :
    w.Rel (w.p i z' - w.p i z) z z' :=
  ⟨i, ha, by ring⟩

theorem rel_zero (z : ℤ_[2]) : w.Rel 0 z z := ⟨0, AgreeFrom.refl _ z, by ring⟩

theorem Rel.trans {m n : ℤ} {x y z : ℤ_[2]} (h1 : w.Rel m x y) (h2 : w.Rel n y z) :
    w.Rel (m + n) x z := by
  obtain ⟨i, hi⟩ := h1.exists_agree
  obtain ⟨j, hj⟩ := h2.exists_agree
  have h3 := hi (max i j) (le_max_left _ _)
  have h4 := hj (max i j) (le_max_right _ _)
  have h5 := h1.at_level h3
  have h6 := h2.at_level h4
  exact ⟨max i j, h3.trans h4, by omega⟩

theorem Rel.symm {n : ℤ} {x y : ℤ_[2]} (h1 : w.Rel n x y) : w.Rel (-n) y x := by
  obtain ⟨i, h2, h3⟩ := h1
  exact ⟨i, h2.symm, by omega⟩

theorem Rel.unique {n : ℤ} {x y z : ℤ_[2]} (h1 : w.Rel n x y) (h2 : w.Rel n x z) : y = z := by
  obtain ⟨i, hi, h3⟩ := h1.symm.trans h2
  exact w.eq_of_p_eq hi (by omega)

theorem Rel.eq_zero {n : ℤ} {x : ℤ_[2]} (h1 : w.Rel n x x) : n = 0 := by
  obtain ⟨i, -, h2⟩ := h1
  omega

theorem Rel.exponent_unique {m n : ℤ} {x y : ℤ_[2]} (h1 : w.Rel m x y) (h2 : w.Rel n x y) :
    m = n := by
  have h3 := (h1.trans h2.symm).eq_zero
  omega

/-- A walk of `n` steps inside a block. -/
theorem exists_rel_of_lt {i : ℕ} {z : ℤ_[2]} {n : ℤ} (h0 : 0 ≤ w.p i z + n)
    (h1 : w.p i z + n < 2 ^ h i) :
    ∃ z', AgreeFrom (h i) z z' ∧ (w.p i z' : ℤ) = w.p i z + n ∧ w.Rel n z z' := by
  obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le h0
  obtain ⟨z', h2, h3⟩ := w.exists_p_eq i z (v := v) (by
    rw [hv] at h1
    exact_mod_cast h1)
  have h4 : (w.p i z' : ℤ) = w.p i z + n := by rw [h3, hv]
  exact ⟨z', h2, h4, i, h2, h4⟩

/-- Almost every point has partners in both directions, at every distance. -/
theorem ae_exists_rel (w : Walk h) (n : ℤ) :
    ∀ᵐ z ∂haar, ∃ i, 0 ≤ w.p i z + n ∧ w.p i z + n < 2 ^ h i := by
  let A : ℕ → Finset ℕ := fun i ↦
    {v ∈ range (2 ^ h i) | ¬ (0 ≤ (v : ℤ) + n ∧ (v : ℤ) + n < (2 ^ h i : ℕ))}
  have hA : ∀ i, #(A i) ≤ n.natAbs := fun i ↦ card_leave_le _ n
  have h0 : ∀ i, haar.real {z | w.p i z ∈ A i} ≤ (n.natAbs : ℝ) * (1 / 2) ^ i := by
    intro i
    have h1 : ((#(A i) : ℕ) : ℝ) ≤ (n.natAbs : ℝ) := Nat.cast_le.2 (hA i)
    have h2 : (1 / 2 : ℝ) ^ h i ≤ (1 / 2) ^ i :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) w.strictMono_h.le_apply
    refine (w.measureReal_p_mem_le i (A i)).trans ?_
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have h1 := ae_eventually_notMem_of_le (Eventually.of_forall h0)
  filter_upwards [h1] with z hz
  obtain ⟨i, hi⟩ := hz.exists
  refine ⟨i, ?_⟩
  by_contra hcon
  refine hi (mem_filter.2 ⟨mem_range.2 (w.p_lt i z), ?_⟩)
  rwa [Nat.cast_pow, Nat.cast_ofNat]

/-! ## The transformation of a walk -/

/-- `T` sends almost every point to the next point of the walk. -/
structure Follows (w : Walk h) (T : ℤ_[2] ≃ᵐ ℤ_[2]) : Prop where
  measurePreserving : MeasurePreserving T haar haar
  rel : ∀ᵐ z ∂haar, w.Rel 1 z (T z)

theorem Follows.ae_rel_zpow {T : ℤ_[2] ≃ᵐ ℤ_[2]} (hT : w.Follows T) :
    ∀ᵐ z ∂haar, ∀ n : ℤ, w.Rel n z ((T.toEquiv ^ n) z) := by
  have h1 : ∀ n : ℤ, ∀ᵐ z ∂haar, w.Rel 1 ((T.toEquiv ^ n) z) (T ((T.toEquiv ^ n) z)) := by
    intro n
    have h2 := (measurePreserving_zpow T hT.measurePreserving n).quasiMeasurePreserving.ae hT.rel
    filter_upwards [h2] with z hz
    exact hz
  filter_upwards [ae_all_iff.2 h1] with z hz n
  have h2 : ∀ n : ℤ, T ((T.toEquiv ^ n) z) = (T.toEquiv ^ (n + 1)) z := fun n ↦ by
    rw [add_comm n 1, zpow_add_apply, zpow_one_apply]
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero_apply]
    exact rel_zero z
  | succ n ih =>
    rw [← h2]
    exact ih.trans (hz n)
  | pred n ih =>
    have h3 := hz (-(n : ℤ) - 1)
    rw [h2, sub_add_cancel] at h3
    exact ih.trans h3.symm

theorem measurableSet_rel (n : ℤ) {f g : ℤ_[2] → ℤ_[2]} (hf : Measurable f)
    (hg : Measurable g) : MeasurableSet {z | w.Rel n (f z) (g z)} := by
  have h1 : {z | w.Rel n (f z) (g z)} = ⋃ i, {z | AgreeFrom (h i) (f z) (g z)} ∩
      {z | (w.p i (g z) : ℤ) = w.p i (f z) + n} := by
    ext z
    rw [Set.mem_iUnion]
    exact Iff.rfl
  rw [h1]
  refine MeasurableSet.iUnion fun i ↦ (measurableSet_agreeFrom _ hf hg).inter ?_
  have h2 : Measurable fun z : ℤ_[2] ↦ (w.p i (g z), w.p i (f z)) :=
    ((w.measurable_p i).comp hg).prodMk ((w.measurable_p i).comp hf)
  exact h2 (MeasurableSet.of_discrete (s := {v : ℕ × ℕ | (v.1 : ℤ) = v.2 + n}))

/-- **Every walk is followed by an ergodic transformation.** -/
theorem exists_follows (w : Walk h) :
    ∃ T : ℤ_[2] ≃ᵐ ℤ_[2], w.Follows T ∧ Ergodic T haar := by
  have h1 : ∀ᵐ x ∂haar, (∀ n : ℤ, ∃ i, 0 ≤ w.p i x + n ∧ w.p i x + n < 2 ^ h i) ∧
      ∀ y, SameTail (digit x) (digit y) ↔ ∃ k : ℤ, y = x + k :=
    (ae_all_iff.2 w.ae_exists_rel).and ae_sameTail_iff
  obtain ⟨t, ht, htm, hgood⟩ := Filter.Eventually.exists_measurable_mem h1
  have ht' : ∀ᵐ x ∂haar, x ∈ t := ht
  have hae : ∀ᵐ (x : ℤ_[2]) ∂haar, ∀ l : ℤ, x + l ∈ t := ae_add_int (p := fun x ↦ x ∈ t) ht'
  have hSm : MeasurableSet {x : ℤ_[2] | ∀ l : ℤ, x + l ∈ t} := by
    have h2 : {x : ℤ_[2] | ∀ l : ℤ, x + l ∈ t} =
        ⋂ l : ℤ, (fun x : ℤ_[2] ↦ x + l) ⁻¹' t := by
      ext x
      rw [Set.mem_iInter]
      exact Iff.rfl
    rw [h2]
    exact MeasurableSet.iInter fun l ↦ (measurePreserving_add (l : ℤ_[2])).measurable htm
  have h0 : ∀ x : ℤ_[2], (∀ l : ℤ, x + l ∈ t) → x ∈ t := by
    intro x hx
    have h2 := hx 0
    rwa [Int.cast_zero, add_zero] at h2
  have hrel : ∀ x ∈ {x : ℤ_[2] | ∀ l : ℤ, x + l ∈ t}, ∀ y, (∃ m, AgreeFrom m x y) ↔
      ∃ k : ℤ, y = x + k := fun x hx y ↦
    ⟨fun ⟨m, hm⟩ ↦ ((hgood x (h0 x hx)).2 y).1 hm.sameTail,
      fun hk ↦ exists_agreeFrom_of_sameTail (((hgood x (h0 x hx)).2 y).2 hk)⟩
  obtain ⟨σ, hσ, -, hσR⟩ : ∃ σ : Multiplicative ℤ →* Equiv.Perm ℤ_[2], IsFreeErgodic haar σ ∧
      (∀ᵐ x ∂haar,
        (Set.range fun g ↦ σ g x) = Set.range fun n : ℤ ↦ (odometer.toEquiv ^ n) x) ∧
      ∀ g, ∀ x ∈ {x : ℤ_[2] | ∀ l : ℤ, x + l ∈ t}, w.Rel g.toAdd x (σ g x) := by
    refine exists_action_of_relation
      (R := fun (g : Multiplicative ℤ) x y ↦ w.Rel g.toAdd x y) hSm hae
      (fun x hx l ↦ ?_) (fun x ↦ rel_zero x) (fun g k x y z h2 h3 ↦ ?_) (fun x hx g ↦ ?_)
      (fun x hx g l l' h2 h3 ↦ ?_) (fun x hx l ↦ ?_) (fun g x h2 ↦ ?_)
      (fun g l ↦ measurableSet_rel _ measurable_id
        (measurePreserving_add (l : ℤ_[2])).measurable)
    · have hx' : ∀ l : ℤ, x + l ∈ t := hx
      have h2 : ∀ l' : ℤ, x + l + l' ∈ t := by
        intro l'
        have h3 := hx' (l + l')
        rwa [Int.cast_add, ← add_assoc] at h3
      exact h2
    · rw [toAdd_mul, add_comm]
      exact h2.trans h3
    · obtain ⟨i, h2, h3⟩ := (hgood x (h0 x hx)).1 g.toAdd
      obtain ⟨y, h4, -, h5⟩ := exists_rel_of_lt h2 h3
      obtain ⟨l, rfl⟩ := (hrel x hx y).1 ⟨_, h4⟩
      exact ⟨l, h5⟩
    · exact Int.cast_injective (add_left_cancel (h2.unique h3))
    · obtain ⟨m, hm⟩ := (hrel x hx (x + l)).2 ⟨l, rfl⟩
      exact ⟨Multiplicative.ofAdd _, rel_of_agree (hm.mono w.strictMono_h.le_apply)⟩
    · exact Multiplicative.toAdd.injective h2.eq_zero
  have hinv : ∀ x, σ (Multiplicative.ofAdd 1)⁻¹ x = (σ (Multiplicative.ofAdd 1)).symm x :=
    fun x ↦ by
      rw [map_inv]
      rfl
  let T : ℤ_[2] ≃ᵐ ℤ_[2] :=
    { toEquiv := σ (Multiplicative.ofAdd 1)
      measurable_toFun := (hσ.measurePreserving _).measurable
      measurable_invFun := by
        have h2 := (hσ.measurePreserving (Multiplicative.ofAdd 1)⁻¹).measurable
        rwa [funext hinv] at h2 }
  have hT : ∀ x, T x = σ (Multiplicative.ofAdd 1) x := fun _ ↦ rfl
  have hmp : MeasurePreserving T haar haar := hσ.measurePreserving (Multiplicative.ofAdd 1)
  refine ⟨T, ⟨hmp, ?_⟩, hmp, ⟨fun s hs hTs ↦ ?_⟩⟩
  · exact hae.mono fun x hx ↦ hσR (Multiplicative.ofAdd 1) x hx
  · have h2 : ∀ g, σ g ⁻¹' s = s := by
      have h3 : σ (Multiplicative.ofAdd 1) ⁻¹' s = s := hTs
      intro g
      have h4 : g = Multiplicative.ofAdd 1 ^ g.toAdd := by
        rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
      rw [h4, _root_.map_zpow]
      induction g.toAdd using Int.induction_on with
      | zero => rfl
      | succ n ih =>
        rw [zpow_add_one, Equiv.Perm.coe_mul, Set.preimage_comp, ih, h3]
      | pred n ih =>
        have h5 : ⇑(σ (Multiplicative.ofAdd 1))⁻¹ ⁻¹' s = s := by
          conv_lhs => rw [← h3]
          rw [← Set.preimage_comp, ← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one,
            Set.preimage_id]
        rw [zpow_sub_one, Equiv.Perm.coe_mul, Set.preimage_comp, ih, h5]
    rw [eventuallyConst_set]
    rcases hσ.ergodic s hs h2 with h3 | h3
    · exact Or.inr (measure_eq_zero_iff_ae_notMem.1 h3)
    · exact Or.inl (mem_ae_iff.2 h3)

end Walk

/-! ## The walk of the odometer -/

/-- The walk that visits the points of a tile one after the other. -/
noncomputable def odometerWalk {h : ℕ → ℕ} (h0 : h 0 = 0) (hh : StrictMono h) : Walk h where
  h_zero := h0
  strictMono_h := hh
  p i := pos (h i)
  measurable_p i := measurable_pos (h i)
  p_lt i := pos_lt (h i)
  p_mod i := pos_mod (hh.monotone (Nat.le_succ i))
  div_eq i _ _ ha := div_pos_eq (h (i + 1)) ha
  agree _ _ _ ha hd := ha.of_div_eq hd

theorem follows_odometer {h : ℕ → ℕ} (h0 : h 0 = 0) (hh : StrictMono h) :
    (odometerWalk h0 hh).Follows odometer where
  measurePreserving := measurePreserving_odometer
  rel := by
    filter_upwards [ae_exists_pos_add_lt] with z hz
    obtain ⟨n, hn⟩ := hz 1
    have h1 : pos (h n) z + 1 < 2 ^ h n := pos_add_lt_of_le hh.le_apply hn
    have h2 : pos (h n) (z + (1 : ℕ)) = pos (h n) z + 1 := by
      rw [pos_add_natCast, Nat.mod_eq_of_lt h1]
    have h3 : odometer z = z + (1 : ℕ) := by rw [odometer_apply, Nat.cast_one]
    rw [h3]
    refine ⟨n, agreeFrom_add h1, ?_⟩
    change ((pos (h n) (z + (1 : ℕ)) : ℕ) : ℤ) = (pos (h n) z : ℕ) + 1
    rw [h2, Nat.cast_add, Nat.cast_one]

end NoQuantitativeDye
