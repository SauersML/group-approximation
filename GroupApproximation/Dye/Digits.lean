import GroupApproximation.Dye.Cocycles
import GroupApproximation.Dye.Factor

/-!
# The binary digits of a `2`-adic integer

A `2`-adic integer is the same as a sequence of binary digits (`digits`).  For almost every `x` the
orbit of `x` under the odometer consists of all `y` whose digits differ from those of `x` in only
finitely many places (`ae_sameTail_iff`).  This second description does not depend on the order of
the places.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace NoQuantitativeDye

/-! ## Digits and positions -/

/-- The binary digit of `x` at the place `i`. -/
noncomputable def digit (x : ℤ_[2]) (i : ℕ) : Bool :=
  (pos (i + 1) x).testBit i

theorem testBit_pos {n i : ℕ} (h : i < n) (x : ℤ_[2]) : (pos n x).testBit i = digit x i := by
  unfold digit
  rw [← pos_mod (show i + 1 ≤ n from h) x, Nat.testBit_mod_two_pow,
    decide_eq_true (Nat.lt_add_one i), Bool.true_and]

theorem testBit_pos_of_le {n i : ℕ} (h : n ≤ i) (x : ℤ_[2]) : (pos n x).testBit i = false :=
  Nat.testBit_lt_two_pow ((pos_lt n x).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two h))

/-- The position in the tile of size `2 ^ n` is the same as the first `n` digits. -/
theorem pos_eq_iff {n : ℕ} {x y : ℤ_[2]} : pos n x = pos n y ↔ ∀ i < n, digit x i = digit y i := by
  constructor
  · intro h i hi
    rw [← testBit_pos hi x, h, testBit_pos hi y]
  · intro h
    refine Nat.eq_of_testBit_eq fun i ↦ ?_
    rcases lt_or_ge i n with hi | hi
    · rw [testBit_pos hi x, testBit_pos hi y, h i hi]
    · rw [testBit_pos_of_le hi x, testBit_pos_of_le hi y]

theorem pos_natCast (n m : ℕ) : pos n (m : ℤ_[2]) = m % 2 ^ n := by
  have h0 : pos n (0 : ℤ_[2]) = 0 := by rw [pos_eq_zero_iff, map_zero]
  have h1 := pos_add_natCast n 0 m
  rwa [zero_add, h0, zero_add] at h1

theorem digit_natCast (m i : ℕ) : digit (m : ℤ_[2]) i = m.testBit i := by
  unfold digit
  rw [pos_natCast, Nat.testBit_mod_two_pow, decide_eq_true (Nat.lt_add_one i), Bool.true_and]

/-! ## Every sequence of digits occurs exactly once -/

theorem digit_injective : Function.Injective digit := by
  intro x y h
  refine PadicInt.ext_of_toZModPow.1 fun n ↦ ?_
  have h1 : pos n x = pos n y := pos_eq_iff.2 fun i _ ↦ congrFun h i
  exact ZMod.val_injective _ h1

theorem continuous_digit : Continuous digit :=
  continuous_pi fun i ↦
    (continuous_of_discreteTopology (f := fun p : ℕ ↦ p.testBit i)).comp (continuous_pos (i + 1))

/-- Every finite sequence of digits is that of a natural number. -/
theorem exists_testBit (n : ℕ) (b : ℕ → Bool) : ∃ m : ℕ, ∀ i < n, m.testBit i = b i := by
  induction n generalizing b with
  | zero => exact ⟨0, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih fun i ↦ b (i + 1)
    refine ⟨Nat.bit (b 0) m, fun i hi ↦ ?_⟩
    cases i with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ i => exact (Nat.testBit_bit_succ _ _ _).trans (hm i (Nat.lt_of_succ_lt_succ hi))

theorem digit_surjective : Function.Surjective digit := by
  intro b
  have h : ∀ n, ∃ m : ℕ, ∀ i < n, m.testBit i = b i := fun n ↦ exists_testBit n b
  choose m hm using h
  have h1 : Tendsto (fun n ↦ digit (m n : ℤ_[2])) atTop (𝓝 b) := by
    refine tendsto_pi_nhds.2 fun i ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i] with n hn
    rw [digit_natCast, hm n i hn]
  exact (isCompact_range continuous_digit).isClosed.mem_of_tendsto h1
    (Eventually.of_forall fun n ↦ mem_range_self _)

/-- The `2`-adic integers and the sequences of digits. -/
noncomputable def digits : ℤ_[2] ≃ₜ (ℕ → Bool) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective digit ⟨digit_injective, digit_surjective⟩) continuous_digit

theorem digits_apply (x : ℤ_[2]) : digits x = digit x := rfl

/-! ## The orbits of the odometer -/

/-- Two sequences differ in only finitely many places. -/
def SameTail (a b : ℕ → Bool) : Prop :=
  {i | a i ≠ b i}.Finite

theorem SameTail.symm {a b : ℕ → Bool} (h : SameTail a b) : SameTail b a :=
  Set.Finite.subset h fun _ hi ↦ Ne.symm hi

theorem exists_add_of_sameTail {x y : ℤ_[2]} (h : SameTail (digit x) (digit y)) :
    ∃ k : ℤ, y = x + k := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ i, n ≤ i → digit x i = digit y i := by
    obtain ⟨m, hm⟩ := Set.Finite.bddAbove h
    refine ⟨m + 1, fun i hi ↦ ?_⟩
    by_contra hne
    have h1 : i ≤ m := hm hne
    omega
  have h1 : ∀ N, n ≤ N → pos N x + pos n y = pos N y + pos n x := by
    intro N hN
    have h2 : pos N x / 2 ^ n = pos N y / 2 ^ n := by
      refine Nat.eq_of_testBit_eq fun i ↦ ?_
      rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
      rcases lt_or_ge (i + n) N with hi | hi
      · rw [testBit_pos hi x, testBit_pos hi y, hn _ (Nat.le_add_left n i)]
      · rw [testBit_pos_of_le hi x, testBit_pos_of_le hi y]
    have h4 := Nat.div_add_mod (pos N x) (2 ^ n)
    have h5 := Nat.div_add_mod (pos N y) (2 ^ n)
    rw [pos_mod hN x, h2] at h4
    rw [pos_mod hN y] at h5
    obtain ⟨c, hc⟩ : ∃ c, c = 2 ^ n * (pos N y / 2 ^ n) := ⟨_, rfl⟩
    rw [← hc] at h4 h5
    omega
  have h6 : ∀ N, n ≤ N → pos N (x + (pos n y : ℕ)) = pos N (y + (pos n x : ℕ)) := fun N hN ↦ by
    rw [pos_add_natCast, pos_add_natCast, h1 N hN]
  have h7 : x + (pos n y : ℕ) = y + (pos n x : ℕ) := by
    refine PadicInt.ext_of_toZModPow.1 fun N ↦ ?_
    have h8 : pos N (x + (pos n y : ℕ)) = pos N (y + (pos n x : ℕ)) := by
      rcases le_total n N with hN | hN
      · exact h6 N hN
      · rw [← pos_mod hN (x + _), ← pos_mod hN (y + _), h6 n le_rfl]
    exact ZMod.val_injective _ h8
  refine ⟨(pos n y : ℤ) - pos n x, ?_⟩
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  linear_combination -h7

/-- A translation that does not leave the tile changes only the digits below it. -/
theorem sameTail_add_natCast {x : ℤ_[2]} {n q : ℕ} (h : pos n x + q < 2 ^ n) :
    SameTail (digit (x + (q : ℕ))) (digit x) := by
  refine Set.Finite.subset (Set.finite_lt_nat n) fun i hi ↦ ?_
  change i < n
  by_contra hcon
  refine hi ?_
  have h1 := win_add (i := 1) (pos_add_lt_of_le (not_lt.1 hcon) h)
  unfold win at h1
  unfold digit
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, h1]

/-- Almost every point is, for each `q`, in some tile more than `q` steps away from its end. -/
theorem ae_exists_pos_add_lt : ∀ᵐ x ∂haar, ∀ q : ℕ, ∃ n, pos n x + q < 2 ^ n := by
  refine ae_all_iff.2 fun q ↦ ?_
  refine ae_iff.2 ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 ?_)
  have hlim : Tendsto (fun n : ℕ ↦ (q : ℝ) / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine le_antisymm (ge_of_tendsto' hlim fun n ↦ ?_) measureReal_nonneg
  have h1 := measureReal_le_pos_add_le measurePreserving_odometer (π := id) measurable_id
    odometer_apply n q
  simp only [id_eq] at h1
  have h2 : {x : ℤ_[2] | ¬ ∃ n, pos n x + q < 2 ^ n} ⊆ {x | 2 ^ n ≤ pos n x + q} := by
    intro x hx
    have hx' : ¬ ∃ n, pos n x + q < 2 ^ n := hx
    exact not_lt.1 fun h ↦ hx' ⟨n, h⟩
  exact (measureReal_mono h2).trans h1

/-- **The orbits of the odometer.**  For almost every `x` the points `x + k` with `k ∈ ℤ` are the
points whose digits differ from those of `x` in finitely many places. -/
theorem ae_sameTail_iff :
    ∀ᵐ x ∂haar, ∀ y, SameTail (digit x) (digit y) ↔ ∃ k : ℤ, y = x + k := by
  filter_upwards [ae_exists_pos_add_lt, ae_add_int ae_exists_pos_add_lt] with x h1 h2 y
  refine ⟨exists_add_of_sameTail, ?_⟩
  rintro ⟨k, rfl⟩
  obtain ⟨q, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · obtain ⟨n, hn⟩ := h1 q
    rw [Int.cast_natCast]
    exact (sameTail_add_natCast hn).symm
  · obtain ⟨n, hn⟩ := h2 (-(q : ℤ)) q
    have h3 := sameTail_add_natCast hn
    have h4 : x + ((-(q : ℤ) : ℤ) : ℤ_[2]) + (q : ℕ) = x := by
      rw [Int.cast_neg, Int.cast_natCast, neg_add_cancel_right]
    rwa [h4] at h3

end NoQuantitativeDye
