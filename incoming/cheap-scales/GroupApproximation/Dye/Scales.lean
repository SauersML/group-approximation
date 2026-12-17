import GroupApproximation.Dye.CheapStatement

/-!
# The numbers for a rate

All lengths are powers of two; the exponents are chosen one level after the other.  At level `i`,
with `k = i + 5`:

* a block has the length `2 ^ h i`, and a block of the next level has the length `2 ^ (m i + k)`;
* the transformation `T` has runs of the length `2 ^ R i`, and `Q` has runs of the length `2 ^ S i`,
  in groups of the length `2 ^ S' i`;
* `2 ^ m i` is the length of a phase, and `2 ^ U i` is the size of a tile of the odometer.

The first three inequalities say that `φ` is small enough for `Q` and `T` to be matched with the
odometer and with each other.  The last two say that `φ` is large enough to keep `T` away from the
odometer.
-/

open Filter
open scoped NNReal Topology

namespace NoQuantitativeDye

/-- Exponents of the lengths for the rate `φ`. -/
structure Scales (φ : ℝ≥0 → ℝ≥0) where
  /-- the blocks -/
  h : ℕ → ℕ
  /-- the short runs -/
  R : ℕ → ℕ
  /-- the long runs -/
  S : ℕ → ℕ
  /-- the groups of long runs -/
  S' : ℕ → ℕ
  /-- the phases -/
  m : ℕ → ℕ
  /-- the tiles -/
  U : ℕ → ℕ
  h_zero : h 0 = 0
  h_succ : ∀ i, h (i + 1) = m i + (i + 5)
  h_lt : ∀ i, h i < R i
  R_le : ∀ i, R i ≤ S i
  S_le : ∀ i, S i ≤ S' i
  S'_le : ∀ i, S' i + (i + 5) ≤ m i
  U_le : ∀ i, U i ≤ m i
  R_le_U : ∀ i, R i ≤ U i
  cheap_R : ∀ i, φ (2 ^ (S i + (i + 5) + 2)) * 2 ^ (i + 1) ≤ 2 ^ R i
  cheap_S : ∀ i, φ (2 ^ (S' i + 2 * (i + 5) + 2)) * 2 ^ (i + 1) ≤ 2 ^ S i
  cheap_S' : ∀ i, φ (2 ^ (m i + (i + 5) + 2)) * 2 ^ (i + 1) ≤ 2 ^ S' i
  dear_R : ∀ i, 2 ^ (i + 1 + (i + 5) + R i) ≤ φ (2 ^ U i)
  dear_U : ∀ i, 2 ^ (i + 1 + U i) ≤ φ (2 ^ (m i - (i + 1)))

/-! ## Rates -/

namespace IsRate

variable {φ : ℝ≥0 → ℝ≥0} (hφ : IsRate φ)

include hφ

/-- `φ t / t` does not increase. -/
theorem mul_le_mul {a v : ℝ≥0} (h : a ≤ v) : a * φ v ≤ v * φ a := by
  rcases eq_or_ne v 0 with rfl | hv
  · obtain rfl : a = 0 := le_antisymm h zero_le
    exact le_rfl
  · have h1 : a / v ≤ 1 := div_le_one_of_le₀ h zero_le
    have h2 := hφ.concaveOn.2 (Set.mem_univ v) (Set.mem_univ 0) (zero_le : 0 ≤ a / v)
      (zero_le : 0 ≤ 1 - a / v) (add_tsub_cancel_of_le h1)
    simp only [hφ.map_zero, smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ a hv] at h2
    have h3 : v * (a / v) = a := by rw [mul_comm, div_mul_cancel₀ a hv]
    calc a * φ v = v * (a / v * φ v) := by rw [← mul_assoc, h3]
      _ ≤ v * φ a := by gcongr

theorem add_le (s t : ℝ≥0) : φ (s + t) ≤ φ s + φ t := by
  rcases eq_or_ne (s + t) 0 with h | h
  · rw [h, hφ.map_zero]
    exact zero_le
  · refine le_of_mul_le_mul_left ?_ (pos_iff_ne_zero.2 h)
    calc (s + t) * φ (s + t) = s * φ (s + t) + t * φ (s + t) := add_mul _ _ _
      _ ≤ (s + t) * φ s + (s + t) * φ t :=
          add_le_add (hφ.mul_le_mul le_self_add) (hφ.mul_le_mul le_add_self)
      _ = (s + t) * (φ s + φ t) := (mul_add _ _ _).symm

theorem mul_le {C : ℝ≥0} (hC : 1 ≤ C) (t : ℝ≥0) : φ (C * t) ≤ C * φ t := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [mul_zero, hφ.map_zero]
    exact zero_le
  · refine le_of_mul_le_mul_left ?_ (pos_iff_ne_zero.2 ht)
    calc t * φ (C * t) ≤ C * t * φ t := hφ.mul_le_mul (le_mul_of_one_le_left zero_le hC)
      _ = t * (C * φ t) := by rw [mul_comm C t, mul_assoc]

theorem sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0) : φ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, φ (f i) :=
  Finset.le_sum_of_subadditive φ hφ.map_zero.le hφ.add_le s f

/-! ## The choice of the exponents -/

/-- An upper bound for `φ` at one power of two gives upper bounds at all later ones. -/
theorem two_pow_mul_le {n b : ℕ} (h : φ (2 ^ n) ≤ 2 ^ b) (c : ℕ) {n' b' j : ℕ} (hn : n' = n + c)
    (hb : b + c + j ≤ b') : φ (2 ^ n') * 2 ^ j ≤ 2 ^ b' := by
  have h1 : φ (2 ^ n') ≤ 2 ^ c * φ (2 ^ n) := by
    rw [hn, pow_add, mul_comm]
    exact hφ.mul_le (one_le_pow₀ one_le_two) _
  calc φ (2 ^ n') * 2 ^ j ≤ 2 ^ c * 2 ^ b * 2 ^ j := by
        gcongr
        exact h1.trans (by gcongr)
    _ = 2 ^ (b + c + j) := by rw [← pow_add, ← pow_add, add_comm c b]
    _ ≤ 2 ^ b' := pow_le_pow_right₀ one_le_two hb

/-- From some power of two on, `φ t` is at most `t / 2 ^ N`. -/
theorem exists_small (N h : ℕ) : ∃ R, h < R ∧ ∀ n, R ≤ n → φ (2 ^ n) * 2 ^ N ≤ 2 ^ n := by
  have h0 : (0 : ℝ≥0) < 2 ^ N := pow_pos two_pos N
  obtain ⟨t, ht⟩ := eventually_atTop.1 (hφ.tendsto_div.eventually_lt_const (inv_pos.2 h0))
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt t (one_lt_two : (1 : ℝ≥0) < 2)
  refine ⟨max r (h + 1), lt_of_lt_of_le (Nat.lt_succ_self h) (le_max_right _ _), fun n hn ↦ ?_⟩
  have h1 : t ≤ 2 ^ n := hr.le.trans (pow_le_pow_right₀ one_le_two ((le_max_left _ _).trans hn))
  have h2 : φ (2 ^ n) < (2 ^ N)⁻¹ * 2 ^ n := (div_lt_iff₀ (pow_pos two_pos n)).1 (ht _ h1)
  calc φ (2 ^ n) * 2 ^ N ≤ (2 ^ N)⁻¹ * 2 ^ n * 2 ^ N := by gcongr
    _ = 2 ^ n := by rw [mul_right_comm, inv_mul_cancel₀ h0.ne', one_mul]

/-- The first power of two at which an unbounded rate reaches `2 ^ a`: there it is at most
`2 ^ (a + 1)`. -/
theorem exists_first (hub : ¬ BddAbove (Set.range φ)) {n a : ℕ} (h : φ (2 ^ n) < 2 ^ a) :
    ∃ u, 2 ^ a ≤ φ (2 ^ u) ∧ φ (2 ^ u) ≤ 2 ^ (a + 1) ∧ n ≤ u := by
  classical
  have h1 : ∃ u, 2 ^ a ≤ φ (2 ^ u) := by
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := not_bddAbove_iff.1 hub (2 ^ a)
    obtain ⟨u, hu⟩ := pow_unbounded_of_one_lt t (one_lt_two : (1 : ℝ≥0) < 2)
    exact ⟨u, ht.le.trans (hφ.mono hu.le)⟩
  obtain ⟨u, hu, hmin⟩ : ∃ u, 2 ^ a ≤ φ (2 ^ u) ∧ ∀ v < u, ¬ 2 ^ a ≤ φ (2 ^ v) :=
    ⟨Nat.find h1, Nat.find_spec h1, fun _ hv ↦ Nat.find_min h1 hv⟩
  have h2 : n < u := by
    by_contra h3
    exact absurd (hu.trans (hφ.mono (pow_le_pow_right₀ one_le_two (not_lt.1 h3)))) (not_le.2 h)
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  have h3 : φ (2 ^ v) ≤ 2 ^ a := (not_le.1 (hmin v (Nat.lt_succ_self v))).le
  refine ⟨v + 1, hu, ?_, h2.le⟩
  have h4 := hφ.two_pow_mul_le h3 1 (b' := a + 1) (j := 0) rfl le_rfl
  rwa [pow_zero, mul_one] at h4

/-- One level.  The exponents are chosen in the order `R`, `U`, `m`, `S'`, `S`. -/
theorem exists_level (hub : ¬ BddAbove (Set.range φ)) (h j k : ℕ) : ∃ R S S' m U : ℕ,
    h < R ∧ R ≤ S ∧ S ≤ S' ∧ S' + k ≤ m ∧ U ≤ m ∧ R ≤ U ∧
    φ (2 ^ (S + k + 2)) * 2 ^ j ≤ 2 ^ R ∧ φ (2 ^ (S' + 2 * k + 2)) * 2 ^ j ≤ 2 ^ S ∧
    φ (2 ^ (m + k + 2)) * 2 ^ j ≤ 2 ^ S' ∧ 2 ^ (j + k + R) ≤ φ (2 ^ U) ∧
    2 ^ (j + U) ≤ φ (2 ^ (m - j)) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 5 * j + 5 * k + 8 := ⟨_, rfl⟩
  obtain ⟨R, hhR, hR⟩ := hφ.exists_small (j + c) h
  -- where `φ` reaches `2 ^ b`, the argument is much larger than `2 ^ b`
  have hlarge : ∀ n b, R ≤ n → 2 ^ b ≤ φ (2 ^ n) → b + (j + c) ≤ n := by
    intro n b hn hb
    refine (pow_le_pow_iff_right₀ (one_lt_two : (1 : ℝ≥0) < 2)).1 ?_
    calc (2 : ℝ≥0) ^ (b + (j + c)) = 2 ^ b * 2 ^ (j + c) := pow_add _ _ _
      _ ≤ φ (2 ^ n) * 2 ^ (j + c) := by gcongr
      _ ≤ 2 ^ n := hR n hn
  have h1 : φ (2 ^ R) < 2 ^ (j + k + R) := not_le.1 fun h2 ↦ by
    have h3 := hlarge R _ le_rfl h2
    omega
  obtain ⟨U, hU, hU', hRU⟩ := hφ.exists_first hub h1
  have hU2 := hlarge U _ hRU hU
  have h4 : φ (2 ^ U) < 2 ^ (j + U) := not_le.1 fun h2 ↦ by
    have h3 := hlarge U _ hRU h2
    omega
  obtain ⟨D, hD, hD', hUD⟩ := hφ.exists_first hub h4
  have hD2 := hlarge D _ (hRU.trans hUD) hD
  refine ⟨R, R + 5 * j + 4 * k + 6, U + 3 * j + k + 3, D + j, U, hhR, by omega, by omega,
    by omega, by omega, hRU, ?_, hφ.two_pow_mul_le hU' (3 * j + 3 * k + 5) (by omega) (by omega),
    hφ.two_pow_mul_le hD' (j + k + 2) (by omega) (by omega), hU, ?_⟩
  · have h5 : R + 5 * j + 4 * k + 6 + k + 2 = R + c := by omega
    rw [h5]
    refine le_of_mul_le_mul_right ?_ (pow_pos two_pos c)
    calc φ (2 ^ (R + c)) * 2 ^ j * 2 ^ c = φ (2 ^ (R + c)) * 2 ^ (j + c) := by
          rw [mul_assoc, ← pow_add]
      _ ≤ 2 ^ (R + c) := hR _ (Nat.le_add_right _ _)
      _ = 2 ^ R * 2 ^ c := pow_add _ _ _
  · rwa [Nat.add_sub_cancel]

/-- Every unbounded rate has exponents as in `Scales`. -/
theorem exists_scales (hub : ¬ BddAbove (Set.range φ)) : Nonempty (Scales φ) := by
  choose R S S' m U h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 using
    fun h i ↦ hφ.exists_level hub h (i + 1) (i + 5)
  obtain ⟨h, h0, hs⟩ : ∃ h : ℕ → ℕ, h 0 = 0 ∧ ∀ i, h (i + 1) = m (h i) i + (i + 5) :=
    ⟨fun n ↦ Nat.rec 0 (fun i x ↦ m x i + (i + 5)) n, rfl, fun _ ↦ rfl⟩
  exact ⟨{
    h := h
    R := fun i ↦ R (h i) i
    S := fun i ↦ S (h i) i
    S' := fun i ↦ S' (h i) i
    m := fun i ↦ m (h i) i
    U := fun i ↦ U (h i) i
    h_zero := h0
    h_succ := hs
    h_lt := fun i ↦ h1 (h i) i
    R_le := fun i ↦ h2 (h i) i
    S_le := fun i ↦ h3 (h i) i
    S'_le := fun i ↦ h4 (h i) i
    U_le := fun i ↦ h5 (h i) i
    R_le_U := fun i ↦ h6 (h i) i
    cheap_R := fun i ↦ h7 (h i) i
    cheap_S := fun i ↦ h8 (h i) i
    cheap_S' := fun i ↦ h9 (h i) i
    dear_R := fun i ↦ h10 (h i) i
    dear_U := fun i ↦ h11 (h i) i }⟩

end IsRate

end NoQuantitativeDye
