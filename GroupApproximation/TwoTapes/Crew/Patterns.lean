import GroupApproximation.TwoTapes.Crew.Rows
import GroupApproximation.TwoTapes.Hotel.CopiesModels
import GroupApproximation.TwoTapes.Labels.Sift

/-!
# Two moves that notice each other, and four patterns

Let `w` and `x` be self-adjoint unitary matrices, `p = (x + w x w) / 2` the part of `x` that `w` leaves alone, and
`q = (x - w x w) / 2` the part that `w` turns into its negative.  As `x² = 1`, we have `p² + q² = 1` and `p q = - q p`.  And
`w x - x w = 2 w q`, so `|q|²` says how much the two moves get in each other's way.  The four patterns are

* `q² / √2` and `q / √2`, with two parents each;
* `p` and `w p q / √2`, with one parent each.

They are self-adjoint, their squares add up to `1`, and `w` leaves the first and the third alone and turns the other two into
their negatives.  They are polynomials in `w` and `x`: what nearly commutes with `w` and `x` nearly commutes with them.

`Patterns.room`, **the room for two:** for each `r`, let `P r` be the part of `r` that `w` treats as it treats the pattern
`a`.  Then `∑ e |(P r) a|² ≤ |r|²`, where `e` is the number of parents.
-/

open Matrix
open scoped ComplexOrder

namespace GroupApproximation.TwoTapes.Crew

open Labels
open Hotel (mnorm_rsmul)

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {κ : Type*} [Fintype κ]

/-! ### Matrices that make nothing longer -/

/-- Multiplication by `m`, from either side, makes no matrix longer. -/
def Con (m : Mat d) : Prop := (∀ z, mnorm (z * m) ≤ mnorm z) ∧ ∀ z, mnorm (m * z) ≤ mnorm z

theorem Con.unitary (u : UMat d) : Con (u : Mat d) :=
  ⟨fun z => (mnorm_mul_unitary z u).le, fun z => (mnorm_unitary_mul u z).le⟩

theorem Con.mul {m n : Mat d} (hm : Con m) (hn : Con n) : Con (m * n) := by
  refine ⟨fun z => ?_, fun z => ?_⟩
  · rw [← Matrix.mul_assoc]
    exact (hn.1 _).trans (hm.1 z)
  · rw [Matrix.mul_assoc]
    exact (hm.2 _).trans (hn.2 z)

theorem Con.smul {m : Mat d} (hm : Con m) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : Con (c • m) := by
  refine ⟨fun z => ?_, fun z => ?_⟩
  · rw [Matrix.mul_smul, mnorm_rsmul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (mnorm_nonneg _) h1).trans (hm.1 z)
  · rw [Matrix.smul_mul, mnorm_rsmul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (mnorm_nonneg _) h1).trans (hm.2 z)

theorem Con.half {m : Mat d} (hm : Con m) (θ : Bool) (w : UMat d) : Con (half θ w m) := by
  have hy : Con ((w : Mat d) * m * (w : Mat d)ᴴ) := by
    have h := ((Con.unitary w).mul hm).mul (Con.unitary w⁻¹)
    rwa [coe_inv_eq] at h
  refine ⟨fun z => ?_, fun z => ?_⟩
  · rw [half_apply, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, mnorm_rsmul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h := mnorm_add_le (z * m) (sign θ • (z * ((w : Mat d) * m * (w : Mat d)ᴴ)))
    rw [mnorm_rsmul, abs_sign, one_mul] at h
    linarith [hm.1 z, hy.1 z]
  · rw [half_apply, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul, mnorm_rsmul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h := mnorm_add_le (m * z) (sign θ • ((w : Mat d) * m * (w : Mat d)ᴴ * z))
    rw [mnorm_rsmul, abs_sign, one_mul] at h
    linarith [hm.2 z, hy.2 z]

theorem Con.msq_right {m : Mat d} (hm : Con m) (z : Mat d) : msq (z * m) ≤ msq z := by
  rw [← mnorm_sq, ← mnorm_sq]
  exact pow_le_pow_left₀ (mnorm_nonneg _) (hm.1 z) 2

theorem Con.msq_left {m : Mat d} (hm : Con m) (z : Mat d) : msq (m * z) ≤ msq z := by
  rw [← mnorm_sq, ← mnorm_sq]
  exact pow_le_pow_left₀ (mnorm_nonneg _) (hm.2 z) 2

theorem Con.mnorm_le_one {m : Mat d} (hm : Con m) : mnorm m ≤ 1 := by
  have h := hm.1 1
  rw [Matrix.one_mul] at h
  refine h.trans ?_
  rw [mnorm, msq_eq_ntr, conjTranspose_one, Matrix.one_mul]
  exact Real.sqrt_le_one.2 ntr_one_le

theorem Con.lnorm_right {m : Mat d} (hm : Con m) (A : κ → Mat d) : lnorm (fun k => A k * m) ≤ lnorm A :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => hm.msq_right (A k))

theorem Con.lnorm_left {m : Mat d} (hm : Con m) (A : κ → Mat d) : lnorm (fun k => m * A k) ≤ lnorm A :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => hm.msq_left (A k))

/-! ### What nearly commutes with two matrices nearly commutes with their polynomials -/

theorem lnorm_comm_mul_le {m n : Mat d} (hm : Con m) (hn : Con n) {Z : κ → Mat d} {a b : ℝ}
    (h1 : lnorm (comm m Z) ≤ a) (h2 : lnorm (comm n Z) ≤ b) : lnorm (comm (m * n) Z) ≤ a + b := by
  have e : comm (m * n) Z = (fun k => comm m Z k * n) + fun k => m * comm n Z k := by
    funext k
    show Z k * (m * n) - m * n * Z k = (Z k * m - m * Z k) * n + m * (Z k * n - n * Z k)
    noncomm_ring
  rw [e]
  exact (lnorm_add_le _ _).trans (add_le_add ((hn.lnorm_right _).trans h1) ((hm.lnorm_left _).trans h2))

theorem lnorm_comm_smul_le {m : Mat d} {Z : κ → Mat d} {a c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1)
    (h : lnorm (comm m Z) ≤ a) : lnorm (comm (c • m) Z) ≤ a := by
  have e : comm (c • m) Z = c • comm m Z := by
    funext k
    show Z k * (c • m) - c • m * Z k = c • (Z k * m - m * Z k)
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  rw [e, lnorm_rsmul, abs_of_nonneg h0]
  exact (mul_le_of_le_one_left (lnorm_nonneg _) h1).trans h

theorem lnorm_comm_half_le (θ : Bool) {w x : UMat d} (hw : (w : Mat d)ᴴ = (w : Mat d)) {Z : κ → Mat d} {a : ℝ}
    (h1 : lnorm (comm (w : Mat d) Z) ≤ a) (h2 : lnorm (comm (x : Mat d) Z) ≤ a) :
    lnorm (comm (half θ w (x : Mat d)) Z) ≤ 2 * a := by
  have e : comm (half θ w (x : Mat d)) Z
      = (1 / 2 : ℝ) • (comm (x : Mat d) Z + sign θ • comm ((w : Mat d) * (x : Mat d) * (w : Mat d)) Z) := by
    funext k
    show Z k * half θ w (x : Mat d) - half θ w (x : Mat d) * Z k
      = (1 / 2 : ℝ) • ((Z k * (x : Mat d) - (x : Mat d) * Z k)
        + sign θ • (Z k * ((w : Mat d) * (x : Mat d) * (w : Mat d)) - (w : Mat d) * (x : Mat d) * (w : Mat d) * Z k))
    rw [half_apply, hw, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    module
  have h3 := lnorm_comm_mul_le ((Con.unitary w).mul (Con.unitary x)) (Con.unitary w)
    (lnorm_comm_mul_le (Con.unitary w) (Con.unitary x) h1 h2) h1
  have h4 := lnorm_add_le (comm (x : Mat d) Z) (sign θ • comm ((w : Mat d) * (x : Mat d) * (w : Mat d)) Z)
  rw [lnorm_rsmul, abs_sign, one_mul] at h4
  rw [e, lnorm_rsmul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-! ### Four patterns -/

/-- How `w` treats a pattern: `true` if it turns it into its negative. -/
def sgn : Fin 4 → Bool := ![false, true, false, true]

/-- The number of parents. -/
def par : Fin 4 → ℝ := ![2, 2, 1, 1]

/-- What we need to know about the four patterns. -/
structure Patterns (w x : UMat d) (a : Fin 4 → Mat d) : Prop where
  chk : (w : Mat d)ᴴ = (w : Mat d)
  herm : ∀ k, (a k)ᴴ = a k
  part : ∀ k, sign (sgn k) • ((w : Mat d) * a k * (w : Mat d)ᴴ) = a k
  full : Full a
  con : ∀ k, Con (a k)
  room : ∀ r : Mat d, ∑ k, par k * msq (half (sgn k) w r * a k) ≤ msq r
  comm_le : ∀ {κ : Type} [Fintype κ] {Z : κ → Mat d} {θ : ℝ}, lnorm (comm (w : Mat d) Z) ≤ θ →
    lnorm (comm (x : Mat d) Z) ≤ θ → ∀ k, lnorm (comm (a k) Z) ≤ 5 * θ
  gain : 1 / 8 * msq ((w : Mat d) * (x : Mat d) - (x : Mat d) * (w : Mat d)) ≤ msq (a 0) + msq (a 1)

/-- The same from the other side. -/
theorem Patterns.room_left {w x : UMat d} {a : Fin 4 → Mat d} (h : Patterns w x a) (r : Mat d) :
    ∑ k, par k * msq (a k * half (sgn k) w r) ≤ msq r := by
  rw [← msq_conjTranspose r]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) (h.room rᴴ)
  rw [← msq_conjTranspose (a k * half (sgn k) w r), conjTranspose_mul, h.herm k, half_star]

theorem inv_sqrt_two_nonneg : (0 : ℝ) ≤ (√2)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)

theorem inv_sqrt_two_le : ((√2)⁻¹ : ℝ) ≤ 1 := by nlinarith [inv_sqrt_two_nonneg, inv_sqrt_two_sq]

theorem inv_sqrt_two_mul : ((√2)⁻¹ : ℝ) * (√2)⁻¹ = 1 / 2 := by rw [← sq, inv_sqrt_two_sq]

theorem msq_mul_root (z m : Mat d) : msq (z * ((√2)⁻¹ : ℝ) • m) = 1 / 2 * msq (z * m) := by
  rw [Matrix.mul_smul, msq_real_smul, inv_sqrt_two_sq]

/-- **Two moves that notice each other** give four patterns. -/
theorem exists_patterns {w x : UMat d} (hw : (w : Mat d)ᴴ = (w : Mat d)) (hx : (x : Mat d)ᴴ = (x : Mat d)) :
    ∃ a, Patterns w x a := by
  have hww : (w : Mat d) * (w : Mat d) = 1 := by
    have h := coe_mul_conjTranspose w
    rwa [hw] at h
  have hxx : (x : Mat d) * (x : Mat d) = 1 := by
    have h := coe_mul_conjTranspose x
    rwa [hx] at h
  obtain ⟨p, hp⟩ : ∃ p, p = half false w (x : Mat d) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = half true w (x : Mat d) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (w : Mat d) * (x : Mat d) * (w : Mat d) := ⟨_, rfl⟩
  have hp' : p = (1 / 2 : ℝ) • ((x : Mat d) + y) := by
    rw [hp, half_apply, hw, ← hy, sign, if_neg Bool.false_ne_true, one_smul]
  have hq' : q = (1 / 2 : ℝ) • ((x : Mat d) - y) := by
    rw [hq, half_apply, hw, ← hy, sign, if_pos rfl, neg_one_smul, sub_eq_add_neg]
  have hyy : y * y = 1 := by
    calc y * y = (w : Mat d) * ((x : Mat d) * ((w : Mat d) * (w : Mat d)) * (x : Mat d)) * (w : Mat d) := by
          rw [hy]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hww, Matrix.mul_one, hxx, Matrix.mul_one, hww]
  have hwy : (w : Mat d) * y = (x : Mat d) * (w : Mat d) := by
    rw [hy, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hww, Matrix.one_mul]
  have hyw : y * (w : Mat d) = (w : Mat d) * (x : Mat d) := by
    rw [hy, Matrix.mul_assoc, hww, Matrix.mul_one]
  -- the rules of the game
  have h1 : p * p + q * q = 1 := by
    rw [hp', hq']
    simp only [smul_mul_smul_comm, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, hxx, hyy]
    module
  have h2 : q * p = -(p * q) := by
    rw [hp', hq']
    simp only [smul_mul_smul_comm, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, hxx, hyy]
    module
  have h3 : p * (w : Mat d) = (w : Mat d) * p := by
    rw [hp', Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, hwy, hyw, add_comm]
  have h4 : q * (w : Mat d) = -((w : Mat d) * q) := by
    rw [hq', Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, hwy, hyw]
    module
  have h5 : pᴴ = p := by rw [hp, half_star, hx]
  have h6 : qᴴ = q := by rw [hq, half_star, hx]
  have h7 : (w : Mat d) * p * (w : Mat d) = p := by rw [Matrix.mul_assoc, h3, ← Matrix.mul_assoc, hww, Matrix.one_mul]
  have h8 : (w : Mat d) * q * (w : Mat d) = -q := by
    rw [Matrix.mul_assoc, h4, Matrix.mul_neg, ← Matrix.mul_assoc, hww, Matrix.one_mul]
  have h9 : p * p = 1 - q * q := eq_sub_of_add_eq h1
  have cp : Con p := by
    rw [hp]
    exact (Con.unitary x).half _ _
  have cq : Con q := by
    rw [hq]
    exact (Con.unitary x).half _ _
  have cw : Con (w : Mat d) := Con.unitary w
  -- the last pattern
  obtain ⟨t, ht⟩ : ∃ t, t = (w : Mat d) * p * q := ⟨_, rfl⟩
  have t1 : tᴴ = t := by
    rw [ht, conjTranspose_mul, conjTranspose_mul, h5, h6, hw]
    calc q * (p * (w : Mat d)) = q * p * (w : Mat d) := (Matrix.mul_assoc _ _ _).symm
      _ = -(p * (q * (w : Mat d))) := by rw [h2, Matrix.neg_mul, Matrix.mul_assoc]
      _ = p * (w : Mat d) * q := by rw [h4, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = (w : Mat d) * p * q := by rw [h3]
  have t2 : (w : Mat d) * t * (w : Mat d) = -t := by
    calc (w : Mat d) * t * (w : Mat d) = (w : Mat d) * ((w : Mat d) * p * (q * (w : Mat d))) := by
          rw [ht]
          simp only [Matrix.mul_assoc]
      _ = -((w : Mat d) * ((w : Mat d) * p * (w : Mat d)) * q) := by
          rw [h4]
          simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -t := by rw [h7, ht]
  have t3 : t * t = q * q - q * q * (q * q) := by
    calc t * t = (w : Mat d) * p * (q * (w : Mat d)) * (p * q) := by
          rw [ht]
          simp only [Matrix.mul_assoc]
      _ = -((w : Mat d) * p * (w : Mat d) * (q * p) * q) := by
          rw [h4]
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = p * p * (q * q) := by
          rw [h7, h2]
          simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = q * q - q * q * (q * q) := by rw [h9, Matrix.sub_mul, Matrix.one_mul]
  have ct : Con t := by
    rw [ht]
    exact (cw.mul cp).mul cq
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (√2)⁻¹ := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by
    rw [hc]
    exact inv_sqrt_two_nonneg
  have c1 : c ≤ 1 := by
    rw [hc]
    exact inv_sqrt_two_le
  have c2 : c * c = 1 / 2 := by
    rw [hc]
    exact inv_sqrt_two_mul
  have c3 : ∀ z m : Mat d, msq (z * c • m) = 1 / 2 * msq (z * m) := fun z m => by
    rw [hc]
    exact msq_mul_root z m
  -- all four
  obtain ⟨a, ha⟩ : ∃ a : Fin 4 → Mat d, a = ![c • (q * q), c • q, p, c • t] := ⟨_, rfl⟩
  have a0 : a 0 = c • (q * q) := by
    rw [ha]
    rfl
  have a1 : a 1 = c • q := by
    rw [ha]
    rfl
  have a2 : a 2 = p := by
    rw [ha]
    rfl
  have a3 : a 3 = c • t := by
    rw [ha]
    rfl
  have herm : ∀ k, (a k)ᴴ = a k := by
    refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩⟩
    · show (a 0)ᴴ = a 0
      rw [a0, conjTranspose_smul, star_trivial, conjTranspose_mul, h6]
    · show (a 1)ᴴ = a 1
      rw [a1, conjTranspose_smul, star_trivial, h6]
    · show (a 2)ᴴ = a 2
      rw [a2, h5]
    · show (a 3)ᴴ = a 3
      rw [a3, conjTranspose_smul, star_trivial, t1]
  have sq1 : ∑ k, a k * a k = 1 := by
    rw [Fin.sum_univ_four, a0, a1, a2, a3, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, c2, t3, h9]
    module
  have full : Full a := by
    constructor
    · rw [gramR]
      simp only [herm]
      exact sq1
    · rw [gramL]
      simp only [herm]
      exact sq1
  have con : ∀ k, Con (a k) := by
    refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩⟩
    · show Con (a 0)
      rw [a0]
      exact (cq.mul cq).smul c0 c1
    · show Con (a 1)
      rw [a1]
      exact cq.smul c0 c1
    · show Con (a 2)
      rw [a2]
      exact cp
    · show Con (a 3)
      rw [a3]
      exact ct.smul c0 c1
  -- `z p` and `z q` share the length of `z`
  have split : ∀ z : Mat d, msq (z * p) + msq (z * q) = msq z := fun z => by
    rw [msq_eq_ntr', msq_eq_ntr', msq_eq_ntr', ← map_add, conjTranspose_mul, conjTranspose_mul, h5, h6]
    have e : z * p * (p * zᴴ) + z * q * (q * zᴴ) = z * (p * p + q * q) * zᴴ := by
      rw [Matrix.mul_add, Matrix.add_mul]
      simp only [Matrix.mul_assoc]
    rw [e, h1, Matrix.mul_one]
  refine ⟨a, hw, herm, ?_, full, con, fun r => ?_, ?_, ?_⟩
  · refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩⟩
    · show (1 : ℝ) • ((w : Mat d) * a 0 * (w : Mat d)ᴴ) = a 0
      have e : (w : Mat d) * (q * q) * (w : Mat d) = q * q := by
        calc (w : Mat d) * (q * q) * (w : Mat d) = (w : Mat d) * q * (q * (w : Mat d)) := by
              simp only [Matrix.mul_assoc]
          _ = -((w : Mat d) * q * (w : Mat d) * q) := by
              rw [h4]
              simp only [Matrix.mul_neg, Matrix.mul_assoc]
          _ = q * q := by rw [h8, Matrix.neg_mul, neg_neg]
      rw [a0, one_smul, hw, Matrix.mul_smul, Matrix.smul_mul, e]
    · show (-1 : ℝ) • ((w : Mat d) * a 1 * (w : Mat d)ᴴ) = a 1
      rw [a1, hw, Matrix.mul_smul, Matrix.smul_mul, h8]
      module
    · show (1 : ℝ) • ((w : Mat d) * a 2 * (w : Mat d)ᴴ) = a 2
      rw [a2, one_smul, hw, h7]
    · show (-1 : ℝ) • ((w : Mat d) * a 3 * (w : Mat d)ᴴ) = a 3
      rw [a3, hw, Matrix.mul_smul, Matrix.smul_mul, t2]
      module
  · rw [Fin.sum_univ_four]
    show 2 * msq (half false w r * a 0) + 2 * msq (half true w r * a 1) + 1 * msq (half false w r * a 2)
      + 1 * msq (half true w r * a 3) ≤ msq r
    obtain ⟨R, hR⟩ : ∃ R, R = half false w r := ⟨_, rfl⟩
    obtain ⟨T, hT⟩ : ∃ T, T = half true w r := ⟨_, rfl⟩
    have e1 := msq_half w r
    rw [← hR, ← hT] at e1 ⊢
    have e2 : msq (R * (q * q)) ≤ msq (R * q) := by
      rw [← Matrix.mul_assoc]
      exact cq.msq_right _
    have e3 : msq (T * t) ≤ msq (T * p) := by
      have e : T * t = T * p * ((w : Mat d) * q) := by
        rw [ht, ← h3]
        simp only [Matrix.mul_assoc]
      rw [e]
      exact (cw.mul cq).msq_right _
    rw [a0, a1, a2, a3, c3, c3, c3]
    linarith [split R, split T, msq_nonneg (T * p)]
  · intro κ _ Z θ z1 z2
    have hθ : 0 ≤ θ := (lnorm_nonneg _).trans z1
    have bp : lnorm (comm p Z) ≤ 2 * θ := by
      rw [hp]
      exact lnorm_comm_half_le _ hw z1 z2
    have bq : lnorm (comm q Z) ≤ 2 * θ := by
      rw [hq]
      exact lnorm_comm_half_le _ hw z1 z2
    refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩⟩
    · show lnorm (comm (a 0) Z) ≤ 5 * θ
      rw [a0]
      exact lnorm_comm_smul_le c0 c1 ((lnorm_comm_mul_le cq cq bq bq).trans (by linarith))
    · show lnorm (comm (a 1) Z) ≤ 5 * θ
      rw [a1]
      exact lnorm_comm_smul_le c0 c1 (bq.trans (by linarith))
    · show lnorm (comm (a 2) Z) ≤ 5 * θ
      rw [a2]
      exact bp.trans (by linarith)
    · show lnorm (comm (a 3) Z) ≤ 5 * θ
      rw [a3, ht]
      exact lnorm_comm_smul_le c0 c1
        ((lnorm_comm_mul_le (cw.mul cp) cq (lnorm_comm_mul_le cw cp z1 bp) bq).trans (by linarith))
  · have e1 : (w : Mat d) * (x : Mat d) - (x : Mat d) * (w : Mat d) = (w : Mat d) * (2 : ℝ) • q := by
      rw [hq', smul_smul, Matrix.mul_smul, Matrix.mul_sub, hwy]
      module
    have e2 : msq (a 1) = 1 / 2 * msq q := by
      have h := c3 1 q
      rwa [Matrix.one_mul, Matrix.one_mul, ← a1] at h
    rw [e1, msq_unitary_mul, msq_real_smul, e2]
    linarith [msq_nonneg (a 0)]

end

end GroupApproximation.TwoTapes.Crew
