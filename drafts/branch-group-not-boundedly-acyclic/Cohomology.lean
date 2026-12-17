import GroupApproximation.Branch.Statement
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasimorphisms and bounded cohomology in degree 2

* `exists_homogeneous`: near every quasimorphism `φ` there is a homogeneous one, the limit of `φ (g ^ (2 ^ k)) / 2 ^ k`.
* `not_isBoundedlyAcyclic`: a perfect group with an unbounded quasimorphism `φ` is not boundedly acyclic. The function
  `φ h - φ (g h) + φ g` of two variables is a bounded cocycle. If it were the coboundary of a bounded function `u`, then
  `φ - u` would be a homomorphism to `ℝ`. On a perfect group it is `0`, so `φ = u` would be bounded.
-/

set_option autoImplicit false

open Filter Topology

namespace BranchGroup

variable {G : Type} [Group G]

/-! ### Homogeneous quasimorphisms -/

/-- A bounded function that doubles when the argument is squared is `0`. -/
theorem eq_zero_of_double {A : G → ℝ} (h2 : ∀ x, A (x ^ 2) = 2 * A x) {C : ℝ} (hC : ∀ x, |A x| ≤ C) (x : G) :
    A x = 0 := by
  have h3 : ∀ k : ℕ, A (x ^ 2 ^ k) = 2 ^ k * A x := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_one, pow_zero, one_mul]
    | succ k ih =>
      have h3 : x ^ 2 ^ (k + 1) = (x ^ 2 ^ k) ^ 2 := by rw [← pow_mul, pow_succ]
      rw [h3, h2, ih, pow_succ]
      ring
  by_contra hx
  have h4 : 0 < |A x| := abs_pos.2 hx
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / |A x|) (one_lt_two : (1 : ℝ) < 2)
  have h5 := hC (x ^ 2 ^ k)
  rw [h3, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)] at h5
  have h6 := (div_lt_iff₀ h4).1 hk
  linarith

/-- For a quasimorphism the values at the powers are linear up to a bounded error. -/
theorem abs_zpow_le {φ : G → ℝ} {D : ℝ} (h : ∀ g k, |φ (g * k) - φ g - φ k| ≤ D) (n : ℤ) :
    ∃ C : ℝ, ∀ x : G, |φ (x ^ n) - n * φ x| ≤ C := by
  induction n using Int.induction_on with
  | zero =>
    refine ⟨|φ 1|, fun x => le_of_eq ?_⟩
    rw [zpow_zero, Int.cast_zero, zero_mul, sub_zero]
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨C + D, fun x => ?_⟩
    have h1 := abs_le.1 (h (x ^ (n : ℤ)) x)
    have h2 := abs_le.1 (hC x)
    rw [← zpow_add_one] at h1
    rw [Int.cast_add, Int.cast_one]
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith [h1.1, h2.1]
    · linarith [h1.2, h2.2]
  | pred n ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨C + D, fun x => ?_⟩
    have h1 := abs_le.1 (h (x ^ (-(n : ℤ) - 1)) x)
    have h2 := abs_le.1 (hC x)
    rw [← zpow_add_one, sub_add_cancel] at h1
    rw [Int.cast_sub, Int.cast_one]
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith [h1.2, h2.1]
    · linarith [h1.1, h2.2]

theorem div_two_pow (b : ℝ) (k : ℕ) : b / 2 ^ (k + 1) = b / 2 / 2 ^ k := by
  rw [pow_succ, div_div, mul_comm (2 : ℝ) (2 ^ k)]

/-- **Near every quasimorphism there is a homogeneous one.** -/
theorem exists_homogeneous {φ : G → ℝ} {D : ℝ} (h : ∀ g k, |φ (g * k) - φ g - φ k| ≤ D) :
    ∃ ψ : G → ℝ, IsQuasimorphism ψ ∧ (∀ (g : G) (n : ℤ), ψ (g ^ n) = n * ψ g) ∧
      ∀ (g : G) (a : ℝ), (∀ n : ℕ, φ (g ^ n) = n * a) → ψ g = a := by
  have hstep : ∀ (g : G) (k : ℕ),
      dist (φ (g ^ 2 ^ k) / 2 ^ k) (φ (g ^ 2 ^ (k + 1)) / 2 ^ (k + 1)) ≤ D / 2 / 2 ^ k := by
    intro g k
    have h1 := h (g ^ 2 ^ k) (g ^ 2 ^ k)
    have h2 : g ^ 2 ^ k * g ^ 2 ^ k = g ^ 2 ^ (k + 1) := by
      rw [← pow_add]
      congr 1
      ring
    rw [h2] at h1
    have h3 : (0 : ℝ) < 2 ^ k := by positivity
    have h4 : φ (g ^ 2 ^ k) / 2 ^ k - φ (g ^ 2 ^ (k + 1)) / 2 ^ (k + 1) =
        -(φ (g ^ 2 ^ (k + 1)) - φ (g ^ 2 ^ k) - φ (g ^ 2 ^ k)) / 2 / 2 ^ k := by
      rw [div_two_pow]
      ring
    rw [Real.dist_eq, h4, abs_div, abs_div, abs_neg, abs_of_pos h3, abs_two]
    gcongr
  have hlim : ∀ g : G, ∃ a : ℝ, Tendsto (fun k : ℕ => φ (g ^ 2 ^ k) / 2 ^ k) atTop (𝓝 a) := fun g =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (hstep g))
  choose ψ hψ using hlim
  have hnear : ∀ g, |φ g - ψ g| ≤ D := by
    intro g
    have h1 := dist_le_of_le_geometric_two_of_tendsto₀ (hstep g) (hψ g)
    simpa [Real.dist_eq] using h1
  have hquasi : ∀ g k, |ψ (g * k) - ψ g - ψ k| ≤ 4 * D := by
    intro g k
    have h1 := abs_le.1 (h g k)
    have h2 := abs_le.1 (hnear (g * k))
    have h3 := abs_le.1 (hnear g)
    have h4 := abs_le.1 (hnear k)
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith [h1.1, h2.2, h3.1, h4.1]
    · linarith [h1.2, h2.1, h3.2, h4.2]
  have hdouble : ∀ g, ψ (g ^ 2) = 2 * ψ g := by
    intro g
    have h1 := ((hψ g).comp (tendsto_add_atTop_nat 1)).const_mul 2
    refine tendsto_nhds_unique (hψ (g ^ 2)) (h1.congr fun k => ?_)
    show 2 * (φ (g ^ 2 ^ (k + 1)) / 2 ^ (k + 1)) = φ ((g ^ 2) ^ 2 ^ k) / 2 ^ k
    have h2 : (g ^ 2) ^ 2 ^ k = g ^ 2 ^ (k + 1) := by
      rw [← pow_mul]
      congr 1
      ring
    rw [h2, div_two_pow]
    ring
  refine ⟨ψ, ⟨4 * D, hquasi⟩, fun g n => ?_, fun g a ha => ?_⟩
  · obtain ⟨C, hC⟩ := abs_zpow_le hquasi n
    have h1 : ∀ x : G, ψ ((x ^ 2) ^ n) - n * ψ (x ^ 2) = 2 * (ψ (x ^ n) - n * ψ x) := by
      intro x
      have h2 : (x ^ 2) ^ n = (x ^ n) ^ 2 := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
      rw [h2, hdouble, hdouble]
      ring
    exact sub_eq_zero.1 (eq_zero_of_double (A := fun x => ψ (x ^ n) - n * ψ x) h1 hC g)
  · refine tendsto_nhds_unique (hψ g) (tendsto_const_nhds.congr fun k => ?_)
    have h3 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
    rw [ha, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ h3]

/-- A homogeneous function that is not `0` is unbounded. -/
theorem unbounded_of_homogeneous {ψ : G → ℝ} (h : ∀ (g : G) (n : ℤ), ψ (g ^ n) = n * ψ g) {g : G} (hg : ψ g ≠ 0)
    (C : ℝ) : ∃ x, C < |ψ x| := by
  obtain ⟨n, hn⟩ := exists_nat_gt (C / |ψ g|)
  refine ⟨g ^ (n : ℤ), ?_⟩
  rw [h, abs_mul, Int.cast_natCast, Nat.abs_cast]
  exact (div_lt_iff₀ (abs_pos.2 hg)).1 hn

/-! ### Bounded cohomology -/

theorem coboundary_one (u : (Fin 1 → G) → ℝ) (g : Fin 2 → G) :
    coboundary u g = u (fun _ => g 1) - u (fun _ => g 0 * g 1) + u fun _ => g 0 := by
  have h0 : (fun i : Fin 1 => g i.succ) = fun _ => g 1 := funext fun i => by fin_cases i; rfl
  have h1 : Fin.contractNth (0 : Fin 2) (· * ·) g = fun _ => g 0 * g 1 := funext fun i => by fin_cases i; rfl
  have h2 : Fin.contractNth (1 : Fin 2) (· * ·) g = fun _ => g 0 := funext fun i => by fin_cases i; rfl
  have e0 : (-1 : ℝ) ^ (((0 : Fin 2) : ℕ) + 1) = -1 := pow_one _
  have e1 : (-1 : ℝ) ^ (((1 : Fin 2) : ℕ) + 1) = 1 := by
    show (-1 : ℝ) ^ 2 = 1
    norm_num
  show u (fun i : Fin 1 => g i.succ) + ∑ j : Fin 2, (-1 : ℝ) ^ ((j : ℕ) + 1) * u (Fin.contractNth j (· * ·) g) = _
  rw [Fin.sum_univ_two, h0, h1, h2, e0, e1]
  ring

theorem coboundary_two (f : (Fin 2 → G) → ℝ) (g : Fin 3 → G) :
    coboundary f g = f ![g 1, g 2] - f ![g 0 * g 1, g 2] + f ![g 0, g 1 * g 2] - f ![g 0, g 1] := by
  have h0 : (fun i : Fin 2 => g i.succ) = ![g 1, g 2] := funext fun i => by fin_cases i <;> rfl
  have h1 : Fin.contractNth (0 : Fin 3) (· * ·) g = ![g 0 * g 1, g 2] := funext fun i => by fin_cases i <;> rfl
  have h2 : Fin.contractNth (1 : Fin 3) (· * ·) g = ![g 0, g 1 * g 2] := funext fun i => by fin_cases i <;> rfl
  have h3 : Fin.contractNth (2 : Fin 3) (· * ·) g = ![g 0, g 1] := funext fun i => by fin_cases i <;> rfl
  have e0 : (-1 : ℝ) ^ (((0 : Fin 3) : ℕ) + 1) = -1 := pow_one _
  have e1 : (-1 : ℝ) ^ (((1 : Fin 3) : ℕ) + 1) = 1 := by
    show (-1 : ℝ) ^ 2 = 1
    norm_num
  have e2 : (-1 : ℝ) ^ (((2 : Fin 3) : ℕ) + 1) = -1 := by
    show (-1 : ℝ) ^ 3 = -1
    norm_num
  show f (fun i : Fin 2 => g i.succ) + ∑ j : Fin 3, (-1 : ℝ) ^ ((j : ℕ) + 1) * f (Fin.contractNth j (· * ·) g) = _
  rw [Fin.sum_univ_three, h0, h1, h2, h3, e0, e1, e2]
  ring

/-- **A perfect group with an unbounded quasimorphism is not boundedly acyclic.** -/
theorem not_isBoundedlyAcyclic (hG : commutator G = ⊤) {φ : G → ℝ} (hφ : IsQuasimorphism φ)
    (hub : ∀ C : ℝ, ∃ x, C < |φ x|) : ¬ IsBoundedlyAcyclic G := by
  intro hac
  obtain ⟨D, hD⟩ := hφ
  obtain ⟨u, ⟨C, hC⟩, hu⟩ := hac 1 (fun g => φ (g 1) - φ (g 0 * g 1) + φ (g 0)) ⟨D, fun g => by
      have h1 := hD (g 0) (g 1)
      rw [← abs_neg] at h1
      have h2 : φ (g 1) - φ (g 0 * g 1) + φ (g 0) = -(φ (g 0 * g 1) - φ (g 0) - φ (g 1)) := by ring
      show |φ (g 1) - φ (g 0 * g 1) + φ (g 0)| ≤ D
      rw [h2]
      exact h1⟩ fun g => by
    refine (coboundary_two _ g).trans ?_
    show φ (g 2) - φ (g 1 * g 2) + φ (g 1) - (φ (g 2) - φ (g 0 * g 1 * g 2) + φ (g 0 * g 1)) +
      (φ (g 1 * g 2) - φ (g 0 * (g 1 * g 2)) + φ (g 0)) - (φ (g 1) - φ (g 0 * g 1) + φ (g 0)) = 0
    rw [mul_assoc]
    ring
  have h1 : ∀ x y : G, φ (x * y) - u (fun _ => x * y) = φ x - u (fun _ => x) + (φ y - u fun _ => y) := by
    intro x y
    have h2 := (coboundary_one u ![x, y]).symm.trans (hu ![x, y])
    have h3 : u (fun _ => y) - u (fun _ => x * y) + u (fun _ => x) = φ y - φ (x * y) + φ x := h2
    linarith
  let θ : G →* Multiplicative ℝ := MonoidHom.mk' (fun x => Multiplicative.ofAdd (φ x - u fun _ => x)) fun x y =>
    (congrArg Multiplicative.ofAdd (h1 x y)).trans (ofAdd_add _ _)
  have h2 : ∀ x : G, φ x = u fun _ => x := by
    intro x
    have h3 : x ∈ θ.ker := Abelianization.commutator_subset_ker θ (by rw [hG]; exact Subgroup.mem_top x)
    have h4 : Multiplicative.ofAdd (φ x - u fun _ => x) = 1 := MonoidHom.mem_ker.1 h3
    have h5 : φ x - (u fun _ => x) = 0 := ofAdd_eq_one.1 h4
    linarith
  obtain ⟨x, hx⟩ := hub C
  rw [h2 x] at hx
  exact absurd (hC _) (not_le.2 hx)

end BranchGroup
