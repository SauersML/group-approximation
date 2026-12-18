import GroupApproximation.Taut.Model.Scalar
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A gap for the quaternions, by linear algebra

Let `V` be the space of columns of length `n` over the quaternions.  The tangent vectors `u` of
the symmetric space of `Sp(n,1)` at its base point are the elements of `V`, and their curvature is

  `triple u v w = u ⟨v, w⟩ - v ⟨u, w⟩ - w (⟨u, v⟩ - ⟨v, u⟩)`,  where  `⟨u, v⟩ = ∑ i, star (u i) * v i`.

Let `x u`, for `u` in `V`, be skew operators on a real vector space with a semidefinite form `B`,
such that `[[x u, x v], x w] = x (triple u v w)`, and let `β` be a vector that all `[x u, x v]`
kill.  Let `Δ β = ∑ a, x a (x a β)` and `D = ∑ a, B (x a β) (x a β)`, where `a` runs over the `4
n` columns with one entry `1`, `i`, `j` or `k`.  Then `8 n D ≤ B (Δ β) (Δ β)` for `n ≥ 2` (`gap`).

The reason: `h a b = x a (x b β)` is symmetric.  The sum of its squares is `B (Δ β) (Δ β) + (4 n +
8) D` (`sum_hessian`).  Multiply both places from the right by `i`, `j` or `k`: the product of `h`
with this turned `h` is `- 4 n D`, for each of the three (`sum_hessian_turned`).  So the mean of
`h` over the four units is smaller than `h`, but it has the same trace `Δ β`, and the inequality
of Cauchy and Schwarz bounds the trace.

For `n = 1` the argument gives nothing, as it should: `Sp(1,1)` does not have property (T).

The inequality is the spectral gap of B. Kostant (1969) on vectors fixed by the compact subgroup.
Identities of this kind, from a contraction of the curvature, are in K. Corlette, in N. Mok, Y.-T.
Siu and S.-K. Yeung, and in P. Pansu, *Formules de Matsushima, de Garland et propriété (T) pour
des groupes agissant sur des espaces symétriques ou des immeubles*, Bull. Soc. Math. France 126
(1998).
-/

set_option autoImplicit false

open Finset
open scoped Quaternion

namespace GroupApproximation.Taut.Kazhdan

/-! ### The four units -/

/-- The units `1`, `i`, `j`, `k` of the quaternions. -/
noncomputable def quatUnit : Fin 4 → ℍ[ℝ] := ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

theorem quatUnit_zero : quatUnit 0 = 1 := rfl

theorem quatUnit_table :
    (quatUnit 1 * quatUnit 1 = -1 ∧ quatUnit 2 * quatUnit 2 = -1 ∧ quatUnit 3 * quatUnit 3 = -1) ∧
    (quatUnit 1 * quatUnit 2 = quatUnit 3 ∧ quatUnit 2 * quatUnit 3 = quatUnit 1 ∧
      quatUnit 3 * quatUnit 1 = quatUnit 2) ∧
    (quatUnit 2 * quatUnit 1 = -quatUnit 3 ∧ quatUnit 3 * quatUnit 2 = -quatUnit 1 ∧
      quatUnit 1 * quatUnit 3 = -quatUnit 2) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> apply Quaternion.ext <;> norm_num [quatUnit]

/-- Multiplication by a unit from the right permutes the four units up to signs. -/
theorem sum_mul_quatUnit {M : Type*} [AddCommMonoid M] {f : ℍ[ℝ] → M} (hf : ∀ y, f (-y) = f y)
    (s : Fin 4) : ∑ p, f (quatUnit p * quatUnit s) = ∑ p, f (quatUnit p) := by
  obtain ⟨⟨h11, h22, h33⟩, ⟨h12, h23, h31⟩, h21, h32, h13⟩ := quatUnit_table
  match s with
  | 0 => simp only [quatUnit_zero, mul_one]
  | 1 => simp only [Fin.sum_univ_four, quatUnit_zero, one_mul, h11, h21, h31, hf]; abel
  | 2 => simp only [Fin.sum_univ_four, quatUnit_zero, one_mul, h12, h22, h32, hf]; abel
  | 3 => simp only [Fin.sum_univ_four, quatUnit_zero, one_mul, h13, h23, h33, hf]; abel

/-- Multiplication by a unit from the left permutes the four units up to signs. -/
theorem sum_quatUnit_mul {M : Type*} [AddCommMonoid M] {f : ℍ[ℝ] → M} (hf : ∀ y, f (-y) = f y)
    (s : Fin 4) : ∑ p, f (quatUnit s * quatUnit p) = ∑ p, f (quatUnit p) := by
  obtain ⟨⟨h11, h22, h33⟩, ⟨h12, h23, h31⟩, h21, h32, h13⟩ := quatUnit_table
  match s with
  | 0 => simp only [quatUnit_zero, one_mul]
  | 1 => simp only [Fin.sum_univ_four, quatUnit_zero, mul_one, h11, h12, h13, hf]; abel
  | 2 => simp only [Fin.sum_univ_four, quatUnit_zero, mul_one, h21, h22, h23, hf]; abel
  | 3 => simp only [Fin.sum_univ_four, quatUnit_zero, mul_one, h31, h32, h33, hf]; abel

theorem star_quatUnit {s : Fin 4} (hs : s ≠ 0) : star (quatUnit s) = -quatUnit s := by
  match s, hs with
  | 0, h => exact absurd rfl h
  | 1, _ => apply Quaternion.ext <;> norm_num [quatUnit]
  | 2, _ => apply Quaternion.ext <;> norm_num [quatUnit]
  | 3, _ => apply Quaternion.ext <;> norm_num [quatUnit]

theorem quatUnit_mul_self {s : Fin 4} (hs : s ≠ 0) : quatUnit s * quatUnit s = -1 := by
  match s, hs with
  | 0, h => exact absurd rfl h
  | 1, _ => exact quatUnit_table.1.1
  | 2, _ => exact quatUnit_table.1.2.1
  | 3, _ => exact quatUnit_table.1.2.2

theorem star_quatUnit_mul_self (s : Fin 4) : star (quatUnit s) * quatUnit s = 1 := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [quatUnit_zero, star_one, one_mul]
  · rw [star_quatUnit hs, neg_mul, quatUnit_mul_self hs, neg_neg]

theorem sum_quatUnit_mul_star (y : ℍ[ℝ]) :
    ∑ p, quatUnit p * y * star (quatUnit p) = (4 * y.re) • (1 : ℍ[ℝ]) := by
  rw [Fin.sum_univ_four]
  apply Quaternion.ext <;> simp [quatUnit] <;> ring

theorem sum_quatUnit_mul_star_eq_zero {y : ℍ[ℝ]} (hy : star y = -y) :
    ∑ p, quatUnit p * y * star (quatUnit p) = 0 := by
  have h : (star y).re = (-y).re := by rw [hy]
  rw [Quaternion.re_star, Quaternion.re_neg] at h
  have h0 : y.re = 0 := by linarith
  rw [sum_quatUnit_mul_star, h0, mul_zero, zero_smul]

theorem sum_quatUnit_contract (y : ℍ[ℝ]) :
    ∑ p, (quatUnit p * (star y * quatUnit p) - y -
      quatUnit p * (star (quatUnit p) * y - star y * quatUnit p)) = (-12 : ℝ) • y := by
  rw [Fin.sum_univ_four]
  apply Quaternion.ext <;> simp [quatUnit] <;> ring

/-! ### Columns with one entry -/

section Columns

variable {n : ℕ}

theorem sum_coord {ι : Type*} (s : Finset ι) (f : ι → V ℍ[ℝ] n) (k : Fin n) :
    (∑ a ∈ s, f a) k = ∑ a ∈ s, f a k := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

theorem neg_rmul (u : V ℍ[ℝ] n) (c : ℍ[ℝ]) : rmul (-u) c = -rmul u c := by
  ext k
  simp

/-- The column with the entry `c` at the place `i` and zeros elsewhere. -/
noncomputable def col (i : Fin n) (c : ℍ[ℝ]) : V ℍ[ℝ] n :=
  WithLp.toLp 2 fun k => if k = i then c else 0

theorem col_self (i : Fin n) (c : ℍ[ℝ]) : col i c i = c :=
  show (if i = i then c else 0) = c from if_pos rfl

theorem col_ne {i k : Fin n} (h : k ≠ i) (c : ℍ[ℝ]) : col i c k = 0 :=
  show (if k = i then c else 0) = 0 from if_neg h

theorem col_neg (i : Fin n) (c : ℍ[ℝ]) : col i (-c) = -col i c := by
  ext k
  by_cases h : k = i
  · subst h
    simp [col_self]
  · simp [col_ne h]

theorem rmul_col (i : Fin n) (c d : ℍ[ℝ]) : rmul (col i c) d = col i (c * d) := by
  ext k
  by_cases h : k = i
  · subst h
    simp [col_self]
  · simp [col_ne h]

theorem hdot_col_left (i : Fin n) (c : ℍ[ℝ]) (w : V ℍ[ℝ] n) : hdot (col i c) w = star c * w i := by
  rw [hdot, Finset.sum_eq_single i]
  · rw [col_self]
  · intro k _ hk
    rw [col_ne hk, star_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem hdot_col_right (i : Fin n) (c : ℍ[ℝ]) (w : V ℍ[ℝ] n) :
    hdot w (col i c) = star (w i) * c := by
  rw [← star_hdot, hdot_col_left, star_mul, star_star]

/-- The `4 n` columns with one entry `1`, `i`, `j` or `k`, an orthonormal basis over the reals. -/
noncomputable def basisVec (a : Fin n × Fin 4) : V ℍ[ℝ] n := col a.1 (quatUnit a.2)

/-! ### The curvature and its two contractions -/

/-- The curvature of the quaternionic hyperbolic space at the base point. -/
def triple (u v w : V ℍ[ℝ] n) : V ℍ[ℝ] n :=
  rmul u (hdot v w) - rmul v (hdot u w) - rmul w (hdot u v - hdot v u)

theorem triple_apply (u v w : V ℍ[ℝ] n) (k : Fin n) :
    triple u v w k = u k * hdot v w - v k * hdot u w - w k * (hdot u v - hdot v u) := rfl

/-- The Ricci contraction. -/
theorem sum_triple (b : V ℍ[ℝ] n) :
    ∑ a : Fin n × Fin 4, triple (basisVec a) b (basisVec a) = (-(4 * n + 8) : ℝ) • b := by
  ext k
  have h : ∀ i : Fin n, ∑ p : Fin 4, triple (basisVec (i, p)) b (basisVec (i, p)) k =
      (if k = i then (-8 : ℝ) • b i else 0) + (-4 : ℝ) • b k := by
    intro i
    simp only [triple_apply, basisVec, hdot_col_left, hdot_col_right, col_self,
      star_quatUnit_mul_self, mul_one]
    by_cases hk : k = i
    · subst hk
      simp only [col_self, if_true]
      rw [sum_quatUnit_contract]
      module
    · simp only [col_ne hk, zero_mul, zero_sub, sub_zero, if_neg hk, Fin.sum_univ_four]
      module
  rw [sum_coord, Fintype.sum_prod_type, Finset.sum_congr rfl fun i _ => h i,
    Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ k), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, PiLp.smul_apply]
  module

/-- The contraction with one of the units `i`, `j`, `k`. -/
theorem sum_triple_turned {s : Fin 4} (hs : s ≠ 0) (b : V ℍ[ℝ] n) :
    ∑ a : Fin n × Fin 4, triple (basisVec a) (rmul (basisVec a) (quatUnit s))
      (rmul b (quatUnit s)) = (8 * n : ℝ) • b := by
  ext k
  have h1 : ∀ (i : Fin n) (p : Fin 4),
      triple (basisVec (i, p)) (rmul (basisVec (i, p)) (quatUnit s)) (rmul b (quatUnit s)) k =
        (-2 : ℝ) • (col i (quatUnit p) k * quatUnit s * star (quatUnit p) * (b i * quatUnit s)) +
          (2 : ℝ) • b k := by
    intro i p
    change triple (col i (quatUnit p)) (rmul (col i (quatUnit p)) (quatUnit s))
      (rmul b (quatUnit s)) k = _
    have e1 : hdot (rmul (col i (quatUnit p)) (quatUnit s)) (rmul b (quatUnit s)) =
        star (quatUnit s) * (star (quatUnit p) * b i * quatUnit s) := by
      rw [hdot_rmul_left, hdot_rmul_right, hdot_col_left]
    have e2 : hdot (col i (quatUnit p)) (rmul b (quatUnit s)) =
        star (quatUnit p) * b i * quatUnit s := by
      rw [hdot_rmul_right, hdot_col_left]
    have e3 : hdot (col i (quatUnit p)) (rmul (col i (quatUnit p)) (quatUnit s)) = quatUnit s := by
      rw [hdot_rmul_right, hdot_col_left, col_self, star_quatUnit_mul_self, one_mul]
    have e4 : hdot (rmul (col i (quatUnit p)) (quatUnit s)) (col i (quatUnit p)) =
        star (quatUnit s) := by
      rw [hdot_rmul_left, hdot_col_left, col_self, star_quatUnit_mul_self, mul_one]
    have e5 : b k * quatUnit s * (quatUnit s - -quatUnit s) = (-2 : ℝ) • b k := by
      rw [sub_neg_eq_add, mul_add, mul_assoc, quatUnit_mul_self hs, mul_neg, mul_one]
      module
    rw [triple_apply, e1, e2, e3, e4, rmul_apply, rmul_apply, star_quatUnit hs, e5]
    simp only [neg_mul, mul_neg, mul_assoc]
    module
  have h2 : ∀ i : Fin n, ∑ p, col i (quatUnit p) k * quatUnit s * star (quatUnit p) = 0 := by
    intro i
    by_cases hk : k = i
    · subst hk
      simp only [col_self]
      exact sum_quatUnit_mul_star_eq_zero (star_quatUnit hs)
    · simp only [col_ne hk, zero_mul, Finset.sum_const_zero]
  have h3 : ∀ i : Fin n, ∑ p : Fin 4, triple (basisVec (i, p))
      (rmul (basisVec (i, p)) (quatUnit s)) (rmul b (quatUnit s)) k = (8 : ℝ) • b k := by
    intro i
    rw [Finset.sum_congr rfl fun p _ => h1 i p, Finset.sum_add_distrib, ← Finset.smul_sum,
      ← Finset.sum_mul, h2, zero_mul, smul_zero, zero_add, Fin.sum_univ_four]
    module
  rw [sum_coord, Fintype.sum_prod_type, Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, PiLp.smul_apply]
  module

end Columns

/-! ### The second derivatives of `β` -/

section Gap

variable {n : ℕ} {A : Type*} [AddCommGroup A] [Module ℝ A]

/-- `Δ β`, the sum of `x a (x a β)` over the basis. -/
noncomputable def laplace (x : V ℍ[ℝ] n →ₗ[ℝ] A →ₗ[ℝ] A) (β : A) : A :=
  ∑ a : Fin n × Fin 4, x (basisVec a) (x (basisVec a) β)

/-- `D`, the sum of the squares of `x a β` over the basis. -/
noncomputable def energy (B : A →ₗ[ℝ] A →ₗ[ℝ] ℝ) (x : V ℍ[ℝ] n →ₗ[ℝ] A →ₗ[ℝ] A) (β : A) : ℝ :=
  ∑ a : Fin n × Fin 4, B (x (basisVec a) β) (x (basisVec a) β)

variable {B : A →ₗ[ℝ] A →ₗ[ℝ] ℝ} {x : V ℍ[ℝ] n →ₗ[ℝ] A →ₗ[ℝ] A} {β : A}

/-- The sum of the squares of the second derivatives. -/
theorem sum_hessian (hskew : ∀ u a b, B (x u a) b = -B a (x u b))
    (hbr : ∀ u v w a, x u (x v (x w a)) - x v (x u (x w a)) - x w (x u (x v a) - x v (x u a)) =
      x (triple u v w) a)
    (hβ : ∀ u v, x u (x v β) = x v (x u β)) :
    ∑ a : Fin n × Fin 4, ∑ b : Fin n × Fin 4,
      B (x (basisVec a) (x (basisVec b) β)) (x (basisVec a) (x (basisVec b) β)) =
        B (laplace x β) (laplace x β) + (4 * n + 8) * energy B x β := by
  have key : ∀ b : V ℍ[ℝ] n, ∑ a : Fin n × Fin 4, x (basisVec a) (x (basisVec a) (x b β)) =
      x b (laplace x β) - (4 * n + 8 : ℝ) • x b β := by
    intro b
    have h1 : ∀ a : Fin n × Fin 4, x (basisVec a) (x (basisVec a) (x b β)) =
        x b (x (basisVec a) (x (basisVec a) β)) + x (triple (basisVec a) b (basisVec a)) β := by
      intro a
      have h := hbr (basisVec a) b (basisVec a) β
      rw [hβ (basisVec a) b, sub_self, map_zero, sub_zero] at h
      rw [hβ (basisVec a) b, ← h]
      abel
    have h2 : x (∑ a : Fin n × Fin 4, triple (basisVec a) b (basisVec a)) β =
        ∑ a : Fin n × Fin 4, x (triple (basisVec a) b (basisVec a)) β := by
      rw [map_sum, LinearMap.sum_apply]
    rw [sum_triple, map_smul, LinearMap.smul_apply] at h2
    rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib, ← h2, laplace, map_sum]
    module
  have h : ∀ b : Fin n × Fin 4, ∑ a : Fin n × Fin 4,
      B (x (basisVec a) (x (basisVec b) β)) (x (basisVec a) (x (basisVec b) β)) =
        B (x (basisVec b) (x (basisVec b) β)) (laplace x β) +
          (4 * n + 8) * B (x (basisVec b) β) (x (basisVec b) β) := by
    intro b
    calc ∑ a : Fin n × Fin 4,
        B (x (basisVec a) (x (basisVec b) β)) (x (basisVec a) (x (basisVec b) β))
        = ∑ a : Fin n × Fin 4,
          -B (x (basisVec b) β) (x (basisVec a) (x (basisVec a) (x (basisVec b) β))) :=
          Finset.sum_congr rfl fun a _ => hskew _ _ _
      _ = -B (x (basisVec b) β)
          (∑ a : Fin n × Fin 4, x (basisVec a) (x (basisVec a) (x (basisVec b) β))) := by
          rw [Finset.sum_neg_distrib, map_sum]
      _ = _ := by
          rw [key, map_sub, map_smul, smul_eq_mul, hskew (basisVec b) (x (basisVec b) β)]
          ring
  have h3 : B (laplace x β) (laplace x β) =
      ∑ b : Fin n × Fin 4, B (x (basisVec b) (x (basisVec b) β)) (laplace x β) :=
    LinearMap.map_sum₂ B _ _ _
  rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ => h b, Finset.sum_add_distrib,
    ← Finset.mul_sum, h3, energy]

/-- A sum over the basis changes its sign if the unit is moved from one place to the other. -/
theorem sum_turned_comm (x : V ℍ[ℝ] n →ₗ[ℝ] A →ₗ[ℝ] A) {s : Fin 4} (hs : s ≠ 0) (y : A) :
    ∑ a : Fin n × Fin 4, x (rmul (basisVec a) (quatUnit s)) (x (basisVec a) y) =
      -∑ a : Fin n × Fin 4, x (basisVec a) (x (rmul (basisVec a) (quatUnit s)) y) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  have h := sum_mul_quatUnit
    (f := fun z => -x (col i z) (x (rmul (col i z) (quatUnit s)) y))
    (fun z => by simp only [col_neg, neg_rmul, map_neg, LinearMap.neg_apply, neg_neg]) s
  refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) h
  change x (rmul (col i (quatUnit p)) (quatUnit s)) (x (col i (quatUnit p)) y) =
    -x (col i (quatUnit p * quatUnit s))
      (x (rmul (col i (quatUnit p * quatUnit s)) (quatUnit s)) y)
  rw [rmul_col, rmul_col, mul_assoc, quatUnit_mul_self hs, mul_neg, mul_one, col_neg, map_neg,
    LinearMap.neg_apply, map_neg, neg_neg]

/-- The product of the second derivatives with the turned second derivatives. -/
theorem sum_hessian_turned (hskew : ∀ u a b, B (x u a) b = -B a (x u b))
    (hbr : ∀ u v w a, x u (x v (x w a)) - x v (x u (x w a)) - x w (x u (x v a) - x v (x u a)) =
      x (triple u v w) a)
    (hβ : ∀ u v, x u (x v β) = x v (x u β)) {s : Fin 4} (hs : s ≠ 0) :
    ∑ a : Fin n × Fin 4, ∑ b : Fin n × Fin 4,
      B (x (basisVec a) (x (basisVec b) β))
        (x (rmul (basisVec a) (quatUnit s)) (x (rmul (basisVec b) (quatUnit s)) β)) =
      -(4 * n * energy B x β) := by
  have key : ∀ b : V ℍ[ℝ] n,
      ∑ a : Fin n × Fin 4,
          x (basisVec a) (x (rmul (basisVec a) (quatUnit s)) (x (rmul b (quatUnit s)) β)) +
        ∑ a : Fin n × Fin 4,
          x (basisVec a) (x (rmul (basisVec a) (quatUnit s)) (x (rmul b (quatUnit s)) β)) =
      (8 * n : ℝ) • x b β := by
    intro b
    have h1 : ∀ a : Fin n × Fin 4,
        x (triple (basisVec a) (rmul (basisVec a) (quatUnit s)) (rmul b (quatUnit s))) β =
          x (basisVec a) (x (rmul (basisVec a) (quatUnit s)) (x (rmul b (quatUnit s)) β)) -
          x (rmul (basisVec a) (quatUnit s)) (x (basisVec a) (x (rmul b (quatUnit s)) β)) := by
      intro a
      have h := hbr (basisVec a) (rmul (basisVec a) (quatUnit s)) (rmul b (quatUnit s)) β
      rw [hβ (basisVec a) (rmul (basisVec a) (quatUnit s)), sub_self, map_zero, sub_zero] at h
      exact h.symm
    have h2 : x (∑ a : Fin n × Fin 4,
        triple (basisVec a) (rmul (basisVec a) (quatUnit s)) (rmul b (quatUnit s))) β =
        ∑ a : Fin n × Fin 4,
          x (triple (basisVec a) (rmul (basisVec a) (quatUnit s)) (rmul b (quatUnit s))) β := by
      rw [map_sum, LinearMap.sum_apply]
    rw [sum_triple_turned hs, map_smul, LinearMap.smul_apply,
      Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_sub_distrib, sum_turned_comm x hs,
      sub_neg_eq_add] at h2
    exact h2.symm
  have h : ∀ b : Fin n × Fin 4, ∑ a : Fin n × Fin 4,
      B (x (basisVec a) (x (basisVec b) β))
        (x (rmul (basisVec a) (quatUnit s)) (x (rmul (basisVec b) (quatUnit s)) β)) =
      -(4 * n * B (x (basisVec b) β) (x (basisVec b) β)) := by
    intro b
    have h1 := congrArg (B (x (basisVec b) β)) (key (basisVec b))
    rw [map_add, map_smul, smul_eq_mul] at h1
    have h2 : ∑ a : Fin n × Fin 4,
        B (x (basisVec a) (x (basisVec b) β))
          (x (rmul (basisVec a) (quatUnit s)) (x (rmul (basisVec b) (quatUnit s)) β)) =
        -B (x (basisVec b) β) (∑ a : Fin n × Fin 4, x (basisVec a)
          (x (rmul (basisVec a) (quatUnit s)) (x (rmul (basisVec b) (quatUnit s)) β))) := by
      rw [map_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => hskew _ _ _
    rw [h2]
    linarith
  rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ => h b, Finset.sum_neg_distrib,
    ← Finset.mul_sum, energy]

/-! ### The mean over the units, and the trace -/

/-- Add up `H` over the four ways to turn both places by a unit.  The squares of these sums are the
products of `H` with the turned `H`. -/
theorem sum_mean (B : A →ₗ[ℝ] A →ₗ[ℝ] ℝ) {H : ℍ[ℝ] → ℍ[ℝ] → A} (h1 : ∀ y z, H (-y) z = -H y z)
    (h2 : ∀ y z, H y (-z) = -H y z) :
    ∑ r, B (∑ q, H (quatUnit r * quatUnit q) (quatUnit q))
        (∑ q, H (quatUnit r * quatUnit q) (quatUnit q)) =
      ∑ s, ∑ p, ∑ q, B (H (quatUnit p) (quatUnit q))
        (H (quatUnit p * quatUnit s) (quatUnit q * quatUnit s)) := by
  have e1 : ∀ r, B (∑ q, H (quatUnit r * quatUnit q) (quatUnit q))
        (∑ q, H (quatUnit r * quatUnit q) (quatUnit q)) =
      ∑ q, ∑ s, B (H (quatUnit r * quatUnit q) (quatUnit q))
        (H (quatUnit r * quatUnit q * quatUnit s) (quatUnit q * quatUnit s)) := by
    intro r
    rw [LinearMap.map_sum₂]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_sum]
    refine Eq.trans (sum_quatUnit_mul
      (f := fun y => B (H (quatUnit r * quatUnit q) (quatUnit q)) (H (quatUnit r * y) y))
      (fun y => ?_) q).symm ?_
    · simp only [mul_neg, h1, h2, neg_neg]
    · simp only [mul_assoc]
  have e2 : ∀ q s, ∑ r, B (H (quatUnit r * quatUnit q) (quatUnit q))
        (H (quatUnit r * quatUnit q * quatUnit s) (quatUnit q * quatUnit s)) =
      ∑ p, B (H (quatUnit p) (quatUnit q))
        (H (quatUnit p * quatUnit s) (quatUnit q * quatUnit s)) := fun q s =>
    sum_mul_quatUnit
      (f := fun y => B (H y (quatUnit q)) (H (y * quatUnit s) (quatUnit q * quatUnit s)))
      (fun y => by simp only [neg_mul, h1, map_neg, LinearMap.neg_apply, neg_neg]) q
  rw [Finset.sum_congr rfl fun r _ => e1 r, Finset.sum_comm]
  refine (Finset.sum_congr rfl fun q _ => Finset.sum_comm).trans ?_
  refine (Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ => e2 q s).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_comm

/-- The inequality of Cauchy and Schwarz for a sum of `n` vectors and a semidefinite form. -/
theorem sum_sum_le (hsymm : ∀ a b, B a b = B b a) (hpos : ∀ a, 0 ≤ B a a) (t : Fin n → A) :
    B (∑ i, t i) (∑ i, t i) ≤ n * ∑ i, B (t i) (t i) := by
  have h : 0 ≤ ∑ i, ∑ j, B (t i - t j) (t i - t j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hpos _
  have e : ∀ i j, B (t i - t j) (t i - t j) =
      B (t i) (t i) + B (t j) (t j) - 2 * B (t i) (t j) := by
    intro i j
    simp only [map_sub, LinearMap.sub_apply]
    rw [hsymm (t j) (t i)]
    ring
  have e1 : B (∑ i, t i) (∑ i, t i) = ∑ i, ∑ j, B (t i) (t j) := by
    rw [LinearMap.map_sum₂]
    exact Finset.sum_congr rfl fun i _ => map_sum _ _ _
  have e2 : ∑ i, ∑ j, B (t i - t j) (t i - t j) =
      2 * (n * ∑ i, B (t i) (t i)) - 2 * B (∑ i, t i) (∑ i, t i) := by
    simp only [e, e1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [e2] at h
  linarith

/-- The gap for every `n`; for `n = 1` it says nothing. -/
theorem gap_mul (hsymm : ∀ a b, B a b = B b a) (hpos : ∀ a, 0 ≤ B a a)
    (hskew : ∀ u a b, B (x u a) b = -B a (x u b))
    (hbr : ∀ u v w a, x u (x v (x w a)) - x v (x u (x w a)) - x w (x u (x v a) - x v (x u a)) =
      x (triple u v w) a)
    (hβ : ∀ u v, x u (x v β) = x v (x u β)) :
    (n - 1 : ℝ) * (8 * n * energy B x β) ≤ (n - 1 : ℝ) * B (laplace x β) (laplace x β) := by
  -- the products of the second derivatives with the turned ones, in the pair `i`, `j` of places
  let F : Fin n → Fin n → Fin 4 → Fin 4 → Fin 4 → ℝ := fun i j s p q =>
    B (x (col i (quatUnit p)) (x (col j (quatUnit q)) β))
      (x (col i (quatUnit p * quatUnit s)) (x (col j (quatUnit q * quatUnit s)) β))
  let t : Fin n → A := fun i => ∑ q, x (col i (quatUnit q)) (x (col i (quatUnit q)) β)
  have mean : ∀ i j, ∑ r, B (∑ q, x (col i (quatUnit r * quatUnit q)) (x (col j (quatUnit q)) β))
      (∑ q, x (col i (quatUnit r * quatUnit q)) (x (col j (quatUnit q)) β)) =
      ∑ s, ∑ p, ∑ q, F i j s p q := fun i j =>
    sum_mean B (H := fun y z => x (col i y) (x (col j z) β))
      (fun y z => by simp only [col_neg, map_neg, LinearMap.neg_apply])
      (fun y z => by simp only [col_neg, map_neg, LinearMap.neg_apply])
  have nonneg : ∀ i j, 0 ≤ ∑ s, ∑ p, ∑ q, F i j s p q := by
    intro i j
    rw [← mean]
    exact Finset.sum_nonneg fun r _ => hpos _
  have diag : ∀ i, B (t i) (t i) ≤ ∑ j, ∑ s, ∑ p, ∑ q, F i j s p q := by
    intro i
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => nonneg i j) (Finset.mem_univ i))
    rw [← mean]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun r _ => hpos _) (Finset.mem_univ 0))
    simp only [quatUnit_zero, one_mul, t]
  have trace : B (laplace x β) (laplace x β) ≤ n * ∑ i, B (t i) (t i) := by
    have h : laplace x β = ∑ i, t i := Fintype.sum_prod_type _
    rw [h]
    exact sum_sum_le hsymm hpos t
  have order : ∑ i, ∑ j, ∑ s, ∑ p, ∑ q, F i j s p q =
      ∑ s, ∑ a : Fin n × Fin 4, ∑ b : Fin n × Fin 4,
        B (x (basisVec a) (x (basisVec b) β))
          (x (rmul (basisVec a) (quatUnit s)) (x (rmul (basisVec b) (quatUnit s)) β)) := by
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [F, basisVec, rmul_col]
  have total : ∑ i, ∑ j, ∑ s, ∑ p, ∑ q, F i j s p q =
      B (laplace x β) (laplace x β) + (4 * n + 8) * energy B x β - 12 * n * energy B x β := by
    rw [order, Fin.sum_univ_four,
      sum_hessian_turned hskew hbr hβ (show (1 : Fin 4) ≠ 0 by decide),
      sum_hessian_turned hskew hbr hβ (show (2 : Fin 4) ≠ 0 by decide),
      sum_hessian_turned hskew hbr hβ (show (3 : Fin 4) ≠ 0 by decide)]
    simp only [quatUnit_zero, rmul_one]
    rw [sum_hessian hskew hbr hβ]
    ring
  have final := trace.trans (mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum fun i _ => diag i).trans_eq total) (Nat.cast_nonneg n))
  linarith

/-- **The gap.**  Let `n ≥ 2`, let `B` be a semidefinite form and `x u` skew operators for it with
`[[x u, x v], x w] = x (triple u v w)`, and let all `[x u, x v]` kill `β`.  Then `8 n D` is at most
the square of `Δ β`. -/
theorem gap (hn : 2 ≤ n) (hsymm : ∀ a b, B a b = B b a) (hpos : ∀ a, 0 ≤ B a a)
    (hskew : ∀ u a b, B (x u a) b = -B a (x u b))
    (hbr : ∀ u v w a, x u (x v (x w a)) - x v (x u (x w a)) - x w (x u (x v a) - x v (x u a)) =
      x (triple u v w) a)
    (hβ : ∀ u v, x u (x v β) = x v (x u β)) :
    8 * n * energy B x β ≤ B (laplace x β) (laplace x β) := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact le_of_mul_le_mul_left (gap_mul hsymm hpos hskew hbr hβ) (by linarith)

end Gap

end GroupApproximation.Taut.Kazhdan
