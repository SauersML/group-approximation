/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Kazhdan.PlaneGap
public import HyperbolicLatticeCouplings.Taut.Lr.Weighted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The second derivatives with a weight, for the Cayley hyperbolic plane

Let `B` be the first derivatives and `H` the second derivatives at one point of a harmonic function
on the Cayley hyperbolic plane, with values in a Hilbert space, and let `S i` be the nine symmetric
involutions of the file `PlaneNine`. Put `τ i = ∑ a, H a (S i a)`, a sum over an orthonormal basis,
and

  `A (a, b) = H (a, b) + 3/8 ∑ i, ⟪S i a, b⟫ τ i`.

* The divergence of `A` does not contain the curvature (`sum_full`).
* If `0 ≤ s` and `9 s² < 120 s + 128`, then
  `‖B‖² ⟪A, H⟫ + s ∑ a, ⟪A a, B⟫ ⟪H a, B⟫` is at least `δ ‖B‖² ‖H‖²` with a number `δ > 0`
  (`exists_weighted_le`). The condition says `s < (20 + 4 √33) / 3`, about `14.3`.

The part of `H` in the span of the `S i` is `H¹ (a, b) = 1/16 ∑ i, ⟪S i a, b⟫ τ i`. With
`H² = H - H¹` one has `A = 7 H¹ + H²`. For a vector `g` let `T (a, b) = ⟪g, a⟫ B b`. The inner
product of `H²` with `T` does not change if `T` is made symmetric and its parts along the identity
and along the `S i` are taken away (`proj`). What is left has a square of at most
`7/8 ‖g‖² ‖B‖²` (`inner_proj_self_le`). The inner product of `H¹` with `T` is at most
`1/4 ‖H¹‖ ‖g‖ ‖B‖`, because the nine vectors `S i g` are orthogonal (`sum_apply_sq_le`).

The formula for `s = 0` is credited to K. Corlette, see the file `PlaneGap`.
-/

@[expose] public section

open scoped RealInnerProductSpace

noncomputable section

namespace HyperbolicLatticeCouplings.Lib.Taut.Lr.Nine

open Kazhdan

/-! ### The divergence -/

section Divergence

variable {ι E A F α : Type*} [Fintype ι] [Fintype α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup A] [Module ℝ A] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (e : OrthonormalBasis α ℝ E)

theorem sum_inner_smul_map (L : E →ₗ[ℝ] A) (w : E) : ∑ a, ⟪w, e a⟫ • L (e a) = L w := by
  conv_rhs => rw [← e.sum_repr' w, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, real_inner_comm]

variable {S : ι → E →ₗ[ℝ] E} {x : E →ₗ[ℝ] A →ₗ[ℝ] A} {T : A →ₗ[ℝ] F} {β : A}

/-- Three derivatives, with two of the directions turned by the nine operators. -/
theorem sum_turned_third (hX : IsPlaneGapData S x T β) (hS : IsNine S) (c : E) :
    (2 : ℝ) • ∑ i, ∑ a, x (e a) (x (S i (e a)) (x (S i c) β)) +
        ∑ i, x (S i c) (turned e x β (S i)) =
      (2 : ℝ) • ∑ a, x (e a) (x (e a) (x c β)) + x c (turned e x β LinearMap.id) := by
  obtain ⟨H, hH⟩ : ∃ H : E → E →ₗ[ℝ] E →ₗ[ℝ] A, ∀ d u v, H d u v = x d (x u (x v β)) :=
    ⟨fun d => LinearMap.mk₂ ℝ (fun u v => x d (x u (x v β)))
      (fun u u' v => by rw [map_add, LinearMap.add_apply, map_add])
      (fun c u v => by rw [map_smul, LinearMap.smul_apply, map_smul])
      (fun u v v' => by rw [map_add, LinearMap.add_apply, map_add, map_add])
      (fun c u v => by rw [map_smul, LinearMap.smul_apply, map_smul, map_smul]), fun _ _ _ => rfl⟩
  have hc : ∀ d u v, H d u v = H d v u := fun d u v => by rw [hH, hH, hX.symm]
  -- the rule for three vectors, for the second derivatives, in the direction `d`
  have h1 : ∀ d u v : E, (2 : ℝ) • ∑ i, H d (S i u) (S i v) +
      ∑ i, ⟪S i u, v⟫ • x d (turned e x β (S i)) =
        (2 : ℝ) • H d u v + ⟪u, v⟫ • x d (turned e x β LinearMap.id) := fun d u v => by
    have h2 : ∀ a, ∑ i, ⟪S i u, e a⟫ • H d (S i v) (e a) +
        ∑ i, ⟪S i v, e a⟫ • H d (S i u) (e a) + ∑ i, ⟪S i u, v⟫ • H d (S i (e a)) (e a) =
        ⟪u, e a⟫ • H d v (e a) + ⟪v, e a⟫ • H d u (e a) + ⟪u, v⟫ • H d (e a) (e a) := fun a => by
      have h := congrArg (fun w => H d w (e a)) (hS.fierz₃ u v (e a))
      simpa only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply] using h
    have h3 := Finset.sum_congr (rfl : (Finset.univ : Finset α) = Finset.univ) fun a _ => h2 a
    have t1 : ∑ a, ∑ i, ⟪S i u, e a⟫ • H d (S i v) (e a) = ∑ i, H d (S i u) (S i v) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => (sum_inner_smul_map e (H d (S i v)) _).trans (hc _ _ _)
    have t2 : ∑ a, ∑ i, ⟪S i v, e a⟫ • H d (S i u) (e a) = ∑ i, H d (S i u) (S i v) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => sum_inner_smul_map e (H d (S i u)) _
    have t3 : ∑ a, ∑ i, ⟪S i u, v⟫ • H d (S i (e a)) (e a) =
        ∑ i, ⟪S i u, v⟫ • x d (turned e x β (S i)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [turned, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [hc, hH]
    have t4 : ∑ a, ⟪u, e a⟫ • H d v (e a) = H d u v :=
      (sum_inner_smul_map e (H d v) u).trans (hc _ _ _)
    have t5 : ∑ a, ⟪v, e a⟫ • H d u (e a) = H d u v := sum_inner_smul_map e (H d u) v
    have t6 : ∑ a, ⟪u, v⟫ • H d (e a) (e a) = ⟪u, v⟫ • x d (turned e x β LinearMap.id) := by
      rw [turned, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ => congrArg (fun w => ⟪u, v⟫ • w) (hH _ _ _)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, t1, t2, t3, t4, t5, t6] at h3
    rw [two_smul, two_smul]
    exact h3
  have h2 := Finset.sum_congr (rfl : (Finset.univ : Finset α) = Finset.univ)
    fun a _ => h1 (e a) (e a) c
  have t1 : ∑ a, ∑ i, H (e a) (S i (e a)) (S i c) =
      ∑ i, ∑ a, x (e a) (x (S i (e a)) (x (S i c) β)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => hH _ _ _
  have t2 : ∑ a, ∑ i, ⟪S i (e a), c⟫ • x (e a) (turned e x β (S i)) =
      ∑ i, x (S i c) (turned e x β (S i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Eq.trans ?_ (sum_inner_smul_map e (x.flip (turned e x β (S i))) (S i c))
    exact Finset.sum_congr rfl fun a _ => by
      rw [LinearMap.flip_apply, hS.inner_swap i c (e a)]
  have t3 : ∑ a, H (e a) (e a) c = ∑ a, x (e a) (x (e a) (x c β)) :=
    Finset.sum_congr rfl fun a _ => hH _ _ _
  have t4 : ∑ a, ⟪e a, c⟫ • x (e a) (turned e x β LinearMap.id) =
      x c (turned e x β LinearMap.id) := by
    refine Eq.trans ?_ (sum_inner_smul_map e (x.flip (turned e x β LinearMap.id)) c)
    exact Finset.sum_congr rfl fun a _ => by rw [LinearMap.flip_apply, real_inner_comm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, t1, t2,
    t3, t4] at h2
  exact h2

/-- **The divergence without curvature.** The divergence of `A` is a multiple of the derivative of
the Laplacian. -/
theorem sum_full (hX : IsPlaneGapData S x T β) (hS : IsNine S) (hι : Fintype.card ι = 9)
    (hα : Fintype.card α = 16) (c : E) :
    ∑ a, x (e a) (x (e a) (x c β)) + (3 / 8 : ℝ) • ∑ i, x (S i c) (turned e x β (S i)) =
      (11 / 8 : ℝ) • x c (turned e x β LinearMap.id) := by
  haveI : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have k1 : (3 * Fintype.card α - 3 - Fintype.card ι : ℝ) = 36 := by
    rw [hι, hα]
    norm_num
  have k2 : (Fintype.card α + Fintype.card ι - 5 : ℝ) = 20 := by
    rw [hι, hα]
    norm_num
  have h1 : ∑ a, x (e a) (x (e a) (x c β)) =
      x c (turned e x β LinearMap.id) - (36 : ℝ) • x c β :=
    hX.sum_third e (R := LinearMap.id) (κ := 36)
      (fun c => (hS.sum_curv_self e c).trans (by rw [k1])) c
  have h2 : ∀ i, ∑ a, x (e a) (x (S i (e a)) (x (S i c) β)) =
      x (S i c) (turned e x β (S i)) - (20 : ℝ) • x c β := fun i => by
    have h := hX.sum_third e (R := S i) (κ := 20)
      (fun c => (hS.sum_curv_turned e i c).trans (by rw [k2])) (S i c)
    rwa [hS.sq] at h
  have h3 := sum_turned_third e hX hS c
  rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, hι, ← Nat.cast_smul_eq_nsmul ℝ, h1] at h3
  rw [h1]
  obtain ⟨Z, hZ⟩ : ∃ Z, ∑ i, x (S i c) (turned e x β (S i)) = Z := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, x c (turned e x β LinearMap.id) = L := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, x c β = b := ⟨_, rfl⟩
  rw [hZ, hL, hb] at h3 ⊢
  have h4 : (3 : ℝ) • Z = (3 : ℝ) • (L + (96 : ℝ) • b) := by
    have h5 : (3 : ℝ) • Z = ((2 : ℝ) • (Z - ((9 : ℕ) : ℝ) • (20 : ℝ) • b) + Z) +
        (360 : ℝ) • b := by
      push_cast
      module
    rw [h5, h3]
    module
  have h5 : Z = L + (96 : ℝ) • b := by
    calc Z = (1 / 3 : ℝ) • ((3 : ℝ) • Z) := by module
      _ = L + (96 : ℝ) • b := by
        rw [h4]
        module
  rw [h5]
  module

end Divergence

/-! ### Bilinear maps as vectors -/

variable {ι E F α : Type*} [Fintype ι] [Fintype α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e : OrthonormalBasis α ℝ E)

/-- The values of a bilinear map on a basis, as one vector. -/
def arr : (E →ₗ[ℝ] E →ₗ[ℝ] F) →ₗ[ℝ] PiLp 2 fun _ : α × α => F where
  toFun H := WithLp.toLp 2 fun k => H (e k.1) (e k.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem inner_arr (H K : E →ₗ[ℝ] E →ₗ[ℝ] F) :
    ⟪arr e H, arr e K⟫ = ∑ a, ∑ b, ⟪H (e a) (e b), K (e a) (e b)⟫ :=
  (PiLp.inner_apply _ _).trans (Fintype.sum_prod_type _)

/-- The trace of a bilinear map against an operator. -/
def trip (R : E →ₗ[ℝ] E) : (E →ₗ[ℝ] E →ₗ[ℝ] F) →ₗ[ℝ] F where
  toFun H := ∑ a, H (e a) (R (e a))
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := Finset.smul_sum.symm

theorem trip_apply (R : E →ₗ[ℝ] E) (H : E →ₗ[ℝ] E →ₗ[ℝ] F) :
    trip e R H = ∑ a, H (e a) (R (e a)) := rfl

/-- The bilinear map `⟪R a, b⟫ m`. -/
def form (R : E →ₗ[ℝ] E) (m : F) : E →ₗ[ℝ] E →ₗ[ℝ] F :=
  LinearMap.mk₂ ℝ (fun a b => ⟪R a, b⟫ • m)
    (fun a a' b => by rw [map_add, inner_add_left, add_smul])
    (fun c a b => by rw [map_smul, real_inner_smul_left, mul_smul])
    (fun a b b' => by rw [inner_add_right, add_smul])
    (fun c a b => by rw [real_inner_smul_right, mul_smul])

theorem form_apply (R : E →ₗ[ℝ] E) (m : F) (a b : E) : form R m a b = ⟪R a, b⟫ • m := rfl

/-- The bilinear map `⟪g, a⟫ B b`. -/
def tens (g : E) (B : E →ₗ[ℝ] F) : E →ₗ[ℝ] E →ₗ[ℝ] F :=
  LinearMap.mk₂ ℝ (fun a b => ⟪g, a⟫ • B b)
    (fun a a' b => by rw [inner_add_right, add_smul])
    (fun c a b => by rw [real_inner_smul_right, mul_smul])
    (fun a b b' => by rw [map_add, smul_add])
    (fun c a b => by rw [map_smul, smul_comm])

theorem tens_apply (g : E) (B : E →ₗ[ℝ] F) (a b : E) : tens g B a b = ⟪g, a⟫ • B b := rfl

theorem inner_arr_form (H : E →ₗ[ℝ] E →ₗ[ℝ] F) (R : E →ₗ[ℝ] E) (m : F) :
    ⟪arr e H, arr e (form R m)⟫ = ⟪trip e R H, m⟫ := by
  refine (inner_arr e _ _).trans (Finset.sum_comm.trans
    (Eq.trans ?_ (sum_inner_mul_inner_apply e H (fun a => R (e a)) m)))
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
    rw [form_apply, real_inner_smul_right]

theorem inner_arr_tens (H : E →ₗ[ℝ] E →ₗ[ℝ] F) (g : E) (B : E →ₗ[ℝ] F) :
    ⟪arr e H, arr e (tens g B)⟫ = ∑ b, ⟪H g (e b), B (e b)⟫ := by
  refine (inner_arr e _ _).trans (Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => ?_))
  have h : ∑ a, ⟪g, e a⟫ • H (e a) (e b) = H g (e b) := sum_inner_smul_map e (H.flip (e b)) g
  rw [← h, sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tens_apply, real_inner_smul_right, real_inner_smul_left]

theorem inner_arr_tens_flip {K : E →ₗ[ℝ] E →ₗ[ℝ] F} (hK : ∀ u v, K u v = K v u) (g : E)
    (B : E →ₗ[ℝ] F) : ⟪arr e K, arr e (tens g B).flip⟫ = ⟪arr e K, arr e (tens g B)⟫ := by
  refine (inner_arr e _ _).trans (Finset.sum_comm.trans (Eq.trans ?_ (inner_arr e _ _).symm))
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
    congrArg (fun w => ⟪w, tens g B (e c) (e d)⟫) (hK (e d) (e c))

theorem trip_form (R R' : E →ₗ[ℝ] E) (m : F) :
    trip e R' (form R m) = (∑ a, ⟪R (e a), R' (e a)⟫) • m := by
  rw [trip_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun a _ => form_apply _ _ _ _

theorem trip_tens (R : E →ₗ[ℝ] E) (g : E) (B : E →ₗ[ℝ] F) : trip e R (tens g B) = B (R g) := by
  rw [trip_apply]
  exact sum_inner_smul_map e (B ∘ₗ R) g

theorem trip_tens_flip {R : E →ₗ[ℝ] E} (hR : ∀ v w, ⟪R v, w⟫ = ⟪v, R w⟫) (g : E)
    (B : E →ₗ[ℝ] F) : trip e R (tens g B).flip = B (R g) := by
  rw [trip_apply]
  refine Eq.trans ?_ (sum_inner_smul_map e B (R g))
  exact Finset.sum_congr rfl fun a _ => congrArg (fun c : ℝ => c • B (e a)) (hR g (e a)).symm

/-- The sum over the basis of the inner products with a multiple of a fixed vector. -/
theorem sum_inner_smul_inner (w : E) (m : F) (B : E →ₗ[ℝ] F) :
    ∑ b, ⟪⟪w, e b⟫ • m, B (e b)⟫ = ⟪m, B w⟫ := by
  rw [← sum_inner_smul_map e B w, inner_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [real_inner_smul_left, real_inner_smul_right]

/-- A linear function on `E` is the inner product with a vector. -/
theorem exists_vector (φ : E →ₗ[ℝ] ℝ) :
    ∃ g : E, φ g = ∑ a, φ (e a) ^ 2 ∧ ⟪g, g⟫ = ∑ a, φ (e a) ^ 2 := by
  obtain ⟨g, hg⟩ : ∃ g : E, g = ∑ a, φ (e a) • e a := ⟨_, rfl⟩
  have h1 : φ g = ∑ a, φ (e a) ^ 2 := by
    rw [hg, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, sq]
  have h2 : ⟪g, g⟫ = φ g := by
    refine Eq.trans ?_ (sum_inner_smul_map e φ g)
    conv_lhs => rw [hg, sum_inner, ← hg]
    exact Finset.sum_congr rfl fun a _ => by
      rw [real_inner_smul_left, smul_eq_mul, mul_comm, real_inner_comm]
  exact ⟨g, h1, h2.trans h1⟩

theorem sum_inner_sq_le (t u : ι → F) :
    (∑ i, ⟪t i, u i⟫) ^ 2 ≤ (∑ i, ⟪t i, t i⟫) * ∑ i, ⟪u i, u i⟫ := by
  have h := real_inner_mul_inner_self_le (WithLp.toLp 2 t : PiLp 2 fun _ : ι => F)
    (WithLp.toLp 2 u : PiLp 2 fun _ : ι => F)
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply] at h
  rw [sq]
  exact h

/-- The square of the first derivatives. -/
def gradSq (B : E →ₗ[ℝ] F) : ℝ := ∑ b, ⟪B (e b), B (e b)⟫

theorem gradSq_nonneg (B : E →ₗ[ℝ] F) : 0 ≤ gradSq e B :=
  Finset.sum_nonneg fun _ _ => real_inner_self_nonneg

/-- The values of a linear map on orthogonal vectors of the same length. -/
theorem sum_apply_sq_le {v : ι → E} {c : ℝ} (hc : 0 ≤ c) (h1 : ∀ i, ⟪v i, v i⟫ = c)
    (h2 : ∀ i j, i ≠ j → ⟪v i, v j⟫ = 0) (B : E →ₗ[ℝ] F) :
    ∑ i, ⟪B (v i), B (v i)⟫ ≤ c * gradSq e B := by
  classical
  rcases hc.eq_or_lt with rfl | hc
  · rw [zero_mul]
    refine (Finset.sum_eq_zero fun i _ => ?_).le
    rw [inner_self_eq_zero.1 (h1 i), map_zero, inner_zero_left]
  obtain ⟨L, hL⟩ : ∃ L : E →ₗ[ℝ] F, ∀ z, L z = ∑ i, ⟪v i, z⟫ • B (v i) :=
    ⟨{ toFun := fun z => ∑ i, ⟪v i, z⟫ • B (v i)
       map_add' := fun z z' => by simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
       map_smul' := fun r z => by
        simp only [real_inner_smul_right, mul_smul, Finset.smul_sum, RingHom.id_apply] },
      fun _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ i, ⟪B (v i), B (v i)⟫ := ⟨_, rfl⟩
  have h3 : ∀ i, L (v i) = c • B (v i) := fun i => by
    refine (hL _).trans ((Finset.sum_eq_single i (fun j _ hj => ?_)
      (fun h => absurd (Finset.mem_univ i) h)).trans ?_)
    · rw [h2 j i hj, zero_smul]
    · rw [h1]
  have h4 : ∀ K : E →ₗ[ℝ] F, ∑ b, ⟪L (e b), K (e b)⟫ = ∑ i, ⟪B (v i), K (v i)⟫ := fun K => by
    have h : ∀ b, ⟪L (e b), K (e b)⟫ = ∑ i, ⟪⟪v i, e b⟫ • B (v i), K (e b)⟫ := fun b => by
      rw [hL, sum_inner]
    rw [Finset.sum_congr rfl fun b _ => h b, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => sum_inner_smul_inner e _ _ _
  have h5 : ∑ b, ⟪L (e b), B (e b)⟫ = P := (h4 B).trans hP.symm
  have h6 : ∑ b, ⟪L (e b), L (e b)⟫ = c * P := by
    rw [h4 L, hP, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [h3, real_inner_smul_right]
  have h7 : 0 ≤ ∑ b, ⟪c • B (e b) - L (e b), c • B (e b) - L (e b)⟫ :=
    Finset.sum_nonneg fun _ _ => real_inner_self_nonneg
  have h8 : ∀ b, ⟪c • B (e b) - L (e b), c • B (e b) - L (e b)⟫ =
      c ^ 2 * ⟪B (e b), B (e b)⟫ - 2 * c * ⟪L (e b), B (e b)⟫ + ⟪L (e b), L (e b)⟫ := fun b => by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (L (e b)) (B (e b))]
    ring
  rw [Finset.sum_congr rfl fun b _ => h8 b, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, h5, h6] at h7
  rw [← hP]
  have h9 : 0 ≤ c * (c * gradSq e B - P) := by
    refine h7.trans_eq ?_
    rw [gradSq]
    ring
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h9 hc)

/-! ### The nine operators -/

/-- The bilinear map `∑ i, ⟪S i a, b⟫ t i`. -/
def top (S : ι → E →ₗ[ℝ] E) (t : ι → F) : E →ₗ[ℝ] E →ₗ[ℝ] F := ∑ i, form (S i) (t i)

theorem inner_arr_top (S : ι → E →ₗ[ℝ] E) (K : E →ₗ[ℝ] E →ₗ[ℝ] F) (t : ι → F) :
    ⟪arr e K, arr e (top S t)⟫ = ∑ i, ⟪trip e (S i) K, t i⟫ := by
  rw [top, map_sum, inner_sum]
  exact Finset.sum_congr rfl fun i _ => inner_arr_form e _ _ _

/-- The symmetric part of `⟪g, a⟫ B b`, without its parts along the identity and along the nine
operators. -/
def proj (S : ι → E →ₗ[ℝ] E) (g : E) (B : E →ₗ[ℝ] F) : E →ₗ[ℝ] E →ₗ[ℝ] F :=
  (1 / 2 : ℝ) • (tens g B + (tens g B).flip) - (1 / 16 : ℝ) • form LinearMap.id (B g) -
    (1 / 16 : ℝ) • top S fun i => B (S i g)

variable {S : ι → E →ₗ[ℝ] E} (hS : IsNine S)

include hS

theorem trip_top (hα : Fintype.card α = 16) (t : ι → F) (j : ι) :
    trip e (S j) (top S t) = (16 : ℝ) • t j := by
  classical
  have h1 : ((Fintype.card α : ℕ) : ℝ) = 16 := by
    rw [hα]
    norm_num
  have h2 : ∑ a, ⟪S j (e a), S j (e a)⟫ = 16 := by
    simpa only [hS.inner_apply_self, real_inner_self_eq_norm_sq, e.orthonormal.1, one_pow,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using h1
  rw [top, map_sum]
  refine (Finset.sum_eq_single j (fun i _ hij => ?_)
    (fun h => absurd (Finset.mem_univ j) h)).trans ?_
  · have h3 : ∑ a, ⟪S i (e a), S j (e a)⟫ = 0 :=
      Finset.sum_eq_zero fun a _ => hS.inner_apply_of_ne hij (e a)
    rw [trip_form, h3, zero_smul]
  · rw [trip_form, h2]

theorem trip_id_top [Nontrivial ι] (t : ι → F) : trip e LinearMap.id (top S t) = 0 := by
  rw [top, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : ∑ a, ⟪S i (e a), (LinearMap.id : E →ₗ[ℝ] E) (e a)⟫ = 0 := hS.sum_inner_self e i
  rw [trip_form, h, zero_smul]

theorem trip_form_id [Nontrivial ι] (m : F) (j : ι) :
    trip e (S j) (form LinearMap.id m) = 0 := by
  have h : ∑ a, ⟪(LinearMap.id : E →ₗ[ℝ] E) (e a), S j (e a)⟫ = 0 :=
    (Finset.sum_congr rfl fun a _ => (hS.symm j (e a) (e a)).symm).trans (hS.sum_inner_self e j)
  rw [trip_form, h, zero_smul]

theorem proj_comm (g : E) (B : E →ₗ[ℝ] F) (u v : E) : proj S g B u v = proj S g B v u := by
  have h1 : ∀ i, ⟪S i u, v⟫ = ⟪S i v, u⟫ := fun i => hS.inner_swap i v u
  have h2 : ⟪(LinearMap.id : E →ₗ[ℝ] E) u, v⟫ = ⟪(LinearMap.id : E →ₗ[ℝ] E) v, u⟫ :=
    real_inner_comm v u
  have h3 : ∀ a b, proj S g B a b = (1 / 2 : ℝ) • (⟪g, a⟫ • B b + ⟪g, b⟫ • B a) -
      (1 / 16 : ℝ) • ⟪(LinearMap.id : E →ₗ[ℝ] E) a, b⟫ • B g -
        (1 / 16 : ℝ) • ∑ i, ⟪S i a, b⟫ • B (S i g) := fun a b => by
    simp only [proj, top, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.flip_apply, LinearMap.sum_apply, form_apply, tens_apply]
  have h4 : ∑ i, ⟪S i u, v⟫ • B (S i g) = ∑ i, ⟪S i v, u⟫ • B (S i g) :=
    Finset.sum_congr rfl fun i _ => by rw [h1 i]
  rw [h3, h3, h2, h4,
    add_comm (⟪g, u⟫ • B v) (⟪g, v⟫ • B u)]

theorem trip_id_proj [Nontrivial ι] (hα : Fintype.card α = 16) (g : E) (B : E →ₗ[ℝ] F) :
    trip e LinearMap.id (proj S g B) = 0 := by
  have h1 : ∑ a, ⟪(LinearMap.id : E →ₗ[ℝ] E) (e a), (LinearMap.id : E →ₗ[ℝ] E) (e a)⟫ =
      (16 : ℝ) := by
    have h2 : ((Fintype.card α : ℕ) : ℝ) = 16 := by
      rw [hα]
      norm_num
    simpa only [LinearMap.id_apply, real_inner_self_eq_norm_sq, e.orthonormal.1, one_pow,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using h2
  rw [proj, map_sub, map_sub, map_smul, map_smul, map_smul, map_add, trip_tens,
    trip_tens_flip e (R := LinearMap.id) (fun _ _ => rfl), trip_form, h1, trip_id_top e hS,
    LinearMap.id_apply]
  module

theorem trip_proj [Nontrivial ι] (hα : Fintype.card α = 16) (g : E) (B : E →ₗ[ℝ] F) (j : ι) :
    trip e (S j) (proj S g B) = 0 := by
  rw [proj, map_sub, map_sub, map_smul, map_smul, map_smul, map_add, trip_tens,
    trip_tens_flip e (hS.symm j), trip_form_id e hS, trip_top e hS hα]
  module

omit hS in
theorem inner_arr_proj {K : E →ₗ[ℝ] E →ₗ[ℝ] F} (hK : ∀ u v, K u v = K v u) (g : E)
    (B : E →ₗ[ℝ] F) : ⟪arr e K, arr e (proj S g B)⟫ = ∑ b, ⟪K g (e b), B (e b)⟫ -
      1 / 16 * ⟪trip e LinearMap.id K, B g⟫ - 1 / 16 * ∑ i, ⟪trip e (S i) K, B (S i g)⟫ := by
  rw [proj, map_sub, map_sub, map_smul, map_smul, map_smul, map_add, inner_sub_right,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    inner_add_right, inner_arr_tens_flip e hK, inner_arr_tens, inner_arr_form, inner_arr_top]
  ring

theorem inner_proj_self [Nontrivial ι] (hα : Fintype.card α = 16) (g : E) (B : E →ₗ[ℝ] F) :
    ⟪arr e (proj S g B), arr e (proj S g B)⟫ =
      1 / 2 * (⟪g, g⟫ * gradSq e B + ⟪B g, B g⟫) - 1 / 16 * ⟪B g, B g⟫ -
        1 / 16 * ∑ i, ⟪B (S i g), B (S i g)⟫ := by
  have h1 : ∀ b, ⟪proj S g B g (e b), B (e b)⟫ =
      1 / 2 * (⟪g, g⟫ * ⟪B (e b), B (e b)⟫ + ⟪⟪g, e b⟫ • B g, B (e b)⟫) -
        1 / 16 * ⟪⟪g, e b⟫ • B g, B (e b)⟫ -
          1 / 16 * ∑ i, ⟪⟪S i g, e b⟫ • B (S i g), B (e b)⟫ := fun b => by
    simp only [proj, top, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.flip_apply, LinearMap.sum_apply, form_apply, tens_apply, LinearMap.id_apply,
      inner_sub_left, inner_add_left, real_inner_smul_left, sum_inner]
  have h2 : ∑ b, ⟪⟪g, e b⟫ • B g, B (e b)⟫ = ⟪B g, B g⟫ := sum_inner_smul_inner e _ _ _
  have h3 : ∑ b, ∑ i, ⟪⟪S i g, e b⟫ • B (S i g), B (e b)⟫ = ∑ i, ⟪B (S i g), B (S i g)⟫ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => sum_inner_smul_inner e _ _ _
  have h4 : ∑ i, ⟪trip e (S i) (proj S g B), B (S i g)⟫ = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [trip_proj e hS hα, inner_zero_left]
  rw [inner_arr_proj e (proj_comm hS g B), trip_id_proj e hS hα, inner_zero_left, mul_zero,
    sub_zero, h4, mul_zero, sub_zero, Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.mul_sum, h2, h3, gradSq]

theorem sum_apply_nine_le (g : E) (B : E →ₗ[ℝ] F) :
    ∑ i, ⟪B (S i g), B (S i g)⟫ ≤ ⟪g, g⟫ * gradSq e B :=
  sum_apply_sq_le e real_inner_self_nonneg (fun i => hS.inner_apply_self i g g)
    (fun _ _ h => hS.inner_apply_of_ne h g) B

/-- The vector `g` is a combination of the nine vectors `S i g`. -/
theorem apply_sq_le (g : E) (B : E →ₗ[ℝ] F) : ⟪B g, B g⟫ ≤ ∑ i, ⟪B (S i g), B (S i g)⟫ := by
  rcases eq_or_ne g 0 with rfl | hg
  · rw [map_zero, inner_zero_left]
    exact Finset.sum_nonneg fun _ _ => real_inner_self_nonneg
  obtain ⟨c, hc⟩ : ∃ c : ι → ℝ, ∀ i, ⟪S i g, g⟫ = c i := ⟨_, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, ‖g‖ ^ 2 = N := ⟨_, rfl⟩
  have hN0 : 0 < N := by
    rw [← hN]
    exact pow_pos (norm_pos_iff.2 hg) 2
  have h1 := hS.moment g
  simp only [hc, hN] at h1
  have h2 : ∑ i, c i ^ 2 = N ^ 2 := by
    have h := congrArg (fun w => ⟪w, g⟫) h1
    simp only [sum_inner, real_inner_smul_left, hc, real_inner_self_eq_norm_sq, hN] at h
    rw [sq N, ← h]
    exact Finset.sum_congr rfl fun i _ => sq _
  have h3 : ∑ i, c i * ⟪B (S i g), B g⟫ = N * ⟪B g, B g⟫ := by
    have h := congrArg (fun w => ⟪B w, B g⟫) h1
    simpa only [map_sum, map_smul, sum_inner, real_inner_smul_left] using h
  have h4 : 0 ≤ ∑ i, ⟪N • B (S i g) - c i • B g, N • B (S i g) - c i • B g⟫ :=
    Finset.sum_nonneg fun _ _ => real_inner_self_nonneg
  have h5 : ∀ i, ⟪N • B (S i g) - c i • B g, N • B (S i g) - c i • B g⟫ =
      N ^ 2 * ⟪B (S i g), B (S i g)⟫ - 2 * N * (c i * ⟪B (S i g), B g⟫) +
        c i ^ 2 * ⟪B g, B g⟫ := fun i => by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (B (S i g)) (B g)]
    ring
  rw [Finset.sum_congr rfl fun i _ => h5 i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, h2, h3] at h4
  have h6 : 0 ≤ N ^ 2 * (∑ i, ⟪B (S i g), B (S i g)⟫ - ⟪B g, B g⟫) := by
    refine h4.trans_eq ?_
    ring
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h6 (pow_pos hN0 2))

theorem inner_proj_self_le [Nontrivial ι] (hα : Fintype.card α = 16) (g : E) (B : E →ₗ[ℝ] F) :
    ⟪arr e (proj S g B), arr e (proj S g B)⟫ ≤ 7 / 8 * (⟪g, g⟫ * gradSq e B) := by
  rw [inner_proj_self e hS hα]
  have h1 := sum_apply_nine_le e hS g B
  have h2 := apply_sq_le hS g B
  linarith

/-! ### The two parts of the second derivatives -/

omit hS in
/-- The inner products of the second derivatives in the direction `a` with the first ones. -/
def slope (H : E →ₗ[ℝ] E →ₗ[ℝ] F) (B : E →ₗ[ℝ] F) : E →ₗ[ℝ] ℝ where
  toFun a := ∑ b, ⟪H a (e b), B (e b)⟫
  map_add' a a' := by
    simp only [map_add, LinearMap.add_apply, inner_add_left, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left, ← Finset.mul_sum,
      RingHom.id_apply, smul_eq_mul]

omit hS in
theorem slope_apply (H : E →ₗ[ℝ] E →ₗ[ℝ] F) (B : E →ₗ[ℝ] F) (a : E) :
    slope e H B a = ∑ b, ⟪H a (e b), B (e b)⟫ := rfl

omit hS in
/-- The same for the bilinear map `∑ i, ⟪S i a, b⟫ τ i`. -/
theorem slope_top (t : ι → F) (B : E →ₗ[ℝ] F) (a : E) :
    slope e (top S t) B a = ∑ i, ⟪t i, B (S i a)⟫ := by
  have h : ∀ b, ⟪top S t a (e b), B (e b)⟫ = ∑ i, ⟪⟪S i a, e b⟫ • t i, B (e b)⟫ := fun b => by
    simp only [top, LinearMap.sum_apply, form_apply, sum_inner]
  rw [slope_apply, Finset.sum_congr rfl fun b _ => h b, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => sum_inner_smul_inner e _ _ _

/-- The part along the nine operators. -/
theorem sum_slope_top_sq_le (t : ι → F) (B : E →ₗ[ℝ] F) :
    ∑ a, slope e (top S t) B (e a) ^ 2 ≤ (∑ i, ⟪t i, t i⟫) * gradSq e B := by
  obtain ⟨g, h1, h2⟩ := exists_vector e (slope e (top S t) B)
  obtain ⟨q, hq⟩ : ∃ q, ∑ a, slope e (top S t) B (e a) ^ 2 = q := ⟨_, rfl⟩
  rw [hq] at h1 h2 ⊢
  have hq0 : 0 ≤ q := by
    rw [← hq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht : 0 ≤ ∑ i, ⟪t i, t i⟫ := Finset.sum_nonneg fun _ _ => real_inner_self_nonneg
  have h3 := sum_inner_sq_le t fun i => B (S i g)
  have h4 := mul_le_mul_of_nonneg_left (sum_apply_nine_le e hS g B) ht
  rw [slope_top] at h1
  rw [h1] at h3
  rw [h2] at h4
  have h5 := le_of_sq_le (c := 1) hq0 (mul_nonneg ht (gradSq_nonneg e B)) (by
    rw [one_mul]
    refine (h3.trans h4).trans_eq ?_
    ring)
  rwa [one_mul] at h5

/-- The rest. -/
theorem sum_slope_rest_sq_le [Nontrivial ι] (hα : Fintype.card α = 16)
    {H : E →ₗ[ℝ] E →ₗ[ℝ] F} (hH : ∀ u v, H u v = H v u) (h0 : trip e LinearMap.id H = 0)
    (B : E →ₗ[ℝ] F) :
    ∑ a, (slope e H B (e a) - 1 / 16 * slope e (top S fun i => trip e (S i) H) B (e a)) ^ 2 ≤
      7 / 8 * ((⟪arr e H, arr e H⟫ - 1 / 16 * ∑ i, ⟪trip e (S i) H, trip e (S i) H⟫) *
        gradSq e B) := by
  obtain ⟨t, ht⟩ : ∃ t : ι → F, ∀ i, trip e (S i) H = t i := ⟨_, fun _ => rfl⟩
  have ht' : (fun i => trip e (S i) H) = t := funext ht
  rw [ht']
  simp only [ht]
  obtain ⟨g, h1, h2⟩ := exists_vector e (slope e H B - (1 / 16 : ℝ) • slope e (top S t) B)
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h1 h2
  obtain ⟨q, hq⟩ : ∃ q, ∑ a, (slope e H B (e a) - 1 / 16 * slope e (top S t) B (e a)) ^ 2 = q :=
    ⟨_, rfl⟩
  rw [hq] at h1 h2 ⊢
  have hq0 : 0 ≤ q := by
    rw [← hq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : ⟪arr e (H - (1 / 16 : ℝ) • top S t), arr e (proj S g B)⟫ = q := by
    have h4 : ⟪arr e (top S t), arr e (proj S g B)⟫ = 0 := by
      rw [real_inner_comm, inner_arr_top]
      exact Finset.sum_eq_zero fun i _ => by rw [trip_proj e hS hα, inner_zero_left]
    rw [map_sub, map_smul, inner_sub_left, real_inner_smul_left, h4, inner_arr_proj e hH, h0,
      inner_zero_left, ← h1, slope_top, slope_apply]
    simp only [ht]
    ring
  have h5 : ⟪arr e (H - (1 / 16 : ℝ) • top S t), arr e (H - (1 / 16 : ℝ) • top S t)⟫ =
      ⟪arr e H, arr e H⟫ - 1 / 16 * ∑ i, ⟪t i, t i⟫ := by
    have h6 : ⟪arr e H, arr e (top S t)⟫ = ∑ i, ⟪t i, t i⟫ := by
      rw [inner_arr_top]
      simp only [ht]
    have h7 : ⟪arr e (top S t), arr e (top S t)⟫ = 16 * ∑ i, ⟪t i, t i⟫ := by
      rw [inner_arr_top, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [trip_top e hS hα, real_inner_smul_left]
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (arr e H) (arr e (top S t)), h6, h7]
    ring
  have h6 := real_inner_mul_inner_self_le (arr e (H - (1 / 16 : ℝ) • top S t))
    (arr e (proj S g B))
  have h7 : 0 ≤ ⟪arr e (H - (1 / 16 : ℝ) • top S t), arr e (H - (1 / 16 : ℝ) • top S t)⟫ :=
    real_inner_self_nonneg
  rw [h3, h5] at h6
  rw [h5] at h7
  have h8 := mul_le_mul_of_nonneg_left (inner_proj_self_le e hS hα g B) h7
  rw [h2] at h8
  have h9 := le_of_sq_le (c := 1) hq0
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 8) (mul_nonneg h7 (gradSq_nonneg e B))) (by
      rw [one_mul, sq]
      refine (h6.trans h8).trans_eq ?_
      ring)
  rwa [one_mul] at h9

/-- **The inequality at one point.** The condition on `s` says `s < (20 + 4 √33) / 3`. -/
theorem exists_weighted_le [Nontrivial ι] (hα : Fintype.card α = 16) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : 9 * s ^ 2 < 120 * s + 128) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (H : E →ₗ[ℝ] E →ₗ[ℝ] F) (B : E →ₗ[ℝ] F), (∀ u v, H u v = H v u) →
      trip e LinearMap.id H = 0 → δ * (⟪arr e H, arr e H⟫ * gradSq e B) ≤
        gradSq e B * (⟪arr e H, arr e H⟫ + 3 / 8 * ∑ i, ⟪trip e (S i) H, trip e (S i) H⟫) +
          s * ∑ a, (slope e H B (e a) +
            3 / 8 * slope e (top S fun i => trip e (S i) H) B (e a)) * slope e H B (e a) := by
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_quadratic (P := 7 * (16 + s)) (Q := 8 / 7 + s) (t := 8 * s)
    (by positivity) (by positivity) (by linarith)
  refine ⟨1 - θ, sub_pos.2 hθ1, fun H B hH h0 => ?_⟩
  have h1 := sum_slope_top_sq_le e hS (fun i => trip e (S i) H) B
  have h2 := sum_slope_rest_sq_le e hS hα hH h0 B
  have hB := gradSq_nonneg e B
  have hT : 0 ≤ ∑ i, ⟪trip e (S i) H, trip e (S i) H⟫ :=
    Finset.sum_nonneg fun _ _ => real_inner_self_nonneg
  obtain ⟨x, hx⟩ : ∃ x : α → ℝ, ∀ a, slope e H B (e a) = x a := ⟨_, fun _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : α → ℝ, ∀ a,
      slope e (top S fun i => trip e (S i) H) B (e a) = y a := ⟨_, fun _ => rfl⟩
  simp only [hx, hy] at h1 h2 ⊢
  obtain ⟨D, hD⟩ : ∃ D, gradSq e B = D := ⟨_, rfl⟩
  obtain ⟨T, hT'⟩ : ∃ T, ∑ i, ⟪trip e (S i) H, trip e (S i) H⟫ = T := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, ⟪arr e H, arr e H⟫ = Q := ⟨_, rfl⟩
  rw [hD] at h1 h2 hB ⊢
  rw [hT'] at h1 h2 hT ⊢
  rw [hQ] at h2 ⊢
  have h3 : 0 ≤ ∑ a, (θ * (7 * (16 + s) * (1 / 16 * y a) ^ 2 +
      (8 / 7 + s) * (x a - 1 / 16 * y a) ^ 2) +
        8 * s * (1 / 16 * y a * (x a - 1 / 16 * y a))) := Finset.sum_nonneg fun a _ => hθ _ _
  obtain ⟨X, hX⟩ : ∃ X, ∑ a, y a ^ 2 = X := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, ∑ a, (x a - 1 / 16 * y a) ^ 2 = Y := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [← hX]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hY0 : 0 ≤ Y := by
    rw [← hY]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 : ∑ a, (θ * (7 * (16 + s) * (1 / 16 * y a) ^ 2 +
      (8 / 7 + s) * (x a - 1 / 16 * y a) ^ 2) +
        8 * s * (1 / 16 * y a * (x a - 1 / 16 * y a))) =
      s * ∑ a, (x a + 3 / 8 * y a) * x a - (7 / 256 * (s - θ * (16 + s)) * X +
        (s - θ * (8 / 7 + s)) * Y) := by
    rw [← hX, ← hY, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h4] at h3
  rw [hX] at h1
  rw [hY] at h2
  have h5 : 0 ≤ (1 - θ) * s * (7 / 256 * X + Y) :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 hθ1.le) hs0) (by positivity)
  have h6 := mul_le_mul_of_nonneg_left h1 hθ0
  have h7 := mul_le_mul_of_nonneg_left h2 hθ0
  have h8 : 0 ≤ (1 - θ) * (T * D) := mul_nonneg (sub_nonneg.2 hθ1.le) (mul_nonneg hT hB)
  linarith

end HyperbolicLatticeCouplings.Lib.Taut.Lr.Nine
