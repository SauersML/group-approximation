/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TwistedSymmetricGroups.Functions
public import TwistedSymmetricGroups.KleinPair

/-!
# The twist of `C(G)` by a four-group is a finite quantum group

Let `K = (x, y)` be a pair of commuting elements of order at most two in a finite group `G`, and
`F = ∑ c p • (a p ⊗ b p) = (1 ⊗ 1 + x ⊗ 1 + 1 ⊗ y - x ⊗ y) / 2` as in `KleinPair`. The functional
`σ(f, g) = ∑ c p f(a p) g(b p)` is a normalized 2-cocycle on `C(G)` and its own convolution inverse.
The twist `C(G)^σ` is `KleinTwist K`: the space of functions on `G` with the coalgebra of `C(G)` and

* product `(f ⋆ g)(t) = ∑ p q, c p c q f(a p t a q) g(b p t b q)`,
* star `f*(t) = ∑ p q, c p c q conj f(w p t w q)`,
* antipode `S(f)(t) = ∑ p q, c p c q f(w p t⁻¹ w q)`,

where `∑ c p • w p = (1 + x + y - x y) / 2`.

The cocycle is unitary: `F* = F` and `F² = 1`. So the star of `KleinTwist K` is the star of `C(G)`
twisted by the same cocycle, and `KleinTwist K` is a twist of `C(G)` also as a `C*`-algebra.

The ring axioms, the star axioms and the `C*`-norm come from one injective map `theta` into the
functions on `G` with values in 4 × 4 matrices.

Main results: `isFiniteQuantumGroup` and `isTwistOf`.
-/

@[expose] public section

set_option autoImplicit false

namespace TwistedSymmetricGroups

open Coalgebra
open scoped TensorProduct

noncomputable section

/-! ### Exchange of finite sums -/

section Sums

lemma reorderL (H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ) :
    ∑ p, ∑ q, ∑ i, ∑ j, H p q i j = ∑ q, ∑ i, ∑ p, ∑ j, H p q i j :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

lemma reorderR (H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ) :
    ∑ p, ∑ q, ∑ i, ∑ j, H p q i j = ∑ p, ∑ j, ∑ q, ∑ i, H p q i j :=
  Finset.sum_congr rfl fun _ _ =>
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

lemma sum_scale {H H' : Fin 4 → Fin 4 → ℂ} {v : ℂ} (z : ℂ) (h : ∑ p, ∑ q, H p q = v)
    (e : ∀ p q, H' p q = z * H p q) : ∑ p, ∑ q, H' p q = z * v := by
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => e p q

variable {ι κ : Type*} (I : Finset ι) (J : Finset κ)

lemma rot3 (H : ι → κ → Fin 4 → ℂ) :
    ∑ i ∈ I, ∑ j ∈ J, ∑ q, H i j q = ∑ q, ∑ i ∈ I, ∑ j ∈ J, H i j q :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

lemma convOne (P : ι → ℂ) (Q : κ → ℂ) (A' : ι → Fin 4 → ℂ) (B' : κ → Fin 4 → ℂ)
    (d' : Fin 4 → ℂ) :
    ∑ i ∈ I, ∑ j ∈ J, P i * Q j * ∑ q, d' q * (A' i q * B' j q) =
      ∑ q, d' q * ((∑ i ∈ I, P i * A' i q) * ∑ j ∈ J, Q j * B' j q) := by
  have h1 : ∑ i ∈ I, ∑ j ∈ J, P i * Q j * ∑ q, d' q * (A' i q * B' j q) =
      ∑ i ∈ I, ∑ j ∈ J, ∑ q, P i * Q j * (d' q * (A' i q * B' j q)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
  rw [h1, rot3]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma convTwo (A A' : ι → Fin 4 → ℂ) (B B' : κ → Fin 4 → ℂ) (c' d' : Fin 4 → ℂ) :
    ∑ i ∈ I, ∑ j ∈ J, (∑ p, c' p * (A i p * B j p)) * ∑ q, d' q * (A' i q * B' j q) =
      ∑ p, ∑ q, c' p * d' q * ((∑ i ∈ I, A i p * A' i q) * ∑ j ∈ J, B j p * B' j q) := by
  have h1 : ∑ i ∈ I, ∑ j ∈ J, (∑ p, c' p * (A i p * B j p)) * ∑ q, d' q * (A' i q * B' j q) =
      ∑ i ∈ I, ∑ j ∈ J, ∑ p, c' p * (A i p * B j p * ∑ q, d' q * (A' i q * B' j q)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => mul_assoc _ _ _
  rw [h1, rot3]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h2 : ∑ i ∈ I, ∑ j ∈ J, c' p * (A i p * B j p * ∑ q, d' q * (A' i q * B' j q)) =
      c' p * ∑ i ∈ I, ∑ j ∈ J, A i p * B j p * ∑ q, d' q * (A' i q * B' j q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [h2, convOne I J (fun i => A i p) (fun j => B j p), Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => (mul_assoc _ _ _).symm

end Sums

/-! ### Two lemmas on comultiplications -/

open FunctionAlgebra in
/-- `∑ f₁(s) f₂(t) = f(s t)`. -/
lemma fn_repr {G : Type} [Group G] [Fintype G] [DecidableEq G] (f : FunctionAlgebra G)
    (s t : G) : ∑ i ∈ (ℛ ℂ f).index,
      fn ((ℛ ℂ f).left i) s * fn ((ℛ ℂ f).right i) t = fn f (s * t) := by
  have h := congrArg (evalTwo fn s t) (ℛ ℂ f).eq
  rw [map_sum] at h
  simp only [evalTwo_tmul] at h
  exact h.trans (FunctionAlgebra.evalTwo_comul s t f)

lemma evalTwo_map {G A A' : Type} [AddCommMonoid A] [Module ℂ A] [AddCommMonoid A'] [Module ℂ A']
    (e : A ≃ₗ[ℂ] (G → ℂ)) (e' : A' ≃ₗ[ℂ] (G → ℂ)) (φ : A →ₗ[ℂ] A') (h : ∀ f, e' (φ f) = e f)
    (g k : G) (X : A ⊗[ℂ] A) :
    evalTwo e' g k (TensorProduct.map φ φ X) = evalTwo e g k X := by
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add X Y hX hY => rw [map_add, map_add, map_add, hX, hY]
  | tmul a b => rw [TensorProduct.map_tmul, evalTwo_tmul, evalTwo_tmul, h, h]

/-! ### The operations on functions -/

namespace KleinPair

variable {G : Type} [Group G] (K : KleinPair G)

/-- The twisted product of two functions. -/
def mulFun (f g : G → ℂ) (t : G) : ℂ :=
  ∑ p, ∑ q, c p * c q * (f (K.a p * t * K.a q) * g (K.b p * t * K.b q))

/-- The star of the twisted algebra. -/
def starFun (f : G → ℂ) (t : G) : ℂ := ∑ p, ∑ q, c p * c q * star (f (K.w p * t * K.w q))

/-- The antipode of the twisted algebra. -/
def antiFun (f : G → ℂ) (t : G) : ℂ := ∑ p, ∑ q, c p * c q * f (K.w p * t⁻¹ * K.w q)

/-- The words `y ^ i x ^ p`. -/
def e : Fin 2 → Fin 2 → G := ![![1, K.x], ![K.y, K.x * K.y]]

/-- The coefficients `(-1) ^ (p (i + j)) / 2`. -/
def d : Fin 2 → Fin 2 → Fin 2 → ℂ :=
  ![![![1 / 2, 1 / 2], ![1 / 2, -1 / 2]], ![![1 / 2, -1 / 2], ![1 / 2, 1 / 2]]]

lemma e_00 : K.e 0 0 = 1 := rfl
lemma e_01 : K.e 0 1 = K.x := rfl
lemma e_10 : K.e 1 0 = K.y := rfl
lemma e_11 : K.e 1 1 = K.x * K.y := rfl
lemma d_000 : d 0 0 0 = 1 / 2 := rfl
lemma d_001 : d 0 0 1 = 1 / 2 := rfl
lemma d_010 : d 0 1 0 = 1 / 2 := rfl
lemma d_011 : d 0 1 1 = -1 / 2 := rfl
lemma d_100 : d 1 0 0 = 1 / 2 := rfl
lemma d_101 : d 1 0 1 = -1 / 2 := rfl
lemma d_110 : d 1 1 0 = 1 / 2 := rfl
lemma d_111 : d 1 1 1 = 1 / 2 := rfl

/-- `klein_expand` for sums that also run over the two values of a matrix index. -/
macro "klein_expand₂" : tactic =>
  `(tactic| simp only [Fin.sum_univ_two, Fin.sum_univ_four, KleinPair.e_00, KleinPair.e_01,
    KleinPair.e_10, KleinPair.e_11, KleinPair.d_000, KleinPair.d_001, KleinPair.d_010,
    KleinPair.d_011, KleinPair.d_100, KleinPair.d_101, KleinPair.d_110, KleinPair.d_111,
    KleinPair.a_zero, KleinPair.a_one, KleinPair.a_two,
    KleinPair.a_three, KleinPair.b_zero, KleinPair.b_one, KleinPair.b_two, KleinPair.b_three,
    KleinPair.w_zero, KleinPair.w_one, KleinPair.w_two, KleinPair.w_three, KleinPair.c_zero,
    KleinPair.c_one, KleinPair.c_two, KleinPair.c_three, one_mul, mul_one, mul_assoc,
    KleinPair.yx, KleinPair.yx_assoc, KleinPair.hx, KleinPair.hy, KleinPair.xx_assoc,
    KleinPair.yy_assoc])

lemma key_mul (i j : Fin 2) (F : G → G → ℂ) :
    ∑ p, ∑ r, d i j p * c r * F (K.a r * K.e i p) (K.b r * K.e i p) =
      ∑ m, ∑ p, ∑ q, d i m p * d m j q * F (K.e i p) (K.e m q) := by
  match i, j with
  | 0, 0 => klein_expand₂; ring
  | 0, 1 => klein_expand₂; ring
  | 1, 0 => klein_expand₂; ring
  | 1, 1 => klein_expand₂; ring

lemma key_mul' (i j : Fin 2) (F : G → G → ℂ) :
    ∑ p, ∑ r, d i j p * c r * F (K.e i p * K.a r) (K.e i p * K.b r) =
      ∑ m, ∑ p, ∑ q, d i m p * d m j q * F (K.e i p) (K.e m q) := by
  match i, j with
  | 0, 0 => klein_expand₂; ring
  | 0, 1 => klein_expand₂; ring
  | 1, 0 => klein_expand₂; ring
  | 1, 1 => klein_expand₂; ring

lemma key_star (i j : Fin 2) (F : G → ℂ) :
    ∑ p, ∑ r, d i j p * c r * F (K.w r * K.e i p) = ∑ p, d j i p * F (K.e j p) := by
  match i, j with
  | 0, 0 => klein_expand₂; ring
  | 0, 1 => klein_expand₂; ring
  | 1, 0 => klein_expand₂; ring
  | 1, 1 => klein_expand₂; ring

lemma key_star' (i j : Fin 2) (F : G → ℂ) :
    ∑ p, ∑ r, d i j p * c r * F (K.e i p * K.w r) = ∑ p, d j i p * F (K.e j p) := by
  match i, j with
  | 0, 0 => klein_expand₂; ring
  | 0, 1 => klein_expand₂; ring
  | 1, 0 => klein_expand₂; ring
  | 1, 1 => klein_expand₂; ring

lemma sum_d (i j : Fin 2) : ∑ p, d i j p = if i = j then 1 else 0 := by
  match i, j with
  | 0, 0 => simp only [Fin.sum_univ_two, d_000, d_001]; norm_num
  | 0, 1 => simp only [Fin.sum_univ_two, d_010, d_011]; norm_num
  | 1, 0 => simp only [Fin.sum_univ_two, d_100, d_101]; norm_num
  | 1, 1 => simp only [Fin.sum_univ_two, d_110, d_111]; norm_num

lemma star_half : star (1 / 2 : ℂ) = 1 / 2 := by
  rw [star_div₀, star_one, star_ofNat]

lemma star_neg_half : star (-1 / 2 : ℂ) = -1 / 2 := by
  rw [star_div₀, star_neg, star_one, star_ofNat]

lemma star_c (p : Fin 4) : star (c p) = c p := by
  match p with
  | 0 => exact star_half
  | 1 => exact star_half
  | 2 => exact star_half
  | 3 => exact star_neg_half

lemma star_d (i j p : Fin 2) : star (d i j p) = d i j p := by
  match i, j, p with
  | 0, 0, 0 => exact star_half
  | 0, 0, 1 => exact star_half
  | 0, 1, 0 => exact star_half
  | 0, 1, 1 => exact star_neg_half
  | 1, 0, 0 => exact star_half
  | 1, 0, 1 => exact star_neg_half
  | 1, 1, 0 => exact star_half
  | 1, 1, 1 => exact star_half

/-! ### The matrix picture -/

/-- The entries `(-1) ^ (p (i + j) + q (k + l)) / 4 * f(y ^ i x ^ p t x ^ q y ^ k)`, summed over
`p, q`, at the place `(i, k), (j, l)`. -/
def theta (f : G → ℂ) (t : G) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun r s => ∑ p, ∑ q, d r.1 s.1 p * d r.2 s.2 q * f (K.e r.1 p * t * K.e r.2 q)

lemma theta_apply (f : G → ℂ) (t : G) (i k j l : Fin 2) : K.theta f t (i, k) (j, l) =
    ∑ p, ∑ q, d i j p * d k l q * f (K.e i p * t * K.e k q) := rfl

lemma theta_mulFun (f g : G → ℂ) (t : G) :
    K.theta (K.mulFun f g) t = K.theta f t * K.theta g t := by
  ext ⟨i, k⟩ ⟨j, l⟩
  let F : G → G → ℂ := fun u v => ∑ q, ∑ s, d k l q * c s *
    (f (u * t * (K.e k q * K.a s)) * g (v * t * (K.e k q * K.b s)))
  have h1 : K.theta (K.mulFun f g) t (i, k) (j, l) =
      ∑ p, ∑ r, d i j p * c r * F (K.a r * K.e i p) (K.b r * K.e i p) := by
    simp only [theta_apply, mulFun, F, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun s _ => ?_
    simp only [mul_assoc]
    ring
  have h2 (u v : G) : F u v = ∑ n, ∑ q, ∑ q', d k n q * d n l q' *
      (f (u * t * K.e k q) * g (v * t * K.e n q')) :=
    K.key_mul' k l fun u' v' => f (u * t * u') * g (v * t * v')
  rw [h1, K.key_mul i j F, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [h2, theta_apply, Fin.sum_univ_two]
  ring

lemma theta_one (t : G) : K.theta (fun _ => 1) t = 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [theta_apply, Matrix.one_apply]
  simp only [mul_one]
  rw [← Finset.sum_mul_sum, sum_d, sum_d]
  by_cases h1 : i = j <;> by_cases h2 : k = l <;> simp [h1, h2]

lemma theta_starFun (f : G → ℂ) (t : G) : K.theta (K.starFun f) t = star (K.theta f t) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  let F : G → ℂ := fun u => ∑ q, ∑ s, d k l q * c s * star (f (u * t * (K.e k q * K.w s)))
  have h1 : K.theta (K.starFun f) t (i, k) (j, l) =
      ∑ p, ∑ r, d i j p * c r * F (K.w r * K.e i p) := by
    simp only [theta_apply, starFun, F, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun s _ => ?_
    simp only [mul_assoc]
    ring
  have h2 (u : G) : F u = ∑ q, d l k q * star (f (u * t * K.e l q)) :=
    K.key_star' k l fun v => star (f (u * t * v))
  rw [h1, K.key_star i j F, Matrix.star_apply, theta_apply, star_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [h2, star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [star_mul', star_mul', star_d, star_d]
  ring

lemma theta_add (f g : G → ℂ) : K.theta (f + g) = K.theta f + K.theta g := by
  funext t
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Pi.add_apply, Matrix.add_apply, theta_apply, mul_add, Finset.sum_add_distrib]

lemma theta_smul (z : ℂ) (f : G → ℂ) : K.theta (z • f) = z • K.theta f := by
  funext t
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Pi.smul_apply, Matrix.smul_apply, theta_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-- The matrix picture is faithful: the first row of the matrix determines `f(t)`. -/
lemma eq_sum_theta (f : G → ℂ) (t : G) : f t = ∑ j, ∑ l, K.theta f t (0, 0) (j, l) := by
  simp only [theta_apply, Fin.sum_univ_two, d_000, d_001, d_010, d_011, e_00, one_mul, mul_one]
  ring

lemma theta_injective : Function.Injective K.theta := by
  intro f g h
  funext t
  rw [K.eq_sum_theta f, K.eq_sum_theta g, h]

lemma mulFun_assoc (f g h : G → ℂ) :
    K.mulFun (K.mulFun f g) h = K.mulFun f (K.mulFun g h) :=
  K.theta_injective (funext fun t => by simp only [theta_mulFun, mul_assoc])

lemma one_mulFun (f : G → ℂ) : K.mulFun (fun _ => 1) f = f :=
  K.theta_injective (funext fun t => by rw [theta_mulFun, theta_one, one_mul])

lemma mulFun_one (f : G → ℂ) : K.mulFun f (fun _ => 1) = f :=
  K.theta_injective (funext fun t => by rw [theta_mulFun, theta_one, mul_one])

lemma mulFun_add (f g h : G → ℂ) : K.mulFun f (g + h) = K.mulFun f g + K.mulFun f h := by
  funext t
  simp only [mulFun, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma add_mulFun (f g h : G → ℂ) : K.mulFun (f + g) h = K.mulFun f h + K.mulFun g h := by
  funext t
  simp only [mulFun, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]

lemma zero_mulFun (f : G → ℂ) : K.mulFun 0 f = 0 := by
  funext t
  simp only [mulFun, Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero]

lemma mulFun_zero (f : G → ℂ) : K.mulFun f 0 = 0 := by
  funext t
  simp only [mulFun, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

lemma smul_mulFun (z : ℂ) (f g : G → ℂ) : K.mulFun (z • f) g = z • K.mulFun f g := by
  funext t
  simp only [mulFun, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

lemma mulFun_smul (z : ℂ) (f g : G → ℂ) : K.mulFun f (z • g) = z • K.mulFun f g := by
  funext t
  simp only [mulFun, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

lemma starFun_starFun (f : G → ℂ) : K.starFun (K.starFun f) = f :=
  K.theta_injective (funext fun t => by rw [theta_starFun, theta_starFun, star_star])

lemma starFun_mulFun (f g : G → ℂ) :
    K.starFun (K.mulFun f g) = K.mulFun (K.starFun g) (K.starFun f) :=
  K.theta_injective (funext fun t => by
    rw [theta_starFun, theta_mulFun, theta_mulFun, theta_starFun, theta_starFun, star_mul])

lemma starFun_add (f g : G → ℂ) : K.starFun (f + g) = K.starFun f + K.starFun g := by
  funext t
  simp only [starFun, Pi.add_apply, star_add, mul_add, Finset.sum_add_distrib]

lemma starFun_smul (z : ℂ) (f : G → ℂ) : K.starFun (z • f) = star z • K.starFun f := by
  funext t
  simp only [starFun, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-! ### The Hopf algebra identities for functions -/

lemma mulFun_at_one (f g : G → ℂ) : K.mulFun f g 1 = f 1 * g 1 := by
  simp only [mulFun, mul_one]
  exact K.sum_F fun s t => f s * g t

/-- The comultiplication is multiplicative. -/
lemma mulFun_at_mul (f k : G → ℂ) (g h : G) :
    ∑ p, ∑ q, ∑ r, ∑ s, c p * c q * (c r * c s) *
      (f (K.a p * g * K.a q * (K.a r * h * K.a s)) *
        k (K.b p * g * K.b q * (K.b r * h * K.b s))) = K.mulFun f k (g * h) := by
  rw [reorderR]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => ?_
  refine (sum_scale (c p * c s) (K.sum_F fun u v =>
    f (K.a p * g * u * (h * K.a s)) * k (K.b p * g * v * (h * K.b s))) fun q r => ?_).trans ?_
  · have e1 : K.a p * g * K.a q * (K.a r * h * K.a s) =
        K.a p * g * (K.a q * K.a r) * (h * K.a s) := by group
    have e2 : K.b p * g * K.b q * (K.b r * h * K.b s) =
        K.b p * g * (K.b q * K.b r) * (h * K.b s) := by group
    simp only [e1, e2]
    ring
  · have e1 : K.a p * g * 1 * (h * K.a s) = K.a p * (g * h) * K.a s := by group
    have e2 : K.b p * g * 1 * (h * K.b s) = K.b p * (g * h) * K.b s := by group
    simp only [e1, e2]

/-- The left antipode law. -/
lemma antipode_left (f : G → ℂ) (t : G) :
    ∑ p, ∑ q, ∑ i, ∑ j, c p * c q * (c i * c j) *
      f (K.w i * (K.a p * t * K.a q)⁻¹ * K.w j * (K.b p * t * K.b q)) = f 1 := by
  rw [reorderL, ← K.sum_S₂ f]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => ?_
  refine (sum_scale (c q * c i) (K.sum_S₁ fun u =>
    f (K.w i * (K.a q)⁻¹ * t⁻¹ * u * (t * K.b q))) fun p j => ?_).trans ?_
  · have e1 : K.w i * (K.a p * t * K.a q)⁻¹ * K.w j * (K.b p * t * K.b q) =
        K.w i * (K.a q)⁻¹ * t⁻¹ * ((K.a p)⁻¹ * (K.w j * K.b p)) * (t * K.b q) := by group
    simp only [e1]
    ring
  · have e1 : K.w i * (K.a q)⁻¹ * t⁻¹ * 1 * (t * K.b q) = K.w i * ((K.a q)⁻¹ * K.b q) := by group
    simp only [e1]

/-- The right antipode law. -/
lemma antipode_right (f : G → ℂ) (t : G) :
    ∑ p, ∑ q, ∑ i, ∑ j, c p * c q * (c i * c j) *
      f (K.a p * t * K.a q * (K.w i * (K.b p * t * K.b q)⁻¹ * K.w j)) = f 1 := by
  rw [reorderR, ← K.sum_S₄ f]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
  refine (sum_scale (c p * c j) (K.sum_S₃ fun u =>
    f (K.a p * t * u * (t⁻¹ * (K.b p)⁻¹ * K.w j))) fun q i => ?_).trans ?_
  · have e1 : K.a p * t * K.a q * (K.w i * (K.b p * t * K.b q)⁻¹ * K.w j) =
        K.a p * t * (K.a q * (K.w i * (K.b q)⁻¹)) * (t⁻¹ * (K.b p)⁻¹ * K.w j) := by group
    simp only [e1]
    ring
  · have e1 : K.a p * t * 1 * (t⁻¹ * (K.b p)⁻¹ * K.w j) = K.a p * ((K.b p)⁻¹ * K.w j) := by group
    simp only [e1]

lemma starFun_at_one (f : G → ℂ) : K.starFun f 1 = star (f 1) := by
  simp only [starFun, mul_one]
  exact K.sum_U fun s => star (f s)

/-- The comultiplication respects the star. -/
lemma starFun_at_mul (f : G → ℂ) (g h : G) :
    ∑ p, ∑ q, ∑ r, ∑ s, c p * c q * (c r * c s) *
      star (f (K.w p * g * K.w q * (K.w r * h * K.w s))) = K.starFun f (g * h) := by
  rw [reorderR]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => ?_
  refine (sum_scale (c p * c s) (K.sum_U fun u =>
    star (f (K.w p * g * u * (h * K.w s)))) fun q r => ?_).trans ?_
  · have e1 : K.w p * g * K.w q * (K.w r * h * K.w s) =
        K.w p * g * (K.w q * K.w r) * (h * K.w s) := by group
    simp only [e1]
    ring
  · have e1 : K.w p * g * 1 * (h * K.w s) = K.w p * (g * h) * K.w s := by group
    simp only [e1]

lemma w_inv (p : Fin 4) : (K.w p)⁻¹ = K.w p := by
  match p with
  | 0 => exact inv_one
  | 1 => exact K.inv_x
  | 2 => exact K.inv_y
  | 3 =>
    change (K.x * K.y)⁻¹ = K.x * K.y
    rw [mul_inv_rev, K.inv_x, K.inv_y, K.yx]

lemma antiFun_starFun (f : G → ℂ) (t : G) : K.antiFun (K.starFun f) t = star (f t⁻¹) := by
  have h1 : K.antiFun (K.starFun f) t = ∑ i, ∑ j, ∑ p, ∑ q, c i * c j * (c p * c q) *
      star (f (K.w p * (K.w i * t⁻¹ * K.w j) * K.w q)) := by
    simp only [antiFun, starFun, Finset.mul_sum, mul_assoc]
  have h2 (j q : Fin 4) : ∑ i, ∑ p, c i * c j * (c p * c q) *
      star (f (K.w p * (K.w i * t⁻¹ * K.w j) * K.w q)) =
        c j * c q * star (f (t⁻¹ * (K.w j * K.w q))) := by
    rw [Finset.sum_comm]
    refine (sum_scale (c j * c q) (K.sum_U fun u =>
      star (f (u * t⁻¹ * K.w j * K.w q))) fun p i => ?_).trans ?_
    · have e1 : K.w p * (K.w i * t⁻¹ * K.w j) * K.w q =
          K.w p * K.w i * t⁻¹ * K.w j * K.w q := by group
      simp only [e1]
      ring
    · have e1 : 1 * t⁻¹ * K.w j * K.w q = t⁻¹ * (K.w j * K.w q) := by group
      simp only [e1]
  have h3 : ∑ p, ∑ q, c p * c q * star (f (t⁻¹ * (K.w p * K.w q))) = star (f t⁻¹) := by
    simpa only [mul_one] using K.sum_U fun u => star (f (t⁻¹ * u))
  rw [h1, Finset.sum_comm, ← h3]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Eq.trans ?_ (Finset.sum_congr rfl fun q _ => h2 j q)
  exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

lemma starFun_antiFun (f : G → ℂ) (t : G) : K.starFun (K.antiFun f) t = star (f t⁻¹) := by
  have h1 : K.starFun (K.antiFun f) t = ∑ i, ∑ j, ∑ p, ∑ q, c i * c j * (c p * c q) *
      star (f (K.w p * (K.w i * t * K.w j)⁻¹ * K.w q)) := by
    simp only [antiFun, starFun, star_sum, star_mul', star_c, Finset.mul_sum, mul_assoc]
  have h2 (i q : Fin 4) : ∑ p, ∑ j, c i * c j * (c p * c q) *
      star (f (K.w p * (K.w i * t * K.w j)⁻¹ * K.w q)) =
        c i * c q * star (f (t⁻¹ * (K.w i * K.w q))) := by
    refine (sum_scale (c i * c q) (K.sum_U_inv fun u =>
      star (f (u * t⁻¹ * (K.w i)⁻¹ * K.w q))) fun p j => ?_).trans ?_
    · have e1 : K.w p * (K.w i * t * K.w j)⁻¹ * K.w q =
          K.w p * (K.w j)⁻¹ * t⁻¹ * (K.w i)⁻¹ * K.w q := by group
      simp only [e1]
      ring
    · have e1 : 1 * t⁻¹ * K.w i * K.w q = t⁻¹ * (K.w i * K.w q) := by group
      simp only [w_inv, e1]
  have h3 : ∑ p, ∑ q, c p * c q * star (f (t⁻¹ * (K.w p * K.w q))) = star (f t⁻¹) := by
    simpa only [mul_one] using K.sum_U fun u => star (f (t⁻¹ * u))
  rw [h1, ← h3]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (Finset.sum_congr rfl fun q _ => h2 i q)
  exact ((Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm).trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

end KleinPair

/-! ### The twisted Hopf `*`-algebra -/

open KleinPair

/-- The twist of `C(G)` by the pair `K`: the functions on `G` with a new product. -/
def KleinTwist {G : Type} [Group G] (_K : KleinPair G) : Type := G → ℂ

namespace KleinTwist

variable {G : Type} [Group G] (K : KleinPair G)

instance : Ring (KleinTwist K) where
  __ := (inferInstanceAs (AddCommGroup (G → ℂ)) : AddCommGroup (KleinTwist K))
  mul f g := K.mulFun f g
  one := fun _ : G => (1 : ℂ)
  mul_assoc f g h := K.mulFun_assoc f g h
  one_mul f := K.one_mulFun f
  mul_one f := K.mulFun_one f
  left_distrib f g h := K.mulFun_add f g h
  right_distrib f g h := K.add_mulFun f g h
  zero_mul f := K.zero_mulFun f
  mul_zero f := K.mulFun_zero f

instance : Algebra ℂ (KleinTwist K) :=
  letI : Module ℂ (KleinTwist K) := inferInstanceAs (Module ℂ (G → ℂ))
  Algebra.ofModule (fun z f g => K.smul_mulFun z f g) (fun z f g => K.mulFun_smul z f g)

instance : StarRing (KleinTwist K) where
  star f := K.starFun f
  star_involutive f := K.starFun_starFun f
  star_mul f g := K.starFun_mulFun f g
  star_add f g := K.starFun_add f g

instance : StarModule ℂ (KleinTwist K) where
  star_smul z f := K.starFun_smul z f

/-- An element of the twisted algebra as a function. -/
def val : KleinTwist K ≃ₗ[ℂ] (G → ℂ) where
  toFun f := f
  invFun f := f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma val_mul (f g : KleinTwist K) : val K (f * g) = K.mulFun (val K f) (val K g) := rfl

lemma val_one : val K 1 = fun _ => 1 := rfl

lemma val_star (f : KleinTwist K) : val K (star f) = K.starFun (val K f) := rfl

lemma val_algebraMap (z : ℂ) (t : G) : val K (algebraMap ℂ (KleinTwist K) z) t = z := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, Pi.smul_apply, val_one, smul_eq_mul, mul_one]

/-- The antipode. -/
def antipodeMap : KleinTwist K →ₗ[ℂ] KleinTwist K :=
  (val K).symm.toLinearMap ∘ₗ
    (∑ p, ∑ q, (c p * c q) • LinearMap.funLeft ℂ ℂ fun t : G => K.w p * t⁻¹ * K.w q) ∘ₗ
      (val K).toLinearMap

lemma val_antipodeMap (f : KleinTwist K) : val K (antipodeMap K f) = K.antiFun (val K f) := by
  funext t
  simp only [antipodeMap, antiFun, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, LinearMap.funLeft_apply, smul_eq_mul]

variable [Fintype G] [DecidableEq G]

/-- The coalgebra is the one of `C(G)`. -/
instance : Coalgebra ℂ (KleinTwist K) := coalgebraOf (val K)

lemma comul_eq (f : KleinTwist K) : comul (R := ℂ) f = comulOf (val K) f := rfl

lemma counit_eq (f : KleinTwist K) : counit (R := ℂ) f = val K f 1 := rfl

omit [Fintype G] [DecidableEq G] in
lemma evalTwo_mul (g h : G) (S T : KleinTwist K ⊗[ℂ] KleinTwist K) :
    evalTwo (val K) g h (S * T) = ∑ p, ∑ q, ∑ r, ∑ s, c p * c q * (c r * c s) *
      (evalTwo (val K) (K.a p * g * K.a q) (K.a r * h * K.a s) S *
        evalTwo (val K) (K.b p * g * K.b q) (K.b r * h * K.b s) T) := by
  induction S using TensorProduct.induction_on with
  | zero => simp only [zero_mul, map_zero, mul_zero, Finset.sum_const_zero]
  | add S S' hS hS' =>
    rw [add_mul, map_add, hS, hS']
    simp only [map_add, add_mul, mul_add, Finset.sum_add_distrib]
  | tmul x x' =>
    induction T using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero, Finset.sum_const_zero]
    | add T T' hT hT' =>
      rw [mul_add, map_add, hT, hT']
      simp only [map_add, mul_add, Finset.sum_add_distrib]
    | tmul y y' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, evalTwo_tmul, val_mul, val_mul]
      unfold mulFun
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [evalTwo_tmul, evalTwo_tmul]
      ring

instance : Bialgebra ℂ (KleinTwist K) :=
  Bialgebra.mk' ℂ (KleinTwist K) rfl (fun {f g} => K.mulFun_at_one (val K f) (val K g))
    (tensor_ext (val K) fun g h => by
      rw [Algebra.TensorProduct.one_def, evalTwo_tmul]
      exact (evalTwo_comulOf (val K) g h 1).trans (one_mul (1 : ℂ)).symm)
    (fun {f k} => tensor_ext (val K) fun g h => by
      rw [evalTwo_mul]
      refine (evalTwo_comulOf (val K) g h (f * k)).trans ?_
      rw [val_mul, ← K.mulFun_at_mul]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      have e1 := evalTwo_comulOf (val K) (K.a p * g * K.a q) (K.a r * h * K.a s) f
      have e2 := evalTwo_comulOf (val K) (K.b p * g * K.b q) (K.b r * h * K.b s) k
      exact (congrArg₂ (fun u v => c p * c q * (c r * c s) * (u * v)) e1 e2).symm)

omit [Fintype G] [DecidableEq G] in
lemma val_leftFold (X : KleinTwist K ⊗[ℂ] KleinTwist K) (t : G) :
    val K (LinearMap.mul' ℂ (KleinTwist K) ((antipodeMap K).rTensor (KleinTwist K) X)) t =
      ∑ p, ∑ q, ∑ i, ∑ j, c p * c q * (c i * c j) *
        evalTwo (val K) (K.w i * (K.a p * t * K.a q)⁻¹ * K.w j) (K.b p * t * K.b q) X := by
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  | add X Y hX hY =>
    rw [map_add, map_add, map_add, Pi.add_apply, hX, hY]
    simp only [map_add, mul_add, Finset.sum_add_distrib]
  | tmul f g =>
    rw [LinearMap.rTensor_tmul, LinearMap.mul'_apply, val_mul, val_antipodeMap]
    simp only [mulFun, antiFun, evalTwo_tmul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [Fintype G] [DecidableEq G] in
lemma val_rightFold (X : KleinTwist K ⊗[ℂ] KleinTwist K) (t : G) :
    val K (LinearMap.mul' ℂ (KleinTwist K) ((antipodeMap K).lTensor (KleinTwist K) X)) t =
      ∑ p, ∑ q, ∑ i, ∑ j, c p * c q * (c i * c j) *
        evalTwo (val K) (K.a p * t * K.a q) (K.w i * (K.b p * t * K.b q)⁻¹ * K.w j) X := by
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  | add X Y hX hY =>
    rw [map_add, map_add, map_add, Pi.add_apply, hX, hY]
    simp only [map_add, mul_add, Finset.sum_add_distrib]
  | tmul f g =>
    rw [LinearMap.lTensor_tmul, LinearMap.mul'_apply, val_mul, val_antipodeMap]
    simp only [mulFun, antiFun, evalTwo_tmul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

instance : HopfAlgebra ℂ (KleinTwist K) where
  antipode := antipodeMap K
  mul_antipode_rTensor_comul := LinearMap.ext fun f => (val K).injective (funext fun t => by
    refine (val_leftFold K (comulOf (val K) f) t).trans ?_
    simp only [evalTwo_comulOf]
    exact (K.antipode_left (val K f) t).trans (val_algebraMap K _ t).symm)
  mul_antipode_lTensor_comul := LinearMap.ext fun f => (val K).injective (funext fun t => by
    refine (val_rightFold K (comulOf (val K) f) t).trans ?_
    simp only [evalTwo_comulOf]
    exact (K.antipode_right (val K f) t).trans (val_algebraMap K _ t).symm)

lemma val_antipode (f : KleinTwist K) :
    val K (HopfAlgebra.antipode ℂ f) = K.antiFun (val K f) := val_antipodeMap K f

omit [Fintype G] [DecidableEq G] in
lemma evalTwo_star (g h : G) (X : KleinTwist K ⊗[ℂ] KleinTwist K) :
    evalTwo (val K) g h (star X) = ∑ p, ∑ q, ∑ r, ∑ s, c p * c q * (c r * c s) *
      star (evalTwo (val K) (K.w p * g * K.w q) (K.w r * h * K.w s) X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp only [star_zero, map_zero, mul_zero, Finset.sum_const_zero]
  | add X Y hX hY =>
    rw [star_add, map_add, hX, hY]
    simp only [map_add, star_add, mul_add, Finset.sum_add_distrib]
  | tmul x y =>
    rw [TensorProduct.star_tmul, evalTwo_tmul, val_star, val_star]
    unfold starFun
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [evalTwo_tmul, star_mul']
    ring

/-! ### The `C*`-norm -/

omit [DecidableEq G] in
instance : Module.Finite ℂ (KleinTwist K) := Module.Finite.equiv (val K).symm

/-- The operators on a Hilbert space of dimension four. -/
abbrev Op : Type := EuclideanSpace ℂ (Fin 2 × Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 2)

/-- Matrices as operators. -/
abbrev toOp : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ≃⋆ₐ[ℂ] Op :=
  Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ)

/-- The faithful `*`-representation given by `theta`. -/
def rep : KleinTwist K →⋆ₐ[ℂ] (G → Op) where
  toAlgHom := AlgHom.ofLinearMap
    ({ toFun := fun f t => toOp (K.theta (val K f) t)
       map_add' := fun f g => funext fun t => by
        change toOp (K.theta (val K (f + g)) t) =
          toOp (K.theta (val K f) t) + toOp (K.theta (val K g) t)
        rw [map_add, theta_add, Pi.add_apply, map_add]
       map_smul' := fun z f => funext fun t => by
        change toOp (K.theta (val K (z • f)) t) = z • toOp (K.theta (val K f) t)
        rw [map_smul, theta_smul, Pi.smul_apply, map_smul] } :
      KleinTwist K →ₗ[ℂ] (G → Op))
    (funext fun t => by
      change toOp (K.theta (val K 1) t) = 1
      rw [val_one, theta_one, map_one])
    (fun f g => funext fun t => by
      change toOp (K.theta (val K (f * g)) t) =
        toOp (K.theta (val K f) t) * toOp (K.theta (val K g) t)
      rw [val_mul, theta_mulFun, map_mul])
  map_star' f := funext fun t => by
    change toOp (K.theta (val K (star f)) t) = star (toOp (K.theta (val K f) t))
    rw [val_star, theta_starFun, map_star]

omit [Fintype G] [DecidableEq G] in
lemma rep_injective : Function.Injective (rep K) := by
  intro f g h
  refine (val K).injective (K.theta_injective (funext fun t => ?_))
  exact toOp.injective (congrFun h t)

omit [DecidableEq G] in
lemma isClosed_range : IsClosed ((rep K).range : Set (G → Op)) := by
  have h := (LinearMap.range (rep K).toAlgHom.toLinearMap).isClosed_of_finiteDimensional
  have e : ((rep K).range : Set (G → Op)) =
      (LinearMap.range (rep K).toAlgHom.toLinearMap : Set (G → Op)) := by
    ext x
    rw [SetLike.mem_coe, SetLike.mem_coe, ← StarSubalgebra.mem_toSubalgebra, LinearMap.mem_range]
    exact AlgHom.mem_range (rep K).toAlgHom
  rw [e]
  exact h

/-- The twisted algebra is the algebra of functions on a finite quantum group. -/
theorem isFiniteQuantumGroup : IsFiniteQuantumGroup (KleinTwist K) where
  finite := inferInstance
  cstar := ⟨(rep K).range, StarSubalgebra.cstarAlgebra (rep K).range (h_closed := isClosed_range K),
    ⟨StarAlgEquiv.ofInjective (rep K) (rep_injective K)⟩⟩
  comul_star f := tensor_ext (val K) fun g h => by
    rw [evalTwo_star]
    refine (evalTwo_comulOf (val K) g h (star f)).trans ?_
    rw [val_star, ← K.starFun_at_mul]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    have e1 := evalTwo_comulOf (val K) (K.w p * g * K.w q) (K.w r * h * K.w s) f
    exact (congrArg (fun u => c p * c q * (c r * c s) * star u) e1).symm
  counit_star f := K.starFun_at_one (val K f)
  antipode_star f := (val K).injective (funext fun t => by
    rw [val_antipode, val_star, val_star, val_antipode, K.antiFun_starFun, K.starFun_antiFun])

/-! ### The cocycle -/

open FunctionAlgebra

/-- The functional `σ(f, g) = ∑ c p f(a p) g(b p)`. -/
def sigma : FunctionAlgebra G →ₗ[ℂ] FunctionAlgebra G →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun f g => ∑ p, c p * (fn f (K.a p) * fn g (K.b p)))
    (fun f f' g => by
      simp only [map_add, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib])
    (fun z f g => by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring)
    (fun f g g' => by
      simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun z f g => by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring)

omit [Fintype G] [DecidableEq G] in
lemma sigma_apply (f g : FunctionAlgebra G) :
    sigma K f g = ∑ p, c p * (fn f (K.a p) * fn g (K.b p)) := rfl

lemma isTwoCocycle : IsTwoCocycle (sigma K) where
  cocycle x y z := by
    have h1 := convTwo (ℛ ℂ x).index (ℛ ℂ y).index
      (fun i p => fn ((ℛ ℂ x).left i) (K.a p)) (fun i q => fn ((ℛ ℂ x).right i) (K.a q))
      (fun j p => fn ((ℛ ℂ y).left j) (K.b p)) (fun j q => fn ((ℛ ℂ y).right j) (K.a q))
      c (fun q => c q * fn z (K.b q))
    have h2 := convTwo (ℛ ℂ y).index (ℛ ℂ z).index
      (fun i p => fn ((ℛ ℂ y).left i) (K.a p)) (fun i q => fn ((ℛ ℂ y).right i) (K.b q))
      (fun j p => fn ((ℛ ℂ z).left j) (K.b p)) (fun j q => fn ((ℛ ℂ z).right j) (K.b q))
      c (fun q => c q * fn x (K.a q))
    simp only [fn_repr] at h1 h2
    have h3 := K.sum_cocycle (fn x) (fn y) (fn z)
    simp only [mul_assoc] at h1 h2 h3
    simp only [sigma_apply, fn_mul]
    refine Eq.trans ?_ (h1.trans (h3.trans (h2.symm.trans ?_)))
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      congr 1
      exact Finset.sum_congr rfl fun q _ => by ring
    · rfl
  one_left x := by
    rw [sigma_apply, FunctionAlgebra.counit_eq]
    simp only [fn_one, one_mul, Fin.sum_univ_four, b_zero, b_one, b_two, b_three, c_zero, c_one,
      c_two, c_three]
    ring
  one_right x := by
    rw [sigma_apply, FunctionAlgebra.counit_eq]
    simp only [fn_one, mul_one, Fin.sum_univ_four, a_zero, a_one, a_two, a_three, c_zero, c_one,
      c_two, c_three]
    ring

lemma sigma_conv (x y : FunctionAlgebra G) :
    ∑ i ∈ (ℛ ℂ x).index, ∑ j ∈ (ℛ ℂ y).index,
      sigma K ((ℛ ℂ x).left i) ((ℛ ℂ y).left j) * sigma K ((ℛ ℂ x).right i) ((ℛ ℂ y).right j) =
    counit (R := ℂ) x * counit (R := ℂ) y := by
  have h1 := convTwo (ℛ ℂ x).index (ℛ ℂ y).index
    (fun i p => fn ((ℛ ℂ x).left i) (K.a p)) (fun i q => fn ((ℛ ℂ x).right i) (K.a q))
    (fun j p => fn ((ℛ ℂ y).left j) (K.b p)) (fun j q => fn ((ℛ ℂ y).right j) (K.b q)) c c
  simp only [fn_repr] at h1
  exact h1.trans (K.sum_F fun s t => fn x s * fn y t)

lemma isConvolutionInverse : IsConvolutionInverse (sigma K) (sigma K) where
  right := sigma_conv K
  left := sigma_conv K

/-- The inner two sums of the twisted product. -/
lemma fn_inner (x y : FunctionAlgebra G) (S : ℂ) (t : G) :
    fn (∑ k ∈ (ℛ ℂ x).index, ∑ l ∈ (ℛ ℂ y).index,
      (S * sigma K ((ℛ ℂ x).right k) ((ℛ ℂ y).right l)) • ((ℛ ℂ x).left k * (ℛ ℂ y).left l)) t =
      S * ∑ q, c q * (fn x (t * K.a q) * fn y (t * K.b q)) := by
  have h1 := convOne (ℛ ℂ x).index (ℛ ℂ y).index
    (fun k => fn ((ℛ ℂ x).left k) t) (fun l => fn ((ℛ ℂ y).left l) t)
    (fun k q => fn ((ℛ ℂ x).right k) (K.a q)) (fun l q => fn ((ℛ ℂ y).right l) (K.b q)) c
  simp only [fn_repr] at h1
  rw [← h1, fn_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fn_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, fn_mul, sigma_apply]
  ring

/-- The product of `KleinTwist K` is the printed formula for the twist by `σ`. -/
lemma fn_twistedMul (x y : FunctionAlgebra G) (t : G) :
    fn (twistedMul (sigma K) (sigma K) x y) t = K.mulFun (fn x) (fn y) t := by
  have h1 := convTwo (ℛ ℂ x).index (ℛ ℂ y).index
    (fun i p => fn ((ℛ ℂ x).left i) (K.a p)) (fun i q => fn ((ℛ ℂ x).right i) (t * K.a q))
    (fun j p => fn ((ℛ ℂ y).left j) (K.b p)) (fun j q => fn ((ℛ ℂ y).right j) (t * K.b q)) c c
  simp only [fn_repr, ← mul_assoc (K.a _) t, ← mul_assoc (K.b _) t] at h1
  refine Eq.trans ?_ h1
  rw [twistedMul, fn_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fn_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact fn_inner K ((ℛ ℂ x).right i) ((ℛ ℂ y).right j) _ t

/-- The identity map of the functions, as an isomorphism of coalgebras. -/
def untwist : FunctionAlgebra G ≃ₗc[ℂ] KleinTwist K where
  __ := fn.trans (val K).symm
  counit_comp := LinearMap.ext fun _ => rfl
  map_comp_comul := LinearMap.ext fun f => tensor_ext (val K) fun g h =>
    (evalTwo_map fn (val K) (fn.trans (val K).symm).toLinearMap (fun _ => rfl) g h
      (comulOf fn f)).trans ((evalTwo_comulOf fn g h f).trans
        (evalTwo_comulOf (val K) g h ((val K).symm (fn f))).symm)

/-- The algebra `KleinTwist K` is a twist of `C(G)`. -/
theorem isTwistOf : IsTwistOf (FunctionAlgebra G) (KleinTwist K) :=
  ⟨sigma K, sigma K, isTwoCocycle K, isConvolutionInverse K, untwist K, rfl, fun x y =>
    (val K).injective (funext fun t => (fn_twistedMul K x y t).symm)⟩

end KleinTwist

end

end TwistedSymmetricGroups
