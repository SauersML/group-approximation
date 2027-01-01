/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Kazhdan.PlaneNine

set_option autoImplicit false

/-!
# One formula for the gap of the three hyperbolic planes

Let `d` be 2, 4 or 8, for the complex numbers, the quaternions or the octonions. The gap of the
hyperbolic plane over this algebra is

  `2 * d * (d - 2)`,

that is 0, 16 or 96. For `d = 4` and `d = 8` this is a gap, and the isometry groups have property
(T) (`kazhdan_Sp_n_1` for `n = 2`, by another formula in the file `Gap`, and `kazhdan_cayleyIsom`).
For the complex numbers the formula gives nothing, and in fact that group does not have property
(T).

Let `x u`, for `u` in the plane `ℝ^(2 d)`, be skew operators whose double brackets are given by the
curvature, and let `β` be a vector that is killed by all brackets `[x u, x v]`. With
`Δ = ∑ (x a)²`, the sum over an orthonormal basis, and the `d + 1` operators `S i` of the file
`PlaneNine`,

  `‖Δ β‖² = 2 * d * (d - 2) * ∑ ‖x a β‖² + ∑ i, ‖∑ a, x a (x (S i a) β)‖²`

(`IsPlaneGapData.gap_eq_dim`). That there are such operators is proved in `PlaneNine` for `d = 8`
only (`isNine_gen`), and this case is `IsPlaneGapData.gap_eq`.

The second derivatives `h a b = x a (x b β)` are symmetric in `a` and `b`. For a symmetric
involution `R` the sum of `⟪h a b, h (R a) (R b)⟫` is found by moving one operator to the other
side (`products`). It is `‖Δ β‖² + (5 d - 4) D` for `R = 1`, and
`‖∑ a, x a (x (S i a) β)‖² + (3 d - 4) D` for `R = S i`, where `D = ∑ ‖x a β‖²`. The rule
`∑ i, ⟪S i v, v⟫ • S i v = ‖v‖² • v` gives one more relation between these `d + 2` sums
(`IsNine.sum_turned`), and together they are the identity.

The numbers 16 and 96 follow from B. Kostant's list of the spherical unitary representations.
Formulas of this kind, from a parallel tensor that is orthogonal to the curvature, are due to
K. Corlette, and property (T) was derived from them by N. Mok (1995) and P. Pansu (1998).
-/

@[expose] public section

open scoped RealInnerProductSpace

noncomputable section

namespace QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan

/-! ### Symmetric bilinear maps -/

section Bilinear

variable {ι E F α : Type*} [Fintype ι] [Fintype α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e : OrthonormalBasis α ℝ E)
  (H : E →ₗ[ℝ] E →ₗ[ℝ] F)

theorem sum_inner_smul_apply (p w : E) : ∑ a, ⟪w, e a⟫ • H p (e a) = H p w := by
  conv_rhs => rw [← e.sum_repr' w, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, real_inner_comm]

theorem sum_inner_mul_inner_apply (r : α → E) (w : F) :
    ∑ b, ∑ a, ⟪r a, e b⟫ * ⟪H (e a) (e b), w⟫ = ⟪∑ a, H (e a) (r a), w⟫ := by
  rw [Finset.sum_comm, sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← sum_inner_smul_apply e H (e a) (r a), sum_inner]
  exact Finset.sum_congr rfl fun b _ => (real_inner_smul_left _ _ _).symm

variable {H}

/-- The rule for three vectors, for a symmetric bilinear map. -/
theorem IsNine.apply_turned {S : ι → E →ₗ[ℝ] E} (hS : IsNine S) (hH : ∀ u v, H u v = H v u)
    (u v : E) : (2 : ℝ) • ∑ i, H (S i u) (S i v) + ∑ i, ⟪S i u, v⟫ • ∑ a, H (e a) (S i (e a)) =
      (2 : ℝ) • H u v + ⟪u, v⟫ • ∑ a, H (e a) (e a) := by
  have h2 : ∀ a, ∑ i, ⟪S i u, e a⟫ • H (S i v) (e a) + ∑ i, ⟪S i v, e a⟫ • H (S i u) (e a) +
      ∑ i, ⟪S i u, v⟫ • H (S i (e a)) (e a) =
      ⟪u, e a⟫ • H v (e a) + ⟪v, e a⟫ • H u (e a) + ⟪u, v⟫ • H (e a) (e a) := fun a => by
    have h := congrArg (fun w => H w (e a)) (hS.fierz₃ u v (e a))
    simpa only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply] using h
  have h3 := Finset.sum_congr (rfl : (Finset.univ : Finset α) = Finset.univ) fun a _ => h2 a
  have t1 : ∑ a, ∑ i, ⟪S i u, e a⟫ • H (S i v) (e a) = ∑ i, H (S i u) (S i v) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (sum_inner_smul_apply e H _ _).trans (hH _ _)
  have t2 : ∑ a, ∑ i, ⟪S i v, e a⟫ • H (S i u) (e a) = ∑ i, H (S i u) (S i v) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => sum_inner_smul_apply e H _ _
  have t3 : ∑ a, ∑ i, ⟪S i u, v⟫ • H (S i (e a)) (e a) =
      ∑ i, ⟪S i u, v⟫ • ∑ a, H (e a) (S i (e a)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [hH]
  have t4 : ∑ a, ⟪u, e a⟫ • H v (e a) = H u v := (sum_inner_smul_apply e H v u).trans (hH v u)
  have t5 : ∑ a, ⟪v, e a⟫ • H u (e a) = H u v := sum_inner_smul_apply e H u v
  have t6 : ∑ a, ⟪u, v⟫ • H (e a) (e a) = ⟪u, v⟫ • ∑ a, H (e a) (e a) := Finset.smul_sum.symm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, t1, t2, t3, t4, t5, t6] at h3
  rw [two_smul, two_smul]
  exact h3

theorem sum_rotate {β γ δ : Type*} [Fintype β] [Fintype γ] [Fintype δ] (f : β → γ → δ → ℝ) :
    ∑ b, ∑ a, ∑ i, f b a i = ∑ i, ∑ b, ∑ a, f b a i :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

/-- The relation between the ten sums of products. -/
theorem IsNine.sum_turned {S : ι → E →ₗ[ℝ] E} (hS : IsNine S) (hH : ∀ u v, H u v = H v u) :
    2 * ∑ i, ∑ b, ∑ a, ⟪H (e a) (e b), H (S i (e a)) (S i (e b))⟫ +
        ∑ i, ‖∑ a, H (e a) (S i (e a))‖ ^ 2 =
      2 * ∑ b, ∑ a, ‖H (e a) (e b)‖ ^ 2 + ‖∑ a, H (e a) (e a)‖ ^ 2 := by
  have h1 := fun u v => hS.apply_turned e hH u v
  have m1 := fun i w => sum_inner_mul_inner_apply e H (fun a => S i (e a)) w
  have m2 := fun w => sum_inner_mul_inner_apply e H (fun a => e a) w
  obtain ⟨W, hW⟩ : ∃ W : ι → F, ∀ i, ∑ a, H (e a) (S i (e a)) = W i := ⟨_, fun _ => rfl⟩
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : F, ∑ a, H (e a) (e a) = W₀ := ⟨_, rfl⟩
  simp only [hW, hW₀] at h1 m1 m2 ⊢
  have h2 : ∀ b a, 2 * ∑ i, ⟪H (e a) (e b), H (S i (e a)) (S i (e b))⟫ +
      ∑ i, ⟪S i (e a), e b⟫ * ⟪H (e a) (e b), W i⟫ =
      2 * ‖H (e a) (e b)‖ ^ 2 + ⟪e a, e b⟫ * ⟪H (e a) (e b), W₀⟫ := fun b a => by
    have h := congrArg (fun w => ⟪H (e a) (e b), w⟫) (h1 (e a) (e b))
    simpa only [inner_add_right, real_inner_smul_right, inner_sum,
      real_inner_self_eq_norm_sq] using h
  have h3 : ∑ b, ∑ a, (2 * ∑ i, ⟪H (e a) (e b), H (S i (e a)) (S i (e b))⟫ +
      ∑ i, ⟪S i (e a), e b⟫ * ⟪H (e a) (e b), W i⟫) =
      ∑ b, ∑ a, (2 * ‖H (e a) (e b)‖ ^ 2 + ⟪e a, e b⟫ * ⟪H (e a) (e b), W₀⟫) :=
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => h2 b a
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h3
  have r1 : ∑ b, ∑ a, ∑ i, ⟪H (e a) (e b), H (S i (e a)) (S i (e b))⟫ =
      ∑ i, ∑ b, ∑ a, ⟪H (e a) (e b), H (S i (e a)) (S i (e b))⟫ := sum_rotate _
  have r2 : ∑ b, ∑ a, ∑ i, ⟪S i (e a), e b⟫ * ⟪H (e a) (e b), W i⟫ = ∑ i, ‖W i‖ ^ 2 :=
    (sum_rotate _).trans (Finset.sum_congr rfl fun i _ =>
      (m1 i (W i)).trans (real_inner_self_eq_norm_sq _))
  rw [r1, r2, m2, real_inner_self_eq_norm_sq] at h3
  exact h3

end Bilinear

/-! ### The operators -/

variable {ι E A F α : Type*} [Fintype ι] [Fintype α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup A] [Module ℝ A] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Skew operators `x u` whose double brackets are given by the curvature, and a vector `β` that is
killed by the brackets of two of them. The inner product is that of the images under `T`. -/
structure IsPlaneGapData (S : ι → E →ₗ[ℝ] E) (x : E →ₗ[ℝ] A →ₗ[ℝ] A) (T : A →ₗ[ℝ] F) (β : A) :
    Prop where
  skew : ∀ u φ ψ, ⟪T (x u φ), T ψ⟫ = -⟪T φ, T (x u ψ)⟫
  symm : ∀ u v, x u (x v β) = x v (x u β)
  third : ∀ u v w, x u (x v (x w β)) - x v (x u (x w β)) = x (curv S u v w) β

/-- The sum of the second derivatives in the directions `a` and `R a`. For `R = 1` this is the
Laplacian. -/
def turned (e : OrthonormalBasis α ℝ E) (x : E →ₗ[ℝ] A →ₗ[ℝ] A) (β : A) (R : E →ₗ[ℝ] E) : A :=
  ∑ a, x (e a) (x (R (e a)) β)

namespace IsPlaneGapData

variable {S : ι → E →ₗ[ℝ] E} {x : E →ₗ[ℝ] A →ₗ[ℝ] A} {T : A →ₗ[ℝ] F} {β : A}
  (hX : IsPlaneGapData S x T β) (e : OrthonormalBasis α ℝ E)

include hX

/-- Two derivatives in the directions `a` and `R a`, moved past one derivative. -/
theorem sum_third {R : E →ₗ[ℝ] E} {κ : ℝ}
    (hκ : ∀ c, ∑ a, curv S (e a) c (R (e a)) = -(κ • R c)) (c : E) :
    ∑ a, x (e a) (x (R (e a)) (x c β)) = x c (turned e x β R) - κ • x (R c) β := by
  have h1 : ∀ a, x (e a) (x (R (e a)) (x c β)) =
      x c (x (e a) (x (R (e a)) β)) + x (curv S (e a) c (R (e a))) β := fun a => by
    rw [hX.symm (R (e a)) c, ← sub_eq_iff_eq_add', hX.third]
  have h2 : ∑ a, x (curv S (e a) c (R (e a))) β = -(κ • x (R c) β) := by
    rw [← LinearMap.sum_apply, ← map_sum, hκ, map_neg, map_smul, LinearMap.neg_apply,
      LinearMap.smul_apply]
  have h3 : ∑ a, x c (x (e a) (x (R (e a)) β)) = x c (turned e x β R) := (map_sum (x c) _ _).symm
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib, h2, h3, sub_eq_add_neg]

/-- The products of the second derivatives with their copies turned by an involution. -/
theorem products {R : E →ₗ[ℝ] E} (hR : ∀ v, R (R v) = v) {κ : ℝ}
    (hκ : ∀ c, ∑ a, curv S (e a) c (R (e a)) = -(κ • R c)) :
    ∑ b, ∑ a, ⟪T (x (e a) (x (e b) β)), T (x (R (e a)) (x (R (e b)) β))⟫ =
      ‖T (turned e x β R)‖ ^ 2 + κ * ∑ b, ‖T (x (e b) β)‖ ^ 2 := by
  have h1 : ∀ b, ∑ a, ⟪T (x (e a) (x (e b) β)), T (x (R (e a)) (x (R (e b)) β))⟫ =
      ⟪T (x (e b) (x (R (e b)) β)), T (turned e x β R)⟫ + κ * ‖T (x (e b) β)‖ ^ 2 := fun b => by
    calc ∑ a, ⟪T (x (e a) (x (e b) β)), T (x (R (e a)) (x (R (e b)) β))⟫
        = -⟪T (x (e b) β), T (∑ a, x (e a) (x (R (e a)) (x (R (e b)) β)))⟫ := by
          rw [map_sum, inner_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun a _ => hX.skew _ _ _
      _ = ⟪T (x (e b) (x (R (e b)) β)), T (turned e x β R)⟫ + κ * ‖T (x (e b) β)‖ ^ 2 := by
          rw [hX.sum_third e hκ, hR, map_sub, map_smul, inner_sub_right, real_inner_smul_right,
            real_inner_self_eq_norm_sq, hX.symm (e b) (R (e b)), hX.skew (R (e b))]
          ring
  have h2 : ∑ b, ⟪T (x (e b) (x (R (e b)) β)), T (turned e x β R)⟫ =
      ‖T (turned e x β R)‖ ^ 2 := by
    rw [← sum_inner, ← map_sum, ← real_inner_self_eq_norm_sq]
    rfl
  rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_add_distrib, h2, ← Finset.mul_sum]

/-- **The gap, with the rest, for the three planes.** For the plane over an algebra of dimension `d`
the square of the Laplacian is `2 * d * (d - 2)` times the square of the gradient, plus a sum of
`d + 1` squares. -/
theorem gap_eq_dim (hS : IsNine S) {d : ℕ} (hd : 0 < d) (hι : Fintype.card ι = d + 1)
    (hα : Fintype.card α = 2 * d) :
    ‖T (turned e x β LinearMap.id)‖ ^ 2 =
      2 * (d : ℝ) * (d - 2) * ∑ a, ‖T (x (e a) β)‖ ^ 2 +
        ∑ i, ‖T (turned e x β (S i))‖ ^ 2 := by
  haveI : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have k1 : (3 * Fintype.card α - 3 - Fintype.card ι : ℝ) = 5 * d - 4 := by
    rw [hι, hα]
    push_cast
    ring
  have k2 : (Fintype.card α + Fintype.card ι - 5 : ℝ) = 3 * d - 4 := by
    rw [hι, hα]
    push_cast
    ring
  have h1 := hX.products e (R := LinearMap.id) (fun _ => rfl) (κ := 5 * d - 4) fun c =>
    (hS.sum_curv_self e c).trans (by rw [k1])
  have h2 := fun i => hX.products e (hS.sq i) (κ := 3 * d - 4) fun c =>
    (hS.sum_curv_turned e i c).trans (by rw [k2])
  obtain ⟨H, hH⟩ : ∃ H : E →ₗ[ℝ] E →ₗ[ℝ] F, ∀ u v, H u v = T (x u (x v β)) :=
    ⟨LinearMap.mk₂ ℝ (fun u v => T (x u (x v β)))
      (fun u u' v => by rw [map_add, LinearMap.add_apply, map_add])
      (fun c u v => by rw [map_smul, LinearMap.smul_apply, map_smul])
      (fun u v v' => by rw [map_add, LinearMap.add_apply, map_add, map_add])
      (fun c u v => by rw [map_smul, LinearMap.smul_apply, map_smul, map_smul]), fun _ _ => rfl⟩
  have h3 := hS.sum_turned e (H := H) fun u v => by rw [hH, hH, hX.symm]
  simp only [hH] at h3
  have h4 : ∀ R : E →ₗ[ℝ] E, ∑ a, T (x (e a) (x (R (e a)) β)) = T (turned e x β R) := fun R =>
    (map_sum T _ _).symm
  have h5 : ∑ a, T (x (e a) (x (e a) β)) = T (turned e x β LinearMap.id) := h4 LinearMap.id
  have h6 : ∑ i, ∑ b, ∑ a, ⟪T (x (e a) (x (e b) β)), T (x (S i (e a)) (x (S i (e b)) β))⟫ =
      ∑ i, ‖T (turned e x β (S i))‖ ^ 2 +
        ((d : ℝ) + 1) * ((3 * d - 4) * ∑ a, ‖T (x (e a) β)‖ ^ 2) := by
    refine (Finset.sum_congr rfl fun i _ => h2 i).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hι, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
  have h7 : ∑ b, ∑ a, ‖T (x (e a) (x (e b) β))‖ ^ 2 =
      ‖T (turned e x β LinearMap.id)‖ ^ 2 + (5 * d - 4) * ∑ a, ‖T (x (e a) β)‖ ^ 2 := by
    refine Eq.trans ?_ h1
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
      (real_inner_self_eq_norm_sq _).symm
  have h8 : ∑ i, ‖∑ a, T (x (e a) (x (S i (e a)) β))‖ ^ 2 = ∑ i, ‖T (turned e x β (S i))‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [h4 (S i)]
  rw [h6, h7, h8, h5] at h3
  linear_combination (-1 / 3 : ℝ) * h3

/-- **The gap of the Cayley hyperbolic plane, with the rest.** The case `d = 8`. -/
theorem gap_eq (hS : IsNine S) (hι : Fintype.card ι = 9) (hα : Fintype.card α = 16) :
    ‖T (turned e x β LinearMap.id)‖ ^ 2 =
      96 * ∑ a, ‖T (x (e a) β)‖ ^ 2 + ∑ i, ‖T (turned e x β (S i))‖ ^ 2 := by
  have h := hX.gap_eq_dim e hS (d := 8) (by norm_num) hι hα
  have k : 2 * ((8 : ℕ) : ℝ) * (((8 : ℕ) : ℝ) - 2) = 96 := by norm_num
  rwa [k] at h

/-- **The gap of the Cayley hyperbolic plane.** -/
theorem gap (hS : IsNine S) (hι : Fintype.card ι = 9) (hα : Fintype.card α = 16) :
    96 * ∑ a, ‖T (x (e a) β)‖ ^ 2 ≤ ‖T (turned e x β LinearMap.id)‖ ^ 2 := by
  rw [hX.gap_eq e hS hι hα]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end IsPlaneGapData

end QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan
