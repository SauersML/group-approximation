/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Lattice.Torsion
public import QuaternionicCayleyMERigidity.Taut.Lattice.Twist
public import QuaternionicCayleyMERigidity.Taut.Model.Boost

/-!
# Torsion-free cocompact lattices in `O(n,1)`, `U(n,1)` and `Sp(n,1)`

Let `A` be the ring of integers, of Gaussian integers, or of quaternions with integer coefficients, and
let `O = twist A` be the order of the pairs `(a + √2 b, a - √2 b)` in `K × K`. The diagonal form with
the coefficients `(√2, -1, ..., -1)` in the first factor and `(-√2, -1, ..., -1)` in the second one has
coefficients in `O`. In the first factor it is the hyperbolic form, up to the scaling of one
coordinate by `2 ^ (1/4)`; in the second factor it is definite.

The lattice consists of the matrices over `O` that preserve the form and are congruent to 1 modulo 3.

* It is cocompact by Godement's criterion (`godement_twist`).
* It is discrete, because the second factor of its elements is bounded.
* It has no torsion, because of the congruence (H. Minkowski, `three_smul_eq_zero_of_pow_eq_one`).

This construction of cocompact lattices from a form over a real quadratic field is due to A. Borel and
Harish-Chandra (Arithmetic subgroups of algebraic groups, Ann. of Math. 75, 1962) and to G. D. Mostow
and T. Tamagawa (On the compactness of arithmetically defined homogeneous spaces, Ann. of Math. 76,
1962).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open Topology
open scoped Matrix

namespace QuaternionicCayleyMERigidity.Lib.Taut

section Congruence

variable {R ι : Type*} [NormedRing R] [Fintype ι] [DecidableEq ι] {O : Subring R}
  {M N : Matrix ι ι R}

/-- All entries lie in `O`. -/
def Over (O : Subring R) (M : Matrix ι ι R) : Prop := ∀ i j, M i j ∈ O

/-- The matrix is congruent to `1` modulo 3 over `O`. -/
def CongrOne (O : Subring R) (M : Matrix ι ι R) : Prop :=
  ∃ a : Matrix ι ι R, Over O a ∧ M = 1 + (3 : ℤ) • a

theorem Over.one : Over O (1 : Matrix ι ι R) := by
  intro i j
  rw [Matrix.one_apply]
  split_ifs
  · exact O.one_mem
  · exact O.zero_mem

theorem Over.mul (hM : Over O M) (hN : Over O N) : Over O (M * N) := fun i j =>
  O.sum_mem fun k _ => O.mul_mem (hM i k) (hN k j)

theorem Over.add (hM : Over O M) (hN : Over O N) : Over O (M + N) := fun i j =>
  O.add_mem (hM i j) (hN i j)

theorem Over.neg (hM : Over O M) : Over O (-M) := fun i j => O.neg_mem (hM i j)

theorem Over.smul (hM : Over O M) (m : ℤ) : Over O (m • M) := fun i j => zsmul_mem (hM i j) m

theorem CongrOne.over (hM : CongrOne O M) : Over O M := by
  obtain ⟨a, ha, rfl⟩ := hM
  exact Over.one.add (ha.smul 3)

theorem CongrOne.one : CongrOne O (1 : Matrix ι ι R) :=
  ⟨0, fun _ _ => O.zero_mem, by rw [smul_zero, add_zero]⟩

theorem CongrOne.mul (hM : CongrOne O M) (hN : CongrOne O N) : CongrOne O (M * N) := by
  have hMO := hM.over
  obtain ⟨a, ha, haM⟩ := hM
  obtain ⟨b, hb, hbN⟩ := hN
  refine ⟨a + M * b, ha.add (hMO.mul hb), ?_⟩
  have h : M * ((3 : ℤ) • b) = (3 : ℤ) • (M * b) := mul_smul_comm _ _ _
  rw [smul_add, ← add_assoc, ← haM, hbN, mul_add, mul_one, h]

theorem CongrOne.of_mul_eq_one (hM : CongrOne O M) (hN : Over O N) (hNM : N * M = 1) :
    CongrOne O N := by
  obtain ⟨a, ha, haM⟩ := hM
  refine ⟨-(N * a), (hN.mul ha).neg, ?_⟩
  have h : N * ((3 : ℤ) • a) = (3 : ℤ) • (N * a) := mul_smul_comm _ _ _
  rw [haM, mul_add, mul_one, h] at hNM
  rw [smul_neg, ← sub_eq_add_neg]
  exact eq_sub_of_add_eq hNM

theorem congrOne_of_forall (h : ∀ i j, ∃ a ∈ O, M i j = (1 : Matrix ι ι R) i j + 3 • a) :
    CongrOne O M := by
  choose a ha haM using h
  refine ⟨Matrix.of a, ha, Matrix.ext fun i j => ?_⟩
  have h1 : 3 • a i j = (3 : ℤ) • a i j := by rw [← natCast_zsmul, Nat.cast_ofNat]
  rw [haM, h1]
  rfl

variable [StarRing R] {S T P Q : Matrix ι ι R}

theorem form_mul (hM : Mᴴ * S * M = S) (hN : Nᴴ * S * N = S) : (M * N)ᴴ * S * (M * N) = S := by
  rw [Matrix.conjTranspose_mul]
  calc Nᴴ * Mᴴ * S * (M * N) = Nᴴ * (Mᴴ * S * M) * N := by simp only [Matrix.mul_assoc]
    _ = S := by rw [hM, hN]

theorem form_of_mul_eq_one (hM : Mᴴ * S * M = S) (h : M * N = 1) : Nᴴ * S * N = S := by
  calc Nᴴ * S * N = Nᴴ * (Mᴴ * S * M) * N := by rw [hM]
    _ = Nᴴ * Mᴴ * S * (M * N) := by simp only [Matrix.mul_assoc]
    _ = S := by
      rw [← Matrix.conjTranspose_mul, h, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- Change of coordinates in a form. -/
theorem form_conj (hP : Pᴴ = P) (hQ : Qᴴ = Q) (h1 : Q * S * Q = T) (h2 : P * T * P = S)
    (hM : Mᴴ * T * M = T) : (Q * M * P)ᴴ * S * (Q * M * P) = S := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP, hQ]
  calc P * (Mᴴ * Q) * S * (Q * M * P) = P * (Mᴴ * (Q * S * Q) * M) * P := by
        simp only [Matrix.mul_assoc]
    _ = S := by rw [h1, hM, h2]

theorem conj_conj (h : Q * P = 1) (M : Matrix ι ι R) : Q * (P * M * Q) * P = M := by
  calc Q * (P * M * Q) * P = Q * P * M * (Q * P) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [h, Matrix.one_mul, Matrix.mul_one]

theorem conj_mul_conj (h : Q * P = 1) (M N : Matrix ι ι R) :
    P * M * Q * (P * N * Q) = P * (M * N) * Q := by
  calc P * M * Q * (P * N * Q) = P * (M * (Q * P) * N) * Q := by simp only [Matrix.mul_assoc]
    _ = P * (M * N) * Q := by rw [h, Matrix.mul_one]

end Congruence

section Scale

variable (K : Type*) [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  (n : ℕ)

/-- The diagonal matrix `(2 ^ (1/4), 1, ..., 1)`. -/
noncomputable def scale : Matrix (Fin (n + 1)) (Fin (n + 1)) K := realDiag K (headTail (√(√2)) 1)

/-- The inverse of `scale`. -/
noncomputable def unscale : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  realDiag K (headTail (√(√2))⁻¹ 1)

theorem sqrt_sqrt_two_ne_zero : √(√2) ≠ 0 :=
  (Real.sqrt_pos.2 (Real.sqrt_pos.2 two_pos)).ne'

theorem scale_mul_unscale : scale K n * unscale K n = 1 := by
  rw [scale, unscale, realDiag_mul, headTail_mul, mul_inv_cancel₀ sqrt_sqrt_two_ne_zero, one_mul,
    headTail_one, realDiag_one]

theorem unscale_mul_scale : unscale K n * scale K n = 1 := by
  rw [scale, unscale, realDiag_mul, headTail_mul, inv_mul_cancel₀ sqrt_sqrt_two_ne_zero, one_mul,
    headTail_one, realDiag_one]

theorem scale_form : scale K n * realDiag K (headTail 1 (-1)) * scale K n =
    realDiag K (headTail (√2) (-1)) := by
  have h1 : √(√2) * 1 * √(√2) = √2 := by rw [mul_one, Real.mul_self_sqrt (Real.sqrt_nonneg 2)]
  have h2 : (1 : ℝ) * -1 * 1 = -1 := by norm_num
  rw [scale, realDiag_mul, headTail_mul, realDiag_mul, headTail_mul, h1, h2]

theorem unscale_form : unscale K n * realDiag K (headTail (√2) (-1)) * unscale K n =
    realDiag K (headTail 1 (-1)) := by
  rw [← scale_form]
  calc unscale K n * (scale K n * realDiag K (headTail 1 (-1)) * scale K n) * unscale K n
      = unscale K n * scale K n * realDiag K (headTail 1 (-1)) * (scale K n * unscale K n) := by
        simp only [Matrix.mul_assoc]
    _ = realDiag K (headTail 1 (-1)) := by
      rw [unscale_mul_scale, scale_mul_unscale, Matrix.one_mul, Matrix.mul_one]

theorem conjTranspose_scale : (scale K n)ᴴ = scale K n := conjTranspose_realDiag _

theorem conjTranspose_unscale : (unscale K n)ᴴ = unscale K n := conjTranspose_realDiag _

variable {K n}

theorem unscale_mul_scale_apply_zero (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    (unscale K n * M * scale K n) 0 0 = M 0 0 := by
  rw [unscale, scale, realDiag, realDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, headTail_zero,
    headTail_zero, mul_smul_comm, mul_one, smul_mul_assoc, one_mul, smul_smul,
    mul_inv_cancel₀ sqrt_sqrt_two_ne_zero, one_smul]

theorem one_le_sqrt_two : 1 ≤ √2 := Real.one_le_sqrt.2 one_le_two

theorem sqrt_two_le_two : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩

theorem headTail_ne_zero (i : Fin (n + 1)) : (headTail (√2) (-1) : Fin (n + 1) → ℝ) i ≠ 0 := by
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [headTail_zero]
    exact (Real.sqrt_pos.2 two_pos).ne'
  · rw [headTail_succ]
    norm_num

theorem headTail_le (i : Fin (n + 1)) : (headTail (-√2) (-1) : Fin (n + 1) → ℝ) i ≤ -1 := by
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [headTail_zero]
    exact neg_le_neg one_le_sqrt_two
  · rw [headTail_succ]

theorem neg_headTail_le (i : Fin (n + 1)) :
    -(headTail (-√2) (-1) : Fin (n + 1) → ℝ) i ≤ 2 ^ 2 := by
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [headTail_zero, neg_neg]
    linarith [sqrt_two_le_two]
  · rw [headTail_succ]
    norm_num

theorem headTail_mem_twist (A : Subring K) (i : Fin (n + 1)) :
    ((headTail (√2) (-1) : Fin (n + 1) → ℝ) i • (1 : K),
      (headTail (-√2) (-1) : Fin (n + 1) → ℝ) i • (1 : K)) ∈ twist A := by
  refine Fin.cases ?_ (fun i => ?_) i
  · refine ⟨0, A.zero_mem, 1, A.one_mem, ?_⟩
    rw [headTail_zero, headTail_zero, zero_add, zero_sub, neg_smul]
  · refine ⟨-1, A.neg_mem A.one_mem, 0, A.zero_mem, ?_⟩
    rw [headTail_succ, headTail_succ, smul_zero, add_zero, sub_zero, neg_smul, one_smul]

end Scale

section Lattice

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]

variable (K) in
/-- The form over the order. -/
noncomputable def twistForm (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) (K × K) :=
  pair (realDiag K (headTail (√2) (-1))) (realDiag K (headTail (-√2) (-1)))

/-- The matrices over the order that preserve the form and are congruent to `1` modulo 3. -/
noncomputable def twistUnits (A : Subring K) (n : ℕ) :
    Subgroup (Matrix (Fin (n + 1)) (Fin (n + 1)) (K × K))ˣ where
  carrier := {u | CongrOne (twist A) u.1 ∧ Over (twist A) u⁻¹.1 ∧
    u.1ᴴ * twistForm K n * u.1 = twistForm K n}
  one_mem' := ⟨CongrOne.one, by
    rw [inv_one]
    exact Over.one, by
    rw [Units.val_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]⟩
  mul_mem' {u v} hu hv := ⟨hu.1.mul hv.1, by
    rw [mul_inv_rev]
    exact hv.2.1.mul hu.2.1, form_mul hu.2.2 hv.2.2⟩
  inv_mem' {u} hu := ⟨hu.1.of_mul_eq_one hu.2.1 (Units.inv_mul u), by
    rw [inv_inv]
    exact hu.1.over, form_of_mul_eq_one hu.2.2 (Units.mul_inv u)⟩

theorem mem_twistUnits {A : Subring K} {n : ℕ} {u : (Matrix (Fin (n + 1)) (Fin (n + 1)) (K × K))ˣ} :
    u ∈ twistUnits A n ↔ CongrOne (twist A) u.1 ∧ Over (twist A) u⁻¹.1 ∧
      u.1ᴴ * twistForm K n * u.1 = twistForm K n := Iff.rfl

/-- The lattice: the first factors of these matrices, after the scaling. -/
noncomputable def twistLattice (A : Subring K) (n : ℕ) : Subgroup (hypGroup K n) where
  carrier := {g | ∃ u ∈ twistUnits A n, unscale K n * g.1.1 * scale K n = fstM u.1}
  one_mem' := ⟨1, Subgroup.one_mem _, by
    change unscale K n * 1 * scale K n = fstM 1
    rw [Matrix.mul_one, unscale_mul_scale, fstM_one]⟩
  mul_mem' := by
    rintro g h ⟨u, hu, hgu⟩ ⟨v, hv, hhv⟩
    refine ⟨u * v, Subgroup.mul_mem _ hu hv, ?_⟩
    change unscale K n * (g.1.1 * h.1.1) * scale K n = fstM (u.1 * v.1)
    rw [fstM_mul, ← hgu, ← hhv, conj_mul_conj (scale_mul_unscale K n)]
  inv_mem' := by
    rintro g ⟨u, hu, hgu⟩
    refine ⟨u⁻¹, Subgroup.inv_mem _ hu, ?_⟩
    have h1 : fstM u.1 * fstM u⁻¹.1 = 1 := by rw [← fstM_mul, Units.mul_inv, fstM_one]
    have h2 : g⁻¹.1.1 * g.1.1 = 1 := Units.inv_mul g.1
    have h3 : unscale K n * g⁻¹.1.1 * scale K n * fstM u.1 = 1 := by
      rw [← hgu, conj_mul_conj (scale_mul_unscale K n), h2, Matrix.mul_one, unscale_mul_scale]
    calc unscale K n * g⁻¹.1.1 * scale K n
        = unscale K n * g⁻¹.1.1 * scale K n * (fstM u.1 * fstM u⁻¹.1) := by
          rw [h1, Matrix.mul_one]
      _ = fstM u⁻¹.1 := by rw [← Matrix.mul_assoc, h3, Matrix.one_mul]

theorem mem_twistLattice {A : Subring K} {n : ℕ} {g : hypGroup K n} :
    g ∈ twistLattice A n ↔ ∃ u ∈ twistUnits A n, unscale K n * g.1.1 * scale K n = fstM u.1 := Iff.rfl

variable {A : Subring K} {n : ℕ}

/-- A matrix over the order is determined by its first factor. -/
theorem eq_one_of_fstM_eq_one (hA : IsScalarOrder A)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) (K × K)} (hM : Over (twist A) M) (h : fstM M = 1) :
    M = 1 := by
  refine Matrix.ext fun i j => sub_eq_zero.1 (eq_zero_of_fst hA
    ((twist A).sub_mem (hM i j) (Over.one (O := twist A) i j)) ?_)
  have h1 : (M i j).1 = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i j := by
    rw [← h]
    rfl
  have h2 : ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (K × K)) i j).1 =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i j := by
    rw [← fstM_one]
    rfl
  rw [Prod.fst_sub, h1, h2, sub_self]

/-- **The lattice has no torsion.** -/
theorem eq_one_of_isOfFinOrder (hA : IsScalarOrder A) {g : hypGroup K n}
    (hg : g ∈ twistLattice A n) (hfin : IsOfFinOrder g) : g = 1 := by
  obtain ⟨m, hm, hgm⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  obtain ⟨u, hu, hgu⟩ := mem_twistLattice.1 hg
  have h1 : ∀ k : ℕ, unscale K n * (g ^ k).1.1 * scale K n = fstM (u ^ k).1 := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, pow_zero]
      change unscale K n * 1 * scale K n = fstM 1
      rw [Matrix.mul_one, unscale_mul_scale, fstM_one]
    | succ k ih =>
      rw [pow_succ, pow_succ]
      change unscale K n * ((g ^ k).1.1 * g.1.1) * scale K n = fstM ((u ^ k).1 * u.1)
      rw [fstM_mul, ← ih, ← hgu, conj_mul_conj (scale_mul_unscale K n)]
  have h2 : (u ^ m).1 = 1 := by
    refine eq_one_of_fstM_eq_one hA (mem_twistUnits.1 (Subgroup.pow_mem _ hu m)).1.over ?_
    rw [← h1, hgm]
    change unscale K n * 1 * scale K n = 1
    rw [Matrix.mul_one, unscale_mul_scale]
  -- the same equation in the ring of matrices over the order
  obtain ⟨a, ha, hau⟩ := (mem_twistUnits.1 hu).1
  let a' : Matrix (Fin (n + 1)) (Fin (n + 1)) (twist A) := Matrix.of fun i j => ⟨a i j, ha i j⟩
  let φ : Matrix (Fin (n + 1)) (Fin (n + 1)) (twist A) →+*
    Matrix (Fin (n + 1)) (Fin (n + 1)) (K × K) := (twist A).subtype.mapMatrix
  have hφ : Function.Injective φ := Matrix.map_injective Subtype.val_injective
  have hφa' : φ a' = a := rfl
  have hφa : φ (1 + (3 : ℤ) • a') = u.1 := by rw [map_add, map_one, map_zsmul, hφa', hau]
  have h3 : (1 + (3 : ℤ) • a') ^ m = 1 :=
    hφ (by rw [map_pow, hφa, map_one, ← Units.val_pow_eq_pow_val, h2])
  have htf : ∀ (k : ℤ) (x : Matrix (Fin (n + 1)) (Fin (n + 1)) (twist A)), k ≠ 0 → k • x = 0 →
      x = 0 := by
    intro k x hk hx
    refine Matrix.ext fun i j => Subtype.ext ?_
    have h4 : k • ((x i j : twist A) : K × K) = 0 :=
      congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) (twist A) => ((M i j : twist A) : K × K)) hx
    rw [← Int.cast_smul_eq_zsmul ℝ] at h4
    exact (smul_eq_zero.1 h4).resolve_left (Int.cast_ne_zero.2 hk)
  have hsep : ∀ x : Matrix (Fin (n + 1)) (Fin (n + 1)) (twist A),
      (∀ k : ℕ, ∃ y : Matrix (Fin (n + 1)) (Fin (n + 1)) (twist A), x = (3 : ℤ) ^ k • y) →
      x = 0 := by
    intro x hx
    refine Matrix.ext fun i j => Subtype.ext (eq_zero_of_forall_three_pow hA fun k => ?_)
    obtain ⟨y, hy⟩ := hx k
    exact ⟨y i j, (y i j).2, by rw [hy]; rfl⟩
  have h5 := three_smul_eq_zero_of_pow_eq_one htf hsep m hm a' h3
  have h6 : u.1 = 1 := by rw [← hφa, h5, add_zero, map_one]
  rw [h6, fstM_one] at hgu
  refine Subtype.ext (Units.ext ?_)
  change g.1.1 = 1
  rw [← conj_conj (scale_mul_unscale K n) g.1.1, hgu, Matrix.mul_one, scale_mul_unscale]

/-- **The lattice is discrete.** -/
theorem discreteTopology_twistLattice (hA : IsScalarOrder A) :
    DiscreteTopology (twistLattice A n) := by
  haveI : ProperSpace K := FiniteDimensional.proper_real K
  -- finitely many elements of the order in a ball
  have hF : (Metric.closedBall (0 : K × K) 2 ∩ (twist A : Set (K × K))).Finite := by
    haveI : DiscreteTopology (twist A).toAddSubgroup := discreteTopology_twist hA
    exact Metric.finite_isBounded_inter_isClosed ⟨discreteTopology_twist hA⟩
      Metric.isBounded_closedBall (AddSubgroup.isClosed_of_discreteTopology (U := (twist A).toAddSubgroup))
  have hF1 : {M : Fin (n + 1) → Fin (n + 1) → K × K | ∀ i, M i ∈ {f : Fin (n + 1) → K × K |
      ∀ j, f j ∈ Metric.closedBall (0 : K × K) 2 ∩ (twist A : Set (K × K))}}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => hF
  have hF2 : {M : Matrix (Fin (n + 1)) (Fin (n + 1)) (K × K) |
      ∀ i j, M i j ∈ Metric.closedBall (0 : K × K) 2 ∩ (twist A : Set (K × K))}.Finite := hF1
  -- the first factor
  let c : twistLattice A n → Matrix (Fin (n + 1)) (Fin (n + 1)) K := fun g =>
    unscale K n * g.1.1.1 * scale K n
  have hc : Continuous c :=
    (continuous_const.matrix_mul (Units.continuous_val.comp
      (continuous_subtypeVal.comp continuous_subtypeVal))).matrix_mul continuous_const
  have hinj : Function.Injective c := by
    intro g h hgh
    have h1 : unscale K n * g.1.1.1 * scale K n = unscale K n * h.1.1.1 * scale K n := hgh
    refine Subtype.ext (Subtype.ext (Units.ext ?_))
    rw [← conj_conj (scale_mul_unscale K n) g.1.1.1, h1, conj_conj (scale_mul_unscale K n)]
  have hc1 : c 1 = 1 := by
    change unscale K n * 1 * scale K n = 1
    rw [Matrix.mul_one, unscale_mul_scale]
  let U : Set (twistLattice A n) := {g | ∀ i j, ‖c g i j‖ < 2}
  have hU : IsOpen U := by
    have h1 : U = ⋂ i, ⋂ j, {g | ‖c g i j‖ < 2} := by
      ext g
      simp only [Set.mem_iInter]
      rfl
    rw [h1]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (hc.matrix_elem i j).norm continuous_const
  have hUf : U.Finite := by
    refine ((hF2.image fstM).preimage hinj.injOn).subset fun g hg => ?_
    obtain ⟨u, hu, hgu⟩ := mem_twistLattice.1 g.2
    obtain ⟨hu1, -, hu3⟩ := mem_twistUnits.1 hu
    have h2 : (sndM u.1)ᴴ * realDiag K (headTail (-√2) (-1)) * sndM u.1 =
        realDiag K (headTail (-√2) (-1)) := by
      have h3 := congrArg sndM hu3
      rw [sndM_mul, sndM_mul, sndM_conjTranspose] at h3
      exact h3
    refine ⟨u.1, fun i j => ⟨?_, hu1.over i j⟩, hgu.symm⟩
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le ?_ (norm_le_of_definite headTail_le neg_headTail_le zero_le_two h2 i j)
    have h4 : c g i j = (u.1 i j).1 := congrFun (congrFun hgu i) j
    rw [← h4]
    exact (hg i j).le
  have h1U : (1 : twistLattice A n) ∈ U := by
    intro i j
    rw [hc1, Matrix.one_apply]
    split_ifs
    · rw [norm_one]
      exact one_lt_two
    · rw [norm_zero]
      exact two_pos
  refine discreteTopology_of_isOpen_singleton_one ?_
  rw [← Set.sdiff_sdiff_cancel_left (Set.singleton_subset_iff.2 h1U)]
  exact hU.sdiff (hUf.subset Set.sdiff_subset).isClosed

/-- **The lattice is cocompact.** -/
theorem exists_isCompact_twistLattice (hA : IsScalarOrder A) :
    ∃ C : Set (Hyp K n), IsCompact C ∧ ∀ y, ∃ g ∈ twistLattice A n, g • y ∈ C := by
  obtain ⟨ρ, hρ⟩ := godement_twist (ι := Fin (n + 1)) hA headTail_ne_zero headTail_le
    (headTail_mem_twist A)
  refine ⟨Metric.closedBall 0 ρ, isCompact_closedBall 0 ρ, fun y => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : hypGroup K n, b = (boost y)⁻¹ := ⟨_, rfl⟩
  have hG : (pair (unscale K n * b.1.1 * scale K n) 1)ᴴ * twistForm K n *
      pair (unscale K n * b.1.1 * scale K n) 1 = twistForm K n := by
    rw [twistForm, conjTranspose_pair, pair_mul, pair_mul,
      form_conj (conjTranspose_scale K n) (conjTranspose_unscale K n) (unscale_form K n)
        (scale_form K n) ((mem_hypGroup_iff b.1).1 b.2),
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨γ, γ', h1, h2, h3, h4, h5, h6, h7⟩ := hρ _ hG
  have h8 : (fstM γ)ᴴ * realDiag K (headTail (√2) (-1)) * fstM γ =
      realDiag K (headTail (√2) (-1)) := by
    have h := congrArg fstM h5
    rw [fstM_mul, fstM_mul, fstM_conjTranspose] at h
    exact h
  have h9 : ∀ α β : Matrix (Fin (n + 1)) (Fin (n + 1)) (K × K), α * β = 1 →
      scale K n * fstM α * unscale K n * (scale K n * fstM β * unscale K n) = 1 := by
    intro α β h
    rw [conj_mul_conj (unscale_mul_scale K n), ← fstM_mul, h, fstM_one, Matrix.mul_one,
      scale_mul_unscale]
  let h : hypGroup K n := ⟨⟨scale K n * fstM γ * unscale K n, scale K n * fstM γ' * unscale K n,
    h9 γ γ' h3, h9 γ' γ h4⟩, (mem_hypGroup_iff _).2 (form_conj (conjTranspose_unscale K n)
      (conjTranspose_scale K n) (scale_form K n) (unscale_form K n) h8)⟩
  have hh : unscale K n * h.1.1 * scale K n = fstM γ := conj_conj (unscale_mul_scale K n) _
  have hmem : h ∈ twistLattice A n :=
    mem_twistLattice.2 ⟨⟨γ, γ', h3, h4⟩, mem_twistUnits.2 ⟨congrOne_of_forall h6, h2, h5⟩, hh⟩
  refine ⟨h⁻¹, Subgroup.inv_mem _ hmem, ?_⟩
  have h10 : ‖(b * h).1.1 0 0‖ ≤ ρ := by
    have h11 : unscale K n * (b * h).1.1 * scale K n =
        fstM (pair (unscale K n * b.1.1 * scale K n) 1 * γ) := by
      rw [fstM_mul, ← hh]
      exact (conj_mul_conj (scale_mul_unscale K n) _ _).symm
    calc ‖(b * h).1.1 0 0‖ = ‖(unscale K n * (b * h).1.1 * scale K n) 0 0‖ :=
          congrArg norm (unscale_mul_scale_apply_zero (b * h).1.1).symm
      _ = ‖(fstM (pair (unscale K n * b.1.1 * scale K n) 1 * γ)) 0 0‖ :=
          congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) K => ‖M 0 0‖) h11
      _ ≤ ρ := (norm_fst_le ((pair (unscale K n * b.1.1 * scale K n) 1 * γ) 0 0)).trans (h7 0 0)
  have h12 : h⁻¹ • y = (b * h)⁻¹ • (0 : Hyp K n) := by
    rw [mul_inv_rev, mul_smul, hb, inv_inv, boost_smul_zero]
  have h13 := norm_entry_zero_zero (b * h)⁻¹
  rw [norm_inv_zero_zero] at h13
  rw [h12, Metric.mem_closedBall, dist_comm]
  calc dist 0 ((b * h)⁻¹ • (0 : Hyp K n))
      ≤ Real.sinh (dist 0 ((b * h)⁻¹ • (0 : Hyp K n))) := Real.self_le_sinh_iff.2 dist_nonneg
    _ ≤ Real.cosh (dist 0 ((b * h)⁻¹ • (0 : Hyp K n))) := (Real.sinh_lt_cosh _).le
    _ ≤ ρ := by
      rw [← h13]
      exact h10

/-- An order in `K` gives a torsion-free cocompact lattice. -/
theorem existsUniformLattice_of_order (hA : IsScalarOrder A) (n : ℕ) : ExistsUniformLattice K n :=
  ⟨twistLattice A n, discreteTopology_twistLattice hA,
    fun _ hg hfin => eq_one_of_isOfFinOrder hA hg hfin, exists_isCompact_twistLattice hA⟩

end Lattice

section Orders

theorem int_eq_zero_of_sq_lt {m : ℤ} (h : (m : ℝ) ^ 2 < 1) : m = 0 := by
  have h1 : m ^ 2 < 0 + 1 := by
    rw [zero_add]
    exact_mod_cast h
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (Int.lt_add_one_iff.1 h1) (sq_nonneg m))

theorem discreteTopology_of_gap {R : Type*} [NormedRing R] {O : Subring R}
    (h : ∀ a ∈ O, ‖a‖ < 1 → a = 0) : DiscreteTopology O := by
  refine DiscreteTopology.of_forall_le_norm one_pos fun x hx => ?_
  by_contra hlt
  exact hx (Subtype.ext (h x x.2 (not_le.1 hlt)))

/-- The Gaussian integers. -/
def gaussInt : Subring ℂ where
  carrier := {z | (∃ a : ℤ, z.re = a) ∧ ∃ b : ℤ, z.im = b}
  one_mem' := ⟨⟨1, by rw [Complex.one_re, Int.cast_one]⟩, ⟨0, by rw [Complex.one_im, Int.cast_zero]⟩⟩
  zero_mem' :=
    ⟨⟨0, by rw [Complex.zero_re, Int.cast_zero]⟩, ⟨0, by rw [Complex.zero_im, Int.cast_zero]⟩⟩
  add_mem' := by
    rintro x y ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩
    exact ⟨⟨a + a', by rw [Complex.add_re, ha, ha', Int.cast_add]⟩,
      ⟨b + b', by rw [Complex.add_im, hb, hb', Int.cast_add]⟩⟩
  neg_mem' := by
    rintro x ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨-a, by rw [Complex.neg_re, ha, Int.cast_neg]⟩,
      ⟨-b, by rw [Complex.neg_im, hb, Int.cast_neg]⟩⟩
  mul_mem' := by
    rintro x y ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩
    refine ⟨⟨a * a' - b * b', ?_⟩, ⟨a * b' + b * a', ?_⟩⟩
    · push_cast
      rw [Complex.mul_re, ha, hb, ha', hb']
    · push_cast
      rw [Complex.mul_im, ha, hb, ha', hb']

theorem isScalarOrder_gaussInt : IsScalarOrder gaussInt where
  discrete := by
    refine discreteTopology_of_gap ?_
    rintro z ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hz
    have h1 : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    have h2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    rw [ha, hb] at h1
    have h3 : a = 0 := int_eq_zero_of_sq_lt (by nlinarith [mul_self_nonneg (b : ℝ)])
    have h4 : b = 0 := int_eq_zero_of_sq_lt (by nlinarith [mul_self_nonneg (a : ℝ)])
    refine Complex.ext ?_ ?_
    · rw [ha, h3, Int.cast_zero, Complex.zero_re]
    · rw [hb, h4, Int.cast_zero, Complex.zero_im]
  span_eq_top := by
    rw [eq_top_iff]
    intro z _
    have h1 : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      refine Complex.ext ?_ ?_ <;> simp
    rw [h1]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span gaussInt.one_mem))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, ?_⟩, ⟨1, ?_⟩⟩))
    · rw [Complex.I_re, Int.cast_zero]
    · rw [Complex.I_im, Int.cast_one]
  star_mem := by
    rintro z ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, ?_⟩, ⟨-b, ?_⟩⟩
    · rw [Complex.star_def, Complex.conj_re, ha]
    · rw [Complex.star_def, Complex.conj_im, hb, Int.cast_neg]
  real_mem := by
    rintro r ⟨⟨a, ha⟩, -⟩
    refine ⟨a, ?_⟩
    rwa [Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one] at ha

/-- The integers, as real numbers. -/
theorem isScalarOrder_int : IsScalarOrder (Int.castRingHom ℝ).range where
  discrete := by
    refine discreteTopology_of_gap ?_
    rintro _ ⟨a, rfl⟩ ha
    have h1 : ‖((a : ℤ) : ℝ)‖ < 1 := ha
    have h2 : (a : ℝ) ^ 2 < 1 := by
      rw [← sq_abs, ← Real.norm_eq_abs]
      nlinarith [norm_nonneg (a : ℝ)]
    rw [int_eq_zero_of_sq_lt h2, map_zero]
  span_eq_top := by
    rw [eq_top_iff]
    intro x _
    have h1 : x = x • (1 : ℝ) := by rw [smul_eq_mul, mul_one]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Subring.one_mem _))
  star_mem a ha := by rwa [star_trivial]
  real_mem r hr := by
    obtain ⟨a, ha⟩ := hr
    refine ⟨a, ?_⟩
    rw [smul_eq_mul, mul_one] at ha
    exact ha.symm

open scoped Quaternion

/-- The quaternions with integer coefficients. -/
def quatInt : Subring ℍ[ℝ] where
  carrier := {q | (∃ a : ℤ, q.re = a) ∧ (∃ b : ℤ, q.imI = b) ∧ (∃ c : ℤ, q.imJ = c) ∧
    ∃ d : ℤ, q.imK = d}
  one_mem' := ⟨⟨1, by rw [Quaternion.re_one, Int.cast_one]⟩,
    ⟨0, by rw [Quaternion.imI_one, Int.cast_zero]⟩, ⟨0, by rw [Quaternion.imJ_one, Int.cast_zero]⟩,
    ⟨0, by rw [Quaternion.imK_one, Int.cast_zero]⟩⟩
  zero_mem' := ⟨⟨0, by rw [Quaternion.re_zero, Int.cast_zero]⟩,
    ⟨0, by rw [Quaternion.imI_zero, Int.cast_zero]⟩,
    ⟨0, by rw [Quaternion.imJ_zero, Int.cast_zero]⟩,
    ⟨0, by rw [Quaternion.imK_zero, Int.cast_zero]⟩⟩
  add_mem' := by
    rintro x y ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩, ⟨d', hd'⟩⟩
    exact ⟨⟨a + a', by rw [Quaternion.re_add, ha, ha', Int.cast_add]⟩,
      ⟨b + b', by rw [Quaternion.imI_add, hb, hb', Int.cast_add]⟩,
      ⟨c + c', by rw [Quaternion.imJ_add, hc, hc', Int.cast_add]⟩,
      ⟨d + d', by rw [Quaternion.imK_add, hd, hd', Int.cast_add]⟩⟩
  neg_mem' := by
    rintro x ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
    exact ⟨⟨-a, by rw [Quaternion.re_neg, ha, Int.cast_neg]⟩,
      ⟨-b, by rw [Quaternion.imI_neg, hb, Int.cast_neg]⟩,
      ⟨-c, by rw [Quaternion.imJ_neg, hc, Int.cast_neg]⟩,
      ⟨-d, by rw [Quaternion.imK_neg, hd, Int.cast_neg]⟩⟩
  mul_mem' := by
    rintro x y ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩, ⟨d', hd'⟩⟩
    refine ⟨⟨a * a' - b * b' - c * c' - d * d', ?_⟩, ⟨a * b' + b * a' + c * d' - d * c', ?_⟩,
      ⟨a * c' - b * d' + c * a' + d * b', ?_⟩, ⟨a * d' + b * c' - c * b' + d * a', ?_⟩⟩
    · push_cast
      rw [Quaternion.re_mul, ha, hb, hc, hd, ha', hb', hc', hd']
    · push_cast
      rw [Quaternion.imI_mul, ha, hb, hc, hd, ha', hb', hc', hd']
    · push_cast
      rw [Quaternion.imJ_mul, ha, hb, hc, hd, ha', hb', hc', hd']
    · push_cast
      rw [Quaternion.imK_mul, ha, hb, hc, hd, ha', hb', hc', hd']

theorem isScalarOrder_quatInt : IsScalarOrder quatInt where
  discrete := by
    refine discreteTopology_of_gap ?_
    rintro q ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ hq
    have h1 : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = ‖q‖ * ‖q‖ := by
      rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    have h2 : ‖q‖ * ‖q‖ < 1 := by nlinarith [norm_nonneg q]
    rw [ha, hb, hc, hd] at h1
    have ha2 := sq_nonneg (a : ℝ)
    have hb2 := sq_nonneg (b : ℝ)
    have hc2 := sq_nonneg (c : ℝ)
    have hd2 := sq_nonneg (d : ℝ)
    have h3 : a = 0 := int_eq_zero_of_sq_lt (by linarith)
    have h4 : b = 0 := int_eq_zero_of_sq_lt (by linarith)
    have h5 : c = 0 := int_eq_zero_of_sq_lt (by linarith)
    have h6 : d = 0 := int_eq_zero_of_sq_lt (by linarith)
    apply Quaternion.ext
    · rw [ha, h3, Int.cast_zero, Quaternion.re_zero]
    · rw [hb, h4, Int.cast_zero, Quaternion.imI_zero]
    · rw [hc, h5, Int.cast_zero, Quaternion.imJ_zero]
    · rw [hd, h6, Int.cast_zero, Quaternion.imK_zero]
  span_eq_top := by
    rw [eq_top_iff]
    intro q _
    have h1 : q = q.re • (⟨1, 0, 0, 0⟩ : ℍ[ℝ]) + q.imI • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) +
        q.imJ • (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) + q.imK • (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) := by
      ext <;> simp
    have h0 : (0 : ℝ) = ((0 : ℤ) : ℝ) := Int.cast_zero.symm
    have h2 : (1 : ℝ) = ((1 : ℤ) : ℝ) := Int.cast_one.symm
    rw [h1]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    · exact ⟨⟨1, h2⟩, ⟨0, h0⟩, ⟨0, h0⟩, ⟨0, h0⟩⟩
    · exact ⟨⟨0, h0⟩, ⟨1, h2⟩, ⟨0, h0⟩, ⟨0, h0⟩⟩
    · exact ⟨⟨0, h0⟩, ⟨0, h0⟩, ⟨1, h2⟩, ⟨0, h0⟩⟩
    · exact ⟨⟨0, h0⟩, ⟨0, h0⟩, ⟨0, h0⟩, ⟨1, h2⟩⟩
  star_mem := by
    rintro q ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
    exact ⟨⟨a, by rw [Quaternion.re_star, ha]⟩,
      ⟨-b, by rw [Quaternion.imI_star, hb, Int.cast_neg]⟩,
      ⟨-c, by rw [Quaternion.imJ_star, hc, Int.cast_neg]⟩,
      ⟨-d, by rw [Quaternion.imK_star, hd, Int.cast_neg]⟩⟩
  real_mem := by
    rintro r ⟨⟨a, ha⟩, -⟩
    refine ⟨a, ?_⟩
    rwa [Quaternion.re_smul, Quaternion.re_one, smul_eq_mul, mul_one] at ha

end Orders

/-- There is a torsion-free cocompact lattice in `O(n,1)`. -/
theorem existsUniformLattice_real (n : ℕ) : ExistsUniformLattice ℝ n :=
  existsUniformLattice_of_order isScalarOrder_int n

/-- There is a torsion-free cocompact lattice in `U(n,1)`. -/
theorem existsUniformLattice_complex (n : ℕ) : ExistsUniformLattice ℂ n :=
  existsUniformLattice_of_order isScalarOrder_gaussInt n

/-- There is a torsion-free cocompact lattice in `Sp(n,1)`. -/
theorem existsUniformLattice_quaternion (n : ℕ) : ExistsUniformLattice (Quaternion ℝ) n :=
  existsUniformLattice_of_order isScalarOrder_quatInt n

end QuaternionicCayleyMERigidity.Lib.Taut
