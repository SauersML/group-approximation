/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Lattice.Example

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Cocompact lattices that keep a quadratic, a linear and a trilinear form

`godement_twist` gives matrices over the order `ℤ[√2]` that keep a diagonal quadratic form. Here a
linear form and a trilinear form are kept too. Let `s, τ, P` be the three forms in the first factor
and `t, τ', P` those in the second factor, where `t` is negative definite.

* `Datum.lattice` is the group of the matrices over the order that keep all forms in both factors
  and are congruent to 1 modulo 3.
* `Datum.finite_setOf_norm_le`: only finitely many elements have a bounded first factor.
* `Datum.eq_one_of_pow_eq_one`: there is no torsion.
* `Datum.exists_bound`: every matrix `g` that keeps the forms of the first factor can be moved into
  a fixed bounded set by an element of the lattice.

For the last statement let `u` be the matrix from `godement_twist`; it keeps the quadratic form. The
values of `τ` and `P` on the columns of `u` are those on the columns of `g u`, since `g` keeps `τ`
and `P`. So they are bounded, and they lie in the order. Hence there are only finitely many tables
of such values. If `u` and `u₀` have the same table, then `u u₀⁻¹` keeps `τ` and `P` as well.
-/

open Topology
open scoped Matrix

@[expose] public section

namespace QuaternionicCayleyMERigidity.Lib.Taut.Tensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Expansion in coordinates -/

theorem eq_sum_single (x : ι → ℝ) : x = ∑ i, x i • Pi.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

theorem apply_eq_sum (f : (ι → ℝ) →ₗ[ℝ] ℝ) (x : ι → ℝ) : f x = ∑ i, x i * f (Pi.single i 1) := by
  conv_lhs => rw [eq_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]

/-- The trilinear forms. -/
abbrev Tri (ι : Type*) := (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ

theorem tri_apply_eq_sum (P : Tri ι) (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (x y z : ι → ℝ) :
    P (L x) (L y) (L z) = ∑ i, x i * ∑ j, y j * ∑ k, z k *
      P (L (Pi.single i 1)) (L (Pi.single j 1)) (L (Pi.single k 1)) := by
  have h1 : P (L x) (L y) (L z) = ∑ i, x i * P (L (Pi.single i 1)) (L y) (L z) :=
    apply_eq_sum (((P.flip (L y)).flip (L z)) ∘ₗ L) x
  have h2 : ∀ i, P (L (Pi.single i 1)) (L y) (L z) =
      ∑ j, y j * P (L (Pi.single i 1)) (L (Pi.single j 1)) (L z) := fun i =>
    apply_eq_sum (((P (L (Pi.single i 1))).flip (L z)) ∘ₗ L) y
  have h3 : ∀ i j, P (L (Pi.single i 1)) (L (Pi.single j 1)) (L z) =
      ∑ k, z k * P (L (Pi.single i 1)) (L (Pi.single j 1)) (L (Pi.single k 1)) := fun i j =>
    apply_eq_sum ((P (L (Pi.single i 1)) (L (Pi.single j 1))) ∘ₗ L) z
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h2]
  refine congrArg (x i * ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [h3]

theorem tri_eq_sum (P : Tri ι) (x y z : ι → ℝ) : P x y z = ∑ i, x i * ∑ j, y j * ∑ k, z k *
    P (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) :=
  tri_apply_eq_sum P LinearMap.id x y z

theorem abs_sum_mul_le {x f C : ι → ℝ} {ρ : ℝ} (hx : ∀ i, |x i| ≤ ρ) (hf : ∀ i, |f i| ≤ C i) :
    |∑ i, x i * f i| ≤ ∑ i, ρ * C i := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hx i) (hf i) (abs_nonneg _) ((abs_nonneg _).trans (hx i))

/-! ### Matrices that keep the forms -/

/-- The matrix keeps the diagonal form `s`, the linear form `τ` and the trilinear form `P`. -/
structure Keeps (s : ι → ℝ) (τ : (ι → ℝ) →ₗ[ℝ] ℝ) (P : Tri ι) (M : Matrix ι ι ℝ) : Prop where
  form : ∀ x y, ∑ i, s i * ((M *ᵥ x) i * (M *ᵥ y) i) = ∑ i, s i * (x i * y i)
  lin : ∀ x, τ (M *ᵥ x) = τ x
  tri : ∀ x y z, P (M *ᵥ x) (M *ᵥ y) (M *ᵥ z) = P x y z

section Keeps

variable {s : ι → ℝ} {τ : (ι → ℝ) →ₗ[ℝ] ℝ} {P : Tri ι} {M N : Matrix ι ι ℝ}

theorem Keeps.one : Keeps s τ P 1 where
  form x y := by rw [Matrix.one_mulVec, Matrix.one_mulVec]
  lin x := by rw [Matrix.one_mulVec]
  tri x y z := by rw [Matrix.one_mulVec, Matrix.one_mulVec, Matrix.one_mulVec]

theorem Keeps.mul (hM : Keeps s τ P M) (hN : Keeps s τ P N) : Keeps s τ P (M * N) where
  form x y := by
    rw [← Matrix.mulVec_mulVec x M N, ← Matrix.mulVec_mulVec y M N, hM.form, hN.form]
  lin x := by rw [← Matrix.mulVec_mulVec x M N, hM.lin, hN.lin]
  tri x y z := by
    rw [← Matrix.mulVec_mulVec x M N, ← Matrix.mulVec_mulVec y M N, ← Matrix.mulVec_mulVec z M N,
      hM.tri, hN.tri]

theorem mulVec_of_mul_eq_one (h : M * N = 1) (x : ι → ℝ) : M *ᵥ N *ᵥ x = x := by
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

theorem Keeps.of_mul_eq_one (hM : Keeps s τ P M) (h : M * N = 1) : Keeps s τ P N where
  form x y := by
    have h1 := hM.form (N *ᵥ x) (N *ᵥ y)
    rw [mulVec_of_mul_eq_one h, mulVec_of_mul_eq_one h] at h1
    exact h1.symm
  lin x := by
    have h1 := hM.lin (N *ᵥ x)
    rw [mulVec_of_mul_eq_one h] at h1
    exact h1.symm
  tri x y z := by
    have h1 := hM.tri (N *ᵥ x) (N *ᵥ y) (N *ᵥ z)
    rw [mulVec_of_mul_eq_one h, mulVec_of_mul_eq_one h, mulVec_of_mul_eq_one h] at h1
    exact h1.symm

theorem hform_eq_sum (s x y : ι → ℝ) : hform (realDiag ℝ s) x y = ∑ i, s i * (x i * y i) := by
  rw [hform_realDiag]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_trivial, smul_eq_mul]

/-- The diagonal form is kept, in terms of matrices. -/
theorem form_iff : Mᴴ * realDiag ℝ s * M = realDiag ℝ s ↔
    ∀ x y, ∑ i, s i * ((M *ᵥ x) i * (M *ᵥ y) i) = ∑ i, s i * (x i * y i) := by
  constructor
  · intro h x y
    rw [← hform_eq_sum s (M *ᵥ x) (M *ᵥ y), ← hform_eq_sum s x y, hform_mulVec_mulVec, h]
    rfl
  · intro h
    ext i j
    have h1 := h (Pi.single i 1) (Pi.single j 1)
    rw [← hform_eq_sum s (M *ᵥ Pi.single i 1) (M *ᵥ Pi.single j 1),
      ← hform_eq_sum s (Pi.single i 1) (Pi.single j 1), hform_mulVec_mulVec,
      star_single_dotProduct_mulVec, hform, star_single_dotProduct_mulVec] at h1
    exact h1

end Keeps

/-! ### The order -/

/-- The integers in the real numbers. -/
abbrev intSub : Subring ℝ := (Int.castRingHom ℝ).range

/-- The order `ℤ[√2]` in `ℝ × ℝ`. -/
noncomputable abbrev ord : Subring (ℝ × ℝ) := twist intSub

theorem intCast_mem (n : ℤ) : (n : ℝ) ∈ intSub := ⟨n, rfl⟩

theorem pair_mem_ord (m n : ℤ) : ((m : ℝ) + √2 * n, (m : ℝ) - √2 * n) ∈ ord :=
  ⟨m, intCast_mem m, n, intCast_mem n, rfl⟩

theorem int_mem_ord (m : ℤ) : ((m : ℝ), (m : ℝ)) ∈ ord := by
  have h := pair_mem_ord m 0
  rwa [Int.cast_zero, mul_zero, add_zero, sub_zero] at h

theorem finite_closedBall_inter_ord (r : ℝ) :
    (Metric.closedBall (0 : ℝ × ℝ) r ∩ (ord : Set (ℝ × ℝ))).Finite := by
  haveI : DiscreteTopology ord.toAddSubgroup := discreteTopology_twist isScalarOrder_int
  exact Metric.finite_isBounded_inter_isClosed ⟨discreteTopology_twist isScalarOrder_int⟩
    Metric.isBounded_closedBall (AddSubgroup.isClosed_of_discreteTopology (U := ord.toAddSubgroup))

theorem sndM_one : sndM (1 : Matrix ι ι (ℝ × ℝ)) = 1 := by
  ext i j
  change ((1 : Matrix ι ι (ℝ × ℝ)) i j).2 = _
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> rfl

/-! ### The data and the lattice -/

variable (ι) in
/-- The forms: `s, τ, P` in the first factor, `t, τ', P` in the second one, where `t` is negative
definite. The coefficients lie in the order. -/
structure Datum where
  /-- the quadratic form in the first factor -/
  s : ι → ℝ
  /-- the quadratic form in the second factor -/
  t : ι → ℝ
  /-- the linear form in the first factor -/
  τ : (ι → ℝ) →ₗ[ℝ] ℝ
  /-- the linear form in the second factor -/
  τ' : (ι → ℝ) →ₗ[ℝ] ℝ
  /-- the trilinear form -/
  P : Tri ι
  s_ne_zero : ∀ i, s i ≠ 0
  t_le : ∀ i, t i ≤ -1
  st_mem : ∀ i, (s i, t i) ∈ ord
  lin_mem : ∀ i, (τ (Pi.single i 1), τ' (Pi.single i 1)) ∈ ord
  tri_mem : ∀ i j k, ∃ n : ℤ, P (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) = n

namespace Datum

variable (D : Datum ι)

/-- The matrices over the order that keep all forms and are congruent to 1 modulo 3. -/
noncomputable def lattice : Subgroup (Matrix ι ι (ℝ × ℝ))ˣ where
  carrier := {u | CongrOne ord u.1 ∧ Over ord u⁻¹.1 ∧ Keeps D.s D.τ D.P (fstM u.1) ∧
    Keeps D.t D.τ' D.P (sndM u.1)}
  one_mem' := by
    refine ⟨CongrOne.one, ?_, ?_, ?_⟩
    · rw [inv_one]
      exact Over.one
    · rw [Units.val_one, fstM_one]
      exact Keeps.one
    · rw [Units.val_one, sndM_one]
      exact Keeps.one
  mul_mem' := by
    rintro u v ⟨hu1, hu2, hu3, hu4⟩ ⟨hv1, hv2, hv3, hv4⟩
    refine ⟨hu1.mul hv1, ?_, ?_, ?_⟩
    · rw [mul_inv_rev]
      exact hv2.mul hu2
    · rw [Units.val_mul, fstM_mul]
      exact hu3.mul hv3
    · rw [Units.val_mul, sndM_mul]
      exact hu4.mul hv4
  inv_mem' := by
    rintro u ⟨hu1, hu2, hu3, hu4⟩
    refine ⟨hu1.of_mul_eq_one hu2 (Units.inv_mul u), ?_, hu3.of_mul_eq_one ?_,
      hu4.of_mul_eq_one ?_⟩
    · rw [inv_inv]
      exact hu1.over
    · rw [← fstM_mul, Units.mul_inv, fstM_one]
    · rw [← sndM_mul, Units.mul_inv, sndM_one]

variable {D}

theorem mem_lattice {u : (Matrix ι ι (ℝ × ℝ))ˣ} : u ∈ D.lattice ↔ CongrOne ord u.1 ∧
    Over ord u⁻¹.1 ∧ Keeps D.s D.τ D.P (fstM u.1) ∧ Keeps D.t D.τ' D.P (sndM u.1) := Iff.rfl

variable (D) in
/-- **The lattice is discrete**: only finitely many elements have a bounded first factor. -/
theorem finite_setOf_norm_le (ρ : ℝ) :
    {u : D.lattice | ∀ i j, ‖(u.1.1 i j).1‖ ≤ ρ}.Finite := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 + ∑ i, |D.t i| := ⟨_, rfl⟩
  have hc1 : 1 ≤ c := by
    rw [hc]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have hct : ∀ i, -D.t i ≤ c ^ 2 := fun i => by
    have h1 : |D.t i| ≤ ∑ i, |D.t i| :=
      Finset.single_le_sum (f := fun i => |D.t i|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := neg_le_abs (D.t i)
    have h3 : c ≤ c ^ 2 := by nlinarith
    linarith
  have hF := finite_closedBall_inter_ord (max ρ c)
  have hF1 : {M : ι → ι → ℝ × ℝ | ∀ i, M i ∈ {f : ι → ℝ × ℝ |
      ∀ j, f j ∈ Metric.closedBall (0 : ℝ × ℝ) (max ρ c) ∩ (ord : Set (ℝ × ℝ))}}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => hF
  have hF2 : {M : Matrix ι ι (ℝ × ℝ) | ∀ i j, M i j ∈
      Metric.closedBall (0 : ℝ × ℝ) (max ρ c) ∩ (ord : Set (ℝ × ℝ))}.Finite := hF1
  have hinj : Function.Injective fun u : D.lattice => u.1.1 := fun u v h =>
    Subtype.ext (Units.ext h)
  refine (hF2.preimage hinj.injOn).subset fun u hu => ?_
  obtain ⟨hu1, -, -, hu4⟩ := mem_lattice.1 u.2
  refine fun i j => ⟨?_, hu1.over i j⟩
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le ((hu i j).trans (le_max_left _ _))
    ((norm_le_of_definite D.t_le hct (zero_le_one.trans hc1) (form_iff.2 hu4.form) i j).trans
      (le_max_right _ _))

/-- **The lattice has no torsion.** -/
theorem eq_one_of_pow_eq_one {u : D.lattice} {m : ℕ} (hm : 0 < m) (h : u ^ m = 1) : u = 1 := by
  obtain ⟨⟨a, ha, hau⟩, -, -, -⟩ := mem_lattice.1 u.2
  -- the equation in the ring of matrices over the order
  let a' : Matrix ι ι ord := Matrix.of fun i j => ⟨a i j, ha i j⟩
  let φ : Matrix ι ι ord →+* Matrix ι ι (ℝ × ℝ) := ord.subtype.mapMatrix
  have hφ : Function.Injective φ := Matrix.map_injective Subtype.val_injective
  have hφa' : φ a' = a := rfl
  have hφa : φ (1 + (3 : ℤ) • a') = u.1.1 := by rw [map_add, map_one, map_zsmul, hφa', hau]
  have h2 : u.1.1 ^ m = 1 :=
    calc u.1.1 ^ m = (u ^ m).1.1 := by rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val]
      _ = (1 : D.lattice).1.1 := by rw [h]
      _ = 1 := rfl
  have h3 : (1 + (3 : ℤ) • a') ^ m = 1 := hφ (by rw [map_pow, hφa, map_one, h2])
  have htf : ∀ (k : ℤ) (x : Matrix ι ι ord), k ≠ 0 → k • x = 0 → x = 0 := by
    intro k x hk hx
    refine Matrix.ext fun i j => Subtype.ext ?_
    have h4 : k • ((x i j : ord) : ℝ × ℝ) = 0 :=
      congrArg (fun M : Matrix ι ι ord => ((M i j : ord) : ℝ × ℝ)) hx
    rw [← Int.cast_smul_eq_zsmul ℝ] at h4
    exact (smul_eq_zero.1 h4).resolve_left (Int.cast_ne_zero.2 hk)
  have hsep : ∀ x : Matrix ι ι ord,
      (∀ k : ℕ, ∃ y : Matrix ι ι ord, x = (3 : ℤ) ^ k • y) → x = 0 := by
    intro x hx
    refine Matrix.ext fun i j => Subtype.ext
      (eq_zero_of_forall_three_pow isScalarOrder_int fun k => ?_)
    obtain ⟨y, hy⟩ := hx k
    exact ⟨y i j, (y i j).2, by rw [hy]; rfl⟩
  have h5 := three_smul_eq_zero_of_pow_eq_one htf hsep m hm a' h3
  refine Subtype.ext (Units.ext ?_)
  change u.1.1 = 1
  rw [← hφa, h5, add_zero, map_one]

/-! ### Tables -/

variable (D) in
/-- The values of the linear and the trilinear form on the columns of a matrix. -/
noncomputable def table (M : Matrix ι ι (ℝ × ℝ)) : (ι → ℝ × ℝ) × (ι → ι → ι → ℝ × ℝ) :=
  (fun i => (D.τ (fstM M *ᵥ Pi.single i 1), D.τ' (sndM M *ᵥ Pi.single i 1)),
    fun i j k =>
      (D.P (fstM M *ᵥ Pi.single i 1) (fstM M *ᵥ Pi.single j 1) (fstM M *ᵥ Pi.single k 1),
        D.P (sndM M *ᵥ Pi.single i 1) (sndM M *ᵥ Pi.single j 1) (sndM M *ᵥ Pi.single k 1)))

theorem fstM_mulVec_single (M : Matrix ι ι (ℝ × ℝ)) (i a : ι) :
    (fstM M *ᵥ Pi.single i (1 : ℝ)) a = (M a i).1 := by
  rw [Matrix.mulVec_single_one]
  rfl

theorem sndM_mulVec_single (M : Matrix ι ι (ℝ × ℝ)) (i a : ι) :
    (sndM M *ᵥ Pi.single i (1 : ℝ)) a = (M a i).2 := by
  rw [Matrix.mulVec_single_one]
  rfl

/-- The value of the linear form at a vector over the order lies in the order. -/
theorem lin_mem_ord {x y : ι → ℝ} (h : ∀ i, (x i, y i) ∈ ord) : (D.τ x, D.τ' y) ∈ ord := by
  have h1 : (D.τ x, D.τ' y) =
      ∑ i, (x i, y i) * (D.τ (Pi.single i 1), D.τ' (Pi.single i 1)) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      exact apply_eq_sum D.τ x
    · rw [Prod.snd_sum]
      exact apply_eq_sum D.τ' y
  rw [h1]
  exact ord.sum_mem fun i _ => ord.mul_mem (h i) (D.lin_mem i)

/-- The value of the trilinear form at vectors over the order lies in the order. -/
theorem tri_mem_ord {x x' y y' z z' : ι → ℝ} (hx : ∀ i, (x i, x' i) ∈ ord)
    (hy : ∀ i, (y i, y' i) ∈ ord) (hz : ∀ i, (z i, z' i) ∈ ord) :
    (D.P x y z, D.P x' y' z') ∈ ord := by
  obtain ⟨c, hc⟩ : ∃ c : ι → ι → ι → ℝ, ∀ i j k,
      c i j k = D.P (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) :=
    ⟨fun i j k => D.P (Pi.single i 1) (Pi.single j 1) (Pi.single k 1), fun _ _ _ => rfl⟩
  have hP : ∀ u v w, D.P u v w = ∑ i, u i * ∑ j, v j * ∑ k, w k * c i j k := fun u v w => by
    simp only [hc]
    exact tri_eq_sum D.P u v w
  have h1 : (D.P x y z, D.P x' y' z') =
      ∑ i, (x i, x' i) * ∑ j, (y j, y' j) * ∑ k, (z k, z' k) * (c i j k, c i j k) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum, Prod.fst_mul]
      exact hP x y z
    · simp only [Prod.snd_sum, Prod.snd_mul]
      exact hP x' y' z'
  rw [h1]
  refine ord.sum_mem fun i _ => ord.mul_mem (hx i) (ord.sum_mem fun j _ =>
    ord.mul_mem (hy j) (ord.sum_mem fun k _ => ord.mul_mem (hz k) ?_))
  obtain ⟨n, hn⟩ := D.tri_mem i j k
  rw [hc, hn]
  exact int_mem_ord n

theorem table_mem {M : Matrix ι ι (ℝ × ℝ)} (hM : Over ord M) :
    (∀ i, (D.table M).1 i ∈ ord) ∧ ∀ i j k, (D.table M).2 i j k ∈ ord := by
  have h : ∀ i a, ((fstM M *ᵥ Pi.single i (1 : ℝ)) a, (sndM M *ᵥ Pi.single i (1 : ℝ)) a) ∈ ord := by
    intro i a
    rw [fstM_mulVec_single, sndM_mulVec_single]
    exact hM a i
  exact ⟨fun i => lin_mem_ord (h i), fun i j k => tri_mem_ord (h i) (h j) (h k)⟩

variable (D) in
/-- The table of a bounded matrix is bounded. -/
theorem exists_table_bound (ρ : ℝ) : ∃ C : ℝ, ∀ M : Matrix ι ι (ℝ × ℝ), (∀ i j, ‖M i j‖ ≤ ρ) →
    (∀ i, ‖(D.table M).1 i‖ ≤ C) ∧ ∀ i j k, ‖(D.table M).2 i j k‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ : ∃ C, ∀ x : ι → ℝ, (∀ i, |x i| ≤ ρ) → |D.τ x| ≤ C :=
    ⟨∑ i, ρ * |D.τ (Pi.single i 1)|, fun x hx => by
      rw [apply_eq_sum]
      exact abs_sum_mul_le hx fun i => le_rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C, ∀ x : ι → ℝ, (∀ i, |x i| ≤ ρ) → |D.τ' x| ≤ C :=
    ⟨∑ i, ρ * |D.τ' (Pi.single i 1)|, fun x hx => by
      rw [apply_eq_sum]
      exact abs_sum_mul_le hx fun i => le_rfl⟩
  obtain ⟨C₃, hC₃⟩ : ∃ C, ∀ x y z : ι → ℝ, (∀ i, |x i| ≤ ρ) → (∀ i, |y i| ≤ ρ) →
      (∀ i, |z i| ≤ ρ) → |D.P x y z| ≤ C :=
    ⟨∑ i, ρ * ∑ j, ρ * ∑ k, ρ * |D.P (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)|,
      fun x y z hx hy hz => by
      rw [tri_eq_sum]
      exact abs_sum_mul_le hx fun i => abs_sum_mul_le hy fun j => abs_sum_mul_le hz fun k => le_rfl⟩
  refine ⟨max (max C₁ C₂) C₃, fun M hM => ?_⟩
  have h1 : ∀ i a, |(fstM M *ᵥ Pi.single i (1 : ℝ)) a| ≤ ρ := fun i a => by
    rw [fstM_mulVec_single]
    exact (norm_fst_le (M a i)).trans (hM a i)
  have h2 : ∀ i a, |(sndM M *ᵥ Pi.single i (1 : ℝ)) a| ≤ ρ := fun i a => by
    rw [sndM_mulVec_single]
    exact (norm_snd_le (M a i)).trans (hM a i)
  refine ⟨fun i => ?_, fun i j k => ?_⟩
  · rw [Prod.norm_def]
    exact max_le ((hC₁ _ (h1 i)).trans ((le_max_left _ _).trans (le_max_left _ _)))
      ((hC₂ _ (h2 i)).trans ((le_max_right _ _).trans (le_max_left _ _)))
  · rw [Prod.norm_def]
    exact max_le ((hC₃ _ _ _ (h1 i) (h1 j) (h1 k)).trans (le_max_right _ _))
      ((hC₃ _ _ _ (h2 i) (h2 j) (h2 k)).trans (le_max_right _ _))

/-- A matrix that keeps the forms does not change the table. -/
theorem table_mul {g : Matrix ι ι ℝ} (hg : Keeps D.s D.τ D.P g) (M : Matrix ι ι (ℝ × ℝ)) :
    D.table (pair g 1 * M) = D.table M := by
  have h1 : ∀ x, fstM (pair g 1 * M) *ᵥ x = g *ᵥ fstM M *ᵥ x := fun x => by
    rw [fstM_mul, Matrix.mulVec_mulVec]
    rfl
  have h2 : sndM (pair g 1 * M) = sndM M := by
    rw [sndM_mul]
    exact Matrix.one_mul _
  unfold table
  simp only [h1, h2, hg.lin, hg.tri]

/-- Two matrices with the same table have the same linear and trilinear form. -/
theorem eq_of_table_eq {M N : Matrix ι ι (ℝ × ℝ)} (h : D.table M = D.table N) :
    (∀ x, D.τ (fstM M *ᵥ x) = D.τ (fstM N *ᵥ x)) ∧ (∀ x, D.τ' (sndM M *ᵥ x) = D.τ' (sndM N *ᵥ x)) ∧
      (∀ x y z, D.P (fstM M *ᵥ x) (fstM M *ᵥ y) (fstM M *ᵥ z) =
        D.P (fstM N *ᵥ x) (fstM N *ᵥ y) (fstM N *ᵥ z)) ∧
      ∀ x y z, D.P (sndM M *ᵥ x) (sndM M *ᵥ y) (sndM M *ᵥ z) =
        D.P (sndM N *ᵥ x) (sndM N *ᵥ y) (sndM N *ᵥ z) := by
  have h1 : ∀ i, (D.table M).1 i = (D.table N).1 i := fun i => by rw [h]
  have h2 : ∀ i j k, (D.table M).2 i j k = (D.table N).2 i j k := fun i j k => by rw [h]
  have hlin : ∀ (f : (ι → ℝ) →ₗ[ℝ] ℝ) (A B : Matrix ι ι ℝ),
      (∀ i, f (A *ᵥ Pi.single i 1) = f (B *ᵥ Pi.single i 1)) → ∀ x, f (A *ᵥ x) = f (B *ᵥ x) := by
    intro f A B hAB x
    have hA : f (A *ᵥ x) = ∑ i, x i * f (A *ᵥ Pi.single i 1) := apply_eq_sum (f ∘ₗ A.mulVecLin) x
    have hB : f (B *ᵥ x) = ∑ i, x i * f (B *ᵥ Pi.single i 1) := apply_eq_sum (f ∘ₗ B.mulVecLin) x
    rw [hA, hB]
    exact Finset.sum_congr rfl fun i _ => by rw [hAB]
  have htri : ∀ A B : Matrix ι ι ℝ,
      (∀ i j k, D.P (A *ᵥ Pi.single i 1) (A *ᵥ Pi.single j 1) (A *ᵥ Pi.single k 1) =
        D.P (B *ᵥ Pi.single i 1) (B *ᵥ Pi.single j 1) (B *ᵥ Pi.single k 1)) →
      ∀ x y z, D.P (A *ᵥ x) (A *ᵥ y) (A *ᵥ z) = D.P (B *ᵥ x) (B *ᵥ y) (B *ᵥ z) := by
    intro A B hAB x y z
    refine (tri_apply_eq_sum D.P A.mulVecLin x y z).trans
      (Eq.trans ?_ (tri_apply_eq_sum D.P B.mulVecLin x y z).symm)
    refine Finset.sum_congr rfl fun i _ => congrArg (x i * ·) (Finset.sum_congr rfl fun j _ =>
      congrArg (y j * ·) (Finset.sum_congr rfl fun k _ => congrArg (z k * ·) (hAB i j k)))
  exact ⟨hlin D.τ _ _ fun i => congrArg Prod.fst (h1 i), hlin D.τ' _ _ fun i =>
    congrArg Prod.snd (h1 i), htri _ _ fun i j k => congrArg Prod.fst (h2 i j k), htri _ _
      fun i j k => congrArg Prod.snd (h2 i j k)⟩

/-! ### Compactness -/

variable (D) in
/-- The same quadratic forms, without the other two. -/
noncomputable def bare : Datum ι where
  s := D.s
  t := D.t
  τ := 0
  τ' := 0
  P := 0
  s_ne_zero := D.s_ne_zero
  t_le := D.t_le
  st_mem := D.st_mem
  lin_mem _ := ord.zero_mem
  tri_mem _ _ _ := ⟨0, Int.cast_zero.symm⟩

/-- If `u` and `v` keep the quadratic forms and have the same table, `u v⁻¹` keeps all forms. -/
theorem mul_inv_mem_lattice {u v : (Matrix ι ι (ℝ × ℝ))ˣ} (hu : u ∈ D.bare.lattice)
    (hv : v ∈ D.bare.lattice) (h : D.table u.1 = D.table v.1) : u * v⁻¹ ∈ D.lattice := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_lattice.1 (D.bare.lattice.mul_mem hu (D.bare.lattice.inv_mem hv))
  obtain ⟨e1, e2, e3, e4⟩ := eq_of_table_eq h
  have f1 : fstM v.1 * fstM v⁻¹.1 = 1 := by rw [← fstM_mul, Units.mul_inv, fstM_one]
  have f2 : sndM v.1 * sndM v⁻¹.1 = 1 := by rw [← sndM_mul, Units.mul_inv, sndM_one]
  have g1 : ∀ x, fstM (u * v⁻¹).1 *ᵥ x = fstM u.1 *ᵥ fstM v⁻¹.1 *ᵥ x := fun x => by
    rw [Units.val_mul, fstM_mul, Matrix.mulVec_mulVec]
  have g2 : ∀ x, sndM (u * v⁻¹).1 *ᵥ x = sndM u.1 *ᵥ sndM v⁻¹.1 *ᵥ x := fun x => by
    rw [Units.val_mul, sndM_mul, Matrix.mulVec_mulVec]
  refine mem_lattice.2 ⟨h1, h2, ⟨h3.form, fun x => ?_, fun x y z => ?_⟩,
    ⟨h4.form, fun x => ?_, fun x y z => ?_⟩⟩
  · rw [g1, e1, mulVec_of_mul_eq_one f1]
  · rw [g1, g1, g1, e3, mulVec_of_mul_eq_one f1, mulVec_of_mul_eq_one f1, mulVec_of_mul_eq_one f1]
  · rw [g2, e2, mulVec_of_mul_eq_one f2]
  · rw [g2, g2, g2, e4, mulVec_of_mul_eq_one f2, mulVec_of_mul_eq_one f2, mulVec_of_mul_eq_one f2]

variable (D) in
/-- The matrices of `godement_twist`, as elements of the group of the quadratic forms. -/
theorem exists_bare_bound : ∃ ρ : ℝ, ∀ g : Matrix ι ι ℝ, Keeps D.s D.τ D.P g →
    ∃ u ∈ D.bare.lattice, ∀ i j, ‖(pair g 1 * u.1) i j‖ ≤ ρ := by
  have hst : ∀ i, (D.s i • (1 : ℝ), D.t i • (1 : ℝ)) ∈ ord := fun i => by
    rw [smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    exact D.st_mem i
  obtain ⟨ρ, hρ⟩ := godement_twist (K := ℝ) isScalarOrder_int D.s_ne_zero D.t_le hst
  refine ⟨ρ, fun g hg => ?_⟩
  have hG : (pair g 1)ᴴ * pair (realDiag ℝ D.s) (realDiag ℝ D.t) * pair g 1 =
      pair (realDiag ℝ D.s) (realDiag ℝ D.t) := by
    rw [conjTranspose_pair, pair_mul, pair_mul, form_iff.2 hg.form, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one]
  obtain ⟨γ, γ', h1, h2, h3, h4, h5, h6, h7⟩ := hρ _ hG
  have h8 : (fstM γ)ᴴ * realDiag ℝ D.s * fstM γ = realDiag ℝ D.s := by
    have h := congrArg fstM h5
    rw [fstM_mul, fstM_mul, fstM_conjTranspose] at h
    exact h
  have h9 : (sndM γ)ᴴ * realDiag ℝ D.t * sndM γ = realDiag ℝ D.t := by
    have h := congrArg sndM h5
    rw [sndM_mul, sndM_mul, sndM_conjTranspose] at h
    exact h
  exact ⟨⟨γ, γ', h3, h4⟩, mem_lattice.2 ⟨congrOne_of_forall h6, h2,
    ⟨form_iff.1 h8, fun _ => rfl, fun _ _ _ => rfl⟩, ⟨form_iff.1 h9, fun _ => rfl,
      fun _ _ _ => rfl⟩⟩, h7⟩

theorem norm_mul_apply_le {c N : Matrix ι ι (ℝ × ℝ)} {ρ : ℝ} (hc : ∀ i j, ‖c i j‖ ≤ ρ) (i j : ι) :
    ‖(c * N) i j‖ ≤ ∑ j, ∑ k, |ρ| * ‖N k j‖ := by
  have h1 : ‖(c * N) i j‖ ≤ ∑ k, |ρ| * ‖N k j‖ := by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (norm_mul_le _ _).trans ?_)
    exact mul_le_mul_of_nonneg_right ((hc i k).trans (le_abs_self ρ)) (norm_nonneg _)
  exact h1.trans (Finset.single_le_sum (f := fun j => ∑ k, |ρ| * ‖N k j‖)
    (fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))
    (Finset.mem_univ j))

variable (D) in
/-- **The lattice is cocompact**: every matrix that keeps the forms of the first factor can be moved
into a fixed bounded set by an element of the lattice. -/
theorem exists_bound : ∃ ρ : ℝ, ∀ g : Matrix ι ι ℝ, Keeps D.s D.τ D.P g →
    ∃ u ∈ D.lattice, ∀ i j, ‖(g * fstM u.1) i j‖ ≤ ρ := by
  obtain ⟨ρ, hρ⟩ := D.exists_bare_bound
  obtain ⟨C, hC⟩ := D.exists_table_bound ρ
  -- finitely many tables
  have hF := finite_closedBall_inter_ord C
  have hT₁ : {f : ι → ℝ × ℝ | ∀ i, f i ∈ Metric.closedBall (0 : ℝ × ℝ) C ∩
      (ord : Set (ℝ × ℝ))}.Finite := Set.Finite.pi' fun _ => hF
  have hT₂ : {m : ι → ι → ι → ℝ × ℝ | ∀ i, m i ∈ {f : ι → ι → ℝ × ℝ | ∀ j, f j ∈
      {h : ι → ℝ × ℝ | ∀ k, h k ∈ Metric.closedBall (0 : ℝ × ℝ) C ∩
        (ord : Set (ℝ × ℝ))}}}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => hT₁
  have hT := hT₁.prod hT₂
  -- one bound for each table
  have hB : ∀ m : (ι → ℝ × ℝ) × (ι → ι → ι → ℝ × ℝ), ∃ B : ℝ, ∀ (g : Matrix ι ι ℝ),
      ∀ u ∈ D.bare.lattice, (∀ i j, ‖(pair g 1 * u.1) i j‖ ≤ ρ) → D.table u.1 = m →
        ∃ v ∈ D.lattice, ∀ i j, ‖(g * fstM v.1) i j‖ ≤ B := by
    intro m
    by_cases h : ∃ u₀ ∈ D.bare.lattice, D.table u₀.1 = m
    · obtain ⟨u₀, hu₀, hm₀⟩ := h
      refine ⟨∑ j, ∑ k, |ρ| * ‖u₀⁻¹.1 k j‖, fun g u hu hgu hm =>
        ⟨u * u₀⁻¹, mul_inv_mem_lattice hu hu₀ (hm.trans hm₀.symm), fun i j => ?_⟩⟩
      have h1 : g * fstM (u * u₀⁻¹).1 = fstM (pair g 1 * u.1 * u₀⁻¹.1) := by
        rw [Units.val_mul, Matrix.mul_assoc (pair g 1) u.1 u₀⁻¹.1, fstM_mul (pair g 1)]
        rfl
      rw [h1]
      exact (norm_fst_le ((pair g 1 * u.1 * u₀⁻¹.1) i j)).trans (norm_mul_apply_le hgu i j)
    · exact ⟨0, fun g u hu _ hm => absurd ⟨u, hu, hm⟩ h⟩
  choose B hB using hB
  obtain ⟨B', hB'⟩ := (hT.image B).bddAbove
  refine ⟨B', fun g hg => ?_⟩
  obtain ⟨u, hu, hgu⟩ := hρ g hg
  have hb := hC _ hgu
  rw [table_mul hg] at hb
  have hO := table_mem (D := D) (mem_lattice.1 hu).1.over
  have hmem : D.table u.1 ∈ {f : ι → ℝ × ℝ | ∀ i, f i ∈ Metric.closedBall (0 : ℝ × ℝ) C ∩
      (ord : Set (ℝ × ℝ))} ×ˢ {m : ι → ι → ι → ℝ × ℝ | ∀ i, m i ∈ {f : ι → ι → ℝ × ℝ | ∀ j, f j ∈
        {h : ι → ℝ × ℝ | ∀ k, h k ∈ Metric.closedBall (0 : ℝ × ℝ) C ∩ (ord : Set (ℝ × ℝ))}}} :=
    ⟨fun i => ⟨mem_closedBall_zero_iff.2 (hb.1 i), hO.1 i⟩,
      fun i j k => ⟨mem_closedBall_zero_iff.2 (hb.2 i j k), hO.2 i j k⟩⟩
  obtain ⟨v, hv, hgv⟩ := hB _ g u hu hgu rfl
  exact ⟨v, hv, fun i j => (hgv i j).trans (hB' ⟨_, hmem, rfl⟩)⟩

end Datum

end QuaternionicCayleyMERigidity.Lib.Taut.Tensor
