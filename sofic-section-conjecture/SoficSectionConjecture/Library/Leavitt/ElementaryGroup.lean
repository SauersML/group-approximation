/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Elementary groups over a ring
-/

@[expose] public section

namespace GroupApproximation

open scoped BigOperators commutatorElement

section Basic

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]

theorem single_mul_self_eq_zero (i j : ι) (h : i ≠ j) (a : R) :
    Matrix.single i j a * Matrix.single i j a = 0 :=
  Matrix.single_mul_single_of_ne (c := a) i j i h.symm a

/-- The elementary matrix `x_{ij}(a)`, with its inverse written explicitly. -/
def elementaryUnit (i j : ι) (h : i ≠ j) (a : R) : (Matrix ι ι R)ˣ where
  val := 1 + Matrix.single i j a
  inv := 1 - Matrix.single i j a
  val_inv := by
    have hx := single_mul_self_eq_zero i j h a
    noncomm_ring [hx]
  inv_val := by
    have hx := single_mul_self_eq_zero i j h a
    noncomm_ring [hx]

@[simp] theorem elementaryUnit_zero (i j : ι) (h : i ≠ j) :
    elementaryUnit (R := R) i j h 0 = 1 := by
  apply Units.ext
  simp [elementaryUnit]

theorem elementaryUnit_mul (i j : ι) (h : i ≠ j) (a b : R) :
    elementaryUnit i j h a * elementaryUnit i j h b = elementaryUnit i j h (a + b) := by
  apply Units.ext
  change (1 + Matrix.single i j a) * (1 + Matrix.single i j b) =
    1 + Matrix.single i j (a + b)
  have hab : Matrix.single i j a * Matrix.single i j b = 0 :=
    Matrix.single_mul_single_of_ne (c := a) i j i h.symm b
  rw [Matrix.single_add]
  noncomm_ring [hab]

/-- `EL_ι(R)`. -/
def elementaryGroup (ι R : Type*) [Fintype ι] [DecidableEq ι] [Ring R] :
    Subgroup (Matrix ι ι R)ˣ :=
  Subgroup.closure
    {z | ∃ (i j : ι) (h : i ≠ j) (a : R), elementaryUnit i j h a = z}

theorem elementaryUnit_mem (i j : ι) (h : i ≠ j) (a : R) :
    elementaryUnit i j h a ∈ elementaryGroup ι R :=
  Subgroup.subset_closure ⟨i, j, h, a, rfl⟩

/-- **Lemma `lem:whitehead` in general rank**: the elementary commutator
identity `[x_{ij}(a), x_{jk}(b)] = x_{ik}(ab)`. -/
theorem elementaryUnit_commutator (i j k : ι)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : R) :
    ⁅elementaryUnit i j hij a, elementaryUnit j k hjk b⁆ =
      elementaryUnit i k hik (a * b) := by
  apply Units.ext
  change
    (1 + Matrix.single i j a) * (1 + Matrix.single j k b) *
      (1 - Matrix.single i j a) * (1 - Matrix.single j k b) =
      1 + Matrix.single i k (a * b)
  have hxx := single_mul_self_eq_zero i j hij a
  have hyy := single_mul_self_eq_zero j k hjk b
  have hyx : Matrix.single j k b * Matrix.single i j a = 0 :=
    Matrix.single_mul_single_of_ne (c := b) j k i hik.symm a
  have hxy : Matrix.single i j a * Matrix.single j k b =
      Matrix.single i k (a * b) :=
    Matrix.single_mul_single_same (c := a) i j k b
  have hzx : Matrix.single i k (a * b) * Matrix.single i j a = 0 :=
    Matrix.single_mul_single_of_ne (c := a * b) i k i hik.symm a
  have hzy : Matrix.single i k (a * b) * Matrix.single j k b = 0 :=
    Matrix.single_mul_single_of_ne (c := a * b) i k j hjk.symm b
  have hzz := single_mul_self_eq_zero i k hik (a * b)
  noncomm_ring [hxx, hyy, hyx, hxy, hzx, hzy, hzz]

end Basic

/-! ### Finite generation -/

section FiniteGeneration

variable {R : Type*} [Ring R] [Algebra (ZMod 2) R]

end FiniteGeneration

/-! ### Finite generation over an arbitrary finite coefficient field -/

section FiniteFieldGeneration

variable {k R : Type*} [Field k] [Finite k] [Ring R] [Algebra k R]

end FiniteFieldGeneration

/-! ### Transport across ranks and coefficients -/

section Transport

variable {ι κ R S : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Ring R] [Ring S]

/-- Elementary groups are functorial for ring homomorphisms. -/
def elementaryMatrixUnitMap (f : R →+* S) :
    (Matrix ι ι R)ˣ →* (Matrix ι ι S)ˣ :=
  Units.map f.mapMatrix.toMonoidHom

theorem elementaryMatrixUnitMap_elementaryUnit (f : R →+* S) (i j : ι)
    (hij : i ≠ j) (a : R) :
    elementaryMatrixUnitMap f (elementaryUnit i j hij a) =
      elementaryUnit i j hij (f a) := by
  apply Units.ext
  change f.mapMatrix (1 + Matrix.single i j a) = 1 + Matrix.single i j (f a)
  rw [map_add, map_one]
  congr 1
  ext k l
  change f (if i = k ∧ j = l then a else 0) =
    if i = k ∧ j = l then f a else 0
  split_ifs <;> simp

/-- Entrywise coefficient maps carry the elementary group into the elementary
group, without any surjectivity assumption on the coefficient map. -/
theorem elementaryGroup_map_le (f : R →+* S) :
    (elementaryGroup ι R).map (elementaryMatrixUnitMap f) ≤
      elementaryGroup ι S := by
  rw [elementaryGroup, Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
  rintro _ ⟨i, j, hij, a, rfl⟩
  change elementaryMatrixUnitMap f (elementaryUnit i j hij a) ∈
    elementaryGroup ι S
  rw [elementaryMatrixUnitMap_elementaryUnit]
  exact elementaryUnit_mem i j hij (f a)

theorem elementaryGroup_map_eq_of_surjective (f : R →+* S)
    (hf : Function.Surjective f) :
    (elementaryGroup ι R).map (elementaryMatrixUnitMap f) = elementaryGroup ι S := by
  apply le_antisymm
  · exact elementaryGroup_map_le f
  · rw [elementaryGroup, Subgroup.closure_le]
    rintro _ ⟨i, j, hij, b, rfl⟩
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨elementaryUnit i j hij a, elementaryUnit_mem i j hij a,
      elementaryMatrixUnitMap_elementaryUnit f i j hij a⟩

/-- The group homomorphism on elementary groups induced by a coefficient-ring
homomorphism. -/
def elementaryGroupMap (f : R →+* S) :
    elementaryGroup ι R →* elementaryGroup ι S :=
  ((elementaryMatrixUnitMap f).comp (elementaryGroup ι R).subtype).codRestrict
    (elementaryGroup ι S) fun g ↦
      elementaryGroup_map_le f
        (Subgroup.apply_coe_mem_map (elementaryMatrixUnitMap f)
          (elementaryGroup ι R) g)

@[simp] theorem elementaryGroupMap_apply (f : R →+* S)
    (g : elementaryGroup ι R) :
    (elementaryGroupMap f g : (Matrix ι ι S)ˣ) =
      elementaryMatrixUnitMap f g := rfl

/-- A surjective coefficient-ring map induces a surjective map of elementary
groups. -/
theorem elementaryGroupMap_surjective_of_surjective (f : R →+* S)
    (hf : Function.Surjective f) :
    Function.Surjective (elementaryGroupMap (ι := ι) f) := by
  intro g
  have hg : (g : (Matrix ι ι S)ˣ) ∈
      (elementaryGroup ι R).map (elementaryMatrixUnitMap f) := by
    rw [elementaryGroup_map_eq_of_surjective f hf]
    exact g.property
  obtain ⟨x, hx, hmap⟩ := hg
  refine ⟨⟨x, hx⟩, ?_⟩
  apply Subtype.ext
  exact hmap

/-- Index transport. -/
def elementaryReindexUnitEquiv (e : ι ≃ κ) :
    (Matrix ι ι R)ˣ ≃* (Matrix κ κ R)ˣ :=
  Units.mapEquiv (Matrix.reindexRingEquiv R e).toMulEquiv

theorem elementaryReindexUnitEquiv_elementaryUnit (e : ι ≃ κ) (i j : ι)
    (hij : i ≠ j) (a : R) :
    elementaryReindexUnitEquiv (R := R) e (elementaryUnit i j hij a) =
      elementaryUnit (e i) (e j) (e.injective.ne hij) a := by
  apply Units.ext
  change (Matrix.reindexRingEquiv R e) (1 + Matrix.single i j a) =
    1 + Matrix.single (e i) (e j) a
  rw [map_add, map_one]
  congr 1
  change Matrix.reindex e e (Matrix.single i j a) = Matrix.single (e i) (e j) a
  simpa only [Matrix.reindex_apply, Equiv.symm_symm] using
    Matrix.submatrix_single_equiv e.symm e.symm i j a

theorem elementaryReindexGroup_map (e : ι ≃ κ) :
    (elementaryGroup ι R).map (elementaryReindexUnitEquiv e).toMonoidHom =
      elementaryGroup κ R := by
  apply le_antisymm
  · rw [elementaryGroup, Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    rintro _ ⟨i, j, hij, a, rfl⟩
    change elementaryReindexUnitEquiv e (elementaryUnit i j hij a) ∈
      elementaryGroup κ R
    rw [elementaryReindexUnitEquiv_elementaryUnit]
    exact elementaryUnit_mem _ _ _ a
  · rw [elementaryGroup, Subgroup.closure_le]
    rintro _ ⟨k, l, hkl, a, rfl⟩
    have hij : e.symm k ≠ e.symm l := e.symm.injective.ne hkl
    refine ⟨elementaryUnit (e.symm k) (e.symm l) hij a,
      elementaryUnit_mem _ _ _ a, ?_⟩
    simpa using elementaryReindexUnitEquiv_elementaryUnit e (e.symm k) (e.symm l) hij a

def elementaryReindexEquiv (e : ι ≃ κ) :
    elementaryGroup ι R ≃* elementaryGroup κ R :=
  ((elementaryReindexUnitEquiv (R := R) e).subgroupMap (elementaryGroup ι R)).trans
    (MulEquiv.subgroupCongr (elementaryReindexGroup_map e))

end Transport

end GroupApproximation
