/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.ClockGroup
public import SoficSectionConjecture.Library.ThomGroup.Basic

/-!
# The groups of matrices of the example

For a commutative ring `R` let `thomG0 R` be the group of the matrices

```
1 u d
0 A v        A ∈ SL_3(R), u, v ∈ R³, d ∈ R
0 0 1
```

(A. Thom, Groups Geom. Dyn. 4 (2010), 195-208, Section 2.1, after Y. de Cornulier, Proc. Amer. Math.
Soc. 135 (2007), 951-959, Definition 2.4). The corner entries `d` form a central subgroup.

* If `R` is a compact topological ring of characteristic zero, then `thomClock R` is a group with a
  clock in the sense of `ClockGroup.lean`: the matrices with integral `A`, `u`, `v` and with `d` in
  `R`. The corner is the clock.
* `quotientHom`: the quotient by the corner is a group of integral matrices of size `8`, through the
  two diagonal blocks `(1 u; 0 A)` and `(A v; 0 1)`.
* `isClosedEmbedding_castHom`, `residuallyFinite_of_integral`: a discrete group of integral matrices
  is closed in the group of real matrices, and it is residually finite.
-/

@[expose] public noncomputable section

namespace SoficSectionConjecture

open GroupApproximation.Full.A2Endpoint
open MeasureTheory Set Topology

/-! ### The groups `thomG0 R` -/

section Thom

variable {R R' : Type} [CommRing R] [CommRing R']

/-- The corner entry. -/
def corner (g : thomG0 R) : R := g.1.1 0 4

theorem corner_central (a : Multiplicative R) : corner (thomCentral R a) = a.toAdd := by
  change Matrix.transvection (0 : Fin 5) 4 a.toAdd 0 4 = a.toAdd
  exact transvection_apply_self fin_zero_ne_four _

theorem corner_central_mul (a : Multiplicative R) (g : thomG0 R) :
    corner (thomCentral R a * g) = a.toAdd + corner g := by
  change (Matrix.transvection (0 : Fin 5) 4 a.toAdd * g.1.1) 0 4 = _
  have h : g.1.1 4 4 = 1 := (((mem_thomG0 R).1 g.2).row 4).trans (Matrix.one_apply_eq 4)
  rw [Matrix.transvection_mul_apply_same, h, mul_one, add_comm]
  rfl

theorem thomCentral_injective : Function.Injective (thomCentral R) := by
  intro a b h
  have h1 := congrArg corner h
  rw [corner_central, corner_central] at h1
  exact Multiplicative.toAdd.injective h1

/-- The homomorphism `thomG0 R → thomG0 R'` for a homomorphism of rings. -/
def thomMap (f : R →+* R') : thomG0 R →* thomG0 R' where
  toFun g := ⟨Matrix.SpecialLinearGroup.map f g.1, by
    have hg := (mem_thomG0 R).1 g.2
    refine (mem_thomG0 R').2 ⟨fun i ↦ ?_, fun k ↦ ?_⟩
    · change f (g.1.1 i 0) = _
      rw [hg.col, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    · change f (g.1.1 4 k) = _
      rw [hg.row, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

theorem corner_thomMap (f : R →+* R') (g : thomG0 R) : corner (thomMap f g) = f (corner g) := rfl

theorem thomMap_injective {f : R →+* R'} (hf : Function.Injective f) :
    Function.Injective (thomMap f) := by
  intro g h hgh
  refine Subtype.ext (Subtype.ext (Matrix.ext fun i k ↦ hf ?_))
  exact congrArg (fun x : thomG0 R' ↦ x.1.1 i k) hgh

theorem thomMap_central (f : R →+* R') (a : R) :
    thomMap f (thomCentral R (Multiplicative.ofAdd a)) =
      thomCentral R' (Multiplicative.ofAdd (f a)) := by
  refine Subtype.ext (Subtype.ext (Matrix.ext fun i k ↦ ?_))
  change f (Matrix.transvection (0 : Fin 5) 4 a i k) = Matrix.transvection (0 : Fin 5) 4 (f a) i k
  rw [Matrix.transvection, Matrix.transvection, Matrix.add_apply, Matrix.add_apply, map_add,
    Matrix.one_apply, Matrix.one_apply, Matrix.single_apply, Matrix.single_apply]
  split_ifs <;> simp

theorem central_zpow (n : ℤ) :
    thomCentral ℤ (Multiplicative.ofAdd 1) ^ n = thomCentral ℤ (Multiplicative.ofAdd n) := by
  rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]

end Thom

/-! ### The topology of `thomG0 R` -/

section Topology

variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

theorem continuous_entry (i k : Fin 5) : Continuous fun g : thomG0 R ↦ g.1.1 i k := by
  have h : Continuous fun A : Matrix.SpecialLinearGroup (Fin 5) R ↦ A.1 i k :=
    (continuous_apply k).comp ((continuous_apply i).comp continuous_subtypeVal)
  exact h.comp continuous_subtypeVal

theorem isClosed_thomG0 [T2Space R] :
    IsClosed ((thomG0 R : Subgroup (Matrix.SpecialLinearGroup (Fin 5) R)) :
      Set (Matrix.SpecialLinearGroup (Fin 5) R)) := by
  have hent : ∀ i k : Fin 5, Continuous fun g : Matrix.SpecialLinearGroup (Fin 5) R ↦ g.1 i k :=
    fun i k ↦ (continuous_apply k).comp ((continuous_apply i).comp continuous_subtypeVal)
  have h : ((thomG0 R : Subgroup (Matrix.SpecialLinearGroup (Fin 5) R)) :
      Set (Matrix.SpecialLinearGroup (Fin 5) R)) =
      (⋂ i, {g | g.1 i 0 = (1 : Matrix (Fin 5) (Fin 5) R) i 0}) ∩
        ⋂ k, {g | g.1 4 k = (1 : Matrix (Fin 5) (Fin 5) R) 4 k} := by
    ext g
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun hg ↦ ⟨hg.col, hg.row⟩, fun hg ↦ ⟨hg.1, hg.2⟩⟩
  rw [h]
  exact (isClosed_iInter fun i ↦ isClosed_eq (hent i 0) continuous_const).inter
    (isClosed_iInter fun k ↦ isClosed_eq (hent 4 k) continuous_const)

instance [T2Space R] [CompactSpace R] : CompactSpace (thomG0 R) := by
  haveI : CompactSpace (Matrix (Fin 5) (Fin 5) R) :=
    inferInstanceAs (CompactSpace (Fin 5 → Fin 5 → R))
  haveI : CompactSpace (Matrix.SpecialLinearGroup (Fin 5) R) :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 5) (R := R)).compactSpace
  exact isCompact_iff_compactSpace.mp (isClosed_thomG0 R).isCompact

instance [T2Space R] : T2Space (thomG0 R) := by
  haveI : T2Space (Matrix (Fin 5) (Fin 5) R) := inferInstanceAs (T2Space (Fin 5 → Fin 5 → R))
  haveI : T2Space (Matrix.SpecialLinearGroup (Fin 5) R) :=
    inferInstanceAs (T2Space {A : Matrix (Fin 5) (Fin 5) R // A.det = 1})
  infer_instance

instance [SecondCountableTopology R] : SecondCountableTopology (thomG0 R) := by
  haveI : SecondCountableTopology (Matrix (Fin 5) (Fin 5) R) :=
    inferInstanceAs (SecondCountableTopology (Fin 5 → Fin 5 → R))
  haveI : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin 5) R) :=
    (IsEmbedding.subtypeVal : IsEmbedding
      (Subtype.val : {A : Matrix (Fin 5) (Fin 5) R // A.det = 1} → _)).secondCountableTopology
  exact (IsEmbedding.subtypeVal : IsEmbedding
    (Subtype.val : thomG0 R → Matrix.SpecialLinearGroup (Fin 5) R)).secondCountableTopology

instance [TotallyDisconnectedSpace R] : TotallyDisconnectedSpace (thomG0 R) := by
  haveI : TotallyDisconnectedSpace (Matrix (Fin 5) (Fin 5) R) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin 5 → Fin 5 → R))
  haveI : TotallyDisconnectedSpace (Matrix.SpecialLinearGroup (Fin 5) R) :=
    inferInstanceAs (TotallyDisconnectedSpace {A : Matrix (Fin 5) (Fin 5) R // A.det = 1})
  infer_instance

instance [PolishSpace R] : PolishSpace (thomG0 R) := by
  haveI : TopologicalSpace.IsCompletelyMetrizableSpace (Fin 5 → R) :=
    TopologicalSpace.IsCompletelyMetrizableSpace.pi_countable
  haveI : TopologicalSpace.IsCompletelyMetrizableSpace (Matrix (Fin 5) (Fin 5) R) :=
    TopologicalSpace.IsCompletelyMetrizableSpace.pi_countable (X := fun _ : Fin 5 ↦ Fin 5 → R)
  haveI : TopologicalSpace.IsCompletelyMetrizableSpace (Matrix.SpecialLinearGroup (Fin 5) R) :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 5)
      (R := R)).IsCompletelyMetrizableSpace
  haveI : TopologicalSpace.IsCompletelyMetrizableSpace (thomG0 R) :=
    (isClosed_thomG0 R).isClosedEmbedding_subtypeVal.IsCompletelyMetrizableSpace
  haveI : SecondCountableTopology (thomG0 R) := inferInstance
  infer_instance

theorem continuous_thomCentral : Continuous (thomCentral R) := by
  refine continuous_induced_rng.mpr (continuous_induced_rng.mpr ?_)
  change Continuous fun a : Multiplicative R ↦ Matrix.transvection (0 : Fin 5) 4 a.toAdd
  refine continuous_matrix fun i k ↦ ?_
  by_cases h : 0 = i ∧ 4 = k
  · have h1 : (fun a : Multiplicative R ↦ Matrix.transvection (0 : Fin 5) 4 a.toAdd i k) =
        fun a ↦ (1 : Matrix (Fin 5) (Fin 5) R) i k + a.toAdd := by
      funext a
      rw [Matrix.transvection, Matrix.add_apply, Matrix.single_apply, if_pos h]
    rw [h1]
    exact continuous_const.add continuous_toAdd
  · have h1 : (fun a : Multiplicative R ↦ Matrix.transvection (0 : Fin 5) 4 a.toAdd i k) =
        fun _ ↦ (1 : Matrix (Fin 5) (Fin 5) R) i k + 0 := by
      funext a
      rw [Matrix.transvection, Matrix.add_apply, Matrix.single_apply, if_neg h]
    rw [h1]
    exact continuous_const

end Topology

/-! ### The example -/

theorem intCast_injective (R : Type) [CommRing R] [CharZero R] :
    Function.Injective (Int.castRingHom R) :=
  Int.cast_injective

/-- The data of the example: `thomG0 ℤ`, with its corner completed to the ring `R`. -/
def thomClock (R : Type) [CommRing R] [CharZero R] [TopologicalSpace R] [IsTopologicalRing R] :
    ClockData (Multiplicative R) (thomG0 ℤ) (thomG0 R) where
  κ := thomCentral R
  continuous_κ := continuous_thomCentral R
  central := thomCentral_comm R
  ρ g := Multiplicative.ofAdd (corner g)
  continuous_ρ := continuous_ofAdd.comp (continuous_entry R 0 4)
  ρ_mul a g := by
    rw [corner_central_mul, ofAdd_add, ofAdd_toAdd]
  ρ_one := by
    change Multiplicative.ofAdd ((1 : Matrix (Fin 5) (Fin 5) R) 0 4) = 1
    rw [Matrix.one_apply_ne fin_zero_ne_four, ofAdd_zero]
  j := thomMap (Int.castRingHom R)
  z := thomCentral ℤ (Multiplicative.ofAdd 1)
  z_central := thomCentral_comm ℤ _
  ζ := Multiplicative.ofAdd 1
  j_z := by rw [thomMap_central, map_one]
  zpow_ζ n h := by
    have h1 : Multiplicative.toAdd ((Multiplicative.ofAdd (1 : R)) ^ n) = 0 := by
      rw [h]
      rfl
    rw [toAdd_zpow, toAdd_ofAdd, zsmul_one] at h1
    exact Int.cast_eq_zero.mp h1
  mem_zpowers g a h := by
    have h1 : a = Multiplicative.ofAdd ((Int.castRingHom R) (corner g)) := by
      rw [← corner_thomMap, h, corner_central, ofAdd_toAdd]
    rw [h1, ← thomMap_central] at h
    have h2 : thomCentral ℤ (Multiplicative.ofAdd 1) ^ corner g = g := by
      rw [central_zpow]
      exact (thomMap_injective (intCast_injective R) h).symm
    exact Subgroup.mem_zpowers_iff.mpr ⟨corner g, h2⟩

instance : Infinite (thomG0 ℤ) := Infinite.of_injective _ (thomCentral_injective (R := ℤ))

instance : Countable (thomG0 ℤ) := by
  haveI : Countable (Matrix (Fin 5) (Fin 5) ℤ) := inferInstanceAs (Countable (Fin 5 → Fin 5 → ℤ))
  haveI : Countable (Matrix.SpecialLinearGroup (Fin 5) ℤ) :=
    inferInstanceAs (Countable {A : Matrix (Fin 5) (Fin 5) ℤ // A.det = 1})
  infer_instance

/-! ### The quotient by the corner as a group of integral matrices -/

section Blocks

/-- The block `(1 u; 0 A)`. -/
def upper (g : thomG0 ℤ) : Matrix (Fin 4) (Fin 4) ℤ := g.1.1.submatrix Fin.castSucc Fin.castSucc

/-- The block `(A v; 0 1)`. -/
def lower (g : thomG0 ℤ) : Matrix (Fin 4) (Fin 4) ℤ := g.1.1.submatrix Fin.succ Fin.succ

/-- The first block is multiplicative because the last row is that of the identity. -/
theorem upper_mul (g h : thomG0 ℤ) : upper (g * h) = upper g * upper h := by
  refine Matrix.ext fun i k ↦ ?_
  have h1 : h.1.1 (Fin.last 4) k.castSucc = 0 :=
    (((mem_thomG0 ℤ).1 h.2).row k.castSucc).trans
      (Matrix.one_apply_ne (Fin.castSucc_lt_last k).ne')
  have h2 : (g.1.1 * h.1.1) i.castSucc k.castSucc =
      ∑ j : Fin 4, g.1.1 i.castSucc j.castSucc * h.1.1 j.castSucc k.castSucc := by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, h1, mul_zero, add_zero]
  rw [Matrix.mul_apply]
  exact h2

/-- The second block is multiplicative because the first column is that of the identity. -/
theorem lower_mul (g h : thomG0 ℤ) : lower (g * h) = lower g * lower h := by
  refine Matrix.ext fun i k ↦ ?_
  have h1 : g.1.1 i.succ 0 = 0 :=
    (((mem_thomG0 ℤ).1 g.2).col i.succ).trans (Matrix.one_apply_ne (Fin.succ_ne_zero i))
  have h2 : (g.1.1 * h.1.1) i.succ k.succ =
      ∑ j : Fin 4, g.1.1 i.succ j.succ * h.1.1 j.succ k.succ := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ, h1, zero_mul, zero_add]
  rw [Matrix.mul_apply]
  exact h2

theorem upper_one : upper 1 = 1 := Matrix.submatrix_one _ (Fin.castSucc_injective 4)

theorem lower_one : lower 1 = 1 := Matrix.submatrix_one _ (Fin.succ_injective 4)

/-- The two blocks together, which forget exactly the corner. -/
def blocks : thomG0 ℤ →* Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℤ where
  toFun g := Matrix.fromBlocks (upper g) 0 0 (lower g)
  map_one' := by rw [upper_one, lower_one, Matrix.fromBlocks_one]
  map_mul' g h := by
    rw [upper_mul, lower_mul, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]

theorem one_castSucc (i k : Fin 4) : (1 : Matrix (Fin 5) (Fin 5) ℤ) i.castSucc k.castSucc =
    (1 : Matrix (Fin 4) (Fin 4) ℤ) i k :=
  congrFun (congrFun upper_one i) k

theorem one_succ (i k : Fin 4) : (1 : Matrix (Fin 5) (Fin 5) ℤ) i.succ k.succ =
    (1 : Matrix (Fin 4) (Fin 4) ℤ) i k :=
  congrFun (congrFun lower_one i) k

/-- Away from the corner, a corner matrix agrees with the identity. -/
theorem transvection_of_not (a : ℤ) {i k : Fin 5} (h : ¬(0 = i ∧ 4 = k)) :
    Matrix.transvection (0 : Fin 5) 4 a i k = (1 : Matrix (Fin 5) (Fin 5) ℤ) i k := by
  rw [Matrix.transvection, Matrix.add_apply, Matrix.single_apply, if_neg h, add_zero]

theorem blocks_central (a : Multiplicative ℤ) : blocks (thomCentral ℤ a) = 1 := by
  have h1 : upper (thomCentral ℤ a) = 1 := by
    refine Matrix.ext fun i k ↦ ?_
    have h : ¬((0 : Fin 5) = i.castSucc ∧ (4 : Fin 5) = k.castSucc) := by
      rintro ⟨-, h⟩
      exact (Fin.castSucc_lt_last k).ne h.symm
    exact (transvection_of_not a.toAdd h).trans (one_castSucc i k)
  have h2 : lower (thomCentral ℤ a) = 1 := by
    refine Matrix.ext fun i k ↦ ?_
    have h : ¬((0 : Fin 5) = i.succ ∧ (4 : Fin 5) = k.succ) := by
      rintro ⟨h, -⟩
      exact Fin.succ_ne_zero i h.symm
    exact (transvection_of_not a.toAdd h).trans (one_succ i k)
  change Matrix.fromBlocks (upper (thomCentral ℤ a)) 0 0 (lower (thomCentral ℤ a)) = 1
  rw [h1, h2, Matrix.fromBlocks_one]

/-- A matrix whose two blocks are trivial is a corner matrix. -/
theorem mem_zpowers_of_blocks {g : thomG0 ℤ} (h : blocks g = 1) :
    g ∈ Subgroup.zpowers (thomCentral ℤ (Multiplicative.ofAdd 1)) := by
  have h' : Matrix.fromBlocks (upper g) 0 0 (lower g) = Matrix.fromBlocks 1 0 0 1 :=
    h.trans Matrix.fromBlocks_one.symm
  obtain ⟨hu, -, -, hl⟩ := Matrix.fromBlocks_inj.mp h'
  have hup : ∀ i k : Fin 4, g.1.1 i.castSucc k.castSucc = (1 : Matrix (Fin 4) (Fin 4) ℤ) i k :=
    fun i k ↦ congrFun (congrFun hu i) k
  have hlow : ∀ i k : Fin 4, g.1.1 i.succ k.succ = (1 : Matrix (Fin 4) (Fin 4) ℤ) i k :=
    fun i k ↦ congrFun (congrFun hl i) k
  have hcor : Matrix.transvection (0 : Fin 5) 4 (corner g) 0 4 = corner g :=
    transvection_apply_self fin_zero_ne_four _
  have hg : ∀ i k : Fin 5, g.1.1 i k = Matrix.transvection (0 : Fin 5) 4 (corner g) i k := by
    intro i k
    by_cases hc : 0 = i ∧ 4 = k
    · obtain ⟨rfl, rfl⟩ := hc
      exact hcor.symm
    rw [transvection_of_not _ hc]
    by_cases hi : i = 4
    · rw [hi]
      exact ((mem_thomG0 ℤ).1 g.2).row k
    by_cases hk : k = 0
    · rw [hk]
      exact ((mem_thomG0 ℤ).1 g.2).col i
    by_cases hi0 : i = 0
    · have hk4 : k ≠ Fin.last 4 := fun hk4 ↦ hc ⟨hi0.symm, hk4.symm⟩
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (show i ≠ Fin.last 4 from hi)
      obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.mpr hk4
      rw [hup, one_castSucc]
    · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi0
      obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr hk
      rw [hlow, one_succ]
  have hg' : thomCentral ℤ (Multiplicative.ofAdd (corner g)) = g :=
    Subtype.ext (Subtype.ext (Matrix.ext fun i k ↦ (hg i k).symm))
  exact Subgroup.mem_zpowers_iff.mpr ⟨corner g, (central_zpow _).trans hg'⟩

/-- The same homomorphism with matrices of size `8`. -/
def blocks8 : thomG0 ℤ →* Matrix (Fin (4 + 4)) (Fin (4 + 4)) ℤ :=
  (Matrix.reindexRingEquiv ℤ finSumFinEquiv).toMonoidHom.comp blocks

theorem blocks8_eq_one_iff (g : thomG0 ℤ) :
    blocks8 g = 1 ↔ g ∈ Subgroup.zpowers (thomCentral ℤ (Multiplicative.ofAdd 1)) := by
  constructor
  · intro h
    refine mem_zpowers_of_blocks ((Matrix.reindexRingEquiv ℤ finSumFinEquiv).injective ?_)
    exact h.trans (map_one _).symm
  · intro h
    have h1 : blocks8 (thomCentral ℤ (Multiplicative.ofAdd 1)) = 1 := by
      change Matrix.reindexRingEquiv ℤ finSumFinEquiv (blocks (thomCentral ℤ _)) = 1
      rw [blocks_central, map_one]
    exact Subgroup.zpowers_le.mpr (MonoidHom.mem_ker.mpr h1) h

end Blocks

/-! ### Groups of integral matrices -/

section Integral

variable {Γ : Type} [Group Γ] {n : ℕ}

/-- A homomorphism to integral matrices, read in a commutative ring `A`. -/
def castHom (A : Type) [CommRing A] (f : Γ →* Matrix (Fin n) (Fin n) ℤ) : Γ →* GL (Fin n) A :=
  ((Int.castRingHom A).mapMatrix.toMonoidHom.comp f).toHomUnits

theorem castHom_apply (A : Type) [CommRing A] (f : Γ →* Matrix (Fin n) (Fin n) ℤ) (g : Γ)
    (i k : Fin n) : (castHom A f g).1 i k = (f g i k : A) := rfl

/-- A discrete group of integral matrices is closed in the group of real matrices. -/
theorem isClosedEmbedding_castHom [TopologicalSpace Γ] [DiscreteTopology Γ]
    (f : Γ →* Matrix (Fin n) (Fin n) ℤ) (hf : Function.Injective f) :
    IsClosedEmbedding (castHom ℝ f) := by
  have h0 : IsClosedEmbedding (Pi.map fun _ : Fin n ↦ Pi.map fun _ : Fin n ↦ ((↑) : ℤ → ℝ)) :=
    IsClosedEmbedding.piMap fun _ ↦ IsClosedEmbedding.piMap fun _ ↦ Int.isClosedEmbedding_coe_real
  have h1 : IsClosedEmbedding fun A : Matrix (Fin n) (Fin n) ℤ ↦ A.map ((↑) : ℤ → ℝ) := h0
  have h2 : IsClosedEmbedding f :=
    IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_of_discreteTopology hf
      fun s _ ↦ isClosed_discrete _
  have h12 := h1.comp h2
  have h3 : IsClosedEmbedding fun q ↦ (castHom ℝ f q).1 := h12
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_of_discreteTopology
    (fun a b h ↦ h3.injective (congrArg Units.val h)) fun s hs ↦ ?_
  have h4 : castHom ℝ f '' s = Units.val ⁻¹' ((fun q ↦ (castHom ℝ f q).1) '' s) := by
    ext u
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, rfl⟩
    · rintro ⟨q, hq, h⟩
      exact ⟨q, hq, Units.ext h⟩
  rw [h4]
  exact (h3.isClosedMap s hs).preimage Units.continuous_val

/-- A group of integral matrices is residually finite: reduce the entries modulo an integer. -/
theorem residuallyFinite_of_integral (f : Γ →* Matrix (Fin n) (Fin n) ℤ)
    (hf : Function.Injective f) : Group.ResiduallyFinite Γ := by
  refine Group.residuallyFinite_of_forall_exists_finite_monoidHom fun g hg ↦ ?_
  obtain ⟨i, k, hik⟩ : ∃ i k, f g i k ≠ (1 : Matrix (Fin n) (Fin n) ℤ) i k := by
    by_contra! h
    exact hg (hf ((Matrix.ext h).trans (map_one f).symm))
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (f g i k - (1 : Matrix (Fin n) (Fin n) ℤ) i k).natAbs := ⟨_, rfl⟩
  refine ⟨GL (Fin n) (ZMod (N + 1)), inferInstance, inferInstance, castHom (ZMod (N + 1)) f,
    fun h ↦ hik ?_⟩
  have h1 : (f g i k : ZMod (N + 1)) = (1 : Matrix (Fin n) (Fin n) (ZMod (N + 1))) i k :=
    congrArg (fun u : GL (Fin n) (ZMod (N + 1)) ↦ u.1 i k) h
  have h2 : ((f g i k - (1 : Matrix (Fin n) (Fin n) ℤ) i k : ℤ) : ZMod (N + 1)) = 0 := by
    rw [Int.cast_sub, h1, sub_eq_zero, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  refine sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ (N + 1)).mp h2) ?_)
  rw [Int.abs_eq_natAbs, ← hN]
  exact_mod_cast Nat.lt_succ_self N

end Integral

/-! ### The discrete quotient of the example -/

section Quotient

variable (R : Type) [CommRing R] [CharZero R] [TopologicalSpace R] [IsTopologicalRing R]

/-- The quotient of the example by the clock, as a group of integral matrices of size `8`. -/
def quotientHom : (thomClock R).Q →* Matrix (Fin (4 + 4)) (Fin (4 + 4)) ℤ :=
  QuotientGroup.lift (Subgroup.zpowers (thomClock R).z) blocks8 fun g hg ↦
    MonoidHom.mem_ker.mpr ((blocks8_eq_one_iff g).mpr hg)

theorem quotientHom_injective : Function.Injective (quotientHom R) := by
  rw [injective_iff_map_eq_one]
  intro q hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact (QuotientGroup.eq_one_iff g).mpr ((blocks8_eq_one_iff g).mp hq)

end Quotient

end SoficSectionConjecture
