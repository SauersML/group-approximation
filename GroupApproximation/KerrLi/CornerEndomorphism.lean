import GroupApproximation.KerrLi.Interfaces
import GroupApproximation.Kazhdan.KazhdanFiniteGeneration
import GroupApproximation.Pestov91.Kazhdan
import GroupApproximation.Pestov91.LEF

/-!
# From an endomorphism onto a corner to a group endomorphism

Let `R` be a finitely generated ring and `ψ : R → R` an injective additive and multiplicative map
with `e = ψ(1) ≠ 1`. Then `1 + m ↦ 1 + ψ(m)` is an injective endomorphism `φ` of the group
`B = EL₃(R)` of elementary matrices, and the elementary matrices with entries in the corner of
`1 - e` commute with `φ(B)`, but not with each other.

This is the algebraic part of the example (`exists_example_of_corner`); the ring is made in
`Fibonacci.lean`.
-/

open GroupApproximation

namespace KerrLi

namespace Corner

variable {ι R : Type*} [Ring R] (ψ : R →ₙ+* R)

theorem map_mul_matrix [Fintype ι] (A B : Matrix ι ι R) : (A * B).map ψ = A.map ψ * B.map ψ := by
  ext i j
  rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ map_mul ψ _ _

theorem map_add_matrix (A B : Matrix ι ι R) : (A + B).map ψ = A.map ψ + B.map ψ := by
  ext i j
  exact map_add ψ _ _

theorem map_zero_matrix : (0 : Matrix ι ι R).map ψ = 0 := by
  ext i j
  exact map_zero ψ

theorem map_single [DecidableEq ι] (i j : ι) (a : R) :
    (Matrix.single i j a).map ψ = Matrix.single i j (ψ a) := by
  ext k l
  rw [Matrix.map_apply, Matrix.single_apply, Matrix.single_apply]
  split_ifs
  · rfl
  · exact map_zero ψ

variable [Fintype ι] [DecidableEq ι]

/-- The map `1 + m ↦ 1 + ψ(m)` on matrices. -/
def matrixHom : Matrix ι ι R →* Matrix ι ι R where
  toFun M := 1 + (M - 1).map ψ
  map_one' := by rw [sub_self, map_zero_matrix, add_zero]
  map_mul' M N := by
    have h : M * N - 1 = (M - 1) * (N - 1) + ((M - 1) + (N - 1)) := by noncomm_ring
    rw [h, map_add_matrix, map_add_matrix, map_mul_matrix]
    noncomm_ring

theorem matrixHom_apply (M : Matrix ι ι R) : matrixHom ψ M = 1 + (M - 1).map ψ := rfl

theorem matrixHom_injective (hψ : Function.Injective ψ) :
    Function.Injective (matrixHom (ι := ι) ψ) := by
  intro M N h
  rw [matrixHom_apply, matrixHom_apply] at h
  have h1 : (M - 1).map ψ = (N - 1).map ψ := add_left_cancel h
  have h2 : M - 1 = N - 1 := by
    ext i j
    exact hψ (congrFun (congrFun h1 i) j)
  exact sub_left_injective h2

/-- The map on invertible matrices. -/
def unitsHom : (Matrix ι ι R)ˣ →* (Matrix ι ι R)ˣ := Units.map (matrixHom ψ)

theorem unitsHom_injective (hψ : Function.Injective ψ) :
    Function.Injective (unitsHom (ι := ι) ψ) := fun _ _ h ↦
  Units.ext (matrixHom_injective ψ hψ (congrArg Units.val h))

theorem unitsHom_elementaryUnit (i j : ι) (h : i ≠ j) (a : R) :
    unitsHom ψ (elementaryUnit i j h a) = elementaryUnit i j h (ψ a) := by
  refine Units.ext ?_
  change 1 + ((1 + Matrix.single i j a) - 1).map ψ = 1 + Matrix.single i j (ψ a)
  rw [add_sub_cancel_left, map_single]

theorem unitsHom_mem {u : (Matrix ι ι R)ˣ} (hu : u ∈ elementaryGroup ι R) :
    unitsHom ψ u ∈ elementaryGroup ι R := by
  have hle : elementaryGroup ι R ≤ (elementaryGroup ι R).comap (unitsHom ψ) := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, j, h, a, rfl⟩
    change unitsHom ψ (elementaryUnit i j h a) ∈ elementaryGroup ι R
    rw [unitsHom_elementaryUnit]
    exact elementaryUnit_mem i j h (ψ a)
  exact hle hu

/-- The endomorphism of the group of elementary matrices. -/
def elementaryHom : elementaryGroup ι R →* elementaryGroup ι R :=
  ((unitsHom ψ).comp (elementaryGroup ι R).subtype).codRestrict (elementaryGroup ι R)
    fun u ↦ unitsHom_mem ψ u.2

theorem elementaryHom_injective (hψ : Function.Injective ψ) :
    Function.Injective (elementaryHom (ι := ι) ψ) := fun _ _ h ↦
  Subtype.ext (unitsHom_injective ψ hψ (congrArg Subtype.val h))

theorem one_add_mul_comm {S : Type*} [Ring S] {a b : S} (h1 : a * b = 0) (h2 : b * a = 0) :
    (1 + a) * (1 + b) = (1 + b) * (1 + a) := by
  have e1 : (1 + a) * (1 + b) = 1 + a + b := by
    rw [mul_add, mul_one, add_mul, one_mul, h1, add_zero]
  have e2 : (1 + b) * (1 + a) = 1 + b + a := by
    rw [mul_add, mul_one, add_mul, one_mul, h2, add_zero]
  rw [e1, e2, add_right_comm]

theorem corner_mul (r : R) : (1 - ψ 1) * ψ r = 0 := by
  rw [sub_mul, one_mul, ← map_mul, one_mul, sub_self]

theorem mul_corner (r : R) : ψ r * (1 - ψ 1) = 0 := by
  rw [mul_sub, mul_one, ← map_mul, mul_one, sub_self]

theorem corner_mul_corner : (1 - ψ 1) * (1 - ψ 1) = 1 - ψ 1 := by
  rw [mul_sub, corner_mul, sub_zero, mul_one]

/-- Elementary matrices with entry `1 - ψ(1)` commute with the image. -/
theorem commute_elementaryUnit (i j : ι) (h : i ≠ j) (u : (Matrix ι ι R)ˣ) :
    Commute (elementaryUnit i j h (1 - ψ 1)) (unitsHom ψ u) := by
  refine Units.ext ?_
  change (1 + Matrix.single i j (1 - ψ 1)) * (1 + ((u : Matrix ι ι R) - 1).map ψ) =
    (1 + ((u : Matrix ι ι R) - 1).map ψ) * (1 + Matrix.single i j (1 - ψ 1))
  have h1 : Matrix.single i j (1 - ψ 1) * ((u : Matrix ι ι R) - 1).map ψ = 0 := by
    ext k l
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [Matrix.single_apply, Matrix.map_apply]
    split_ifs
    · exact corner_mul ψ _
    · exact zero_mul _
  have h2 : ((u : Matrix ι ι R) - 1).map ψ * Matrix.single i j (1 - ψ 1) = 0 := by
    ext k l
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [Matrix.single_apply, Matrix.map_apply]
    split_ifs
    · exact mul_corner ψ _
    · exact mul_zero _
  exact one_add_mul_comm h1 h2

/-- Two elementary matrices with entry `1 - ψ(1)` that do not commute. -/
theorem not_commute_elementaryUnit (h1 : ψ 1 ≠ 1) :
    ¬ Commute (elementaryUnit (0 : Fin 3) 1 (by decide) (1 - ψ 1))
      (elementaryUnit (1 : Fin 3) 2 (by decide) (1 - ψ 1)) := by
  intro h
  have h2 := elementaryUnit_commutator (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)
    (1 - ψ 1) (1 - ψ 1)
  rw [commutatorElement_eq_one_iff_commute.2 h, corner_mul_corner] at h2
  have h3 : (1 - ψ 1 : R) = 0 :=
    elementaryUnit_injective (0 : Fin 3) 2 (by decide) (by rw [← h2, elementaryUnit_zero])
  exact h1 (sub_eq_zero.1 h3).symm

end Corner

open Corner

/-- **The algebraic part of the example.** -/
theorem exists_example_of_corner {R : Type} [Ring R] [Infinite R]
    (hfg : IsFinitelyGeneratedRing R) (hLEF : Pestov91.IsLEFRing R) (ψ : R →ₙ+* R)
    (hψ : Function.Injective ψ) (h1 : ψ 1 ≠ 1) :
    ∃ (B : Type) (_ : Group B) (φ : B →* B), Function.Injective φ ∧ Countable B ∧ Infinite B ∧
      HasKazhdanPropertyT.{0, 0} B ∧ IsLEF B ∧
        ∃ g c : B, (∀ x : B, Commute g (φ x)) ∧ ¬ Commute g c := by
  have hT : HasKazhdanPropertyT.{0, 0} (elementaryGroup (Fin 3) R) :=
    Pestov91.elementary_hasKazhdanPropertyT hfg le_rfl
  have hg : elementaryUnit (0 : Fin 3) 1 (by decide) (1 - ψ 1) ∈ elementaryGroup (Fin 3) R :=
    elementaryUnit_mem _ _ _ _
  have hc : elementaryUnit (1 : Fin 3) 2 (by decide) (1 - ψ 1) ∈ elementaryGroup (Fin 3) R :=
    elementaryUnit_mem _ _ _ _
  refine ⟨elementaryGroup (Fin 3) R, inferInstance, elementaryHom ψ,
    elementaryHom_injective ψ hψ,
    countable_of_fg (KazhdanFiniteGeneration.fg_of_hasKazhdanPropertyT _ hT),
    elementaryGroup_infinite (0 : Fin 3) 1 (by decide), hT, Pestov91.isLEF_elementaryGroup hLEF,
    ⟨_, hg⟩, ⟨_, hc⟩, fun x ↦ ?_, fun h ↦ ?_⟩
  · have h := commute_elementaryUnit ψ (0 : Fin 3) 1 (by decide) x.1
    exact (commute_iff_eq _ _).2 (Subtype.ext h.eq)
  · exact not_commute_elementaryUnit ψ h1 ((commute_iff_eq _ _).2 (congrArg Subtype.val h.eq))

end KerrLi
