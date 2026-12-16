/-
Adapted from https://github.com/akopjan/HamSandwich (Apache License 2.0). Its files have no
copyright line. Copyright (c) 2026 Sauers for the changes, which are named below.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import DegreeOneSelfMap.Topology.SubdivisionBoundary

/-!
# The cone operator on affine chains

The cone over a chain with a new first vertex.

Adapted from `akopjan/HamSandwich` (Apache License 2.0, written for Lean 4.28), commit
`76202dbbb6610ffcebbccfbf7a56f833a4c2a376`. Changed first for Lean and Mathlib 4.32 and then for 4.37;
shortened to what is used here, renamed and merged.
-/

@[expose] public section

set_option autoImplicit false

-- The older description of the standard simplex, as a set of functions, is used on purpose.
set_option linter.deprecated false
-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

section

open scoped BigOperators
open Finset

namespace DegreeOneSelfMap.Singular

namespace AffineBarycentricSubdivision

/-! ## 1. The normalized tail of a point of `Δᵏ⁺¹` -/

/-- The (un-normalized) coordinate function of the normalized tail of a point
`x : Δᵏ⁺¹`: the `i`-th coordinate is `x_{i+1} / (1 - x₀)`.  (Lean's `/0 = 0`
convention makes this total; the genuine simplex point is `coneTail` below.) -/
noncomputable def coneTailFun {k : ℕ} (x : Delta (k + 1)) : Fin (k + 1) → ℝ :=
  fun i => (x : Fin (k + 1 + 1) → ℝ) i.succ / (1 - (x : Fin (k + 1 + 1) → ℝ) 0)

end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

section

namespace DegreeOneSelfMap.Singular

namespace AffineBarycentricSubdivision

/-- When `x₀ ≠ 1`, the normalized tail coordinates form a genuine point of `Δᵏ`. -/
theorem coneTailFun_mem {k : ℕ} (x : Delta (k + 1))
    (hx : (x : Fin (k + 1 + 1) → ℝ) 0 ≠ 1) :
    coneTailFun x ∈ stdSimplex ℝ (Fin (k + 1)) := by
  refine' ⟨ fun i => _, _ ⟩;
  · exact div_nonneg ( x.2.1 _ ) ( sub_nonneg.2 ( x.2.2 ▸ Finset.single_le_sum ( fun a _ => x.2.1 a ) ( Finset.mem_univ 0 ) ) );
  · have h_sum : ∑ i : Fin (k + 1), (x : Fin (k + 1 + 1) → ℝ) i.succ = 1 - (x : Fin (k + 1 + 1) → ℝ) 0 := by
      apply eq_sub_of_add_eq'
      rw [← Fin.sum_univ_succ]
      exact x.2.2
    unfold coneTailFun;
    rw [ ← Finset.sum_div, h_sum, div_self ( sub_ne_zero_of_ne <| Ne.symm hx ) ]

end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

section

namespace DegreeOneSelfMap.Singular

namespace AffineBarycentricSubdivision

/-- The normalized tail of `x : Δᵏ⁺¹`, as a point of `Δᵏ`.  Away from the apex
(`x₀ = 1`) it is the genuine normalized tail; at the apex it is given an
irrelevant fallback value. -/
noncomputable def coneTail {k : ℕ} (x : Delta (k + 1)) : Delta k :=
  if h : (x : Fin (k + 1 + 1) → ℝ) 0 = 1 then stdSimplex.vertex (0 : Fin (k + 1))
  else ⟨coneTailFun x, coneTailFun_mem x h⟩

/-
Coordinate formula for `coneTail` away from the apex.
-/
theorem coneTail_apply {k : ℕ} (x : Delta (k + 1))
    (hx : (x : Fin (k + 1 + 1) → ℝ) 0 ≠ 1) (i : Fin (k + 1)) :
    (coneTail x : Fin (k + 1) → ℝ) i
      = (x : Fin (k + 1 + 1) → ℝ) i.succ / (1 - (x : Fin (k + 1 + 1) → ℝ) 0) := by
  unfold coneTail
  rw [dite_eq_right hx]
  rfl

end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

section

namespace DegreeOneSelfMap.Singular

namespace AffineBarycentricSubdivision

/-- The coordinates of the affine cone over `τ` with apex `v`. -/
noncomputable def affineConeMapFun {n k : ℕ} (v : Delta n) (τ : Delta k → Delta n)
    (x : Delta (k + 1)) : Fin (n + 1) → ℝ :=
  fun j => (x : Fin (k + 1 + 1) → ℝ) 0 * (v : Fin (n + 1) → ℝ) j
      + (1 - (x : Fin (k + 1 + 1) → ℝ) 0) * ((τ (coneTail x)) : Fin (n + 1) → ℝ) j

/-
The cone coordinate function always defines a point of `Δⁿ`.
-/
theorem affineConeMapFun_mem {n k : ℕ} (v : Delta n) (τ : Delta k → Delta n)
    (x : Delta (k + 1)) : affineConeMapFun v τ x ∈ stdSimplex ℝ (Fin (n + 1)) := by
  refine' ⟨ fun j => _, _ ⟩;
  · exact add_nonneg ( mul_nonneg ( stdSimplex.zero_le x 0 ) ( stdSimplex.zero_le v j ) ) ( mul_nonneg ( sub_nonneg.mpr ( stdSimplex.le_one x 0 ) ) ( stdSimplex.zero_le ( τ ( coneTail x ) ) j ) );
  · show ∑ j : Fin (n + 1), ((x : Fin (k + 1 + 1) → ℝ) 0 * (v : Fin (n + 1) → ℝ) j
      + (1 - (x : Fin (k + 1 + 1) → ℝ) 0) * ((τ (coneTail x)) : Fin (n + 1) → ℝ) j) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, stdSimplex.sum_eq_one,
      stdSimplex.sum_eq_one]
    ring

/-- **The affine cone map** `Cone_v(τ) : Δᵏ⁺¹ → Δⁿ`. -/
noncomputable def affineConeMap {n k : ℕ} (v : Delta n) (τ : Delta k → Delta n) :
    Delta (k + 1) → Delta n :=
  fun x => ⟨affineConeMapFun v τ x, affineConeMapFun_mem v τ x⟩

@[simp] theorem affineConeMap_coord {n k : ℕ} (v : Delta n) (τ : Delta k → Delta n)
    (x : Delta (k + 1)) (j : Fin (n + 1)) :
    (affineConeMap v τ x : Fin (n + 1) → ℝ) j
      = (x : Fin (k + 1 + 1) → ℝ) 0 * (v : Fin (n + 1) → ℝ) j
        + (1 - (x : Fin (k + 1 + 1) → ℝ) 0) * ((τ (coneTail x)) : Fin (n + 1) → ℝ) j := rfl

end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

section

namespace DegreeOneSelfMap.Singular

namespace AffineBarycentricSubdivision

/-! ## Continuity and the bundled continuous cone map -/

/-- `coneTail` is continuous away from the apex. -/
theorem continuousOn_coneTail {k : ℕ} :
    ContinuousOn (coneTail (k := k)) {x : Delta (k + 1) | (x : Fin (k + 1 + 1) → ℝ) 0 ≠ 1} := by
  -- Write `S := {x : Delta (k+1) | (x:_) 0 ≠ 1}`.
  set S : Set (Delta (k + 1)) := {x | x 0 ≠ 1};
  have h_cont_tail : ContinuousOn (fun x : Delta (k + 1) => (coneTail x : Fin (k + 1) → ℝ)) S := by
    refine' ContinuousOn.congr _ _;
    exact fun x i => ( x : Fin ( k + 1 + 1 ) → ℝ ) i.succ / ( 1 - ( x : Fin ( k + 1 + 1 ) → ℝ ) 0 );
    · exact continuousOn_pi.mpr fun i => ContinuousOn.div ( continuous_apply _ |> Continuous.comp_continuousOn <| continuous_subtypeVal.continuousOn ) ( continuousOn_const.sub <| continuous_apply _ |> Continuous.comp_continuousOn <| continuous_subtypeVal.continuousOn ) fun x (hx : (x : Fin (k + 1 + 1) → ℝ) 0 ≠ 1) => sub_ne_zero_of_ne <| Ne.symm hx;
    · intro x hx; funext i; exact coneTail_apply x hx i;
  exact Topology.IsInducing.subtypeVal.continuousOn_iff.mpr h_cont_tail

/-
The cone of a continuous `τ` over `v` is continuous.
-/
theorem continuous_affineConeMap {n k : ℕ} (v : Delta n) (τ : C(Delta k, Delta n)) :
    Continuous (affineConeMap v (⇑τ)) := by
  refine continuous_induced_rng.mpr ?_
  refine continuous_pi fun j => ?_
  have h0 : Continuous fun x : Delta (k + 1) => (x : Fin (k + 1 + 1) → ℝ) 0 :=
    (continuous_apply (0 : Fin (k + 1 + 1))).comp continuous_subtypeVal
  have hj : Continuous fun z : Delta n => (z : Fin (n + 1) → ℝ) j :=
    (continuous_apply j).comp continuous_subtypeVal
  have hopen : IsOpen {x : Delta (k + 1) | (x : Fin (k + 1 + 1) → ℝ) 0 ≠ 1} :=
    isOpen_ne_fun h0 continuous_const
  -- The second summand is continuous away from the apex, and tends to `0` at the apex.
  have hB_cont : Continuous (fun x : Delta (k + 1) => (1 - (x : Fin (k + 1 + 1) → ℝ) 0)
      * ((τ (coneTail x)) : Fin (n + 1) → ℝ) j) := by
    refine continuous_iff_continuousAt.mpr ?_
    intro x
    by_cases hx : (x : Fin (k + 1 + 1) → ℝ) 0 = 1
    · refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have habs : Continuous fun e : Delta (k + 1) => |1 - (e : Fin (k + 1 + 1) → ℝ) 0| :=
        (continuous_const.sub h0).abs
      have hlim : Filter.Tendsto (fun e : Delta (k + 1) => |1 - (e : Fin (k + 1 + 1) → ℝ) 0|)
          (nhds x) (nhds 0) := by
        refine habs.tendsto' x 0 ?_
        show |1 - (x : Fin (k + 1 + 1) → ℝ) 0| = 0
        rw [hx, sub_self, abs_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun e => ?_) hlim
      show ‖(1 - (e : Fin (k + 1 + 1) → ℝ) 0) * ((τ (coneTail e)) : Fin (n + 1) → ℝ) j
        - (1 - (x : Fin (k + 1 + 1) → ℝ) 0) * ((τ (coneTail x)) : Fin (n + 1) → ℝ) j‖
          ≤ |1 - (e : Fin (k + 1 + 1) → ℝ) 0|
      rw [hx, sub_self, zero_mul, sub_zero, Real.norm_eq_abs, abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨?_, ?_⟩)
      · linarith [stdSimplex.zero_le (τ (coneTail e)) j]
      · exact stdSimplex.le_one (τ (coneTail e)) j
    · have h1 : ContinuousAt (coneTail (k := k)) x :=
        continuousOn_coneTail.continuousAt (hopen.mem_nhds hx)
      have h2 := ContinuousAt.comp (x := x) (hj.comp τ.continuous).continuousAt h1
      exact ContinuousAt.mul (continuous_const.sub h0).continuousAt h2
  have hsum : Continuous (fun x : Delta (k + 1) =>
      (x : Fin (k + 1 + 1) → ℝ) 0 * (v : Fin (n + 1) → ℝ) j
        + (1 - (x : Fin (k + 1 + 1) → ℝ) 0) * ((τ (coneTail x)) : Fin (n + 1) → ℝ) j) :=
    (h0.mul continuous_const).add hB_cont
  exact hsum

/-- **The bundled continuous cone map** `Cone_v(τ) : C(Δᵏ⁺¹, Δⁿ)`. -/
noncomputable def affineConeContinuousMap {n k : ℕ} (v : Delta n) (τ : C(Delta k, Delta n)) :
    C(Delta (k + 1), Delta n) :=
  ⟨affineConeMap v (⇑τ), continuous_affineConeMap v τ⟩

@[simp] theorem affineConeContinuousMap_apply {n k : ℕ} (v : Delta n) (τ : C(Delta k, Delta n))
    (x : Delta (k + 1)) : affineConeContinuousMap v τ x = affineConeMap v (⇑τ) x := rfl
end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

section

namespace DegreeOneSelfMap.Singular

namespace AffineBarycentricSubdivision

/-- The coordinate `k.succAbove t` of the `k`-th coface is the coordinate `t` of the point. -/
theorem cofaceTop_apply_succAbove (n : ℕ) (k : Fin (n + 2)) (t : Fin (n + 1)) (y : Delta n) :
    (cofaceTop n k y : Fin (n + 2) → ℝ) (k.succAbove t) = y t := by
  show (stdSimplex.map (S := ℝ) (Fin.succAbove k) y : Fin (n + 2) → ℝ) (k.succAbove t) = y t
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single t]
  · intro b hb hbt
    exact (hbt (Fin.succAbove_right_injective (Finset.mem_filter.mp hb).2)).elim
  · intro h
    exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim

/-- For the coface deleting vertex zero, every successor coordinate is the
corresponding coordinate of the original simplex. -/
theorem cofaceTop_zero_succ (k : ℕ) (i : Fin (k + 1)) (y : Delta k) :
    (cofaceTop k 0 y : Fin (k + 2) → ℝ) i.succ = y i := by
  have h := cofaceTop_apply_succAbove k 0 i y
  rwa [Fin.succAbove_zero] at h

/-- A coface that keeps vertex zero keeps the coordinate zero. -/
theorem cofaceTop_succ_zero {k : ℕ} (j : Fin (k + 1)) (y : Delta k) :
    (cofaceTop k j.succ y : Fin (k + 2) → ℝ) 0 = y 0 := by
  have h := cofaceTop_apply_succAbove k j.succ 0 y
  rwa [Fin.succ_succAbove_zero] at h

end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

section

namespace DegreeOneSelfMap.Singular

namespace AffineBarycentricSubdivision

/-- Deleting the apex and then taking the normalized tail recovers the base
simplex. -/
theorem coneTail_cofaceTop_zero (k : ℕ) (y : Delta k) :
    coneTail (cofaceTop k 0 y) = y := by
  apply stdSimplex.ext
  funext i
  rw [coneTail_apply]
  · simp [cofaceTop_zero_succ, cofaceTop_apply_base]
  · simp [cofaceTop_apply_base]

end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

section

namespace DegreeOneSelfMap.Singular

namespace AffineBarycentricSubdivision

/-! ## 5. Face formulas -/

/-
**Face opposite the apex.** Restricting the cone along the `0`-th coface
recovers the base simplex `τ`.
-/
theorem cone_face_zero {n k : ℕ} (v : Delta n) (τ : Delta k → Delta n) :
    (fun y : Delta k => affineConeMap v τ (cofaceTop k 0 y)) = τ := by
  funext y
  apply stdSimplex.ext
  funext j
  rw [affineConeMap_coord, coneTail_cofaceTop_zero, cofaceTop_apply_base, zero_mul, zero_add,
    sub_zero, one_mul]
end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

section

namespace DegreeOneSelfMap.Singular

namespace AffineBarycentricSubdivision

/-
**Tail commutes with internal cofaces.** For `y` away from the apex, the
normalized tail of `cofaceTop (k+1) (j+1) y` is the `j`-th coface of the
normalized tail of `y`.
-/
theorem coneTail_cofaceTop_succ {k : ℕ} (j : Fin (k + 1 + 1)) (y : Delta (k + 1))
    (hy : (y : Fin (k + 1 + 1) → ℝ) 0 ≠ 1) :
    coneTail (cofaceTop (k + 1) j.succ y) = cofaceTop k j (coneTail y) := by
  have h0 : (cofaceTop (k + 1) j.succ y : Fin (k + 1 + 1 + 1) → ℝ) 0 = y 0 :=
    cofaceTop_succ_zero j y
  have h1 : (cofaceTop (k + 1) j.succ y : Fin (k + 1 + 1 + 1) → ℝ) 0 ≠ 1 := by
    rw [h0]
    exact hy
  apply stdSimplex.ext
  funext i
  rw [coneTail_apply _ h1, h0]
  rcases Fin.eq_self_or_eq_succAbove j i with hi | ⟨t, hi⟩
  · rw [hi, cofaceTop_apply_base, cofaceTop_apply_base, zero_div]
  · rw [hi, cofaceTop_apply_succAbove, coneTail_apply _ hy, ← Fin.succ_succAbove_succ,
      cofaceTop_apply_succAbove]
end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

section

namespace DegreeOneSelfMap.Singular

namespace AffineBarycentricSubdivision

/-
**Every other face.** Restricting the cone along the `(j+1)`-th coface gives
the cone over the `j`-th face of `τ`.
-/
theorem cone_face_succ {n k : ℕ} (v : Delta n) (τ : Delta (k + 1) → Delta n)
    (j : Fin (k + 1 + 1)) :
    (fun y : Delta (k + 1) => affineConeMap v τ (cofaceTop (k + 1) j.succ y))
      = (fun y : Delta (k + 1) => affineConeMap v (fun z : Delta k => τ (cofaceTop k j z)) y) := by
  funext y
  apply stdSimplex.ext
  funext c
  have h0 : (cofaceTop (k + 1) j.succ y : Fin (k + 1 + 1 + 1) → ℝ) 0 = y 0 :=
    cofaceTop_succ_zero j y
  rw [affineConeMap_coord, affineConeMap_coord, h0]
  by_cases hy : (y : Fin (k + 1 + 1) → ℝ) 0 = 1
  · rw [hy, sub_self, zero_mul, zero_mul]
  · rw [coneTail_cofaceTop_succ j y hy]
end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

section

open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits

namespace DegreeOneSelfMap.Singular

namespace AffineBarycentricSubdivision

/-! ## 6. The cone on singular simplices and chains of `Δⁿ` -/

/-- The cone of a singular `k`-simplex of `Δⁿ` over `v`, as a singular
`(k+1)`-simplex of `Δⁿ`. -/
noncomputable def coneSimplex (n k : ℕ) (v : Delta n)
    (σ : singularSimplices (TopCat.of (Delta n)) k) :
    singularSimplices (TopCat.of (Delta n)) (k + 1) :=
  continuousMapAsSingularSimplex (TopCat.of (Delta n)) (k + 1)
    (affineConeContinuousMap v (singularSimplexAsContinuousMap (TopCat.of (Delta n)) k σ))

/-- The continuous map underlying `coneSimplex`. -/
theorem coneSimplex_continuousMap (n k : ℕ) (v : Delta n)
    (σ : singularSimplices (TopCat.of (Delta n)) k) :
    singularSimplexAsContinuousMap (TopCat.of (Delta n)) (k + 1) (coneSimplex n k v σ)
      = affineConeContinuousMap v (singularSimplexAsContinuousMap (TopCat.of (Delta n)) k σ) := by
  exact asContinuousMap_asSimplex _ _ _

end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

section

open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits

namespace DegreeOneSelfMap.Singular

namespace AffineBarycentricSubdivision

/-
**Apex face of `coneSimplex`.** The `0`-th boundary face of the cone of `σ`
is `σ`.
-/
theorem coneSimplex_face_zero (n k : ℕ) (v : Delta n)
    (σ : singularSimplices (TopCat.of (Delta n)) k) :
    AlexanderWhitney.faceSimplex (TopCat.of (Delta n)) k 0 (coneSimplex n k v σ) = σ := by
  apply singularSimplices_ext
  rw [faceSimplex_continuousMap, coneSimplex_continuousMap]
  apply ContinuousMap.ext
  intro y
  exact congrFun
    (cone_face_zero v
      (fun z => singularSimplexAsContinuousMap (TopCat.of (Delta n)) k σ z)) y
end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

section

open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits

namespace DegreeOneSelfMap.Singular

namespace AffineBarycentricSubdivision

/-
**Internal faces of `coneSimplex`.** The `(j+1)`-th boundary face of the cone
of `σ` is the cone of the `j`-th boundary face of `σ`.
-/
theorem coneSimplex_face_succ (n k : ℕ) (v : Delta n)
    (σ : singularSimplices (TopCat.of (Delta n)) (k + 1)) (j : Fin (k + 1 + 1)) :
    AlexanderWhitney.faceSimplex (TopCat.of (Delta n)) (k + 1) j.succ (coneSimplex n (k + 1) v σ)
      = coneSimplex n k v (AlexanderWhitney.faceSimplex (TopCat.of (Delta n)) k j σ) := by
  apply singularSimplices_ext
  rw [faceSimplex_continuousMap, coneSimplex_continuousMap,
    coneSimplex_continuousMap, faceSimplex_continuousMap]
  apply ContinuousMap.ext
  intro y
  exact congrFun
    (cone_face_succ v
      (singularSimplexAsContinuousMap (TopCat.of (Delta n)) (k + 1) σ) j) y
end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

section

open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits

namespace DegreeOneSelfMap.Singular

namespace AffineBarycentricSubdivision

/-! ## 7. The cone on chains -/

/-- The cone of a basis generator `[σ]`. -/
noncomputable def coneGenerator (R : Type) [CommRing R] (n k : ℕ) (v : Delta n)
    (σ : singularSimplices (TopCat.of (Delta n)) k) :
    singularChainGroup R (TopCat.of (Delta n)) (k + 1) :=
  chainGenerator R (TopCat.of (Delta n)) (k + 1) (coneSimplex n k v σ)

/-- The `R`-linear map `R → C_{k+1}(Δⁿ; R)` sending `1` to `coneGenerator … σ`. -/
noncomputable def coneGeneratorHom (R : Type) [CommRing R] (n k : ℕ) (v : Delta n)
    (σ : singularSimplices (TopCat.of (Delta n)) k) :
    ModuleCat.of R R ⟶ singularChainGroup R (TopCat.of (Delta n)) (k + 1) :=
  ModuleCat.ofHom
    { toFun := fun r => r • coneGenerator R n k v σ
      map_add' := by
        intro r s
        exact add_smul r s _
      map_smul' := by
        intro a r
        exact mul_smul a r _ }

/-- **The cone operator on chains** `Cone_v : C_k(Δⁿ; R) → C_{k+1}(Δⁿ; R)`. -/
noncomputable def coneLinearMap (R : Type) [CommRing R] (n k : ℕ) (v : Delta n) :
    singularChainGroup R (TopCat.of (Delta n)) k
      ⟶ singularChainGroup R (TopCat.of (Delta n)) (k + 1) :=
  Sigma.desc fun σ : singularSimplices (TopCat.of (Delta n)) k => coneGeneratorHom R n k v σ

/-
The cone operator has the prescribed value on a basis generator.
-/
theorem coneLinearMap_generator (R : Type) [CommRing R] (n k : ℕ) (v : Delta n)
    (σ : singularSimplices (TopCat.of (Delta n)) k) :
    (coneLinearMap R n k v).hom (chainGenerator R (TopCat.of (Delta n)) k σ)
      = coneGenerator R n k v σ := by
  have h : Sigma.ι (fun (_ : singularSimplices (TopCat.of (Delta n)) k) =>
        ModuleCat.of R R) σ ≫ coneLinearMap R n k v
      = coneGeneratorHom R n k v σ := Sigma.ι_comp_desc _ _
  have h2 := congrArg
    (fun f : ModuleCat.of R R ⟶ singularChainGroup R (TopCat.of (Delta n)) (k + 1) =>
      f.hom (1 : R)) h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  refine h2.trans ?_
  rw [coneGeneratorHom]
  show (1 : R) • coneGenerator R n k v σ = _
  rw [one_smul]
end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

section

open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits

namespace DegreeOneSelfMap.Singular

namespace AffineBarycentricSubdivision

/-
**Boundary of the cone (successor degree).** For `σ` of degree `m+1`,
`∂ Cone_v([σ]) = [σ] - Cone_v(∂[σ])`.
-/
theorem singularBoundary_coneGenerator_succ (R : Type) [CommRing R] (n m : ℕ) (v : Delta n)
    (σ : singularSimplices (TopCat.of (Delta n)) (m + 1)) :
    (singularBoundary R (TopCat.of (Delta n)) (m + 1)).hom (coneGenerator R n (m + 1) v σ)
      = chainGenerator R (TopCat.of (Delta n)) (m + 1) σ
        - (coneLinearMap R n m v).hom
            ((singularBoundary R (TopCat.of (Delta n)) m).hom
              (chainGenerator R (TopCat.of (Delta n)) (m + 1) σ)) := by
  have h0 : ((-1 : R) ^ (0 : Fin (m + 1 + 2)).val) • chainGenerator R (TopCat.of (Delta n)) (m + 1)
        (AlexanderWhitney.faceSimplex (TopCat.of (Delta n)) (m + 1) 0 (coneSimplex n (m + 1) v σ))
      = chainGenerator R (TopCat.of (Delta n)) (m + 1) σ := by
    have e : (0 : Fin (m + 1 + 2)).val = 0 := rfl
    rw [coneSimplex_face_zero, e, pow_zero, one_smul]
  have h1 : ∀ i : Fin (m + 1 + 1),
      ((-1 : R) ^ i.succ.val) • chainGenerator R (TopCat.of (Delta n)) (m + 1)
          (AlexanderWhitney.faceSimplex (TopCat.of (Delta n)) (m + 1) i.succ
            (coneSimplex n (m + 1) v σ))
        = -(((-1 : R) ^ i.val) • coneGenerator R n m v
            (AlexanderWhitney.faceSimplex (TopCat.of (Delta n)) m i σ)) := by
    intro i
    rw [coneSimplex_face_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
    rfl
  have h2 : ∑ i : Fin (m + 1 + 1),
      ((-1 : R) ^ i.succ.val) • chainGenerator R (TopCat.of (Delta n)) (m + 1)
          (AlexanderWhitney.faceSimplex (TopCat.of (Delta n)) (m + 1) i.succ
            (coneSimplex n (m + 1) v σ))
        = -((coneLinearMap R n m v).hom ((singularBoundary R (TopCat.of (Delta n)) m).hom
            (chainGenerator R (TopCat.of (Delta n)) (m + 1) σ))) := by
    rw [singularBoundary_chainGenerator_formula, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, coneLinearMap_generator]
    exact h1 i
  rw [coneGenerator, singularBoundary_chainGenerator_formula, sub_eq_add_neg]
  exact (Fin.sum_univ_succ _).trans (congrArg₂ (· + ·) h0 h2)
end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

section

open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits

namespace DegreeOneSelfMap.Singular

namespace AffineBarycentricSubdivision

/-
**The cone chain-homotopy identity (successor degree).**
`∂ ∘ Cone + Cone ∘ ∂ = id` on `C_{m+1}(Δⁿ; R)`.
-/
theorem singularBoundary_coneLinearMap (R : Type) [CommRing R] (n m : ℕ) (v : Delta n) :
    coneLinearMap R n (m + 1) v ≫ singularBoundary R (TopCat.of (Delta n)) (m + 1)
        + singularBoundary R (TopCat.of (Delta n)) m ≫ coneLinearMap R n m v
      = 𝟙 (singularChainGroup R (TopCat.of (Delta n)) (m + 1)) := by
  apply Sigma.hom_ext
  intro σ
  ext
  change
    (singularBoundary R (TopCat.of (Delta n)) (m + 1)).hom
        ((coneLinearMap R n (m + 1) v).hom
          (chainGenerator R (TopCat.of (Delta n)) (m + 1) σ))
      + (coneLinearMap R n m v).hom
          ((singularBoundary R (TopCat.of (Delta n)) m).hom
            (chainGenerator R (TopCat.of (Delta n)) (m + 1) σ))
      = chainGenerator R (TopCat.of (Delta n)) (m + 1) σ
  rw [coneLinearMap_generator, singularBoundary_coneGenerator_succ]
  abel
end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end
