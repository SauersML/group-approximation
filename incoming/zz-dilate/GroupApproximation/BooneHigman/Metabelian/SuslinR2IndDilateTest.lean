import GroupApproximation.BooneHigman.Metabelian.SuslinR2Family
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Util.CountHeartbeats
import GroupApproximation.Meta.AxiomGuard

/-!
# Rank induction for R2, part 1: dilations `X ↦ b X`

Lane `bh-met-90q`.  These are polynomial lemmas for the rank induction of
`SuslinR2BlockStatement` (`SuslinR2IndFamily.lean`).

* `dilateTest_lift_poly`: **dilation lift**.  Suppose `q` over `R` has image `f(s) p`, and the
  constant term of `p` is `f(c₀)`.  Then `X q'(s X) + c₀`, with `q' = q.divX`, lifts the
  dilate `p(f(s) X)`.  No denominators survive: the factor `f(s)` of `q` is exactly
  absorbed by the dilation.
* `dilateTest_mem_of_dilate`: if `b` is a unit and the dilate `σ(b X)` of a matrix is
  elementary, then so is `σ`, since `X ↦ b⁻¹ X` undoes the dilation.
-/

namespace GroupApproximation
namespace BooneHigman
namespace Metabelian
namespace Absorption

open Polynomial

section Dilate

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `divX` commutes with coefficient maps. -/
theorem dilateTest_map_divX (f : R →+* S) (q : R[X]) : q.divX.map f = (q.map f).divX := by
  ext n
  rw [coeff_map, coeff_divX, coeff_divX, coeff_map]

#audit_axioms GroupApproximation.BooneHigman.Metabelian.Absorption.dilateTest_map_divX

/-- **Dilation lift.**  If `q ↦ f(s) p` and `p(0) = f(c₀)`, then `X q.divX(s X) + c₀` lifts
`p(f(s) X)`. -/
theorem dilateTest_lift_poly (f : R →+* S) (q : R[X]) (p : S[X]) (s c₀ : R)
    (hq : q.map f = C (f s) * p) (h0 : p.coeff 0 = f c₀) :
    (X * (q.divX.comp (C s * X)) + C c₀).map f = p.comp (C (f s) * X) := by
  have hd : q.divX.map f = C (f s) * p.divX := by
    rw [dilateTest_map_divX, hq, divX_C_mul]
  conv_rhs => rw [← X_mul_divX_add p]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_comp]
  rw [hd, h0]
  simp only [add_comp, mul_comp, X_comp, C_comp]
  ring

#audit_axioms GroupApproximation.BooneHigman.Metabelian.Absorption.dilateTest_lift_poly

/-- Dilating by `b` and then by `c`, with `b c = 1`, is the identity. -/
theorem dilateTest_comp_dilate {b c : S} (hbc : b * c = 1) (p : S[X]) :
    (p.comp (C b * X)).comp (C c * X) = p := by
  rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, hbc, C_1, one_mul, comp_X]

#audit_axioms GroupApproximation.BooneHigman.Metabelian.Absorption.dilateTest_comp_dilate

/-- If `ψ ∘ φ = id`, then `φ` and after it `ψ`, applied to all entries, change no matrix. -/
theorem dilateTest_map_leftInverse {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (φ ψ : R →+* R) (hψφ : ∀ a, ψ (φ a) = a) (σ : (Matrix ι ι R)ˣ) :
    elementaryMatrixUnitMap ψ (elementaryMatrixUnitMap φ σ) = σ := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  change ψ (φ ((σ : Matrix ι ι R) i j)) = (σ : Matrix ι ι R) i j
  exact hψφ _

#audit_axioms GroupApproximation.BooneHigman.Metabelian.Absorption.dilateTest_map_leftInverse

/-- **Undoing a ring map with a left inverse.**  If `ψ ∘ φ = id` and `φ(σ)` is elementary,
then so is `σ`. -/
theorem dilateTest_mem_of_leftInverse {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (φ ψ : R →+* R) (hψφ : ∀ a, ψ (φ a) = a) (σ : (Matrix ι ι R)ˣ)
    (h : elementaryMatrixUnitMap φ σ ∈ elementaryGroup ι R) : σ ∈ elementaryGroup ι R := by
  have h1 : elementaryMatrixUnitMap ψ (elementaryMatrixUnitMap φ σ) ∈ elementaryGroup ι R :=
    elementaryGroup_map_le ψ (Subgroup.mem_map_of_mem (elementaryMatrixUnitMap ψ) h)
  rwa [dilateTest_map_leftInverse φ ψ hψφ σ] at h1

#audit_axioms GroupApproximation.BooneHigman.Metabelian.Absorption.dilateTest_mem_of_leftInverse

/-- The dilations by `b` and by `c`, with `b c = 1`, as ring maps: one undoes the other. -/
theorem dilateTest_compRingHom_leftInverse {b c : S} (hbc : b * c = 1) (p : S[X]) :
    compRingHom (C c * X) (compRingHom (C b * X) p) = p := by
  rw [coe_compRingHom_apply, coe_compRingHom_apply]
  exact dilateTest_comp_dilate hbc p

#audit_axioms GroupApproximation.BooneHigman.Metabelian.Absorption.dilateTest_compRingHom_leftInverse

count_heartbeats in
/-- Way `statement`. -/
theorem dilateTest_statement {ι : Type*} [Fintype ι] [DecidableEq ι] {b c : S}
    (hbc : b * c = 1) (σ : (Matrix ι ι S[X])ˣ)
    (h : elementaryMatrixUnitMap (compRingHom (C b * X)) σ ∈ elementaryGroup ι S[X]) :
    b * c = 1 := hbc

count_heartbeats in
/-- Way `asNow`. -/
theorem dilateTest_asNow {ι : Type*} [Fintype ι] [DecidableEq ι] {b c : S}
    (hbc : b * c = 1) (σ : (Matrix ι ι S[X])ˣ)
    (h : elementaryMatrixUnitMap (compRingHom (C b * X)) σ ∈ elementaryGroup ι S[X]) :
    σ ∈ elementaryGroup ι S[X] := 
  dilateTest_mem_of_leftInverse (compRingHom (C b * X)) (compRingHom (C c * X))
    (dilateTest_compRingHom_leftInverse hbc) σ h

count_heartbeats in
/-- Way `explicitRing`. -/
theorem dilateTest_explicitRing {ι : Type*} [Fintype ι] [DecidableEq ι] {b c : S}
    (hbc : b * c = 1) (σ : (Matrix ι ι S[X])ˣ)
    (h : elementaryMatrixUnitMap (compRingHom (C b * X)) σ ∈ elementaryGroup ι S[X]) :
    σ ∈ elementaryGroup ι S[X] := by
  refine @dilateTest_mem_of_leftInverse ι S[X] _ _ _ (compRingHom (C b * X)) (compRingHom (C c * X)) ?_ σ h
  exact fun p ↦ dilateTest_compRingHom_leftInverse hbc p

count_heartbeats in
/-- Way `firstKey`. -/
theorem dilateTest_firstKey {ι : Type*} [Fintype ι] [DecidableEq ι] {b c : S}
    (hbc : b * c = 1) (σ : (Matrix ι ι S[X])ˣ)
    (h : elementaryMatrixUnitMap (compRingHom (C b * X)) σ ∈ elementaryGroup ι S[X]) :
    σ ∈ elementaryGroup ι S[X] := by
  have key := dilateTest_mem_of_leftInverse (ι := ι) (R := S[X]) _ _ (dilateTest_compRingHom_leftInverse hbc)
  exact key σ h

count_heartbeats in
/-- Way `generalised`. -/
theorem dilateTest_generalised {ι : Type*} [Fintype ι] [DecidableEq ι] {b c : S}
    (hbc : b * c = 1) (σ : (Matrix ι ι S[X])ˣ)
    (h : elementaryMatrixUnitMap (compRingHom (C b * X)) σ ∈ elementaryGroup ι S[X]) :
    σ ∈ elementaryGroup ι S[X] := by
  have key := dilateTest_compRingHom_leftInverse (S := S) hbc
  generalize compRingHom (C b * X) = φ at h key
  generalize compRingHom (C c * X) = ψ at key
  exact dilateTest_mem_of_leftInverse φ ψ key σ h

end Dilate

end Absorption
end Metabelian
end BooneHigman
end GroupApproximation
