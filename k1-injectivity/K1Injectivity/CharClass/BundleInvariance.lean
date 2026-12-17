/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleSpace

/-! # Complex vector bundles in the projection model, VI: isomorphism invariance -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open scoped Matrix
open K1Injectivity.STW59

namespace Bundle

section Invariance

variable {X : Type} [TopologicalSpace X] {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A point of `P(p)` absorbs `p` on the right too. -/
theorem absorb_right_of_mem_projSet {p : Bundle X ι} {z : X × Matrix ι ι ℂ}
    (hz : z ∈ projSet p) : z.2 * p z.1 = z.2 := by
  have h := congrArg Matrix.conjTranspose (absorb_of_mem_projSet hz)
  rwa [Matrix.conjTranspose_mul, p.conjTranspose_eq, hz.1] at h

/-- **Conjugating a point of `P(p)` by a partial isometry.**  The hypotheses are
exactly what an isomorphism supplies at one point of the base; stating them
separately lets the same lemma serve both directions of the homeomorphism. -/
theorem conj_mem_projSet {p : Bundle X ι} {q : Bundle X κ} {x : X} {a : Matrix κ ι ℂ}
    (haa : aᴴ * a = p x) (hqa : q x * a = a) {r : Matrix ι ι ℂ}
    (hz : ((x, r) : X × Matrix ι ι ℂ) ∈ projSet p) :
    ((x, a * r * aᴴ) : X × Matrix κ κ ℂ) ∈ projSet q := by
  have hrH : rᴴ = r := hz.1
  have hrr : r * r = r := hz.2.1
  have hpr : p x * r = r := hz.2.2.2
  have hrp : r * p x = r := absorb_right_of_mem_projSet hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hrH,
      Matrix.mul_assoc]
  · calc a * r * aᴴ * (a * r * aᴴ) = a * (r * ((aᴴ * a) * (r * aᴴ))) := by
          simp only [Matrix.mul_assoc]
      _ = a * (r * (p x * (r * aᴴ))) := by rw [haa]
      _ = a * ((r * p x) * (r * aᴴ)) := by simp only [Matrix.mul_assoc]
      _ = a * (r * (r * aᴴ)) := by rw [hrp]
      _ = a * ((r * r) * aᴴ) := by simp only [Matrix.mul_assoc]
      _ = a * (r * aᴴ) := by rw [hrr]
      _ = a * r * aᴴ := by simp only [Matrix.mul_assoc]
  · rw [Matrix.trace_mul_comm]
    calc (aᴴ * (a * r)).trace = ((aᴴ * a) * r).trace := by simp only [Matrix.mul_assoc]
      _ = (p x * r).trace := by rw [haa]
      _ = r.trace := by rw [hpr]
      _ = 1 := hz.2.2.1
  · calc q x * (a * r * aᴴ) = (q x * a) * r * aᴴ := by simp only [Matrix.mul_assoc]
      _ = a * r * aᴴ := by rw [hqa]

/-- The conjugation is undone by the adjoint. -/
theorem conj_conj {p : Bundle X ι} {x : X} {a : Matrix κ ι ℂ} (haa : aᴴ * a = p x)
    {r : Matrix ι ι ℂ} (hz : ((x, r) : X × Matrix ι ι ℂ) ∈ projSet p) :
    aᴴ * (a * r * aᴴ) * (aᴴ)ᴴ = r := by
  have hpr : p x * r = r := hz.2.2.2
  have hrp : r * p x = r := absorb_right_of_mem_projSet hz
  rw [Matrix.conjTranspose_conjTranspose]
  calc aᴴ * (a * r * aᴴ) * a = (aᴴ * a) * (r * (aᴴ * a)) := by simp only [Matrix.mul_assoc]
    _ = p x * (r * p x) := by rw [haa]
    _ = p x * r := by rw [hrp]
    _ = r := hpr

namespace BundleIso

variable {p : Bundle X ι} {q : Bundle X κ}

/-- The adjoint implementer is absorbed by the source projection on the left. -/
theorem conjTranspose_absorb_left (e : BundleIso p q) (x : X) :
    p x * (e.hom x)ᴴ = (e.hom x)ᴴ := by
  have h := congrArg Matrix.conjTranspose (BundleIso.hom_mul_right e x)
  rwa [Matrix.conjTranspose_mul, p.conjTranspose_eq] at h

theorem conjTranspose_mul_conjTranspose (e : BundleIso p q) (x : X) :
    ((e.hom x)ᴴ)ᴴ * (e.hom x)ᴴ = q x := by
  rw [Matrix.conjTranspose_conjTranspose]
  exact e.mul_conjTranspose x

/-! ### The projective bundles correspond -/

theorem conj_mem_projSet_hom (e : BundleIso p q) {z : X × Matrix ι ι ℂ} (hz : z ∈ projSet p) :
    ((z.1, e.hom z.1 * z.2 * (e.hom z.1)ᴴ) : X × Matrix κ κ ℂ) ∈ projSet q :=
  conj_mem_projSet (e.conjTranspose_mul z.1) (BundleIso.hom_mul_left e z.1) hz

theorem conj_mem_projSet_conjTranspose (e : BundleIso p q) {z : X × Matrix κ κ ℂ}
    (hz : z ∈ projSet q) :
    ((z.1, (e.hom z.1)ᴴ * z.2 * ((e.hom z.1)ᴴ)ᴴ) : X × Matrix ι ι ℂ) ∈ projSet p :=
  conj_mem_projSet (BundleIso.conjTranspose_mul_conjTranspose e z.1)
    (BundleIso.conjTranspose_absorb_left e z.1) hz

/-- **Isomorphic bundles have homeomorphic projective bundles, over the base.** -/
def projHomeo (e : BundleIso p q) : Proj p ≃ₜ Proj q where
  toFun z := ⟨((z : X × Matrix ι ι ℂ).1,
      e.hom (z : X × Matrix ι ι ℂ).1 * (z : X × Matrix ι ι ℂ).2
        * (e.hom (z : X × Matrix ι ι ℂ).1)ᴴ), BundleIso.conj_mem_projSet_hom e z.2⟩
  invFun z := ⟨((z : X × Matrix κ κ ℂ).1,
      (e.hom (z : X × Matrix κ κ ℂ).1)ᴴ * (z : X × Matrix κ κ ℂ).2
        * ((e.hom (z : X × Matrix κ κ ℂ).1)ᴴ)ᴴ), BundleIso.conj_mem_projSet_conjTranspose e z.2⟩
  left_inv z := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    exact conj_conj (e.conjTranspose_mul (z : X × Matrix ι ι ℂ).1) z.2
  right_inv z := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    have h := conj_conj (p := q) (a := (e.hom (z : X × Matrix κ κ ℂ).1)ᴴ)
      (BundleIso.conjTranspose_mul_conjTranspose e (z : X × Matrix κ κ ℂ).1) z.2
    simp only [Matrix.conjTranspose_conjTranspose] at h ⊢
    exact h
  continuous_toFun :=
    ((continuous_fst.comp continuous_subtypeVal).prodMk
      (((e.continuous_hom.comp (continuous_fst.comp continuous_subtypeVal)).matrix_mul
        (continuous_snd.comp continuous_subtypeVal)).matrix_mul
        ((e.continuous_hom.comp
          (continuous_fst.comp continuous_subtypeVal)).matrix_conjTranspose))).subtype_mk _
  continuous_invFun :=
    ((continuous_fst.comp continuous_subtypeVal).prodMk
      ((((e.continuous_hom.comp
          (continuous_fst.comp continuous_subtypeVal)).matrix_conjTranspose).matrix_mul
        (continuous_snd.comp continuous_subtypeVal)).matrix_mul
        (((e.continuous_hom.comp
          (continuous_fst.comp continuous_subtypeVal)).matrix_conjTranspose
            ).matrix_conjTranspose))).subtype_mk _

/-- **The tautological lines correspond.**  The implementer is `a x · r`, with no
normalization: `(a r)ᴴ (a r) = r p r = r` and `(a r)(a r)ᴴ = a r aᴴ`. -/
def tautIso (e : BundleIso p q) :
    BundleIso (tautLine p)
      (comap (⟨BundleIso.projHomeo e, (BundleIso.projHomeo e).continuous⟩ : C(Proj p, Proj q))
        (tautLine q)) where
  hom z := e.hom (z : X × Matrix ι ι ℂ).1 * (z : X × Matrix ι ι ℂ).2
  continuous_hom :=
    (e.continuous_hom.comp (continuous_fst.comp continuous_subtypeVal)).matrix_mul
      (continuous_snd.comp continuous_subtypeVal)
  conjTranspose_mul z := by
    have hrH : ((z : X × Matrix ι ι ℂ).2)ᴴ = (z : X × Matrix ι ι ℂ).2 := z.2.1
    have hpr : p (z : X × Matrix ι ι ℂ).1 * (z : X × Matrix ι ι ℂ).2
        = (z : X × Matrix ι ι ℂ).2 := z.2.2.2.2
    have hrp : (z : X × Matrix ι ι ℂ).2 * p (z : X × Matrix ι ι ℂ).1
        = (z : X × Matrix ι ι ℂ).2 := absorb_right_of_mem_projSet z.2
    rw [Matrix.conjTranspose_mul, hrH]
    calc (z : X × Matrix ι ι ℂ).2 * (e.hom (z : X × Matrix ι ι ℂ).1)ᴴ
            * (e.hom (z : X × Matrix ι ι ℂ).1 * (z : X × Matrix ι ι ℂ).2)
        = (z : X × Matrix ι ι ℂ).2 * (((e.hom (z : X × Matrix ι ι ℂ).1)ᴴ
            * e.hom (z : X × Matrix ι ι ℂ).1) * (z : X × Matrix ι ι ℂ).2) := by
          simp only [Matrix.mul_assoc]
      _ = (z : X × Matrix ι ι ℂ).2 * (p (z : X × Matrix ι ι ℂ).1
            * (z : X × Matrix ι ι ℂ).2) := by rw [e.conjTranspose_mul]
      _ = (z : X × Matrix ι ι ℂ).2 * (z : X × Matrix ι ι ℂ).2 := by rw [hpr]
      _ = (z : X × Matrix ι ι ℂ).2 := z.2.2.1
  mul_conjTranspose z := by
    have hrH : ((z : X × Matrix ι ι ℂ).2)ᴴ = (z : X × Matrix ι ι ℂ).2 := z.2.1
    rw [Matrix.conjTranspose_mul, hrH]
    show e.hom (z : X × Matrix ι ι ℂ).1 * (z : X × Matrix ι ι ℂ).2
        * ((z : X × Matrix ι ι ℂ).2 * (e.hom (z : X × Matrix ι ι ℂ).1)ᴴ)
      = e.hom (z : X × Matrix ι ι ℂ).1 * (z : X × Matrix ι ι ℂ).2
        * (e.hom (z : X × Matrix ι ι ℂ).1)ᴴ
    calc e.hom (z : X × Matrix ι ι ℂ).1 * (z : X × Matrix ι ι ℂ).2
            * ((z : X × Matrix ι ι ℂ).2 * (e.hom (z : X × Matrix ι ι ℂ).1)ᴴ)
        = e.hom (z : X × Matrix ι ι ℂ).1 * (((z : X × Matrix ι ι ℂ).2
            * (z : X × Matrix ι ι ℂ).2) * (e.hom (z : X × Matrix ι ι ℂ).1)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = e.hom (z : X × Matrix ι ι ℂ).1 * ((z : X × Matrix ι ι ℂ).2
            * (e.hom (z : X × Matrix ι ι ℂ).1)ᴴ) := by rw [z.2.2.1]
      _ = e.hom (z : X × Matrix ι ι ℂ).1 * (z : X × Matrix ι ι ℂ).2
            * (e.hom (z : X × Matrix ι ι ℂ).1)ᴴ := by simp only [Matrix.mul_assoc]

end BundleIso

end Invariance

end Bundle

/-! ### Dot notation for the three transport methods -/

section Transport

variable {X : Type} [TopologicalSpace X] {ι κ : Type} [Fintype ι] [Fintype κ]
variable {p : Bundle X ι} {q : Bundle X κ}

/-- `Bundle.BundleIso.projHomeo`, placed where dot notation can find it. -/
def BundleIso.toProjHomeo (e : BundleIso p q) : Bundle.Proj p ≃ₜ Bundle.Proj q :=
  Bundle.BundleIso.projHomeo e

/-- `Bundle.BundleIso.tautIso`, placed where dot notation can find it.  The type
is the original's, written out, so that the alias and the original are the same
term at the same type. -/
def BundleIso.toTautIso (e : BundleIso p q) :
    BundleIso (Bundle.tautLine p)
      (Bundle.comap
        (⟨Bundle.BundleIso.projHomeo e, (Bundle.BundleIso.projHomeo e).continuous⟩ :
          C(Bundle.Proj p, Bundle.Proj q))
        (Bundle.tautLine q)) :=
  Bundle.BundleIso.tautIso e

end Transport

end CharClass
end K1Injectivity
