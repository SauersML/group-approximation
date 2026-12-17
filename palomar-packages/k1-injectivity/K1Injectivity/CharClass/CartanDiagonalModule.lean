/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CartanGroupRing

/-! # `W ⊗ S(X)`, built by hand over `F₂` -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Simplicial

namespace K1Injectivity.CharClass

/-- The standard topological `n`-simplex: the model of the acyclic-models
comparison, and the same model underlying Mathlib's singular chain complex
functor (`SimplexCategory.toTop.obj ⦋n⦌` is definitionally what a singular
`n`-simplex of `X` is a map out of). -/
noncomputable def stdSimplexTop (n : ℕ) : TopCat.{0} := SimplexCategory.toTop.obj (⦋n⦌ : SimplexCategory)

/-- The (mod-2) singular boundary, abstractly: for every space and degree, a
`ZMod 2`-linear map dropping the degree by one, natural in the space, squaring
to zero. -/
structure SingularBoundaryData where
  /-- The boundary map `C_{n+1}(X) → C_n(X)`, in the Finsupp presentation of the
  free module on singular simplices, with **group-ring** coefficients.

  Coefficients in `Λ` rather than in `ZMod 2` is a deliberate choice: the
  boundary then composes with the `Λ`-linear differential of `W ⊗ S(X)` with no
  `Finsupp.mapRange` along the structure map in between, and every later proof
  is plain `Λ`-linear algebra.  The price is paid once, at instantiation:
  `Λ` has characteristic two, so `∂∂ = 0` over `ZMod 2` transfers, each
  cancelling pair of composite faces cancelling for the same reason. -/
  bd : ∀ (X : TopCat.{0}) (n : ℕ),
    ((stdSimplexTop (n + 1) ⟶ X) →₀ GroupRingZ2) →ₗ[GroupRingZ2]
      ((stdSimplexTop n ⟶ X) →₀ GroupRingZ2)
  /-- Naturality in the space. -/
  bd_natural : ∀ {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
      (c : (stdSimplexTop (n + 1) ⟶ X) →₀ GroupRingZ2),
      bd Y n (Finsupp.mapDomain (· ≫ f) c) = Finsupp.mapDomain (· ≫ f) (bd X n c)
  /-- `∂ ∘ ∂ = 0`. -/
  bd_bd : ∀ (X : TopCat.{0}) (n : ℕ) (c : (stdSimplexTop (n + 2) ⟶ X) →₀ GroupRingZ2),
      bd X n (bd X (n + 1) c) = 0

variable (data : SingularBoundaryData)

/-- The basis index of `(W ⊗ S(X))_k`: a simplex degree `n ≤ k` together with
an `n`-simplex of `X`.  The implicit `W`-index is `k - n`. -/
abbrev WSIndex (k : ℕ) (X : TopCat.{0}) : Type := Σ n : Fin (k + 1), stdSimplexTop n.val ⟶ X

/-- The underlying type of `(W ⊗ S(X))_k`: the free `Λ`-module on `WSIndex`.

Both this and `WSIndex` are `abbrev`, i.e. reducible, deliberately: `rw` checks
type-correctness at `instances` transparency and will not unfold a plain `def`,
so a semireducible `WSIndex` makes every goal mentioning `p.1` for
`p : WSIndex k X` untouchable by `rw`. -/
abbrev WTensorSMod (X : TopCat.{0}) (k : ℕ) : Type := WSIndex k X →₀ GroupRingZ2

/-! ## The differential, split into its two halves -/

/-- The `W`-half of the differential on a generator: multiply by `1 + t` and drop
the `W`-index by one, keeping the simplex.  Absent exactly when the `W`-index is
already `0`, which is the `Fin.last` branch. -/
noncomputable def wDiffW (X : TopCat.{0}) (k : ℕ) :
    ∀ n : Fin (k + 2), (stdSimplexTop n.val ⟶ X) → WTensorSMod X k :=
  Fin.lastCases (motive := fun n : Fin (k + 2) => (stdSimplexTop n.val ⟶ X) → WTensorSMod X k)
    (fun _ => 0)
    (fun j σ => (1 + groupRingGen) • Finsupp.single (⟨j, σ⟩ : WSIndex k X) (1 : GroupRingZ2))

@[simp] theorem wDiffW_last (X : TopCat.{0}) (k : ℕ)
    (σ : stdSimplexTop (Fin.last (k + 1)).val ⟶ X) : wDiffW X k (Fin.last (k + 1)) σ = 0 := by
  rw [wDiffW, Fin.lastCases_last]

@[simp] theorem wDiffW_castSucc (X : TopCat.{0}) (k : ℕ) (j : Fin (k + 1))
    (σ : stdSimplexTop (Fin.castSucc j).val ⟶ X) :
    wDiffW X k (Fin.castSucc j) σ
      = (1 + groupRingGen) • Finsupp.single (⟨j, σ⟩ : WSIndex k X) (1 : GroupRingZ2) := by
  rw [wDiffW, Fin.lastCases_castSucc]

/-- The simplicial half of the differential on a generator: the boundary of the
simplex, keeping the `W`-index.  Absent exactly in simplex degree `0`, which is
the `Fin.cases` zero branch. -/
noncomputable def wDiffS (data : SingularBoundaryData) (X : TopCat.{0}) (k : ℕ) :
    ∀ n : Fin (k + 2), (stdSimplexTop n.val ⟶ X) → WTensorSMod X k :=
  Fin.cases (motive := fun n : Fin (k + 2) => (stdSimplexTop n.val ⟶ X) → WTensorSMod X k)
    (fun _ => 0)
    (fun m σ => Finsupp.lmapDomain GroupRingZ2 GroupRingZ2
      (fun τ => (⟨m, τ⟩ : WSIndex k X))
      (data.bd X m.val (Finsupp.single σ (1 : GroupRingZ2))))

@[simp] theorem wDiffS_zero (X : TopCat.{0}) (k : ℕ)
    (σ : stdSimplexTop (0 : Fin (k + 2)).val ⟶ X) : wDiffS data X k 0 σ = 0 := by
  rw [wDiffS, Fin.cases_zero]

@[simp] theorem wDiffS_succ (X : TopCat.{0}) (k : ℕ) (m : Fin (k + 1))
    (σ : stdSimplexTop (Fin.succ m).val ⟶ X) :
    wDiffS data X k (Fin.succ m) σ
      = Finsupp.lmapDomain GroupRingZ2 GroupRingZ2 (fun τ => (⟨m, τ⟩ : WSIndex k X))
          (data.bd X m.val (Finsupp.single σ (1 : GroupRingZ2))) := by
  rw [wDiffS, Fin.cases_succ]

/-- The value of the differential on one generator `e_{k+1-n} ⊗ σ` of degree
`k + 1`. -/
noncomputable def wDiffGen (data : SingularBoundaryData) (X : TopCat.{0}) (k : ℕ)
    (n : Fin (k + 2)) (σ : stdSimplexTop n.val ⟶ X) : WTensorSMod X k :=
  wDiffW X k n σ + wDiffS data X k n σ

/-- The differential of `W ⊗ S(X)`, as a `Λ`-linear map. -/
noncomputable def wDiff (data : SingularBoundaryData) (X : TopCat.{0}) (k : ℕ) :
    WTensorSMod X (k + 1) →ₗ[GroupRingZ2] WTensorSMod X k :=
  Finsupp.linearCombination GroupRingZ2 (fun p : WSIndex (k + 1) X => wDiffGen data X k p.1 p.2)

@[simp] theorem wDiff_single (data : SingularBoundaryData) (X : TopCat.{0}) (k : ℕ)
    (p : WSIndex (k + 1) X) :
    wDiff data X k (Finsupp.single p (1 : GroupRingZ2)) = wDiffGen data X k p.1 p.2 := by
  rw [wDiff, Finsupp.linearCombination_single, one_smul]

end K1Injectivity.CharClass
