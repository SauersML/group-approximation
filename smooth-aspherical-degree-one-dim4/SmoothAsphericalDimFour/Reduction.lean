/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Smooth.Product
public import SmoothAsphericalDimFour.ManifoldDegree.TopClass
public import SmoothAsphericalDimFour.CircleTopClass

/-!
# What has to be built

`Witness n` is the data of a closed aspherical smooth `n`-manifold with a self-map that is one to one
over a nonempty open set, has nonzero top homology, and on `π₁` is onto and not injective.

* `OpenDim4`: there is a witness in dimension `4`.  **This is the open step.**
* `statement_of_open`: this step gives the theorem in every dimension from `4` on (higher dimensions
  by products with circles).
-/

@[expose] public section

open Set Topology CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff

noncomputable section

namespace SmoothAsphericalDimFour

open SmoothAsphericalDimFour.Aspherical SmoothAsphericalDimFour.Construction

/-- A closed aspherical smooth `n`-manifold with a self-map that forgets a loop. -/
structure Witness (n : ℕ) where
  M : Type
  [top : TopologicalSpace M]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [smooth : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [compact : CompactSpace M]
  [t2 : T2Space M]
  [connected : ConnectedSpace M]
  aspherical : HigherHomotopyTrivial M
  top_ne : ¬ IsZero (Homology n M)
  f : C(M, M)
  U : Set M
  isOpen : IsOpen U
  nonempty : U.Nonempty
  once : ∀ y ∈ U, ∃! x, f x = y
  surj : ∀ x, Function.Surjective (FundamentalGroup.map f x)
  notInj : ∃ x, ¬ Function.Injective (FundamentalGroup.map f x)

/-- The open step: a witness in dimension `4`. -/
def OpenDim4 : Prop := Nonempty (Witness 4)

theorem Witness.succ {n : ℕ} (hn : 1 ≤ n) (w : Witness n) : Nonempty (Witness (n + 1)) := by
  letI := w.top
  letI := w.charts
  haveI := w.smooth
  haveI := w.compact
  haveI := w.t2
  haveI := w.connected
  obtain ⟨C, hC⟩ := Smooth.exists_isManifold_prod_circle (n := n) (M := w.M)
  obtain ⟨x₀, hx₀⟩ := w.notInj
  refine ⟨{ M := w.M × Circle
            charts := C
            smooth := hC
            aspherical := Smooth.higherHomotopyTrivial_prod_circle w.aspherical
            top_ne := not_isZero_homology_prod_circle hn w.top_ne
            f := w.f.prodMap (ContinuousMap.id Circle)
            U := w.U ×ˢ univ
            isOpen := w.isOpen.prod isOpen_univ
            nonempty := w.nonempty.prod univ_nonempty
            once := ?_
            surj := fun p => Smooth.surjective_pi_one_prod w.f p.1 p.2 (w.surj p.1)
            notInj := ⟨(x₀, 1), Smooth.not_injective_pi_one_prod w.f x₀ 1 hx₀⟩ }⟩
  rintro ⟨y, z⟩ ⟨hy, -⟩
  obtain ⟨x, hx, hu⟩ := w.once y hy
  refine ⟨(x, z), Prod.ext hx rfl, ?_⟩
  rintro ⟨x', z'⟩ e
  exact Prod.ext (hu x' (congrArg Prod.fst e)) (congrArg Prod.snd e :)

theorem witness_of_open (h4 : OpenDim4) {n : ℕ} (hn : 4 ≤ n) :
    Nonempty (Witness n) := by
  induction n, hn using Nat.le_induction with
  | base => exact h4
  | succ n hn ih =>
    obtain ⟨w⟩ := ih
    exact w.succ (by omega)

/-- The conclusion of the theorem in dimension `n`, from a witness. -/
theorem Witness.conclusion {n : ℕ} (hn : 2 ≤ n) (w : Witness n) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (f : C(M, M)),
      IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M ∧ CompactSpace M ∧ T2Space M ∧
        ConnectedSpace M ∧ Nonempty (Homology n M ≅ ModuleCat.of ℤ ℤ) ∧
        (∀ k : ℕ, 2 ≤ k → ∀ x : M, Subsingleton (HomotopyGroup.Pi k M x)) ∧
        homologyMap n f = 𝟙 (Homology n M) ∧
        (∀ x : M, Function.Surjective (FundamentalGroup.map f x)) ∧
        ∃ x : M, ¬ Function.Injective (FundamentalGroup.map f x) := by
  letI := w.top
  letI := w.charts
  haveI := w.smooth
  haveI := w.compact
  haveI := w.t2
  haveI := w.connected
  have htop : Nonempty (Homology n w.M ≅ ModuleCat.of ℤ ℤ) :=
    (ManifoldDegree.isZero_or_nonempty_iso_int (M := w.M) hn).resolve_left w.top_ne
  have hdeg := ManifoldDegree.hasDegreeOne_comp_self (M := w.M) hn w.isOpen w.nonempty w.once
  obtain ⟨x₀, hx₀⟩ := w.notInj
  refine ⟨w.M, w.top, w.charts, w.f.comp w.f, w.smooth, w.compact, w.t2, w.connected, htop,
    w.aspherical, hdeg, fun x => ?_, x₀, fun h => hx₀ ?_⟩
  · have h : Function.Surjective
        ((FundamentalGroup.map w.f (w.f x)).comp (FundamentalGroup.map w.f x)) :=
      (w.surj (w.f x)).comp (w.surj x)
    intro g
    obtain ⟨a, ha⟩ := h g
    refine ⟨a, Eq.trans ?_ ha⟩
    obtain ⟨q⟩ := a
    induction q using Path.Homotopic.Quotient.ind
    rfl
  · intro a b hab
    apply h
    have e : ∀ c : FundamentalGroup w.M x₀, FundamentalGroup.map (w.f.comp w.f) x₀ c =
        FundamentalGroup.map w.f (w.f x₀) (FundamentalGroup.map w.f x₀ c) := by
      rintro ⟨q⟩
      induction q using Path.Homotopic.Quotient.ind
      rfl
    rw [e, e, hab]

/-- **The theorem follows from the open step.** -/
theorem statement_of_open (h4 : OpenDim4) (n : ℕ) (hn : 4 ≤ n) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (f : C(M, M)),
      IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M ∧ CompactSpace M ∧ T2Space M ∧
        ConnectedSpace M ∧ Nonempty (Homology n M ≅ ModuleCat.of ℤ ℤ) ∧
        (∀ k : ℕ, 2 ≤ k → ∀ x : M, Subsingleton (HomotopyGroup.Pi k M x)) ∧
        homologyMap n f = 𝟙 (Homology n M) ∧
        (∀ x : M, Function.Surjective (FundamentalGroup.map f x)) ∧
        ∃ x : M, ¬ Function.Injective (FundamentalGroup.map f x) := by
  obtain ⟨w⟩ := witness_of_open h4 hn
  exact w.conclusion (by omega)

end SmoothAsphericalDimFour
