/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.Incl
public import SmoothAsphericalDimFour.Geometry.Setup

/-!
# `lem:incl` for the piece

`exists_incl`: with all constants chosen, `lambda ∘ J` maps `L₁` into `Θ`, and followed by `phi` it is
homotopic to the inclusion of `L₁` into the space of tori of `L`.
-/

@[expose] public section

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SmoothAsphericalDimFour.Planes

open SmoothAsphericalDimFour.Geometry SmoothAsphericalDimFour.Aspherical

/-- The first square of `L`. -/
def sq0 : Thicken.Cell 4 := ![(0, false), (0, true), (-1, false), (0, true)]

theorem sq0_mem : sq0 ∈ Squares.squaresL := by
  have h : Squares.squaresL.any (cellEq sq0) = true := by decide +kernel
  obtain ⟨t, ht, he⟩ := List.any_eq_true.1 h
  rw [eq_of_cellEq he]
  exact ht

seal SmoothAsphericalDimFour.Squares.squaresL

theorem mem_centresL {σ : Thicken.Cell 4} (h : σ ∈ Squares.squaresL) {c : Fin 4 → ℤ}
    (hc : c ∈ centres σ) : c ∈ centresL := by
  unfold centresL
  exact Finset.mem_biUnion.2 ⟨σ, List.mem_toFinset.2 h, hc⟩

instance : Nonempty VertL := by
  let t : TriData :=
    { v := ![0, 0, -4, 0], i := 1, j := 3, σ := 1, ς := 1
      even := fun l => by fin_cases l <;> decide
      ne := by decide
      hσ := Or.inl rfl
      hς := Or.inl rfl }
  have hc : t.centre ∈ centres sq0 := by
    refine Fintype.mem_piFinset.2 fun l => ?_
    fin_cases l <;> simp [sq0, t, TriData.centre, unit]
  exact ⟨⟨t.centre, (mem_sqVerts centresL).2
    ⟨t, mem_centresL sq0_mem hc, t.mem_verts.2 (Or.inr (Or.inr rfl))⟩⟩⟩

theorem exists_incl :
    ∃ (D : PlaneData ((Fin 4 → ℝ) × ℂ) VertL) (ε R ν t δ r : ℝ) (T : D.TubeSystem ε R ν t δ)
      (hε : 0 < ε) (hν : 0 ≤ ν) (hr : 0 < r) (hrε : r ≤ ε) (hrρ : r ≤ T.ρ)
      (hQ : ∀ U, SimpL₁ U → D.Simp U)
      (q : C(D.Sub SimpL₁, D.Theta ε R ν t δ r)),
      (∀ ξ, (q ξ).1.1 = PlaneData.bary (fun S => (D.pt S).1) ξ.1.1) ∧
        ContinuousMap.Homotopic
          ((⟨D.phi hε hν hr hrε T hrρ, D.continuous_phi hε hν hr hrε T hrρ⟩ :
            C(D.Theta ε R ν t δ r, XX D.graph Set.univ)).comp q)
          (D.inclTori hQ) := by
  obtain ⟨D, ε, R, ν, t, δ, T, r, W, c, hcc, O, hO, hD, hδ0, hr0, h8, hε0, hν0, hrε, hc,
    hW0, hWW, hcomp, hLO, hreg, l, hls, hle, hl1, hg, hre, hsupp⟩ :=
    exists_setup SimpL₁ simpL₁_L nL nL_zero fun a b c h => nL_cocycle a b c h
  letI := Smooth.SliceChart.chartedSpace c hcc
  have hrρ : r ≤ T.ρ := by linarith
  have hQ : ∀ U, SimpL₁ U → D.Simp U := fun U hU => (hD U).2 (simpL₁_L U hU)
  set J : D.Sub SimpL₁ → (Fin 4 → ℝ) := fun ξ => PlaneData.bary (fun S => (D.pt S).1) ξ.1.1 with hJ
  have hhull : ∀ ξ : D.Sub SimpL₁, J ξ ∈ convexHull ℝ
      (((PlaneData.chain ξ.1.1).image fun S => (D.pt S).1 : Finset (Fin 4 → ℝ)) :
        Set (Fin 4 → ℝ)) := fun ξ =>
    PlaneData.bary_mem_convexHull _ (fun v => ξ.1.2.1.1 v) (PlaneData.realization_sum ξ.1)
  have hJO : ∀ ξ, J ξ ∈ O := by
    intro ξ
    refine hLO ?_
    unfold Lsh
    refine mem_iUnion₂.2 ⟨PlaneData.chain ξ.1.1, ⟨⟨_, ξ.2, fun S hS =>
      PlaneData.chain_subset_vsupp hS⟩, PlaneData.exists_mem_chain _⟩, hhull ξ⟩
  have hJc : Continuous J :=
    (PlaneData.continuous_bary _).comp D.continuous_subVal
  set a : D.Sub SimpL₁ → (⟨O, hO⟩ : TopologicalSpace.Opens (Fin 4 → ℝ)) :=
    fun ξ => ⟨J ξ, hJO ξ⟩ with ha
  have hac : Continuous a := hJc.subtype_mk _
  have hΘ : ∀ ξ, (l (a ξ) : (Fin 4 → ℝ) × ℂ) ∈ D.Theta ε R ν t δ r := fun ξ =>
    (hWW (l (a ξ)).2).1
  have hqc : Continuous fun ξ => (l (a ξ) : (Fin 4 → ℝ) × ℂ) :=
    continuous_subtype_val.comp (hls.continuous.comp hac)
  set q : C(D.Sub SimpL₁, D.Theta ε R ν t δ r) :=
    ⟨fun ξ => ⟨_, hΘ ξ⟩, hqc.subtype_mk _⟩ with hq
  refine ⟨D, ε, R, ν, t, δ, r, T, hε0, hν0, hr0, hrε, hrρ, hQ, q, fun ξ => hl1 (a ξ),
    D.incl_homotopic hQ hε0 hν0 hr0 hrε T hrρ q (fun ξ u => hre (a ξ) u) fun ξ => ?_⟩
  exact hsupp (PlaneData.chain ξ.1.1) _ ξ.2 (fun S hS => PlaneData.chain_subset_vsupp hS)
    _ (PlaneData.exists_mem_chain _).choose_spec (a ξ) (hhull ξ)

end SmoothAsphericalDimFour.Planes
