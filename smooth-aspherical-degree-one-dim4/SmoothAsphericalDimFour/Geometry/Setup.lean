/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.Cocycle
public import SmoothAsphericalDimFour.Geometry.Embed
public import SmoothAsphericalDimFour.Geometry.Lsharp
public import SmoothAsphericalDimFour.Geometry.Phi

/-!
# All constants at once

`exists_setup`: for the complex `L` of the squares, a subcomplex `Q` and a cocycle `n` that is `0` on `Q`,
there are the planes, the polytope, the constants, the tubes, the manifold `W⁺` and the smooth open
embedding `λ` of a neighbourhood of `L_#` into it.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped Manifold BigOperators ContDiff

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

namespace PlaneData

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fintype X] [DecidableEq X] (D : PlaneData E X)
variable {ε R ν t δ : ℝ}

/-- A system of tubes with a smaller radius. -/
def TubeSystem.shrink {D : PlaneData E X} (T : D.TubeSystem ε R ν t δ) (a : ℝ) (ha : 0 < a) :
    D.TubeSystem ε R ν t δ where
  σ := T.σ
  π := T.π
  U := T.U
  ρ := min T.ρ a
  ρ_pos := lt_min T.ρ_pos ha
  smooth := T.smooth
  rinv := T.rinv
  isOpen := T.isOpen
  smooth_π := T.smooth_π
  proj S hS e he hA z hz :=
    T.proj S hS e (cthickening_mono (min_le_left _ _) _ he) hA z (hz.trans (min_le_left _ _))
  compat S U hU h e he hA z hz :=
    T.compat S U hU h e (cthickening_mono (min_le_left _ _) _ he) hA z
      (hz.trans (min_le_left _ _))
  keep S hS e he hA z hz q h :=
    T.keep S hS e (cthickening_mono (min_le_left _ _) _ he) hA z (hz.trans (min_le_left _ _)) q
      (h.imp (fun h => h.trans_le (min_le_left _ _)) fun h => h.trans_le (min_le_left _ _))
  mem_iff S hS e he hA z hz :=
    T.mem_iff S hS e (cthickening_mono (min_le_left _ _) _ he) hA z (hz.trans (min_le_left _ _))
  image S p hp h := T.image S p hp (h.trans (min_le_left _ _))

end PlaneData

end SmoothAsphericalDimFour.Geometry

namespace SmoothAsphericalDimFour.Planes

open SmoothAsphericalDimFour.Geometry

/-- A vertex is a simplex. -/
theorem sqSimp_vertex (C : Finset (Fin 4 → ℤ)) (v : sqVerts C) :
    SqSimp C (({v} : Finset (sqVerts C)).map (Function.Embedding.subtype _)) := by
  obtain ⟨s, hs, hsv⟩ := (mem_sqVerts C).1 v.2
  refine Or.inr ⟨s, hs, fun y hy => ?_⟩
  rw [Finset.map_singleton, Finset.mem_singleton] at hy
  rw [hy]
  exact hsv

/-- **All constants, `W⁺` and `λ`.** -/
theorem exists_setup (Q : Finset VertL → Prop)
    (hQ : ∀ U, Q U → SqSimp centresL (U.map (Function.Embedding.subtype _)))
    (n : VertL → VertL → ℤ) (hn0 : ∀ U, Q U → ∀ a ∈ U, ∀ b ∈ U, n a b = 0)
    (hn : ∀ a b c : VertL,
      SqSimp centresL (({a, b, c} : Finset VertL).map (Function.Embedding.subtype _)) →
        n a c = n a b + n b c) :
    ∃ (D : PlaneData ((Fin 4 → ℝ) × ℂ) VertL) (ε R ν t δ : ℝ) (T : D.TubeSystem ε R ν t δ)
      (r : ℝ) (W : Set ((Fin 4 → ℝ) × ℂ))
      (c : ∀ w : W, Smooth.SliceChart ((Fin 4 → ℝ) × ℂ) (ℝ × ℝ) W 4)
      (hc : ∀ w : W, (w : (Fin 4 → ℝ) × ℂ) ∈ (c w).e.source) (O : Set (Fin 4 → ℝ))
      (hO : IsOpen O),
      (∀ S, D.Simp S ↔ SqSimp centresL (S.map (Function.Embedding.subtype _))) ∧
      0 < δ ∧ 0 < r ∧ 8 * r ≤ T.ρ ∧ 0 < ε ∧ 0 ≤ ν ∧ r ≤ ε ∧ IsCompact (poly (D.P1 ε R ν)) ∧
      T.W₀ r n ⊆ W ∧ W ⊆ T.WW r n ∧ IsCompact (T.W₀ r n) ∧
      Lsh D Q ⊆ O ∧
      (letI := Smooth.SliceChart.chartedSpace c hc
       Smooth.IsRegularFamily (EuclideanSpace ℝ (Fin 4))
          (fun (q : Face (D.P1 ε R ν)) (w : W) => D.gfun t q w.1) ∧
        ∃ l : (⟨O, hO⟩ : TopologicalSpace.Opens (Fin 4 → ℝ)) → W,
          ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ l ∧ IsOpenEmbedding l ∧
          (∀ a, (l a : (Fin 4 → ℝ) × ℂ).1 = a.1) ∧
          (∀ a (q : Face (D.P1 ε R ν)), T.ρ ≤ D.gfun t q (l a : (Fin 4 → ℝ) × ℂ)) ∧
          (∀ a u, (D.w u (l a : (Fin 4 → ℝ) × ℂ)).re < 0) ∧
          ∀ (C : Finset (Finset VertL)) (U : Finset VertL), Q U → (∀ S ∈ C, S ⊆ U) →
            ∀ v, (∀ S ∈ C, v ∈ S) → ∀ a : (⟨O, hO⟩ : TopologicalSpace.Opens (Fin 4 → ℝ)),
              a.1 ∈ convexHull ℝ ((C.image fun S => (D.pt S).1 : Finset (Fin 4 → ℝ)) :
                Set (Fin 4 → ℝ)) → D.supp r (l a : (Fin 4 → ℝ) × ℂ) ⊆ U) := by
  classical
  have hκ : (0 : ℝ) < 1 / 12 := by norm_num
  have hμ : (0 : ℝ) < 1 / 12 / 82 := by norm_num
  have hX : ∀ m ∈ sqVerts centresL, IsVertex m := fun m hm => by
    obtain ⟨s, -, hs⟩ := (mem_sqVerts centresL).1 hm
    exact s.isVertex_of_mem hs
  obtain ⟨η, hη0, Hplace⟩ :=
    exists_place (κ := 1 / 12) (μ := 1 / 12 / 82) (X := sqVerts centresL) hκ.le hμ hX
  obtain ⟨D, hD, hw, hpt⟩ := exists_planeData_L (κ := 1 / 12) (η := η) hκ le_rfl hη0.ne'
  set ε : ℝ := D.μ / 2 with hε
  have hε0 : 0 < ε := half_pos D.μ_pos
  obtain ⟨R, ν, hR, hν, hP1⟩ := D.exists_constants hε0 (half_lt_self D.μ_pos)
  have hc : IsCompact (poly (D.P1 ε R ν)) := D.isCompact_poly hν.le hR
  have hvert : ∀ v : VertL, D.Simp {v} := fun v => (hD _).2 (sqSimp_vertex centresL v)
  have e1 := D.eventually_gfun_pt_pos hP1
  have e2 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ S, D.Simp S → ∀ x ∈ poly (D.cons ε R ν S),
      (∀ q : Face (D.P1 ε R ν), 0 ≤ D.gfun t q x) →
      (∀ q : Face (D.P1 ε R ν), D.gfun t q x = 0 → ∀ v ∈ S, D.OnPlane v q.1) ∧
        ∀ q q' : Face (D.P1 ε R ν), D.gfun t q x = 0 → D.gfun t q' x = 0 →
          q.1 ⊆ q'.1 ∨ q'.1 ⊆ q.1 := by
    refine eventually_all.2 fun S => ?_
    by_cases hS : D.Simp S
    · exact (D.eventually_chain_on_planes hν hc S hS (hP1 S hS)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hS
  have e3 := D.exists_tubeSystem hε0 hν hc hP1 hvert
  have e4 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 :=
    (eventually_le_nhds (one_pos : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ht0 : 0 < t⟩⟩ :=
    ((((e1.and e2).and e3).and e4).and self_mem_nhdsWithin).exists
  have e5 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < t ^ (Module.finrank ℝ ((Fin 4 → ℝ) × ℂ) + 1) :=
    (eventually_lt_nhds (pow_pos ht0 _)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, ⟨⟨⟨T₀⟩, hδt⟩, hδ0 : 0 < δ⟩⟩ := ((h3.and e5).and self_mem_nhdsWithin).exists
  have := Fintype.ofFinite (Face (D.P1 ε R ν))
  have := Fintype.ofFinite (D.Index × (VertL → Bool × Bool))
  have eβ : ∀ᶠ β : ℝ in 𝓝[>] 0, ∀ S, D.Simp S → (∀ i, D.P1 ε R ν i (D.pt S) ≤ 1 - β) ∧
      ∀ q : Face (D.P1 ε R ν), β ≤ D.gfun t q (D.pt S) := by
    refine eventually_all.2 fun S => ?_
    by_cases hS : D.Simp S
    swap
    · exact Eventually.of_forall fun _ h => absurd h hS
    have a1 : ∀ᶠ β : ℝ in 𝓝[>] 0, ∀ i, D.P1 ε R ν i (D.pt S) ≤ 1 - β := by
      refine eventually_all.2 fun i => ?_
      have : ∀ᶠ β : ℝ in 𝓝[>] 0, β < 1 - D.P1 ε R ν i (D.pt S) :=
        (eventually_lt_nhds (sub_pos.2 (hP1 S hS i))).filter_mono nhdsWithin_le_nhds
      exact this.mono fun _ h => by linarith
    have a2 : ∀ᶠ β : ℝ in 𝓝[>] 0, ∀ q : Face (D.P1 ε R ν), β ≤ D.gfun t q (D.pt S) :=
      eventually_all.2 fun q =>
        (eventually_le_nhds (h1 S hS q)).filter_mono nhdsWithin_le_nhds
    exact (a1.and a2).mono fun _ h _ => h
  obtain ⟨β, hβ, hβ0 : 0 < β⟩ := (eβ.and self_mem_nhdsWithin).exists
  set T := T₀.shrink (β / 2) (half_pos hβ0) with hT
  have hTρ : T.ρ ≤ β / 2 := min_le_right _ _
  have hQ' : ∀ U, Q U → D.Simp U := fun U hU => (hD U).2 (hQ U hU)
  have hn' : ∀ a b c : VertL, D.Simp {a, b, c} → n a c = n a b + n b c :=
    fun a b c h => hn a b c ((hD _).1 h)
  have eP := Hplace η (abs_of_pos hη0).le D hw (fun S hS hne => hpt S hS hne) Q hQ' n hn0
    ε R ν t hc β hβ0 hβ δ hδ0.le T
  have e8 : ∀ᶠ r : ℝ in 𝓝[>] 0, 8 * r < T.ρ := eventually_mul_lt 8 T.ρ_pos
  have e9 : ∀ᶠ r : ℝ in 𝓝[>] 0, r ≤ ε :=
    (eventually_le_nhds hε0).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, ⟨⟨⟨⟨O, z, hO, hLO, hzs, hz, hsupp⟩, h8⟩, hrε⟩, hr0 : 0 < r⟩⟩ :=
    (((eP.and e8).and e9).and self_mem_nhdsWithin).exists
  have hd : 4 + 2 = Module.finrank ℝ ((Fin 4 → ℝ) × ℂ) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Complex.finrank_real_complex]
  obtain ⟨W, c, hcc, hW0, hWW, hreg⟩ :=
    T.exists_manifold hδ0 hr0 h8.le hn' ht0 h4 hδt hc hP1 h2 hd
  have hmem : ∀ a ∈ O, (a, z a) ∈ W := by
    intro a ha
    obtain ⟨hWWa, -, hg, -, -⟩ := hz a ha
    refine hW0 ⟨⟨⟨hWWa.1.1.1, fun q => ?_⟩, hWWa.1.2⟩, hWWa.2⟩
    have := hg q
    rw [neg_zero]
    linarith
  obtain ⟨l, hl, hls, hle⟩ := exists_embedding c hcc hWW hO hzs hmem
    (fun a ha => (hz a ha).2.2.2.2)
  refine ⟨D, ε, R, ν, t, δ, T, r, W, c, hcc, O, hO, hD, hδ0, hr0, h8.le, hε0, hν.le, hrε, hc, hW0, hWW,
    T.isCompact_W₀ hc hδ0.le hr0 h8.le hn', hLO, hreg, l, hls, hle, fun a => ?_, fun a q => ?_,
    fun a u => ?_,
    fun C U hU hCU v hv a ha => ?_⟩
  · rw [hl]
  · rw [hl]
    have := (hz a.1 a.2).2.2.1 q
    linarith
  · rw [hl]
    have h := (hz a.1 a.2).2.2.2.1 u
    have := abs_nonneg (D.w u (a.1, z a.1)).im
    linarith
  · rw [hl]
    exact hsupp C U hU hCU v hv a.1 ha

/-- `exists_setup` applies to `L₁` and the cocycle `nL`. -/
example : True := by
  have := exists_setup SimpL₁ simpL₁_L nL nL_zero fun a b c h => nL_cocycle a b c h
  trivial

end SmoothAsphericalDimFour.Planes
