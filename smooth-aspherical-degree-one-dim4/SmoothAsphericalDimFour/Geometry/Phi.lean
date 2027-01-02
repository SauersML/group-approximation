/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Aspherical.TorusSpace
public import SmoothAsphericalDimFour.Geometry.Level

/-!
# The map from `Θ` to the space of tori

The map of `lem:Theta`, written without the Salvetti complex: a point of `Θ` goes to the depths
`τ_v / max τ` and the points `-(w_v / |w_v|)^2` of the circle for `re w_v ≥ 0`, and `1` otherwise.
By property (B) the vertices that are not idle form a clique.  So the map takes values in the space
`XX` of tori of the graph of the complex, which is aspherical by `Voltage.torus_main`.
-/

@[expose] public section

open Set Filter Topology
open scoped BigOperators

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

namespace PlaneData

open SmoothAsphericalDimFour.Aspherical

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fintype X] [DecidableEq X] [Nonempty X] (D : PlaneData E X)
variable {ε R ν t δ r : ℝ}

/-- The graph of the complex. -/
def graph : SimpleGraph X where
  Adj v u := v ≠ u ∧ D.Simp {v, u}
  symm := ⟨fun v u h => ⟨h.1.symm, Finset.pair_comm v u ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The point of the circle of a nonzero complex number: `1` in the left half plane. -/
def circlePt (w : ℂ) : ℂ := if 0 ≤ w.re then -(w / (‖w‖ : ℂ)) ^ 2 else 1

theorem circlePt_of_neg {w : ℂ} (h : w.re < 0) : circlePt w = 1 := if_neg (not_le.2 h)

theorem norm_circlePt {w : ℂ} (hw : w ≠ 0) : ‖circlePt w‖ = 1 := by
  unfold circlePt
  split_ifs
  · rw [norm_neg, norm_pow, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 hw), one_pow]
  · exact norm_one

theorem continuous_circlePt {Z : Type*} [TopologicalSpace Z] {g : Z → ℂ} (hg : Continuous g)
    (h0 : ∀ z, g z ≠ 0) : Continuous fun z => circlePt (g z) := by
  have hn : ∀ z, (‖g z‖ : ℂ) ≠ 0 := fun z =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 z))
  refine continuous_if_le continuous_const (Complex.continuous_re.comp hg) ?_
    continuous_const.continuousOn fun z hz => ?_
  · exact (((hg.div (Complex.continuous_ofReal.comp hg.norm) hn).pow 2).neg).continuousOn
  · have hw : g z ^ 2 = -((‖g z‖ : ℂ) ^ 2) := by
      rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply, ← hz]
      apply Complex.ext <;> simp [sq, ← hz]
    rw [div_pow, hw, neg_div, neg_neg, div_self (pow_ne_zero 2 (hn z))]

/-- The largest `τ`. -/
def tauMax (r : ℝ) (p : E) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun v => D.tau r v p

theorem tau_le_tauMax (r : ℝ) (p : E) (v : X) : D.tau r v p ≤ D.tauMax r p :=
  Finset.le_sup' (fun v => D.tau r v p) (Finset.mem_univ v)

theorem tauMax_pos {p : E} (hp : p ∈ D.Theta ε R ν t δ r) : 0 < D.tauMax r p := by
  by_contra h
  have : ∑ v, D.tau r v p ≤ 0 :=
    Finset.sum_nonpos fun v _ => (D.tau_le_tauMax r p v).trans (not_lt.1 h)
  rw [hp.2] at this
  linarith

theorem w_ne_zero_of_mem_Theta {p : E} (hp : p ∈ D.Theta ε R ν t δ r) (v : X) : D.w v p ≠ 0 := by
  intro h
  have h1 : D.tau r v p ≤ ∑ u, D.tau r u p :=
    Finset.single_le_sum (fun u _ => D.tau_nonneg r u p) (Finset.mem_univ v)
  rw [D.tau_of_w_eq_zero r h, hp.2] at h1
  linarith

/-- The coordinates of the point of the space of tori. -/
def phiFun (r : ℝ) (p : E) : X → ℝ × ℂ :=
  fun v => (D.tau r v p / D.tauMax r p, circlePt (D.w v p))

theorem phiFun_mem (hε : 0 < ε) (hν : 0 ≤ ν) (hr : 0 < r) (hrε : r ≤ ε)
    (T : D.TubeSystem ε R ν t δ) (hrρ : r ≤ T.ρ) {p : E} (hp : p ∈ D.Theta ε R ν t δ r) :
    D.phiFun r p ∈ XX D.graph Set.univ := by
  have hM := D.tauMax_pos hp
  refine ⟨⟨fun v => ⟨div_nonneg (D.tau_nonneg _ _ _) hM.le,
    (div_le_one hM).2 (D.tau_le_tauMax r p v), norm_circlePt (D.w_ne_zero_of_mem_Theta hp v)⟩,
    fun y z hyz hadj => ?_⟩, fun y hy => absurd (Set.mem_univ y) hy, ?_⟩
  · -- a vertex that is not idle is in the support of `τ` or has `re ≥ 0`
    have key : ∀ v, D.phiFun r p v ≠ idle → v ∈ D.supp r p ∨ 0 ≤ (D.w v p).re := by
      intro v hv
      by_contra h
      rw [not_or, D.mem_supp, not_lt, not_le] at h
      refine hv (Prod.ext ?_ (circlePt_of_neg h.2))
      change D.tau r v p / D.tauMax r p = 0
      rw [D.tau_eq_zero hr h.1, zero_div]
    by_contra h
    rw [not_or] at h
    have hS : ¬ D.Simp {y, z} := fun hs => hadj ⟨hyz, hs⟩
    have near : ∀ v ∈ D.supp r p, -r < (D.w v p).re := by
      intro v hv
      have h1 := Complex.abs_re_le_norm (D.w v p)
      have h2 := (D.mem_supp).1 hv
      have := neg_abs_le (D.w v p).re
      linarith
    have sum : (D.w y p).re + (D.w z p).re ≤ -ε := by
      have h3 := D.f_le_of_mem hν hp.1.1 (.inr (.inl ⟨(y, z), hyz, hS⟩))
      change (D.w y p).re + (D.w z p).re + (ε + 1) ≤ 1 at h3
      linarith
    rcases key y h.1 with hy | hy <;> rcases key z h.2 with hz | hz
    · refine hS (D.mono _ _ ?_ (D.simp_supp T hrρ hp.1))
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact hy
      · rw [Finset.mem_singleton.1 ha]
        exact hz
    · linarith [near y hy]
    · linarith [near z hz]
    · linarith
  · obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := X))
      fun v => D.tau r v p
    refine ⟨v, ?_⟩
    change D.tau r v p / D.tauMax r p = 1
    rw [tauMax, ← hv]
    exact div_self (by
      have h : D.tauMax r p = D.tau r v p := hv
      linarith)

/-- The map from `Θ` to the space of tori. -/
def phi (hε : 0 < ε) (hν : 0 ≤ ν) (hr : 0 < r) (hrε : r ≤ ε) (T : D.TubeSystem ε R ν t δ)
    (hrρ : r ≤ T.ρ) (p : D.Theta ε R ν t δ r) : XX D.graph Set.univ :=
  ⟨D.phiFun r p.1, D.phiFun_mem hε hν hr hrε T hrρ p.2⟩

theorem continuous_phi (hε : 0 < ε) (hν : 0 ≤ ν) (hr : 0 < r) (hrε : r ≤ ε)
    (T : D.TubeSystem ε R ν t δ) (hrρ : r ≤ T.ρ) : Continuous (D.phi hε hν hr hrε T hrρ) := by
  refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
  have htau : ∀ u, Continuous fun p : D.Theta ε R ν t δ r => D.tau r u p.1 := fun u =>
    (D.contDiff_tau r u).continuous.comp continuous_subtype_val
  have hmax : Continuous fun p : D.Theta ε R ν t δ r => D.tauMax r p.1 :=
    Continuous.finset_sup'_apply _ fun u _ => htau u
  refine ((htau v).div hmax fun p => (D.tauMax_pos p.2).ne').prodMk ?_
  exact continuous_circlePt
    ((D.w v).continuous_of_finiteDimensional.comp continuous_subtype_val)
    fun p => D.w_ne_zero_of_mem_Theta p.2 v

/-- Where all `w` are in the left half plane, all circles are idle. -/
theorem phiFun_of_neg {p : E} (h : ∀ v, (D.w v p).re < 0) (v : X) :
    D.phiFun r p v = (D.tau r v p / D.tauMax r p, 1) :=
  Prod.ext rfl (circlePt_of_neg (h v))

end PlaneData

end SmoothAsphericalDimFour.Geometry
