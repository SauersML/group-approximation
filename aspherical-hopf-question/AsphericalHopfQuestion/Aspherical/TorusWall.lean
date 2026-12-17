/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.TorusSpace
public import AsphericalHopfQuestion.Aspherical.VoltageTransport

/-!
# The walls of the space `XX`

`XX G M` is the space of tori with some depth `1`, in which `-1` occurs only at the vertices of `M`.

* `wallShape_XX`: the wall of `y` in `XX G M` deforms to the space `QQ` of the neighbours of `y`.
  So it is connected by paths, and aspherical if the graph is finite.
* `restHomeo_XX`: what is left of `XX G (insert y M)` without the wall of `y` is `XX G M`.
* `depthRetract`: if the graph is finite, `XX G ∅` deforms to the complex of cliques of `G`.  The
  depths are divided by their sum, which can be infinite for an infinite graph.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Topology
open scoped unitInterval

noncomputable section

/-! ## Paths -/

theorem Retract.pathConnectedSpace {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (R : Retract Y Z) [PathConnectedSpace Z] : PathConnectedSpace Y where
  nonempty := (PathConnectedSpace.nonempty (X := Z)).map R.i
  joined y y' := by
    obtain ⟨c⟩ := PathConnectedSpace.joined (R.r y) (R.r y')
    have h1 : Joined y (R.i (R.r y)) := ⟨R.homotopy.evalAt y⟩
    have h2 : Joined y' (R.i (R.r y')) := ⟨R.homotopy.evalAt y'⟩
    exact (h1.trans ⟨c.map R.i.continuous⟩).trans h2.symm

section Paths

variable {V : Type} {G : SimpleGraph V}

/-- Turn a point of the circle to `1`, along the shorter arc. -/
noncomputable def unturn (t : ℝ) (u : ℂ) : ℂ :=
  Complex.exp (((1 - t) * Complex.arg u : ℝ) * Complex.I)

theorem unturn_zero {u : ℂ} (hu : ‖u‖ = 1) : unturn 0 u = u := by
  have h := Complex.norm_mul_exp_arg_mul_I u
  rw [hu, Complex.ofReal_one, one_mul] at h
  rw [unturn, sub_zero, one_mul, h]

theorem unturn_one (u : ℂ) : unturn 1 u = 1 := by
  rw [unturn, sub_self, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

theorem unturn_self (t : ℝ) : unturn t 1 = 1 := by
  rw [unturn, Complex.arg_one, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

theorem norm_unturn (t : ℝ) (u : ℂ) : ‖unturn t u‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem continuous_unturn (u : ℂ) : Continuous fun t : I ↦ unturn t u :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    ((continuous_const.sub continuous_subtypeVal).mul continuous_const)).mul continuous_const)

/-- The point with all vertices idle. -/
def allIdle (G : SimpleGraph V) (K : Set V) : QQ G K Set.univ :=
  ⟨fun _ ↦ idle, ⟨fun _ ↦ coord_idle, fun _ _ _ _ ↦ Or.inl rfl⟩,
    fun y hy ↦ absurd (Set.mem_univ y) hy, fun _ _ ↦ rfl⟩

theorem joined_allIdle {K : Set V} (f : QQ G K Set.univ) : Joined f (allIdle G K) := by
  have hi : ∀ (t : I) (p : ℝ × ℂ), p = idle → ((1 - (t : ℝ)) * p.1, unturn t p.2) = idle := by
    intro t p hp
    rw [hp]
    exact Prod.ext (mul_zero _) (unturn_self t)
  have hc : ∀ (t : I) (p : ℝ × ℂ), Coord p → Coord ((1 - (t : ℝ)) * p.1, unturn t p.2) :=
    fun t p hp ↦ ⟨mul_nonneg (sub_nonneg.2 t.2.2) hp.1,
      mul_le_one₀ (sub_le_self _ t.2.1) hp.1 hp.2.1, norm_unturn _ _⟩
  refine ⟨⟨⟨fun t ↦ ⟨fun y ↦ ((1 - (t : ℝ)) * (f.1 y).1, unturn t (f.1 y).2),
    f.2.1.map (fun y ↦ hc t _ (f.2.1.1 y)) (fun y hy ↦ hi t _ hy),
    fun y hy ↦ absurd (Set.mem_univ y) hy, fun y hy ↦ hi t _ (f.2.2.2 y hy)⟩, ?_⟩, ?_, ?_⟩⟩
  · exact Continuous.subtype_mk (continuous_pi fun y ↦
      ((continuous_const.sub continuous_subtypeVal).mul continuous_const).prodMk
        (continuous_unturn _)) _
  · refine Subtype.ext (funext fun y ↦ ?_)
    change ((1 - (0 : ℝ)) * (f.1 y).1, unturn 0 (f.1 y).2) = f.1 y
    rw [unturn_zero (f.2.1.1 y).2.2, sub_zero, one_mul]
  · refine Subtype.ext (funext fun y ↦ ?_)
    change ((1 - (1 : ℝ)) * (f.1 y).1, unturn 1 (f.1 y).2) = idle
    rw [unturn_one, sub_self, zero_mul]
    rfl

theorem pathConnectedSpace_QQ_univ (K : Set V) : PathConnectedSpace (QQ G K Set.univ) where
  nonempty := ⟨allIdle G K⟩
  joined f g := (joined_allIdle f).trans (joined_allIdle g).symm

theorem pathConnectedSpace_QQ (K M : Set V) : PathConnectedSpace (QQ G K M) :=
  haveI := pathConnectedSpace_QQ_univ (G := G) (K ∩ M)
  (killRetract G K M).pathConnectedSpace

end Paths

/-! ## The wall of a vertex -/

section Simple

variable {V : Type} {G : SimpleGraph V}

/-- The vertices that are not idle are joined. -/
theorem close_of_busy {f : V → ℝ × ℂ} (h : IsTorus G f) {p q : V} (hp : f p ≠ idle)
    (hq : f q ≠ idle) : Close G p q := by
  by_contra h'
  have h2 : ¬ (p = q ∨ G.Adj p q) := h'
  rw [not_or] at h2
  exact (h.2 p q h2.1 h2.2).elim hp hq

theorem busy_of_depth {p : ℝ × ℂ} (h : p.1 ≠ 0) : p ≠ idle := fun e ↦ h (by rw [e]; rfl)

theorem XX_mono {M M' : Set V} (h : M ⊆ M') : XX G M ⊆ XX G M' :=
  fun _ hf ↦ ⟨hf.1, fun y hy ↦ hf.2.1 y fun h' ↦ hy (h h'), hf.2.2⟩

end Simple

section Walls

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {M : Set V} {y : V}

theorem turnable_XX (G : SimpleGraph V) (hM : y ∈ M) : Turnable (XX G M) y where
  unit f hf := (hf.1.1 y).2.2
  turn f hf h1 c hc := by
    have hy : f y ≠ idle := fun e ↦ h1 (by rw [e]; rfl)
    refine ⟨hf.1.update ⟨(hf.1.1 y).1, (hf.1.1 y).2.1, hc⟩ fun z hz ha ↦
      Or.inr ((hf.1.2 y z hz.symm ha).resolve_left hy), fun z hz ↦ ?_, ?_⟩
    · have hzy : z ≠ y := fun e ↦ hz (e ▸ hM)
      rw [Function.update_of_ne hzy]
      exact hf.2.1 z hz
    · obtain ⟨w, hw⟩ := hf.2.2
      refine ⟨w, ?_⟩
      by_cases h : w = y
      · rw [h, Function.update_self]
        rw [h] at hw
        exact hw
      · rw [Function.update_of_ne h]
        exact hw

theorem wallShape_XX (G : SimpleGraph V) (hM : y ∈ M) :
    WallShape G (XX G M) (QQ G {z | G.Adj y z} M) y where
  torus f hf := hf.1
  supp b hb z hz := hb.2.2 z hz
  forget f hf := by
    refine ⟨hf.1.cut _, fun z hz ↦ ?_, fun z hz ↦ cut_neg f hz⟩
    by_cases h : z ∈ {z | G.Adj y z}
    · rw [cut_pos f h]
      exact hf.2.1 z hz
    · rw [cut_neg f h]
      exact snd_idle_ne
  add b hb := by
    refine ⟨hb.1.update ⟨zero_le_one, le_rfl, by rw [norm_neg, norm_one]⟩ fun z _ ha ↦
      Or.inr (hb.2.2 z ha), fun z hz ↦ ?_, y, by rw [Function.update_self]⟩
    have hzy : z ≠ y := fun e ↦ hz (e ▸ hM)
    rw [Function.update_of_ne hzy]
    exact hb.2.1 z hz
  deepen f hf h1 d hd hd1 := by
    refine ⟨hf.1.update ⟨(hf.1.1 y).1.trans hd, hd1, by rw [norm_neg, norm_one]⟩ fun z hz ha ↦
      Or.inr ((hf.1.2 y z hz.symm ha).resolve_left (ne_idle_of_neg h1)), fun z hz ↦ ?_, ?_⟩
    · have hzy : z ≠ y := fun e ↦ hz (e ▸ hM)
      rw [Function.update_of_ne hzy]
      exact hf.2.1 z hz
    · obtain ⟨w, hw⟩ := hf.2.2
      refine ⟨w, ?_⟩
      by_cases h : w = y
      · rw [h] at hw
        rw [h, Function.update_self]
        rw [hw] at hd
        exact le_antisymm hd1 hd
      · rw [Function.update_of_ne h]
        exact hw

/-- The wall of `y`. -/
noncomputable abbrev wallXX (G : SimpleGraph V) (M : Set V) (y : V) :
    Wall (XX G (insert y M)) (AtWall (XX G (insert y M)) y) :=
  turnWall (turnable_XX G (Set.mem_insert y M))

theorem isAsph_wallXX [Finite V] (G : SimpleGraph V) (hM : y ∈ M) :
    IsAsph (AtWall (XX G M) y) :=
  (wallShape_XX G hM).wallRetract.isAsph (isAsph_QQ _ _)

theorem pathConnectedSpace_wallXX (G : SimpleGraph V) (hM : y ∈ M) :
    PathConnectedSpace (AtWall (XX G M) y) :=
  haveI := pathConnectedSpace_QQ (G := G) {z | G.Adj y z} M
  (wallShape_XX G hM).wallRetract.pathConnectedSpace

/-- **What is left without the wall of `y`.** -/
noncomputable def restHomeo_XX (G : SimpleGraph V) (hy : y ∉ M) : (wallXX G M y).rest ≃ₜ XX G M :=
  nested
    (fun f hf ↦ ⟨f.2.1, fun z hz ↦ by
      by_cases h : z = y
      · rw [h]
        exact (mem_turnWall_rest _ f).1 hf
      · exact f.2.2.1 z fun h' ↦ (Set.mem_insert_iff.1 h').elim h hz, f.2.2.2⟩)
    (fun f hf ↦ ⟨XX_mono (Set.subset_insert y M) hf, (mem_turnWall_rest _ _).2 (hf.2.1 y hy)⟩)

end Walls

/-! ## The depths -/

section Depths

variable {V : Type} [Fintype V] {G : SimpleGraph V} {M : Set V}

theorem sum_depth_pos (f : XX G M) : 0 < ∑ z, (f.1 z).1 := by
  obtain ⟨y, hy⟩ := f.2.2.2
  refine Finset.sum_pos' (fun z _ ↦ (f.2.1.1 z).1) ⟨y, Finset.mem_univ y, ?_⟩
  rw [hy]
  exact one_pos

/-- **The point of the complex** with the depths as coordinates, made to have sum one. -/
noncomputable def depthPt : C(XX G M, Realization G) where
  toFun f := ⟨fun y ↦ (f.1 y).1 / ∑ z, (f.1 z).1,
    ⟨fun y ↦ div_nonneg (f.2.1.1 y).1 (sum_depth_pos f).le, fun y z hyz ha ↦
      (f.2.1.2 y z hyz ha).imp
        (fun h ↦ (congrArg (fun p : ℝ × ℂ ↦ p.1 / ∑ z, (f.1 z).1) h).trans (zero_div _))
        fun h ↦ (congrArg (fun p : ℝ × ℂ ↦ p.1 / ∑ z, (f.1 z).1) h).trans (zero_div _)⟩,
    Set.toFinite _, by
      rw [finsum_eq_sum_of_fintype, ← Finset.sum_div, div_self (sum_depth_pos f).ne']⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun y ↦
    (continuous_depth y).div (continuous_finsetSum _ fun z _ ↦ continuous_depth z)
      fun f ↦ (sum_depth_pos f).ne') _

theorem depthPt_apply (f : XX G M) (y : V) :
    (depthPt f).1 y = (f.1 y).1 / ∑ z, (f.1 z).1 := rfl

theorem depthPt_ne_zero {f : XX G M} {y : V} : (depthPt f).1 y ≠ 0 ↔ (f.1 y).1 ≠ 0 := by
  rw [depthPt_apply]
  exact ⟨fun h h' ↦ h (by rw [h', zero_div]), fun h ↦ div_ne_zero h (sum_depth_pos f).ne'⟩

/-- The largest coordinate of a point of the complex is positive. -/
theorem complexNorm_pos (ξ : Realization G) : 0 < ‖ξ.1‖ := by
  refine norm_pos_iff.2 fun h ↦ ?_
  obtain ⟨v, hv⟩ := exists_ne_zero ξ
  exact hv (congrFun h v)

/-- A point of the complex, with the coordinates made to have maximum one, as depths. -/
noncomputable def ofComplex (ξ : Realization G) (y : V) : ℝ × ℂ := (ξ.1 y / ‖ξ.1‖, 1)

theorem ofComplex_mem (ξ : Realization G) : ofComplex ξ ∈ XX G M := by
  refine ⟨⟨fun y ↦ ⟨div_nonneg (ξ.2.1.1 y) (norm_nonneg _), ?_, norm_one⟩, fun y z hyz ha ↦ ?_⟩,
    fun y _ ↦ snd_idle_ne, ?_⟩
  · exact div_le_one_of_le₀ ((Real.le_norm_self _).trans (norm_le_pi_norm ξ.1 y)) (norm_nonneg _)
  · exact (ξ.2.1.2 y z hyz ha).imp
      (fun h ↦ Prod.ext (by change ξ.1 y / ‖ξ.1‖ = 0; rw [h, zero_div]) rfl)
      fun h ↦ Prod.ext (by change ξ.1 z / ‖ξ.1‖ = 0; rw [h, zero_div]) rfl
  · obtain ⟨v, -⟩ := exists_ne_zero ξ
    haveI : Nonempty V := ⟨v⟩
    obtain ⟨y, hy⟩ := Finite.exists_max ξ.1
    have e : ‖ξ.1‖ = ξ.1 y := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (ξ.2.1.1 y)).2 fun z ↦ ?_)
        ((Real.le_norm_self _).trans (norm_le_pi_norm ξ.1 y))
      rw [Real.norm_of_nonneg (ξ.2.1.1 z)]
      exact hy z
    refine ⟨y, ?_⟩
    change ξ.1 y / ‖ξ.1‖ = 1
    have h := (complexNorm_pos ξ).ne'
    rw [e] at h ⊢
    exact div_self h

theorem continuous_ofComplex : Continuous fun ξ : Realization G ↦ ofComplex ξ := by
  refine continuous_pi fun y ↦ ?_
  have h1 : Continuous fun ξ : Realization G ↦ ξ.1 y :=
    (continuous_apply y).comp continuous_subtypeVal
  have h2 : Continuous fun ξ : Realization G ↦ ‖ξ.1‖ := continuous_norm.comp continuous_subtypeVal
  exact (h1.div h2 fun ξ ↦ (complexNorm_pos ξ).ne').prodMk continuous_const

/-- Turn all points of the circle to `1`. -/
noncomputable def spinAll (t : ℝ) (f : V → ℝ × ℂ) (y : V) : ℝ × ℂ := ((f y).1, spin t (f y).2)

omit [Fintype V] in
theorem spinAll_mem (t : ℝ) {f : V → ℝ × ℂ} (hf : f ∈ XX G ∅) : spinAll t f ∈ XX G ∅ := by
  refine ⟨hf.1.map (fun y ↦ ⟨(hf.1.1 y).1, (hf.1.1 y).2.1, norm_spin _ _⟩) fun y hy ↦ ?_,
    fun y _ ↦ spin_ne _ _, hf.2.2⟩
  change ((f y).1, spin t (f y).2) = idle
  rw [hy]
  exact Prod.ext rfl (spin_self _)

omit [Fintype V] in
theorem continuous_spinAll :
    Continuous fun q : I × XX G (∅ : Set V) ↦ spinAll (q.1 : ℝ) q.2.1 := by
  refine continuous_pi fun y ↦ ?_
  have h1 : Continuous fun q : I × XX G (∅ : Set V) ↦ (q.2.1 y).1 :=
    (continuous_depth y).comp continuous_snd
  have h2 : Continuous fun q : I × XX G (∅ : Set V) ↦ (q.2.1 y).2 :=
    (continuous_at_vertex y).comp continuous_snd
  have h3 : Continuous fun q : I × XX G (∅ : Set V) ↦ (q.1 : ℝ) :=
    continuous_subtypeVal.comp continuous_fst
  exact h1.prodMk (continuous_spin h3 h2 (fun q ↦ (q.2.2.1.1 y).2.2)
    fun q ↦ q.2.2.2.1 y (Set.notMem_empty y))

/-- **`XX G ∅` deforms to the complex of cliques.** -/
noncomputable def depthRetract (G : SimpleGraph V) : Retract (XX G ∅) (Realization G) where
  i := ⟨fun ξ ↦ ⟨ofComplex ξ, ofComplex_mem ξ⟩, continuous_ofComplex.subtype_mk _⟩
  r := depthPt
  H := ⟨fun q ↦ ⟨spinAll (q.1 : ℝ) q.2.1, spinAll_mem _ q.2.2⟩, continuous_spinAll.subtype_mk _⟩
  r_i ξ := by
    refine Subtype.ext (funext fun y ↦ ?_)
    change ξ.1 y / ‖ξ.1‖ / ∑ z, ξ.1 z / ‖ξ.1‖ = ξ.1 y
    have h : ∑ z, ξ.1 z = 1 := (finsum_eq_sum_of_fintype _).symm.trans ξ.2.2.2
    rw [← Finset.sum_div, h, div_div_div_cancel_right₀ (complexNorm_pos ξ).ne', div_one]
  H_zero f := Subtype.ext (funext fun y ↦
    Prod.ext rfl (spin_zero (f.2.1.1 y).2.2 (f.2.2.1 y (Set.notMem_empty y))))
  H_one f := by
    refine Subtype.ext (funext fun y ↦ Prod.ext ?_ (spin_one _))
    change (f.1 y).1 = (f.1 y).1 / (∑ z, (f.1 z).1) / ‖fun y ↦ (f.1 y).1 / ∑ z, (f.1 z).1‖
    have hs := sum_depth_pos f
    have h1 : ‖fun y ↦ (f.1 y).1 / ∑ z, (f.1 z).1‖ = 1 / ∑ z, (f.1 z).1 := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (one_div_pos.2 hs).le).2 fun y ↦ ?_) ?_
      · exact (Real.norm_of_nonneg (div_nonneg (f.2.1.1 y).1 hs.le)).le.trans
          (div_le_div_of_nonneg_right (f.2.1.1 y).2.1 hs.le)
      · obtain ⟨w, hw⟩ := f.2.2.2
        have h2 := norm_le_pi_norm (fun y ↦ (f.1 y).1 / ∑ z, (f.1 z).1) w
        have h3 : (f.1 w).1 / ∑ z, (f.1 z).1 ≤ ‖fun y ↦ (f.1 y).1 / ∑ z, (f.1 z).1‖ :=
          (Real.le_norm_self _).trans h2
        rwa [hw] at h3
    rw [h1, div_div_div_cancel_right₀ hs.ne', div_one]
  H_i t ξ := Subtype.ext (funext fun y ↦ Prod.ext rfl (spin_self _))

end Depths

end

end AsphericalHopfQuestion.Aspherical
