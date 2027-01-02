/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.Phi
public import SmoothAsphericalDimFour.Aspherical.CliqueComplex

/-!
# `lem:incl` in the space of tori

For a subcomplex `Q` of the complex of `D`:

* `bary`: the map `ξ ↦ ∑_S |S| (min_S ξ - max_{not S} ξ)⁺ pt_S`, the subdivision `J`, as a formula.
  It is a convex combination of the points of a chain of simplices of the support of `ξ`.
* `incl_homotopic`: a map `q` of `Q` into `Θ` with all `re w < 0` and `supp q(ξ) ⊆ supp ξ` followed
  by `phi` is homotopic to the inclusion of `Q` into the space of tori.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped BigOperators unitInterval

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

namespace PlaneData

open SmoothAsphericalDimFour.Aspherical

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fintype X] [DecidableEq X] [Nonempty X] (D : PlaneData E X)
variable {ε R ν t δ r : ℝ}

/-- The vertices with a nonzero coordinate. -/
def vsupp (ξ : X → ℝ) : Finset X := Finset.univ.filter fun v => ξ v ≠ 0

theorem mem_vsupp {ξ : X → ℝ} {v : X} : v ∈ vsupp ξ ↔ ξ v ≠ 0 := by simp [vsupp]

/-- The realization of the subcomplex `Q`. -/
abbrev Sub (Q : Finset X → Prop) : Type := {ξ : Realization D.graph // Q (vsupp ξ.1)}

/-! ## The subdivision as a formula -/

/-- The smallest coordinate on `S`. -/
def lo (S : Finset X) (hS : S.Nonempty) (ξ : X → ℝ) : ℝ := S.inf' hS ξ

/-- The largest coordinate outside of `S`, or `0`. -/
def hi (S : Finset X) (ξ : X → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun u => if u ∈ S then 0 else ξ u

/-- The weight of the simplex `S`, divided by `|S|`. -/
def wgt (S : Finset X) (ξ : X → ℝ) : ℝ :=
  if hS : S.Nonempty then max (lo S hS ξ - hi S ξ) 0 else 0

theorem wgt_nonneg (S : Finset X) (ξ : X → ℝ) : 0 ≤ wgt S ξ := by
  unfold wgt
  split_ifs
  exacts [le_max_right _ _, le_rfl]

theorem continuous_wgt (S : Finset X) : Continuous (wgt S) := by
  unfold wgt
  split_ifs with hS
  · refine Continuous.max (Continuous.sub ?_ ?_) continuous_const
    · exact Continuous.finset_inf'_apply hS fun v _ => continuous_apply v
    · refine Continuous.finset_sup'_apply _ fun u _ => ?_
      split_ifs
      exacts [continuous_const, continuous_apply u]
  · exact continuous_const

theorem hi_nonneg {S : Finset X} (hS : S.Nonempty) {ξ : X → ℝ} : 0 ≤ hi S ξ := by
  obtain ⟨u, hu⟩ := hS
  refine le_trans ?_ (Finset.le_sup' (fun u => if u ∈ S then (0 : ℝ) else ξ u) (Finset.mem_univ u))
  rw [if_pos hu]

/-- A level between `hi` and `lo` determines the simplex. -/
theorem mem_iff_of_level {S : Finset X} {hS : S.Nonempty} {ξ : X → ℝ} {s : ℝ}
    (h1 : hi S ξ ≤ s) (h2 : s < lo S hS ξ) (u : X) : u ∈ S ↔ s < ξ u := by
  constructor
  · exact fun hu => h2.trans_le (Finset.inf'_le ξ hu)
  · intro hu
    by_contra h
    have := Finset.le_sup' (fun u => if u ∈ S then (0 : ℝ) else ξ u) (Finset.mem_univ u)
    rw [if_neg h] at this
    exact absurd (this.trans h1) (not_le.2 hu)

/-- The levels of the simplices with `v` fill `[0, ξ v)`. -/
theorem sum_wgt_of_mem {ξ : X → ℝ} (h0 : ∀ u, 0 ≤ ξ u) (v : X) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset X => v ∈ S), wgt S ξ = ξ v := by
  set F := Finset.univ.filter (fun S : Finset X => v ∈ S) with hF
  set Iv : Finset X → Set ℝ := fun S =>
    if hS : S.Nonempty then Ico (hi S ξ) (lo S hS ξ) else ∅ with hI
  have hne : ∀ S ∈ F, S.Nonempty := fun S hS => ⟨v, (Finset.mem_filter.1 hS).2⟩
  have hvol : ∀ S ∈ F, volume (Iv S) = ENNReal.ofReal (wgt S ξ) := by
    intro S hS
    simp only [hI, wgt, dif_pos (hne S hS), Real.volume_Ico]
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  have hdisj : (F : Set (Finset X)).PairwiseDisjoint Iv := by
    intro S hS T hT hne'
    rw [Function.onFun, Set.disjoint_left]
    intro s h1 h2
    simp only [hI, dif_pos (hne S hS), dif_pos (hne T hT)] at h1 h2
    refine hne' (Finset.ext fun u => ?_)
    rw [mem_iff_of_level h1.1 h1.2, mem_iff_of_level h2.1 h2.2]
  have hun : ⋃ S ∈ F, Iv S = Ico 0 (ξ v) := by
    ext s
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨S, hS, hs⟩
      simp only [hI, dif_pos (hne S hS)] at hs
      exact ⟨(hi_nonneg (hne S hS)).trans hs.1,
        hs.2.trans_le (Finset.inf'_le ξ (Finset.mem_filter.1 hS).2)⟩
    · intro hs
      set S := Finset.univ.filter (fun u => s < ξ u) with hSdef
      have hv : v ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hs.2⟩
      have hS : S ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
      refine ⟨S, hS, ?_⟩
      simp only [hI, dif_pos (hne S hS)]
      constructor
      · refine Finset.sup'_le _ _ fun u _ => ?_
        split_ifs with h
        · exact hs.1
        · exact not_lt.1 fun h' => h (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
      · exact (Finset.lt_inf'_iff _).2 fun u hu => (Finset.mem_filter.1 hu).2
  have hm : ∀ S ∈ F, MeasurableSet (Iv S) := by
    intro S hS
    simp only [hI, dif_pos (hne S hS)]
    exact measurableSet_Ico
  have key := measure_biUnion_finset (μ := volume) hdisj hm
  rw [hun, Real.volume_Ico, sub_zero, Finset.sum_congr rfl hvol,
    ← ENNReal.ofReal_sum_of_nonneg fun S _ => wgt_nonneg S ξ] at key
  exact ((ENNReal.ofReal_eq_ofReal_iff (h0 v)
    (Finset.sum_nonneg fun S _ => wgt_nonneg S ξ)).1 key).symm

theorem sum_card_wgt {ξ : X → ℝ} (h0 : ∀ u, 0 ≤ ξ u) :
    ∑ S : Finset X, (S.card : ℝ) * wgt S ξ = ∑ v, ξ v := by
  have h : ∀ S : Finset X, (S.card : ℝ) * wgt S ξ = ∑ v, if v ∈ S then wgt S ξ else 0 := by
    intro S
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun S _ => h S, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_filter, sum_wgt_of_mem h0 v]

/-- The simplices with a positive weight. -/
def chain (ξ : X → ℝ) : Finset (Finset X) := Finset.univ.filter fun S => 0 < wgt S ξ

theorem level_of_mem_chain {ξ : X → ℝ} {S : Finset X} (h : S ∈ chain ξ) :
    ∃ hS : S.Nonempty, hi S ξ < lo S hS ξ := by
  have h := (Finset.mem_filter.1 h).2
  unfold wgt at h
  split_ifs at h with hS
  · refine ⟨hS, ?_⟩
    rcases lt_max_iff.1 h with h | h
    exacts [sub_pos.1 h, absurd h (lt_irrefl _)]
  · exact absurd h (lt_irrefl _)

theorem chain_subset_vsupp {ξ : X → ℝ} {S : Finset X} (h : S ∈ chain ξ) : S ⊆ vsupp ξ := by
  obtain ⟨hS, hlt⟩ := level_of_mem_chain h
  intro u hu
  rw [mem_vsupp]
  exact (((hi_nonneg hS).trans_lt hlt).trans_le (Finset.inf'_le ξ hu)).ne'

/-- The simplices of the chain contain a common vertex. -/
theorem exists_mem_chain (ξ : X → ℝ) : ∃ v, ∀ S ∈ chain ξ, v ∈ S := by
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := X)) ξ
  refine ⟨v, fun S hS => ?_⟩
  obtain ⟨hne, hlt⟩ := level_of_mem_chain hS
  obtain ⟨u, hu⟩ := hne
  refine (mem_iff_of_level le_rfl hlt v).2 (hlt.trans_le ((Finset.inf'_le ξ hu).trans ?_))
  rw [← hv]
  exact Finset.le_sup' ξ (Finset.mem_univ u)

/-- The subdivision `J`, with values in any vector space. -/
def bary {F : Type*} [AddCommGroup F] [Module ℝ F] (p : Finset X → F) (ξ : X → ℝ) : F :=
  ∑ S : Finset X, ((S.card : ℝ) * wgt S ξ) • p S

theorem continuous_bary {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (p : Finset X → F) :
    Continuous (bary p) :=
  continuous_finsetSum _ fun S _ =>
    (continuous_const.mul (continuous_wgt S)).smul continuous_const

theorem bary_mem_convexHull {F : Type*} [AddCommGroup F] [Module ℝ F] [DecidableEq F]
    (p : Finset X → F) {ξ : X → ℝ} (h0 : ∀ u, 0 ≤ ξ u) (h1 : ∑ v, ξ v = 1) :
    bary p ξ ∈ convexHull ℝ (((chain ξ).image p : Finset F) : Set F) := by
  have hz : ∀ S ∉ chain ξ, wgt S ξ = 0 := fun S hS =>
    le_antisymm (not_lt.1 fun h => hS (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
      (wgt_nonneg S ξ)
  have e1 : bary p ξ = ∑ S ∈ chain ξ, ((S.card : ℝ) * wgt S ξ) • p S := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_).symm
    rw [hz S hS, mul_zero, zero_smul]
  have e2 : ∑ S ∈ chain ξ, (S.card : ℝ) * wgt S ξ = 1 := by
    rw [← h1, ← sum_card_wgt h0]
    refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
    rw [hz S hS, mul_zero]
  rw [e1]
  refine (convex_convexHull ℝ _).sum_mem
    (fun S _ => mul_nonneg (Nat.cast_nonneg _) (wgt_nonneg S ξ)) e2 fun S hS => ?_
  exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem p hS))

theorem realization_sum {G : SimpleGraph X} (ξ : Realization G) : ∑ v, ξ.1 v = 1 := by
  rw [← finsum_eq_sum_of_fintype]
  exact ξ.2.2.2

/-! ## Points of the space of tori with all circles idle -/

/-- The largest depth. -/
def dmax (d : X → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty d

theorem le_dmax (d : X → ℝ) (v : X) : d v ≤ dmax d := Finset.le_sup' d (Finset.mem_univ v)

theorem dmax_pos {d : X → ℝ} (h0 : ∀ v, 0 ≤ d v) (h1 : ∃ v, d v ≠ 0) : 0 < dmax d := by
  obtain ⟨v, hv⟩ := h1
  exact ((h0 v).lt_of_ne' hv).trans_le (le_dmax d v)

/-- The point with the depths `d / max d`. -/
def idleFun (d : X → ℝ) : X → ℝ × ℂ := fun v => (d v / dmax d, 1)

theorem idleFun_mem {d : X → ℝ} (h0 : ∀ v, 0 ≤ d v) (h1 : ∃ v, d v ≠ 0) {U : Finset X}
    (hU : D.Simp U) (hd : ∀ v, d v ≠ 0 → v ∈ U) : idleFun d ∈ XX D.graph Set.univ := by
  have hM := dmax_pos h0 h1
  refine ⟨⟨fun v => ⟨div_nonneg (h0 v) hM.le, (div_le_one hM).2 (le_dmax d v), norm_one⟩,
    fun y z hyz hadj => ?_⟩, fun y hy => absurd (Set.mem_univ y) hy, ?_⟩
  · by_contra h
    rw [not_or] at h
    have mem : ∀ v, idleFun d v ≠ idle → v ∈ U := by
      intro v hv
      refine hd v fun h => hv (Prod.ext ?_ rfl)
      change d v / dmax d = 0
      rw [h, zero_div]
    refine hadj ⟨hyz, D.mono _ U ?_ hU⟩
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact mem _ h.1
    · rw [Finset.mem_singleton.1 ha]
      exact mem _ h.2
  · obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := X)) d
    refine ⟨v, ?_⟩
    change d v / dmax d = 1
    have h : dmax d = d v := hv
    rw [← h]
    exact div_self hM.ne'

theorem continuous_idleFun {Z : Type*} [TopologicalSpace Z] {d : Z → X → ℝ} (hd : Continuous d)
    (hpos : ∀ z, 0 < dmax (d z)) : Continuous fun z => idleFun (d z) := by
  have hm : Continuous fun z => dmax (d z) :=
    Continuous.finset_sup'_apply _ fun v _ => (continuous_apply v).comp hd
  exact continuous_pi fun v =>
    (((continuous_apply v).comp hd).div hm fun z => (hpos z).ne').prodMk continuous_const

/-! ## The inclusion -/

variable {Q : Finset X → Prop}

theorem sub_ne (ξ : D.Sub Q) : ∃ v, ξ.1.1 v ≠ 0 := by
  by_contra h
  rw [not_exists] at h
  have := realization_sum ξ.1
  rw [Finset.sum_eq_zero fun v _ => not_not.1 (h v)] at this
  exact zero_ne_one this

theorem continuous_subVal : Continuous fun ξ : D.Sub Q => (ξ.1.1 : X → ℝ) :=
  continuous_subtype_val.comp continuous_subtype_val

/-- The inclusion of the subcomplex in the space of tori. -/
def inclTori (hQ : ∀ U, Q U → D.Simp U) : C(D.Sub Q, XX D.graph Set.univ) where
  toFun ξ := ⟨idleFun ξ.1.1, D.idleFun_mem (fun v => ξ.1.2.1.1 v) (D.sub_ne ξ) (hQ _ ξ.2)
    fun _ hv => mem_vsupp.2 hv⟩
  continuous_toFun := (continuous_idleFun (D.continuous_subVal)
    fun ξ => dmax_pos (fun v => ξ.1.2.1.1 v) (D.sub_ne ξ)).subtype_mk _

/-- **`lem:incl`.** -/
theorem incl_homotopic (hQ : ∀ U, Q U → D.Simp U) (hε : 0 < ε) (hν : 0 ≤ ν) (hr : 0 < r)
    (hrε : r ≤ ε) (T : D.TubeSystem ε R ν t δ) (hrρ : r ≤ T.ρ)
    (q : C(D.Sub Q, D.Theta ε R ν t δ r)) (hneg : ∀ ξ u, (D.w u (q ξ).1).re < 0)
    (hsupp : ∀ ξ, D.supp r (q ξ).1 ⊆ vsupp ξ.1.1) :
    ContinuousMap.Homotopic
      ((⟨D.phi hε hν hr hrε T hrρ, D.continuous_phi hε hν hr hrε T hrρ⟩ :
        C(D.Theta ε R ν t δ r, XX D.graph Set.univ)).comp q)
      (D.inclTori hQ) := by
  set f : D.Sub Q → X → ℝ := fun ξ v => D.tau r v (q ξ).1 with hf
  set g : D.Sub Q → X → ℝ := fun ξ => ξ.1.1 with hg
  set h : I × D.Sub Q → X → ℝ := fun p v => (1 - (p.1 : ℝ)) * f p.2 v + (p.1 : ℝ) * g p.2 v
    with hh
  have f0 : ∀ ξ v, 0 ≤ f ξ v := fun ξ v => D.tau_nonneg _ _ _
  have g0 : ∀ ξ v, 0 ≤ g ξ v := fun ξ v => ξ.1.2.1.1 v
  have f1 : ∀ ξ, ∃ v, f ξ v ≠ 0 := by
    intro ξ
    by_contra h'
    rw [not_exists] at h'
    have := (q ξ).2.2
    rw [Finset.sum_eq_zero fun v _ => not_not.1 (h' v)] at this
    exact zero_ne_one this
  have fU : ∀ ξ v, f ξ v ≠ 0 → v ∈ vsupp ξ.1.1 := by
    intro ξ v hv
    refine hsupp ξ (D.mem_supp.2 ?_)
    by_contra h'
    exact hv (D.tau_eq_zero hr (not_lt.1 h'))
  have h0 : ∀ p v, 0 ≤ h p v := fun p v =>
    add_nonneg (mul_nonneg (sub_nonneg.2 p.1.2.2) (f0 _ _)) (mul_nonneg p.1.2.1 (g0 _ _))
  have h1 : ∀ p, ∃ v, h p v ≠ 0 := by
    intro p
    by_cases hs : (p.1 : ℝ) = 1
    · obtain ⟨v, hv⟩ := D.sub_ne p.2
      refine ⟨v, ?_⟩
      simpa [hh, hg, hs] using hv
    · obtain ⟨v, hv⟩ := f1 p.2
      have hs' : 0 < 1 - (p.1 : ℝ) := sub_pos.2 (p.1.2.2.lt_of_ne hs)
      refine ⟨v, (add_pos_of_pos_of_nonneg (mul_pos hs' ((f0 _ _).lt_of_ne' hv))
        (mul_nonneg p.1.2.1 (g0 _ _))).ne'⟩
  have hU : ∀ p v, h p v ≠ 0 → v ∈ vsupp p.2.1.1 := by
    intro p v hv
    by_cases hg' : g p.2 v = 0
    · refine fU _ _ fun hf' => hv ?_
      simp only [hh, hf', hg', mul_zero, add_zero]
    · exact mem_vsupp.2 hg'
  have hc : Continuous h := by
    refine continuous_pi fun v => ?_
    have cf : Continuous fun ξ => f ξ v :=
      (D.contDiff_tau r v).continuous.comp (continuous_subtype_val.comp q.continuous)
    have cg : Continuous fun ξ => g ξ v := (continuous_apply v).comp D.continuous_subVal
    have cs : Continuous fun p : I × D.Sub Q => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub cs).mul (cf.comp continuous_snd)).add
      (cs.mul (cg.comp continuous_snd))
  refine ⟨{ toFun := fun p => ⟨idleFun (h p),
              D.idleFun_mem (h0 p) (h1 p) (hQ _ p.2.2) (hU p)⟩
            continuous_toFun := (continuous_idleFun hc
              fun p => dmax_pos (h0 p) (h1 p)).subtype_mk _
            map_zero_left := fun ξ => ?_
            map_one_left := fun ξ => ?_ }⟩
  · refine Subtype.ext (funext fun v => ?_)
    have e : h (0, ξ) = f ξ := by
      funext u
      simp [hh]
    change idleFun (h (0, ξ)) v = D.phiFun r (q ξ).1 v
    rw [e, D.phiFun_of_neg (hneg ξ)]
    rfl
  · refine Subtype.ext ?_
    have e : h (1, ξ) = g ξ := by
      funext u
      simp [hh]
    change idleFun (h (1, ξ)) = idleFun ξ.1.1
    rw [e]

end PlaneData

end SmoothAsphericalDimFour.Geometry
