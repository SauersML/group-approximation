/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Donsker.Approx
public import FiniteRangeExclusion.Donsker.Walk
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Convergence in law of random continuous functions

`convLaw_of_fdd_of_modulus`: finitely many random functions in `C(ℝ, ℝ)` converge in law, uniformly
on compact sets, if their values at finitely many points converge in law and their moduli of
continuity on compact sets are tight.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

namespace FiniteRangeExclusion.Donsker

/-! ## A metric for uniform convergence on compact sets -/

/-- The restrictions to the intervals `[-n, n]`. -/
def restrictions (f : C(ℝ, ℝ)) (n : ℕ) : C(Icc (-(n : ℝ)) n, ℝ) := f.restrict _

theorem isEmbedding_restrictions : IsEmbedding restrictions := by
  have cont : Continuous restrictions :=
    continuous_pi fun n => ContinuousMap.continuous_restrict _
  have inj : Function.Injective restrictions := by
    intro f g h
    ext x
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    have := DFunLike.congr_fun (congrFun h n) ⟨x, abs_le.1 hn⟩
    exact this
  refine ⟨⟨le_antisymm cont.le_induced ?_⟩, inj⟩
  intro U hU
  rw [@isOpen_iff_mem_nhds _ (TopologicalSpace.induced restrictions _)]
  intro f hf
  have key : Tendsto id (@nhds _ (TopologicalSpace.induced restrictions inferInstance) f)
      (𝓝 f) := by
    rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K hK
    obtain ⟨c, hc⟩ := hK.isBounded.exists_norm_le
    obtain ⟨n, hn⟩ := exists_nat_ge c
    have sub : K ⊆ Icc (-(n : ℝ)) n := fun x hx =>
      abs_le.1 (le_trans (by rw [← Real.norm_eq_abs]; exact hc x hx) hn)
    have t : Tendsto (fun g => restrictions g n)
        (@nhds _ (TopologicalSpace.induced restrictions inferInstance) f)
        (𝓝 (restrictions f n)) := by
      rw [nhds_induced]
      exact ((continuous_apply (A := fun k : ℕ => C(Icc (-(k : ℝ)) k, ℝ)) n).tendsto _).comp
        tendsto_comap
    rw [ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff] at t
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [t ε hε] with g hg x hx
    exact hg ⟨x, sub hx⟩
  exact key (hU.mem_nhds hf)

/-- A metric on `C(ℝ, ℝ)` for uniform convergence on compact sets. -/
@[reducible] noncomputable def compactMetric : MetricSpace C(ℝ, ℝ) :=
  letI : MetricSpace (∀ n : ℕ, C(Icc (-(n : ℝ)) n, ℝ)) := PiCountable.metricSpace
  isEmbedding_restrictions.comapMetricSpace _

/-- Being close on a large interval is being close in the metric. -/
theorem exists_compactMetric {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∃ η > 0, ∀ f g : C(ℝ, ℝ), (∀ x ∈ Icc (-(K : ℝ)) K, |f x - g x| < η) →
      @dist C(ℝ, ℝ) compactMetric.toDist f g < ε := by
  letI : MetricSpace (∀ n : ℕ, C(Icc (-(n : ℝ)) n, ℝ)) := PiCountable.metricSpace
  have h := Metric.dist_mem_uniformity (α := ∀ n : ℕ, C(Icc (-(n : ℝ)) n, ℝ)) hε
  rw [Pi.uniformity, Filter.mem_iInf] at h
  obtain ⟨I, hI, V, hV, e⟩ := h
  have : Finite I := hI.to_subtype
  have each : ∀ i : I, ∃ η > 0, ∀ u v : C(Icc (-((i : ℕ) : ℝ)) (i : ℕ), ℝ), dist u v < η →
      ∀ p : (∀ n : ℕ, C(Icc (-(n : ℝ)) n, ℝ)) × (∀ n : ℕ, C(Icc (-(n : ℝ)) n, ℝ)),
        p.1 i = u → p.2 i = v → p ∈ V i := by
    intro i
    obtain ⟨t, ht, sub⟩ := mem_comap.1 (hV i)
    obtain ⟨η, η0, hη⟩ := Metric.mem_uniformity_dist.1 ht
    refine ⟨η, η0, fun u v huv p h1 h2 => sub ?_⟩
    change (p.1 i, p.2 i) ∈ t
    rw [h1, h2]
    exact hη huv
  choose η η0 hη using each
  obtain ⟨K, hK⟩ := hI.bddAbove
  obtain ⟨η₀, η₀0, hη₀⟩ : ∃ η₀ > 0, ∀ i : I, η₀ ≤ η i := by
    have := Fintype.ofFinite I
    rcases isEmpty_or_nonempty I with hI' | hI'
    · exact ⟨1, one_pos, fun i => (hI'.false i).elim⟩
    · refine ⟨Finset.univ.inf' Finset.univ_nonempty η, ?_, fun i =>
        Finset.inf'_le _ (Finset.mem_univ i)⟩
      exact (Finset.lt_inf'_iff _).2 fun i _ => η0 i
  refine ⟨K, η₀, η₀0, fun f g hfg => ?_⟩
  have : (restrictions f, restrictions g) ∈ ⋂ i, V i := by
    refine mem_iInter.2 fun i => hη i (restrictions f i) (restrictions g i) ?_ _ rfl rfl
    refine lt_of_lt_of_le ((ContinuousMap.dist_lt_iff η₀0).2 fun x => ?_) (hη₀ i)
    have iK : ((i : ℕ) : ℝ) ≤ K := Nat.cast_le.2 (hK i.2)
    rw [Real.dist_eq]
    exact hfg x ⟨by linarith [x.2.1], x.2.2.trans iK⟩
  rw [← e] at this
  exact this

/-! ## Piecewise linear approximation -/

/-- The grid points of mesh `1 / (m + 1)` on `[-(m + 1), m + 1]`. -/
noncomputable def node (m : ℕ) (j : ℤ) : ℝ :=
  (max (-((m + 1 : ℤ) ^ 2)) (min ((m + 1 : ℤ) ^ 2) j) : ℤ) / ((m : ℝ) + 1)

noncomputable def nodes (m : ℕ) : Finset ℝ :=
  (Finset.Icc (-((m + 1 : ℤ) ^ 2)) ((m + 1 : ℤ) ^ 2)).image fun j : ℤ => (j : ℝ) / ((m : ℝ) + 1)

theorem node_mem (m : ℕ) (j : ℤ) : node m j ∈ nodes m := by
  have h : -((m + 1 : ℤ) ^ 2) ≤ (m + 1 : ℤ) ^ 2 := by
    have := sq_nonneg (m + 1 : ℤ)
    omega
  exact Finset.mem_image_of_mem _
    (Finset.mem_Icc.2 ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩)

/-- The piecewise linear function with the values `v` at the grid points. -/
noncomputable def polygon (m : ℕ) (v : nodes m → ℝ) : C(ℝ, ℝ) :=
  ⟨fun x => linear (fun j => v ⟨node m j, node_mem m j⟩) (((m : ℝ) + 1) * x),
    (continuous_linear fun j => v ⟨node m j, node_mem m j⟩).comp (continuous_const_mul _)⟩

theorem continuous_polygon (m : ℕ) : Continuous (polygon m) := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  rw [ContinuousAt, ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds v (half_pos hε)] with w hw x _
  have close : ∀ j : ℤ, |v ⟨node m j, node_mem m j⟩ - w ⟨node m j, node_mem m j⟩| ≤ ε / 2 := by
    intro j
    have := (dist_le_pi_dist w v ⟨node m j, node_mem m j⟩).trans (Metric.mem_ball.1 hw).le
    rwa [dist_comm, Real.dist_eq] at this
  have sub : ∀ (a b : ℤ → ℝ) (z : ℝ), linear a z - linear b z = linear (fun j => a j - b j) z := by
    intro a b z
    unfold linear
    ring
  rw [Real.dist_eq]
  have e : ∀ u : nodes m → ℝ, polygon m u x =
      linear (fun j => u ⟨node m j, node_mem m j⟩) (((m : ℝ) + 1) * x) := fun u => rfl
  rw [e, e, sub]
  have := abs_linear_sub_le (fun j => v ⟨node m j, node_mem m j⟩ - w ⟨node m j, node_mem m j⟩)
    (((m : ℝ) + 1) * x) 0 (ε / 2) (by simpa using close _) (by simpa using close _)
  rw [sub_zero] at this
  linarith

/-- The polygon through the values of `f`. -/
noncomputable def approx (m : ℕ) (f : C(ℝ, ℝ)) : C(ℝ, ℝ) := polygon m fun s => f s

theorem abs_approx_sub_le {m K : ℕ} (hK : K ≤ m) {f : C(ℝ, ℝ)} {δ η : ℝ}
    (hm : 1 / ((m : ℝ) + 1) ≤ δ)
    (hf : ∀ x ∈ Icc (-((K : ℝ) + 1)) (K + 1), ∀ y ∈ Icc (-((K : ℝ) + 1)) (K + 1),
      |x - y| ≤ δ → |f x - f y| ≤ η) {x : ℝ} (hx : x ∈ Icc (-(K : ℝ)) K) :
    |approx m f x - f x| ≤ η := by
  set M : ℝ := (m : ℝ) + 1 with hM
  have M0 : 0 < M := by positivity
  have M1 : 1 ≤ M := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have KM : (K : ℝ) + 1 ≤ M := by
    have : (K : ℝ) ≤ m := Nat.cast_le.2 hK
    linarith
  have d1 : 1 / M ≤ 1 := (div_le_one M0).2 M1
  set z := M * x with hz
  have near : ∀ j : ℤ, |(j : ℝ) - z| ≤ 1 → |f (node m j) - f x| ≤ η := by
    intro j hj
    have hjx : |(j : ℝ) / M - x| ≤ 1 / M := by
      have : (j : ℝ) / M - x = (j - z) / M := by
        rw [hz]
        field_simp
      rw [this, abs_div, abs_of_pos M0]
      exact div_le_div_of_nonneg_right hj M0.le
    have xK : |x| ≤ K := abs_le.2 ⟨hx.1, hx.2⟩
    have jb : |(j : ℝ)| ≤ (m + 1 : ℝ) ^ 2 := by
      have h1 : |z| ≤ M * K := by
        rw [hz, abs_mul, abs_of_pos M0]
        exact mul_le_mul_of_nonneg_left xK M0.le
      have h2 := abs_sub_abs_le_abs_sub (j : ℝ) z
      have h3 : M * ((K : ℝ) + 1) ≤ M * M := mul_le_mul_of_nonneg_left KM M0.le
      rw [← hM]
      nlinarith
    have nj : node m j = (j : ℝ) / M := by
      have jb' : |j| ≤ (m + 1 : ℤ) ^ 2 := by exact_mod_cast jb
      have := abs_le.1 jb'
      rw [node, min_eq_right this.2, max_eq_right this.1]
    rw [nj]
    have jx := abs_le.1 (hjx.trans d1)
    refine hf _ ⟨by linarith [hx.1, jx.1], by linarith [hx.2, jx.2]⟩ x
      ⟨by linarith [hx.1], by linarith [hx.2]⟩ (hjx.trans hm)
  have h1 := Int.floor_le z
  have h2 := Int.lt_floor_add_one z
  change |linear (fun j => f (node m j)) z - f x| ≤ η
  refine abs_linear_sub_le _ _ _ _ (near _ (abs_le.2 ⟨by linarith, by linarith⟩))
    (near _ ?_)
  push_cast
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## The criterion -/

variable {ι Ω Ω' κ : Type*} {l : Filter ι} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [Fintype κ]

/-- Some of the functions `f k` moves by more than `η` on `[-K, K]` over a distance `δ`. -/
def Rough (f : κ → C(ℝ, ℝ)) (K δ η : ℝ) : Prop :=
  ∃ k, ∃ x ∈ Icc (-K) K, ∃ y ∈ Icc (-K) K, |x - y| ≤ δ ∧ η < |f k x - f k y|

/-- Continuous functions are uniformly continuous on compact sets, so a fixed random family is
rough at fine scales with small probability. -/
theorem tendsto_measureReal_rough [IsFiniteMeasure P'] (Z₀ : Ω' → κ → C(ℝ, ℝ))
    (mZ₀ : ∀ k x, Measurable fun ω => Z₀ ω k x) (K : ℝ) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ δ > 0, P'.real {ω | Rough (Z₀ ω) K δ η} ≤ ε := by
  -- the event with rational points is measurable
  set A : ℕ → Set Ω' := fun n => ⋃ k, ⋃ x : ℚ, ⋃ y : ℚ,
    ⋃ (_ : (x : ℝ) ∈ Icc (-(K + 1)) (K + 1)), ⋃ (_ : (y : ℝ) ∈ Icc (-(K + 1)) (K + 1)),
    ⋃ (_ : |(x : ℝ) - y| < 2 / (n + 1)), {ω | η / 2 < |Z₀ ω k x - Z₀ ω k y|} with hA
  have mA : ∀ n, MeasurableSet (A n) := by
    intro n
    refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun x =>
      MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => ?_
    exact measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((mZ₀ k x).sub (mZ₀ k y)))
  have anti : Antitone A := by
    intro a b hab
    refine iUnion_mono fun k => iUnion_mono fun x => iUnion_mono fun y => iUnion_mono fun _ =>
      iUnion_mono fun _ => iUnion_subset fun h => ?_
    refine subset_iUnion_of_subset (lt_of_lt_of_le h ?_) subset_rfl
    have : (a : ℝ) ≤ b := Nat.cast_le.2 hab
    exact div_le_div_of_nonneg_left two_pos.le (by positivity) (by linarith)
  have empty : ⋂ n, A n = ∅ := by
    refine eq_empty_of_forall_notMem fun ω hω => ?_
    have uc : ∀ k, ∃ d > 0, ∀ x ∈ Icc (-(K + 1)) (K + 1), ∀ y ∈ Icc (-(K + 1)) (K + 1),
        dist x y < d → dist (Z₀ ω k x) (Z₀ ω k y) < η / 2 := fun k =>
      Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous
        (Z₀ ω k).continuous.continuousOn) _ (half_pos hη)
    choose d d0 hd using uc
    have small : ∀ᶠ n : ℕ in atTop, ∀ k, 2 / ((n : ℝ) + 1) < d k := by
      refine eventually_all.2 fun k => ?_
      have : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      exact this.eventually_lt_const (d0 k)
    obtain ⟨n, hn⟩ := small.exists
    have := mem_iInter.1 hω n
    simp only [hA, mem_iUnion, mem_setOf_eq] at this
    obtain ⟨k, x, y, hx, hy, hxy, h⟩ := this
    have := hd k x hx y hy (by rw [Real.dist_eq]; exact hxy.trans (hn k))
    rw [Real.dist_eq] at this
    linarith
  have lim : Tendsto (fun n => P'.real (A n)) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := P') (fun n => (mA n).nullMeasurableSet) anti
      ⟨0, measure_ne_top P' _⟩
    rw [empty, measure_empty] at this
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
  obtain ⟨n, hn⟩ := (lim.eventually_le_const hε).exists
  refine ⟨1 / (n + 1), by positivity, le_trans (measureReal_mono ?_ (measure_ne_top P' _)) hn⟩
  rintro ω ⟨k, x, hx, y, hy, hxy, h⟩
  -- move to nearby rational points
  have cf := (Z₀ ω k).continuous
  have c1 : Continuous fun q : ℝ × ℝ => q.1 := continuous_fst
  have c2 : Continuous fun q : ℝ × ℝ => q.2 := continuous_snd
  set U : Set (ℝ × ℝ) := {q | q.1 ∈ Ioo (-(K + 1)) (K + 1) ∧ q.2 ∈ Ioo (-(K + 1)) (K + 1) ∧
    |q.1 - q.2| < 2 / (n + 1) ∧ η / 2 < |Z₀ ω k q.1 - Z₀ ω k q.2|} with hU
  have oU : IsOpen U := by
    have o1 : IsOpen (Ioo (-(K + 1)) (K + 1) : Set ℝ) := isOpen_Ioo
    have c3 : Continuous fun q : ℝ × ℝ => |q.1 - q.2| := (c1.sub c2).abs
    have c4 : Continuous fun q : ℝ × ℝ => |Z₀ ω k q.1 - Z₀ ω k q.2| :=
      ((cf.comp c1).sub (cf.comp c2)).abs
    exact (o1.preimage c1).inter ((o1.preimage c2).inter
      ((isOpen_lt c3 continuous_const).inter (isOpen_lt continuous_const c4)))
  have ne : U.Nonempty := by
    refine ⟨(x, y), ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      ⟨by linarith [hy.1], by linarith [hy.2]⟩, lt_of_le_of_lt hxy ?_,
      lt_trans (half_lt_self hη) h⟩
    exact div_lt_div_of_pos_right one_lt_two (by positivity)
  obtain ⟨⟨a, b⟩, hab⟩ :=
    (Rat.denseRange_cast.prodMap Rat.denseRange_cast).exists_mem_open oU ne
  simp only [hA, mem_iUnion, mem_setOf_eq]
  exact ⟨k, a, b, Ioo_subset_Icc_self hab.1, Ioo_subset_Icc_self hab.2.1, hab.2.2.1, hab.2.2.2⟩

theorem measurable_of_eval {A κ : Type*} [MeasurableSpace A] [Countable κ] (W : A → κ → C(ℝ, ℝ))
    (h : ∀ k x, Measurable fun a => W a k x) : Measurable W :=
  measurable_pi_iff.2 fun k => ContinuousMap.measurable_iff_eval.2 (h k)

theorem measurable_approx {A κ : Type*} [MeasurableSpace A] [Countable κ] (m : ℕ)
    (W : A → κ → C(ℝ, ℝ)) (h : ∀ k x, Measurable fun a => W a k x) :
    Measurable fun a k => approx m (W a k) :=
  measurable_of_eval _ fun k x =>
    (continuous_eval_const x).measurable.comp ((continuous_polygon m).measurable.comp
      (measurable_pi_iff.2 fun s => h k s))

/-- **Convergence in law in `C(ℝ, ℝ)`** from finitely many values and tight moduli of
continuity. -/
theorem convLaw_of_fdd_of_modulus [l.IsCountablyGenerated] [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {Z : ι → Ω → κ → C(ℝ, ℝ)} {Z₀ : Ω' → κ → C(ℝ, ℝ)}
    (mZ : ∀ i k x, Measurable fun ω => Z i ω k x)
    (mZ₀ : ∀ k x, Measurable fun ω => Z₀ ω k x)
    (fdd : ∀ s : Finset ℝ, ∀ F : (κ × s → ℝ) →ᵇ ℝ,
      Tendsto (fun i => ∫ ω, F (fun q => Z i ω q.1 q.2) ∂P) l
        (𝓝 (∫ ω, F (fun q => Z₀ ω q.1 q.2) ∂P')))
    (modulus : ∀ K η ε : ℝ, 0 < η → 0 < ε →
      ∃ δ > 0, ∀ᶠ i in l, P.real {ω | Rough (Z i ω) K δ η} ≤ ε)
    (F : (κ → C(ℝ, ℝ)) →ᵇ ℝ) :
    Tendsto (fun i => ∫ ω, F (Z i ω) ∂P) l (𝓝 (∫ ω, F (Z₀ ω) ∂P')) := by
  letI : MetricSpace C(ℝ, ℝ) := compactMetric
  have main : ConvLaw l Z P Z₀ P' := by
    refine convLaw_of_approx (fun i => (measurable_of_eval _ (mZ i)).stronglyMeasurable.aestronglyMeasurable)
      (measurable_of_eval _ mZ₀).stronglyMeasurable.aestronglyMeasurable fun ε hε => ?_
    obtain ⟨K, η, η0, close⟩ := exists_compactMetric (half_pos hε)
    have far : ∀ (m : ℕ) (δ : ℝ), K ≤ m → 1 / ((m : ℝ) + 1) ≤ δ → ∀ f : κ → C(ℝ, ℝ),
        ε < dist f (fun k => approx m (f k)) → Rough f (K + 1) δ (η / 2) := by
      intro m δ Km md f hf
      by_contra hr
      refine absurd hf (not_lt.2 ((dist_pi_le_iff hε.le).2 fun k => ?_))
      refine le_of_lt (lt_of_lt_of_le (close _ _ fun x hx => ?_) (by linarith))
      rw [abs_sub_comm]
      refine lt_of_le_of_lt (abs_approx_sub_le Km md (η := η / 2) (fun a ha b hb hab => ?_) hx)
        (half_lt_self η0)
      exact not_lt.1 fun h => hr ⟨k, a, ha, b, hb, hab, h⟩
    obtain ⟨δ, δ0, hδ⟩ := modulus (K + 1) (η / 2) ε (half_pos η0) hε
    obtain ⟨δ', δ'0, hδ'⟩ := tendsto_measureReal_rough (P' := P') Z₀ mZ₀ (K + 1)
      (half_pos η0) hε
    obtain ⟨m, Km, md⟩ : ∃ m : ℕ, K ≤ m ∧ 1 / ((m : ℝ) + 1) ≤ min δ δ' := by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min δ0 δ'0)
      exact ⟨max K n, le_max_left _ _,
        (Nat.one_div_le_one_div (le_max_right _ _)).trans hn.le⟩
    refine ⟨fun i ω k => approx m (Z i ω k), fun ω k => approx m (Z₀ ω k),
      fun i => (measurable_approx m _ (mZ i)).stronglyMeasurable.aestronglyMeasurable,
      (measurable_approx m _ mZ₀).stronglyMeasurable.aestronglyMeasurable, fun G => ?_, ?_, ?_⟩
    · have c : Continuous fun (v : κ × nodes m → ℝ) (k : κ) => polygon m fun s => v (k, s) :=
        continuous_pi fun k => (continuous_polygon m).comp
          (continuous_pi fun s => continuous_apply (k, s))
      exact fdd (nodes m) (G.compContinuous ⟨_, c⟩)
    · refine hδ.mono fun i hi => le_trans (measureReal_mono ?_ (measure_ne_top P _)) hi
      exact fun ω hω => far m δ Km (md.trans (min_le_left _ _)) _ hω
    · refine le_trans (measureReal_mono ?_ (measure_ne_top P' _)) hδ'
      exact fun ω hω => far m δ' Km (md.trans (min_le_right _ _)) _ hω
  exact main F

end FiniteRangeExclusion.Donsker
