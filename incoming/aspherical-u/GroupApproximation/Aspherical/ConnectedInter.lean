import GroupApproximation.Aspherical.CircleDeformation

/-!
# Two connected open sets that cover a simply connected space meet in a connected set

* `isPreconnected_inter`: let `X` be a normal space such that every map from `X` to the circle lifts to the
  real line.  If two connected open sets cover `X`, then their intersection is connected.
* `isPathConnected_inter`: this holds in a simply connected and locally path connected normal space, with
  "path connected" in place of "connected".

The proof needs no homology.  Suppose that `U ∩ V` is the union of two disjoint open sets `C` and `D` that
are not empty.  Let `t` be a function that is `0` outside of `V` and `1` outside of `U`.  Send `x` in `C` to
the point `exp (2 π i t(x))` of the circle, and all other points to `1`.  This is continuous.  A lift to
the real line differs from `t` (on `C`) and `0` (on the rest of `U`) by a constant, and from `t` (on `C`)
and `1` (on the rest of `V`) by a constant.  A point of `C` and a point of `D` give a contradiction.
-/

namespace GroupApproximation.Aspherical

open Set Topology

noncomputable section

variable {X : Type} [TopologicalSpace X]

/-- A function that is cut off stays continuous at the points at which it is zero. -/
theorem continuousAt_indicator_of_zero {C : Set X} {t : X → ℝ} {x : X} (ht : ContinuousAt t x)
    (h0 : t x = 0) : ContinuousAt (C.indicator t) x := by
  have h1 : C.indicator t x = 0 := by
    by_cases h : x ∈ C
    · rw [indicator_of_mem h, h0]
    · exact indicator_of_notMem h t
  have h3 : Filter.Tendsto (fun y ↦ ‖t y‖) (𝓝 x) (𝓝 ‖t x‖) := ht.norm
  rw [h0, norm_zero] at h3
  show Filter.Tendsto (C.indicator t) (𝓝 x) (𝓝 (C.indicator t x))
  rw [h1]
  exact squeeze_zero_norm (fun y ↦ norm_indicator_le_norm_self t y) h3

/-- Let `U ∩ V` be covered by the disjoint open sets `C` and `D`, and let `t` be zero outside of `V`.  Then
`t` on `C`, and zero elsewhere, is continuous on `U`. -/
theorem continuousOn_indicator_of_split {U V C D : Set X} {t : X → ℝ} (ht : Continuous t)
    (h0 : ∀ x, x ∉ V → t x = 0) (hC : IsOpen C) (hD : IsOpen D) (hcov : ∀ x ∈ U, x ∈ V → x ∈ C ∨ x ∈ D)
    (hCD : ∀ x ∈ C, x ∉ D) : ContinuousOn (C.indicator t) U := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hV : x ∈ V
  · rcases hcov x hx hV with h | h
    · refine ht.continuousAt.congr ?_
      filter_upwards [hC.mem_nhds h] with y hy
      exact (indicator_of_mem hy t).symm
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hD.mem_nhds h] with y hy
      exact (indicator_of_notMem (fun h' ↦ hCD y h' hy) t).symm
  · exact continuousAt_indicator_of_zero ht.continuousAt (h0 x hV)

/-- Two functions on a connected set with the same map to the circle differ by a constant. -/
theorem sub_eq_sub_of_exp_eq {U : Set X} (hU : IsPreconnected U) {g f : X → ℝ} (hg : ContinuousOn g U)
    (hf : ContinuousOn f U) (h : ∀ x ∈ U, Circle.exp (g x) = Circle.exp (f x)) {p q : X} (hp : p ∈ U)
    (hq : q ∈ U) : g p - f p = g q - f q := by
  haveI : ConnectedSpace U := isConnected_iff_connectedSpace.1 ⟨⟨p, hp⟩, hU⟩
  let θ : C(U, ℝ) := ⟨U.restrict fun x ↦ g x - f x, continuousOn_iff_continuous_restrict.1 (hg.sub hf)⟩
  exact eq_of_exp_eq_one θ (fun x ↦ by
    show Circle.exp (g x.1 - f x.1) = 1
    rw [Circle.exp_sub, h x.1 x.2, div_self']) ⟨p, hp⟩ ⟨q, hq⟩

/-- **The intersection of two connected open sets that cover `X` is connected**, if every map from `X` to
the circle lifts to the real line. -/
theorem isPreconnected_inter [NormalSpace X]
    (hlift : ∀ f : C(X, Circle), ∃ g : C(X, ℝ), ∀ x, Circle.exp (g x) = f x) {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (h : U ∪ V = univ) (hUc : IsPreconnected U) (hVc : IsPreconnected V) :
    IsPreconnected (U ∩ V) := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv huv h0
  by_contra hn
  obtain ⟨h1, h2⟩ := not_or.1 hn
  obtain ⟨p, hp, hpu⟩ := not_subset.1 h1
  obtain ⟨q, hq, hqv⟩ := not_subset.1 h2
  -- the two parts
  obtain ⟨C, hC⟩ : ∃ C, C = U ∩ V ∩ v := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = U ∩ V ∩ u := ⟨_, rfl⟩
  have hCo : IsOpen C := by
    rw [hC]
    exact (hU.inter hV).inter hv
  have hDo : IsOpen D := by
    rw [hD]
    exact (hU.inter hV).inter hu
  have hCD : ∀ x ∈ C, x ∉ D := by
    intro x hx hx'
    rw [hC] at hx
    rw [hD] at hx'
    have h3 : x ∈ U ∩ V ∩ (u ∩ v) := ⟨hx.1, hx'.2, hx.2⟩
    rw [h0] at h3
    exact h3
  have hcov : ∀ x ∈ U, x ∈ V → x ∈ C ∨ x ∈ D := by
    intro x hx hx'
    rw [hC, hD]
    exact (huv ⟨hx, hx'⟩).elim (fun h3 ↦ Or.inr ⟨⟨hx, hx'⟩, h3⟩) fun h3 ↦ Or.inl ⟨⟨hx, hx'⟩, h3⟩
  have hpC : p ∈ C := by
    rw [hC]
    exact ⟨hp, (huv hp).resolve_left hpu⟩
  have hqC : q ∉ C := by
    rw [hC]
    exact fun h3 ↦ hqv h3.2
  -- the function
  have hdis : Disjoint Vᶜ Uᶜ := by
    rw [disjoint_left]
    intro x hx hx'
    have h3 : x ∈ U ∪ V := by
      rw [h]
      exact mem_univ x
    exact h3.elim hx' hx
  obtain ⟨t, ht0, ht1, -⟩ := exists_continuous_zero_one_of_isClosed hV.isClosed_compl hU.isClosed_compl hdis
  have hs : Continuous fun x ↦ 1 - t x := continuous_const.sub t.continuous
  have cU : ContinuousOn (fun x ↦ 2 * Real.pi * C.indicator t x) U := continuousOn_const.mul
    (continuousOn_indicator_of_split t.continuous (fun x hx ↦ ht0 hx) hCo hDo hcov hCD)
  have cV : ContinuousOn (fun x ↦ 2 * Real.pi * (1 - C.indicator (fun y ↦ 1 - t y) x)) V :=
    continuousOn_const.mul (continuousOn_const.sub (continuousOn_indicator_of_split hs
      (fun x hx ↦ sub_eq_zero.2 (ht1 hx).symm) hCo hDo (fun x hx hx' ↦ hcov x hx' hx) hCD))
  have key : ∀ x, Circle.exp (2 * Real.pi * C.indicator t x) =
      Circle.exp (2 * Real.pi * (1 - C.indicator (fun y ↦ 1 - t y) x)) := by
    intro x
    by_cases hx : x ∈ C
    · rw [indicator_of_mem hx, indicator_of_mem hx, sub_sub_cancel]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero, sub_zero, mul_one, Circle.exp_zero,
        Circle.exp_two_pi]
  -- the map to the circle, and a lift
  have hf : Continuous fun x ↦ Circle.exp (2 * Real.pi * C.indicator t x) := by
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    have h3 : x ∈ U ∪ V := by
      rw [h]
      exact mem_univ x
    rcases h3 with hx | hx
    · exact (Circle.exp.continuous.comp_continuousOn cU).continuousAt (hU.mem_nhds hx)
    · exact ((Circle.exp.continuous.comp_continuousOn cV).congr fun y _ ↦ key y).continuousAt
        (hV.mem_nhds hx)
  obtain ⟨g, hg⟩ := hlift ⟨_, hf⟩
  have hg' : ∀ x, Circle.exp (g x) = Circle.exp (2 * Real.pi * C.indicator t x) := hg
  have h3 := sub_eq_sub_of_exp_eq hUc g.continuous.continuousOn cU (fun x _ ↦ hg' x) hp.1 hq.1
  have h4 := sub_eq_sub_of_exp_eq hVc g.continuous.continuousOn cV (fun x _ ↦ (hg' x).trans (key x))
    hp.2 hq.2
  rw [indicator_of_mem hpC, indicator_of_notMem hqC] at h3 h4
  have h5 := Real.pi_pos
  linarith

/-- **In a simply connected space the intersection of two path connected open sets that cover it is path
connected.** -/
theorem isPathConnected_inter [NormalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (h : U ∪ V = univ) (hUc : IsPathConnected U)
    (hVc : IsPathConnected V) : IsPathConnected (U ∩ V) := by
  refine (hU.inter hV).isConnected_iff_isPathConnected.1
    ⟨nonempty_inter hU hV h hUc.nonempty hVc.nonempty, isPreconnected_inter (fun f ↦ ?_) hU hV h
      hUc.isConnected.isPreconnected hVc.isConnected.isPreconnected⟩
  obtain ⟨x₀, -⟩ := hUc.nonempty
  obtain ⟨g, ⟨-, hg⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f x₀
    (Complex.arg (f x₀)) (Circle.exp_arg (f x₀))
  exact ⟨g, fun x ↦ congrFun hg x⟩

end

end GroupApproximation.Aspherical
