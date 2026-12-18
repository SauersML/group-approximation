module

public import MixingOfAllOrders.General

/-!
# Piece 7. Commutative groups, `ℝⁿ`, and subgroups isomorphic to `ℝⁿ`

In a commutative group every tuple of times is central, so `tendsto_of_central` applies to all of
them. An open subgroup of `ℝⁿ` is everything, so it isn't compact for `n ≥ 1`. For `n = 0` the group
is compact, and no two times are far apart.

For `n = 1` the result is known: OpenAI, *Rokhlin's multiple-mixing problem for one transformation*,
23 September 2026, Corollary 8.1, part 2. There a mixing flow `S` of measure preserving maps, on any
probability space, is mixing of all orders if `1_A ∘ S_s` tends to `1_A` in `L¹` as `s → 0`, for
every measurable `A`. That is the continuity assumed here, since the distance in `L¹` is
`2 (μ A - μ (A ∩ S_s⁻¹ A))`.
-/

@[expose] public section

namespace MixingOfAllOrders

open MeasureTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma isCountablyGenerated_cocompact (G : Type*) [TopologicalSpace G]
    [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G] :
    (cocompact G).IsCountablyGenerated := by
  let K := CompactExhaustion.choice G
  refine HasBasis.isCountablyGenerated (p := fun _ : ℕ => True) (s := fun n => (K n)ᶜ) ?_
  refine hasBasis_cocompact.to_hasBasis (fun C hC => ?_)
    fun n _ => ⟨K n, K.isCompact n, subset_rfl⟩
  obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hC
  exact ⟨n, trivial, Set.compl_subset_compl.2 hn⟩

lemma isCountablyGenerated_farApart (G : Type*) [Group G] [TopologicalSpace G]
    [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G] (k : ℕ) :
    (farApart G k).IsCountablyGenerated := by
  haveI := isCountablyGenerated_cocompact G
  unfold farApart
  infer_instance

/-- 7.1 A continuous mixing action, by measure preserving maps, of a commutative, locally compact,
second countable Hausdorff group without a compact open subgroup is mixing of all orders: for `k`
times that are far apart, the measure of the intersection tends to the product of the measures. Such
tuples exist for every `k`, since `G` itself isn't compact.

Proof: in a commutative group every tuple is central, so `tendsto_of_central` applies. Sequences are
enough, since `farApart` is countably generated. -/
theorem mixing_of_all_orders_of_commGroup {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MulAction G Ω]
    (hopen : ∀ H : Subgroup G, IsOpen (H : Set G) → ¬ IsCompact (H : Set G))
    (hmp : ∀ g : G, MeasurePreserving (fun x : Ω => g • x) μ μ)
    (hcont : ContinuousTime (fun (g : G) (x : Ω) => g • x) μ)
    (hmix : MixingAlong (fun (g : G) (x : Ω) => g • x) μ (cocompact G))
    {k : ℕ} {A : Fin k → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    Tendsto (fun a : Fin k → G => μ (⋂ i, (fun x => a i • x) ⁻¹' A i))
      (farApart G k) (𝓝 (∏ i, μ (A i))) := by
  haveI := isCountablyGenerated_farApart G k
  refine tendsto_of_seq_tendsto fun a ha => ?_
  unfold farApart at ha
  refine tendsto_of_central hopen hmp hcont hmix a (fun i j hij => ?_) (fun i g => ?_) hA
  · exact tendsto_comap_iff.1 (tendsto_iInf.1 (tendsto_iInf.1 (tendsto_iInf.1 ha i) j) hij)
  · exact tendsto_const_nhds.congr fun b => (mul_inv_cancel_comm (a b i) g).symm

/-- In a compact group no two times are far apart. -/
lemma tendsto_farApart_of_compactSpace {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [MulAction G Ω] (hmp : ∀ g : G, MeasurePreserving (fun x : Ω => g • x) μ μ)
    {k : ℕ} {A : Fin k → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    Tendsto (fun a : Fin k → G => μ (⋂ i, (fun x => a i • x) ⁻¹' A i))
      (farApart G k) (𝓝 (∏ i, μ (A i))) := by
  by_cases hk : ∃ i j : Fin k, i ≠ j
  · obtain ⟨i, j, hij⟩ := hk
    have h : farApart G k ≤ comap (fun a : Fin k → G => a i * (a j)⁻¹) (cocompact G) :=
      iInf_le_of_le i (iInf_le_of_le j (iInf_le_of_le hij le_rfl))
    rw [cocompact_eq_bot, Filter.comap_bot] at h
    rw [le_bot_iff.1 h]
    exact tendsto_bot
  · haveI : Subsingleton (Fin k) := ⟨fun i j => not_not.1 fun h => hk ⟨i, j, h⟩⟩
    exact tendsto_const_nhds.congr fun a =>
      (measure_iInter_of_subsingleton (fun i => hmp (a i)) hA).symm

/-- `ℝⁿ`, written as a multiplicative group, for every `n`. -/
theorem tendsto_farApart_euclidean (n : ℕ)
    [MulAction (Multiplicative (EuclideanSpace ℝ (Fin n))) Ω]
    (hmp : ∀ g : Multiplicative (EuclideanSpace ℝ (Fin n)),
      MeasurePreserving (fun x : Ω => g • x) μ μ)
    (hcont : ContinuousTime
      (fun (g : Multiplicative (EuclideanSpace ℝ (Fin n))) (x : Ω) => g • x) μ)
    (hmix : MixingAlong
      (fun (g : Multiplicative (EuclideanSpace ℝ (Fin n))) (x : Ω) => g • x) μ (cocompact _))
    {k : ℕ} {A : Fin k → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    Tendsto (fun a : Fin k → Multiplicative (EuclideanSpace ℝ (Fin n)) =>
        μ (⋂ i, (fun x => a i • x) ⁻¹' A i))
      (farApart (Multiplicative (EuclideanSpace ℝ (Fin n))) k) (𝓝 (∏ i, μ (A i))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
      ⟨fun x y => by
        ext i
        exact i.elim0⟩
    haveI : CompactSpace (EuclideanSpace ℝ (Fin 0)) := inferInstance
    exact tendsto_farApart_of_compactSpace hmp hA
  · haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    haveI : NoncompactSpace (EuclideanSpace ℝ (Fin n)) := NormedSpace.noncompactSpace ℝ _
    haveI : PreconnectedSpace (EuclideanSpace ℝ (Fin n)) :=
      ⟨(convex_univ : Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))).isPreconnected⟩
    haveI : PreconnectedSpace (Multiplicative (EuclideanSpace ℝ (Fin n))) :=
      inferInstanceAs (PreconnectedSpace (EuclideanSpace ℝ (Fin n)))
    refine mixing_of_all_orders_of_commGroup (fun H hH hcompact => ?_) hmp hcont hmix hA
    have huniv : (H : Set (Multiplicative (EuclideanSpace ℝ (Fin n)))) = Set.univ :=
      IsClopen.eq_univ ⟨H.isClosed_of_isOpen hH, hH⟩ ⟨1, H.one_mem⟩
    rw [huniv] at hcompact
    exact noncompact_univ _ hcompact

/-- 7.2 **Every continuous mixing action of `ℝⁿ` is mixing of all orders.** For `n = 0` the filter
of the hypothesis is trivial, and the conclusion holds since no two times are far apart. -/
theorem mixing_of_all_orders_euclidean (n : ℕ) [AddAction (EuclideanSpace ℝ (Fin n)) Ω]
    (hmp : ∀ v : EuclideanSpace ℝ (Fin n), MeasurePreserving (fun x : Ω => v +ᵥ x) μ μ)
    (hcont : ∀ A : Set Ω, MeasurableSet A →
      Tendsto (fun v : EuclideanSpace ℝ (Fin n) => μ (A ∩ (fun x => v +ᵥ x) ⁻¹' A))
        (𝓝 0) (𝓝 (μ A)))
    (hmix : ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
      Tendsto (fun v : EuclideanSpace ℝ (Fin n) => μ (A ∩ (fun x => v +ᵥ x) ⁻¹' B))
        (cocompact _) (𝓝 (μ A * μ B)))
    {k : ℕ} {A : Fin k → Set Ω} (hA : ∀ i, MeasurableSet (A i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ v : Fin k → EuclideanSpace ℝ (Fin n), (∀ i j, i ≠ j → R ≤ ‖v i - v j‖) →
      |μ.real (⋂ i, (fun x => v i +ᵥ x) ⁻¹' A i) - ∏ i, μ.real (A i)| < ε := by
  have h := tendsto_prod_iff_real.1
    (tendsto_farApart_euclidean (Ω := Ω) (μ := μ) n (fun v => hmp v.toAdd) hcont hmix hA)
  by_contra hcon
  have hcon' : ∀ m : ℕ, ∃ v : Fin k → EuclideanSpace ℝ (Fin n),
      (∀ i j, i ≠ j → (m : ℝ) ≤ ‖v i - v j‖) ∧
        ε ≤ |μ.real (⋂ i, (fun x => v i +ᵥ x) ⁻¹' A i) - ∏ i, μ.real (A i)| := by
    intro m
    by_contra hm
    exact hcon ⟨m, fun v hv => not_le.1 fun h' => hm ⟨v, hv, h'⟩⟩
  choose v hv hv' using hcon'
  have hlim : Tendsto (fun (m : ℕ) (i : Fin k) => Multiplicative.ofAdd (v m i)) atTop
      (farApart (Multiplicative (EuclideanSpace ℝ (Fin n))) k) := by
    refine tendsto_iInf.2 fun i => tendsto_iInf.2 fun j => tendsto_iInf.2 fun hij =>
      tendsto_comap_iff.2 ?_
    have h1 : Tendsto (fun m => ‖v m i - v m j‖) atTop atTop :=
      tendsto_atTop_mono (fun m => hv m i j hij) tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun m => v m i + -v m j) atTop
        (cocompact (EuclideanSpace ℝ (Fin n))) := by
      rw [← Metric.cobounded_eq_cocompact]
      simpa only [sub_eq_add_neg] using tendsto_norm_atTop_iff_cobounded.1 h1
    exact h2
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.1 (h.comp hlim) ε hε
  have hlt := hm m le_rfl
  rw [Real.dist_eq] at hlt
  exact absurd hlt (not_lt.2 (hv' m))

/-- 7.3 A continuous mixing action of any topological group, by measure preserving maps, restricted
to a closed subgroup isomorphic to `ℝⁿ`, is mixing of all orders. -/
theorem mixing_of_all_orders_of_closedEmbedding (n : ℕ) {G : Type*} [Group G]
    [TopologicalSpace G] [MulAction G Ω]
    (φ : Multiplicative (EuclideanSpace ℝ (Fin n)) →* G) (hφ : Topology.IsClosedEmbedding φ)
    (hmp : ∀ g : G, MeasurePreserving (fun x : Ω => g • x) μ μ)
    (hcont : ContinuousTime (fun (g : G) (x : Ω) => g • x) μ)
    (hmix : MixingAlong (fun (g : G) (x : Ω) => g • x) μ (cocompact G))
    {k : ℕ} {A : Fin k → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    Tendsto (fun a => μ (⋂ i, (fun x => φ (a i) • x) ⁻¹' A i))
      (farApart (Multiplicative (EuclideanSpace ℝ (Fin n))) k) (𝓝 (∏ i, μ (A i))) := by
  letI : MulAction (Multiplicative (EuclideanSpace ℝ (Fin n))) Ω := MulAction.compHom Ω φ
  exact tendsto_farApart_euclidean n (fun v => hmp (φ v))
    (fun B hB => (hcont B hB).comp (hφ.continuous.tendsto' 1 1 (map_one φ)))
    (fun B C hB hC => (hmix B C hB hC).comp hφ.tendsto_cocompact) hA

end MixingOfAllOrders
