import GroupApproximation.SmoothCAT.ConicPieces
import GroupApproximation.SmoothCAT.SmoothMain

/-!
# The closed manifold is conic

The parts are stated in `ConicPieces.lean`. This file puts them together.

`conicConstruction_of_parts` and `groupExample_of_conic` give `HasGroupExample 4` from these parts and from
`ConicBoundary`.
-/

open scoped Manifold ContDiff Topology UpperHalfPlane

namespace SmoothCAT

/-! ### The parts fit together -/

theorem conicConstruction_of_parts (h1 : ConicLinks) (h2 : LinksSphericalNearby) (h3 : ConicBody) :
    ConicConstruction := by
  obtain ⟨K, hK⟩ : ∃ K, K = ExplicitComplex.complex (ZMod 11) := ⟨_, rfl⟩
  have hv : ∀ v, {v} ∈ K.faces := by
    intro v
    obtain ⟨c, hc, -⟩ := ExplicitComplex.exists_corner v (v.1 + 1, 1) (by
      have : ∀ k : Fin 3, k ≠ k + 1 := by decide
      exact this v.1)
    rw [hK]
    exact ⟨Finset.singleton_nonempty v, c.2, fun w hw =>
      ⟨_, (Finset.mem_singleton.1 hw).trans hc.symm⟩⟩
  have hcol : ∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s, v.1 = w.1 → v = w := by
    rw [hK]
    rintro s ⟨-, τ, hs⟩ v h1 w h2 e
    obtain ⟨j, rfl⟩ := hs v h1
    obtain ⟨k, rfl⟩ := hs w h2
    have e' : j = k := e
    rw [e']
  obtain ⟨W, fW, dW, X, L, cover, E, nE, sE, t, lam, w, y, dim, fan⟩ :=
    fanExists (ExplicitComplex.Q (ZMod 11)) K hv hcol
  obtain ⟨cmp, conn⟩ := bodyTopology _ W K X (by rw [hK]; exact explicitConnected) hv cover
  have sm := bodyOfFan _ W K X E t lam w y dim fan
  -- the side length
  have near : ∀ v, ∀ᶠ G in 𝓝 (linkGram (V := Fin 3 × ExplicitComplex.Q (ZMod 11)) (W := W) 0),
      (∀ a b, G a b = G b a) → ∀ L₁ G₁, IsLinkOf (vertexLink K X v) G L₁ G₁ → LinkIsSpherical L₁ G₁ := by
    intro v
    obtain ⟨g1, g2⟩ := goodLinksHaveNoCircles _ W (vertexLink K X v) (linkGraph K v) (L v).1
      (fun w w' n h => linkGraph_adj_of_mem n h) (by rw [hK]; exact explicitGirth v)
    exact h2 _ _ _ g1 g2
  have lim : Filter.Tendsto (linkGram (V := Fin 3 × ExplicitComplex.Q (ZMod 11)) (W := W)) (𝓝[>] 0)
      (𝓝 (linkGram 0)) := tendsto_nhdsWithin_of_tendsto_nhds (continuous_linkGram.tendsto 0)
  obtain ⟨z, hz, z0⟩ :=
    ((lim.eventually (Filter.eventually_all.2 near)).and self_mem_nhdsWithin).exists
  have ex : BodyMetricExists := bodyMetricExists fun V W _ _ K X => by
    classical
    exact isCompact_iff_compactSpace.1 (Body.isCompact_body K X)
  obtain ⟨d, d1, hd, geo⟩ := ex _ W K X conn z z0
  have loc := @IsLocallyHyperbolic.isLocallyCATMinusOne _ d
    (bodyLinkCondition linkMetricExists _ W K X z z0 hv
      (fun v => hz v (threeValues_symm _ _ _) _ _ IsLinkOf.refl) d d1)
  have con : @IsConic 4 hypLaw (body K X) d := h3 _ W K X z 3 z0 hv
    (fun v dL hL => h1 3 _ _ _ (isGram_linkGram z _) (L v).2 (hz v (threeValues_symm _ _ _)) dL hL) d d1
  have e := MetricSpace.replaceTopology_eq d hd.symm
  rw [← e] at geo loc con
  subst hK
  have zero : ∀ x : ExplicitSpace, ((x : _ → ℝ), (0 : W → ℝ)) ∈
      body (ExplicitComplex.complex (ZMod 11)) X := by
    intro x
    refine ⟨x.2, fun i => ⟨le_rfl, zero_le_two⟩, fun t ht h => ?_⟩
    obtain ⟨i, hi⟩ := ht
    exact absurd ((h i).1 hi).1 (lt_irrefl _)
  refine ⟨body _ X, d.replaceTopology hd.symm, cmp, conn, geo, loc, sm, con,
    ⟨fun x => ⟨(x, 0), zero x⟩, ?_⟩, ⟨fun p => ⟨p.1.1, p.2.1⟩, ?_⟩, fun x => rfl⟩
  · exact (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  · exact (continuous_fst.comp continuous_subtype_val).subtype_mk _

/-- **The theorem with the parts as hypotheses.** Compared with `smoothGroupTheorem` the theorem of Lytchak, Nagano
and Stadler is replaced by `ConicBoundary`, which is about conic spaces only. -/
theorem groupExample_of_conic (hB : ConicBoundary) (hC : ConicConstruction) (h4 : ConicOfCover)
    (h5 : ProperOfGeodesic) : HasGroupExample 4 := by
  obtain ⟨P, mP, c1, c2, c3, c4, ⟨cs, im⟩, con, i, r, hri⟩ := hC
  obtain ⟨X, mX, cov, hcov, hcat, hcomp⟩ := cartanHadamard P c3 c4
  haveI : SimplyConnectedSpace X := hcov.simplyConnected
  obtain ⟨cX⟩ : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 4)) X) :=
    nonempty_chartedSpace hcov.isCoveringMap.isLocalHomeomorph
  haveI : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) X
  haveI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) X
  haveI : ProperSpace X := h5 X hcat.geodesic
  obtain ⟨x⟩ : Nonempty X := inferInstance
  exact ⟨P, mP, cs, im, c1, c2, c4,
    ⟨X, mX, cov, x, hcov, hcat, hB X (isCAT_iff.1 hcat) (h4 3 hypLaw X P cov hcov con) x⟩,
    groupForbids (hadamardCover_of_locallyHadamard locallyHadamard cartanHadamardZero)
      locallyHadamard cartanHadamardZero hcov.isCoveringMap hcov.surjective i r hri⟩

end SmoothCAT
