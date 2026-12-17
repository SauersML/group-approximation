import GroupApproximation.SmoothCAT.FanExists
import GroupApproximation.SmoothCAT.Main
import GroupApproximation.SmoothCAT.SmoothBody
import GroupApproximation.SmoothCAT.SmoothStatement

/-!
# The smooth manifold

The thickening of `FanExists` comes with a fan, so the closed manifold `body K X` has a smooth structure
(`BodyOfFan`), and its links are good, so it has a locally CAT(-1) metric (`BodyMetric`). This gives

* `smoothExample : HasSmoothExample 4`, without hypotheses: a closed smooth manifold of dimension 4 with a
  locally CAT(-1) metric, whose fundamental group forbids nonpositive curvature;
* `smoothGroupTheorem : SmoothGroupTheorem`: with the theorem of Lytchak, Nagano and Stadler as the only
  hypothesis, the boundary at infinity is also the sphere of dimension 3.

The theorem that closed PL manifolds of dimension 4 are smoothable is not used here.
-/

open scoped Manifold ContDiff Topology UpperHalfPlane

namespace SmoothCAT

/-- Proved for `n = 4` without any hypothesis (`smoothExample`): there is a closed smooth manifold `M` of
dimension `n` with a locally CAT(-1) metric, whose universal cover is a complete CAT(-1) space, and the
fundamental group of `M` forbids nonpositive curvature. Compared with `HasGroupExample`, one thing is missing:
that the boundary at infinity is a sphere. -/
def HasSmoothExample (n : ℕ) : Prop :=
  ∃ (M : Type) (_ : MetricSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
    (_ : IsManifold (𝓡 n) ∞ M),
    CompactSpace M ∧ ConnectedSpace M ∧ IsLocallyCATMinusOne M ∧
    (∃ (X : Type) (_ : MetricSpace X) (cov : X → M), IsMetricUniversalCover cov ∧
      IsCAT ℍ X ∧ CompleteSpace X) ∧
    GroupForbidsNonpositiveCurvature M

/-- **The construction with a smooth structure.** -/
theorem smoothConstruction : SmoothConstruction := by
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
  obtain ⟨d, hd, geo, loc⟩ := bodyMetric _ W K X hv conn (fun v => (L v).1)
    (by rw [hK]; exact explicitGirth)
  have e := MetricSpace.replaceTopology_eq d hd.symm
  rw [← e] at geo loc
  subst hK
  have zero : ∀ x : ExplicitSpace, ((x : _ → ℝ), (0 : W → ℝ)) ∈
      body (ExplicitComplex.complex (ZMod 11)) X := by
    intro x
    refine ⟨x.2, fun i => ⟨le_rfl, zero_le_two⟩, fun t ht h => ?_⟩
    obtain ⟨i, hi⟩ := ht
    exact absurd ((h i).1 hi).1 (lt_irrefl _)
  refine ⟨body _ X, d.replaceTopology hd.symm, cmp, conn, geo, loc, sm,
    ⟨fun x => ⟨(x, 0), zero x⟩, ?_⟩, ⟨fun p => ⟨p.1.1, p.2.1⟩, ?_⟩, fun x => rfl⟩
  · exact (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  · exact (continuous_fst.comp continuous_subtype_val).subtype_mk _

/-- **The smooth theorem without hypotheses**, in dimension 4: a closed smooth manifold with a locally CAT(-1)
metric, whose fundamental group forbids nonpositive curvature. -/
theorem smoothExample : HasSmoothExample 4 := by
  obtain ⟨P, mP, c1, c2, c3, c4, ⟨cs, im⟩, i, r, hri⟩ := smoothConstruction
  obtain ⟨X, mX, cov, hcov, hcat, hcomp⟩ := cartanHadamard P c3 c4
  haveI : SimplyConnectedSpace X := hcov.simplyConnected
  obtain ⟨cX⟩ : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 4)) X) :=
    nonempty_chartedSpace hcov.isCoveringMap.isLocalHomeomorph
  haveI : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) X
  exact ⟨P, mP, cs, im, c1, c2, c4, ⟨X, mX, cov, hcov, hcat, hcomp⟩,
    groupForbids (hadamardCover_of_locallyHadamard locallyHadamard cartanHadamardZero)
      locallyHadamard cartanHadamardZero hcov.isCoveringMap hcov.surjective i r hri⟩

/-- **The theorem with one hypothesis**, in dimension 4: the theorem of Lytchak, Nagano and Stadler gives the
sphere at infinity. -/
theorem smoothGroupTheorem : SmoothGroupTheorem := by
  intro hB
  obtain ⟨P, mP, cs, im, c1, c2, c4, ⟨X, mX, cov, hcov, hcat, hcomp⟩, hf⟩ := smoothExample
  haveI : SimplyConnectedSpace X := hcov.simplyConnected
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨cX⟩ : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 4)) X) :=
    nonempty_chartedSpace hcov.isCoveringMap.isLocalHomeomorph
  exact ⟨P, mP, cs, im, c1, c2, c4,
    ⟨X, mX, cov, x, hcov, hcat, hB X (catMinusOneIsCATZero X hcat) x⟩, hf⟩

end SmoothCAT
