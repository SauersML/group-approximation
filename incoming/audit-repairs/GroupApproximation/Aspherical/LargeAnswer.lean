import GroupApproximation.Aspherical.CircleSphere
import GroupApproximation.Aspherical.ConeEmbed
import GroupApproximation.Aspherical.CoreData
import GroupApproximation.Aspherical.ExchangeAnswer
import GroupApproximation.Aspherical.Fan
import GroupApproximation.Aspherical.MirrorExists
import GroupApproximation.Aspherical.RowCount
import GroupApproximation.Aspherical.RowQuotient
import GroupApproximation.Aspherical.RowTower
import GroupApproximation.Aspherical.ThetaCover
import GroupApproximation.Aspherical.TopW

/-!
# Closed aspherical topological manifolds whose fundamental group is not Hopfian

* `ontoAnswerIn_of_row`: a finite graph with an aspherical complex and a full aspherical subcomplex, whose
  groups form a row, gives a closed orientable aspherical manifold of dimension `2 |V| + m + 2`, for
  every `m`, with a self-map of degree one that is onto, but not injective, on the fundamental group.
* `ontoAnswerIn_of_le`: **such manifolds exist in every dimension from `630` on.**
* `nonHopfAnswerIn_of_le`: their fundamental groups are not Hopfian.
* `not_asphericalHopfQuestion`: so a self-map of a closed orientable aspherical manifold that is an
  isomorphism on the top homology need not be a homotopy equivalence.

Nothing is assumed.  The manifolds are topological; no smooth structure is claimed.  The written proof also has
smooth manifolds, in every dimension from `4` on.
-/

namespace GroupApproximation.Aspherical

open CategoryTheory.Limits Set Topology
open GroupApproximation.HopfDegreeOne
open scoped NNReal

noncomputable section

/-- The copy of the complex in `W` meets no mirror. -/
theorem Sphere.mir_lam_pos {V I : Type} [Fintype V] {G : SimpleGraph V} (S : Sphere G I)
    (hV : Nonempty V) {f : V → ℝ} (h0 : ∀ y, 0 ≤ f y) (hf : f ≠ 0) (r : HalfCube.Cell S.U) : 0 < S.mir r (S.lam f) := by
  haveI := hV
  have h1 : ‖S.lam f‖ = 3 / 8 := Sphere.norm_lam (S := S) h0 hf
  have h2 : ‖S.lam f‖ ≤ 1 := by
    rw [h1]
    norm_num
  refine (HalfCube.mir_nonneg h2 r).lt_of_ne fun h ↦ ?_
  have h3 := ((HalfCube.mir_eq_zero_iff h2 r).1 h.symm).1
  rw [h1] at h3
  norm_num at h3

/-- **From a row on a finite complex to the manifold.**

* `V` is the set of vertices of a finite graph `G`.  The group `Γ` is countable.
* `hu`: the elements `γ` on the edges make `Γ` the group of the complex of cliques of `G`, and this complex
  is aspherical (`Voltage.IsUniversal`).
* `hsub`: the same holds for the full subcomplex on `V₁` and the subgroup `A` (`Voltage.IsSub`).
* `hA`: `A` and the homomorphism `l : Γ → ℤ` form a row (`IsRow`). -/
theorem ontoAnswerIn_of_row {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {Γ : Type} [Group Γ] [Countable Γ] {γ : Voltage G Γ} {l : Γ →* Multiplicative ℤ} {A : Subgroup Γ}
    {V₁ : Set V} (hu : γ.IsUniversal) (hsub : γ.IsSub A V₁) (hA : IsRow l A) (m : ℕ) :
    OntoAnswerIn (2 * Fintype.card V + m + 1 + 1) := by
  have hV : Nonempty V := ⟨hsub.nonempty.some⟩
  -- the groups
  obtain ⟨χ, hχ, hrow, hinj, ⟨e, he⟩, hcount⟩ := RowTower.exists_isRow γ hA
  obtain ⟨Q, _, φ, α, c, hα, hφ, hφk, hc, hck, hαc, hR, hK, hnext⟩ := exists_rowQuotient hinj hrow
  have hl1 : ∀ a ∈ A, l a = 1 := fun a ha ↦ MonoidHom.mem_ker.1 (hA.le ha)
  have hP : ∀ a ∈ A, γ.ofG a ∈ χ.ker := fun a ha ↦
    MonoidHom.mem_ker.2 ((hχ.onG a).trans (hl1 a ha))
  have hne : V₁.Nonempty := hsub.nonempty
  obtain ⟨κ, hκ, hκu⟩ := hsub.sub
  -- the space `W` and its covering
  obtain ⟨S, hS⟩ := statementD V G (m + 4)
  have hcard : Fintype.card ((V × Bool) ⊕ Fin (m + 4)) = 2 * Fintype.card V + m + 1 + 1 + 2 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    ring
  obtain ⟨E₀, _, _, p₀, hE₀⟩ := thetaCover S γ hu.full hu.faithful hu.asph
  obtain ⟨E, _, _, p, hW, β, hβm, hβ⟩ := S.exists_W_cover hu.full hχ hE₀
  have hp := hW.covering
  haveI := hW.point.simplyConnected
  haveI : CompactSpace (S.W γ l) := isCompact_iff_compactSpace.1 (S.isCompact_W γ l)
  haveI : PathConnectedSpace (S.W γ l) :=
    hp.surjective.pathConnectedSpace hp.isCoveringMap.continuous
  -- the mirrors
  haveI : Finite (S.Mirror γ l) := S.finite_mirror γ l
  haveI : Nonempty (S.Mirror γ l) := S.nonempty_mirror γ l (by
    rw [hcard]
    omega)
  letI : PartialOrder (S.Mirror γ l) :=
    PartialOrder.lift (fun r : S.Mirror γ l ↦ (r.1 : HalfCube.Cell S.U)) fun _ _ h ↦ Subtype.ext h
  have hm : ∀ r : S.Mirror γ l, Continuous fun w : S.W γ l ↦ S.mir r.1 w.1 := fun r ↦
    (HalfCube.continuous_mir r.1).comp continuous_subtype_val
  -- the conical neighbourhood of the core
  have h0 := hS.pairForm_add V₁
  have hO := S.isConical_radius V₁ (pairForm V (m + 4))
  obtain ⟨i₀, hi₀, hi₀c⟩ := S.exists_conical_nbhd γ l (c := fun _ ↦ 1) hne
    (fun y hy z hz hyz ↦ γ.zeta_sub hl1 hsub hy hz hyz) (fun y _ ↦ ⟨one_pos, hS.pairForm_eq y⟩) h0
  have hcore : ∀ (r : S.Mirror γ l) (x : S.CoreNbhd V₁ (pairForm V (m + 4))),
      S.radius V₁ (pairForm V (m + 4)) x = 0 → 0 < S.mir r.1 (i₀ x).1 := fun r x hx ↦ by
    obtain ⟨ξ, rfl⟩ : x ∈ range (S.coreMap h0) := by
      rw [S.range_coreMap h0]
      exact hx
    obtain ⟨f, h1, h2⟩ := Sphere.exists_extend ξ
    rw [hi₀c ξ f h1 h2]
    refine S.mir_lam_pos hV (fun y ↦ ?_) (Sphere.ne_zero_of_extend ξ h1) r.1
    by_cases hy : y ∈ V₁
    · rw [h1 y hy]
      exact ξ.2.1.1 _
    · exact (h2 y hy).ge
  obtain ⟨ε, i, hε0, hi, hic, hε⟩ :=
    hO.exists_room (m := fun (r : S.Mirror γ l) (w : S.W γ l) ↦ S.mir r.1 w.1) hi₀ hm hcore
  have hicore : ∀ (ξ : Realization (G.induce V₁)) (f : V → ℝ),
      (∀ y (hy : y ∈ V₁), f y = ξ.1 ⟨y, hy⟩) → (∀ y ∉ V₁, f y = 0) →
        (i (S.coreMap h0 ξ)).1 = S.lam f := fun ξ f h1 h2 ↦ by
    have h3 : S.coreMap h0 ξ ∈ range (S.coreMap h0) := ⟨ξ, rfl⟩
    rw [S.range_coreMap h0] at h3
    have h4 : S.radius V₁ (pairForm V (m + 4)) (S.coreMap h0 ξ) = 0 := h3
    rw [hic _ h4]
    exact hi₀c ξ f h1 h2
  -- the coverings of the core
  obtain ⟨q, hq, hqa⟩ := hW.base A V₁ hsub hP
  obtain ⟨L, _, _, u, π, j, hL, hπ, hπA, hπ', hjA, hjq, hX⟩ :=
    S.exists_core (W := S.W γ l) (p := p) (α := α) (q := q) hne hκ hκu.full hκu.faithful hκu.asph hc
      hck hq fun a ξ ξ' h ↦ (hqa a ξ ξ' h).trans
        (congrArg (fun n : χ.ker ↦ n • q ξ) (Subtype.ext (hα a).symm))
  haveI := hL
  haveI : PathConnectedSpace (unroll (graphOver u)) := hπ.surjective.pathConnectedSpace π.continuous
  haveI : CompactSpace (Realization (G.induce V₁)) := by
    refine isCompact_univ_iff.1 ((S.isEmbedding_coreMap h0).isInducing.isCompact_iff.2 ?_)
    rw [image_univ, S.range_coreMap h0]
    exact hO.isCompact_core
  -- the conical space in `Circle × S`
  obtain ⟨i', hi', hij, hN1, hN2, hsc⟩ := Sphere.exists_circle_piece hS hne u hX
  haveI := hN1
  haveI := hsc
  haveI : LocallyPathConnectedSpace
      (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * Fintype.card V + m + 2))) 1) :=
    locallyPathConnectedSpace_prod_sphere
  -- `beta`
  let t : γ.Cgrp := γ.t (Classical.arbitrary V)
  have ht : χ t = Multiplicative.ofAdd 1 := hχ.onT _
  obtain ⟨b, hb, hbn⟩ := hβ t ht
  let τ : χ.ker → χ.ker := fun n ↦
    ⟨t * n * t⁻¹, (inferInstance : χ.ker.Normal).conj_mem n n.2 t⟩
  -- the dimension
  have hd : S.dim = 2 * Fintype.card V + m + 1 + 1 := by
    change Fintype.card ((V × Bool) ⊕ Fin (m + 4)) - 2 = _
    rw [hcard, Nat.add_sub_cancel]
  refine ontoAnswerIn_of_exchange (k := 2 * Fintype.card V + m + 1) ?_ (φ := φ)
    (m := fun (r : S.Mirror γ l) (w : S.W γ l) ↦ S.mir r.1 w.1)
    (j := ⟨S.coreMap h0, S.continuous_coreMap h0⟩) (r := ⟨S.coreProj V₁, S.continuous_coreProj V₁⟩)
    (l := j) (τ := τ) hp hW.point.acyclic hφ hφk hO hi hi' (S.coreMap_coreProj_eq_smul h0)
    (S.coreProj_coreMap h0) hij hπ hc hπA hπ' hαc (fun z ↦ ?_) hjA hR hX hN2 hm
    (fun r w ↦ HalfCube.mir_nonneg (S.norm_le_one w.2.1.1) r.1) hε hε0
    (fun r ↦ S.wall_nonempty γ l r) (fun w ↦ ?_)
    (fun x ↦ exists_chart_circle_sphere (n := 2 * Fintype.card V + m) x) hW.comparable
    (fun r n x hn hx hcc ↦ hW.stab e he r x n hx hcc (hcount e he n (hK n hn)))
    (fun r s hs hch x hx ↦ ⟨(hW.lifts r s hs hch x hx).simplyConnected,
      (hW.lifts r s hs hch x hx).acyclic⟩)
    (S.not_isZero_WReflected γ l ?_ hcard) β (fun r w h ↦ (hβm r w).1 h)
    (fun r x h ↦ (hε0.trans_le (hε r x)).ne' ((hβm r (i x)).2 h)) ⟨b, b.continuous⟩ hb
    (fun n x ↦ hbn n (τ n) x rfl) fun a ↦ hnext t ht a (τ (α a)) ?_
  · have := Fintype.card_pos (α := V)
    omega
  · obtain ⟨f, h1, h2⟩ := Sphere.exists_extend (π z).1.2
    exact Subtype.ext ((hjq z f h1 h2).trans (hicore _ f h1 h2).symm)
  · rw [← hd]
    exact S.cornerAt_W γ l w
  · omega
  · change t * (α a : γ.Cgrp) * t⁻¹ = t * γ.ofG a * t⁻¹
    rw [hα]

/-- **In every dimension from `630` on there is a closed orientable aspherical manifold with a self-map of
degree one that is onto, but not injective, on the fundamental group.**  Here `630 = 2 * 314 + 2`, and `314` is
the number of vertices of the graph; it is not claimed that the bound is the best one. -/
theorem ontoAnswerIn_of_le {n : ℕ} (hn : 630 ≤ n) : OntoAnswerIn n := by
  obtain ⟨V, _, _, _, G, Γ, _, _, γ, l, A, V₁, hc, hu, hs, hA⟩ := exists_rowGraph_isRow_card
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := ontoAnswerIn_of_row hu hs hA m
  rw [hc] at h
  have e : 630 + m = 2 * 314 + m + 1 + 1 := by omega
  rw [e]
  exact h

/-- **In every dimension from `630` on there is a closed orientable aspherical manifold whose fundamental group
is not Hopfian**, and it has a self-map of degree one that is not injective on this group. -/
theorem nonHopfAnswerIn_of_le {n : ℕ} (hn : 630 ≤ n) : NonHopfAnswerIn n :=
  (ontoAnswerIn_of_le hn).nonHopfAnswerIn

/-- In every sufficiently large dimension there is a closed orientable aspherical manifold with a self-map of
degree one that is not injective on the fundamental group. -/
theorem largeAnswer : LargeAnswer := ⟨630, fun _ hn ↦ (ontoAnswerIn_of_le hn).answerIn⟩

/-- **The answer to the question for aspherical manifolds is no.** -/
theorem not_asphericalHopfQuestion : ¬ AsphericalHopfQuestion :=
  not_asphericalHopfQuestion_of_answerIn (ontoAnswerIn_of_le le_rfl).answerIn

end

end GroupApproximation.Aspherical
