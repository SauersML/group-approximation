import GroupApproximation.SmoothCAT.CircleLimit
import GroupApproximation.SmoothCAT.LinkCondition

/-!
# CAT(1) for all Gram matrices near a given one

Let `L` be a complex of spherical simplices with the Gram matrix `G`, such that neither `L` nor a link
in `L` contains an isometric circle of length at most `2π`. Then `L` is CAT(1) for all Gram matrices near
`G` (`sphericalNearby`, PART M6). This is a proof from the parts M2 (`LinkMetricExists`) and M4
(`SphericalOfLocal`).

The proof is an induction on the size of the simplices. The links of the vertices are CAT(1) for all
matrices near `G`. So by `isSpherical_ball` there is ONE radius `r` such that for all these matrices the
balls of radius `r` in `L` are CAT(1). Hence circles are never shorter than `2r`; we only use `r`.
If `L` were not CAT(1) for matrices arbitrarily near `G`, then by M4 there would be circles with
lengths in `[r, 2π]`, and their limit would be a circle for `G`.
-/

open Filter Real
open scoped Topology

namespace SmoothCAT

/-- There is only one metric of lengths, cut off at `π`. -/
theorem IsCutChainMetric.eq {P : Type*} {d d' : MetricSpace P} {cell : P → P → Prop}
    {len : P → P → ℝ} (h : IsCutChainMetric d cell len) (h' : IsCutChainMetric d' cell len) :
    d = d' := by
  have key : ∀ d d' : MetricSpace P, IsCutChainMetric d cell len → IsCutChainMetric d' cell len →
      ∀ x y, @dist P d.toDist x y ≤ @dist P d'.toDist x y := by
    intro d d' h h' x y
    rcases lt_or_ge (@dist P d'.toDist x y) π with k | k
    · refine le_of_forall_pos_le_add fun _ hε => ?_
      obtain ⟨_, hb, c⟩ := h'.chain x y k _ (lt_add_of_pos_right _ hε)
      exact (cut_dist_le h c).trans hb.le
    · exact (h.le_pi x y).trans k
  refine MetricSpace.ext ?_
  ext x y
  exact le_antisymm (key d d' h h' x y) (key d' d h' h x y)

section Nearby

variable {U : Type} [Fintype U] [DecidableEq U]

omit [Fintype U] in
/-- A link in a link of `L` is a link in `L`. -/
theorem IsLinkOf.of_link {L L' : Cx U} {G G' : Matrix U U ℝ} {u : U} (hu : {u} ∈ L.faces)
    (h : IsLinkOf (linkCx L u) (linkMatrix G u) L' G') : IsLinkOf L G L' G' := by
  induction h with
  | refl => exact IsLinkOf.step u IsLinkOf.refl hu
  | step w _ hw ih => exact IsLinkOf.step w ih hw

theorem NoCircles.link {L : Cx U} {G : Matrix U U ℝ} (h : NoCircles L G) {u : U}
    (hu : {u} ∈ L.faces) : NoCircles (linkCx L u) (linkMatrix G u) :=
  fun L' G' hL => h L' G' (hL.of_link hu)

omit [Fintype U] [DecidableEq U] in
theorem tendsto_linkMatrix {G : Matrix U U ℝ} {u : U} (hu : 0 < G u u) :
    Tendsto (fun G' : Matrix U U ℝ => linkMatrix G' u) (𝓝 G) (𝓝 (linkMatrix G u)) := by
  have el : ∀ a b, Tendsto (fun G' : Matrix U U ℝ => G' a b) (𝓝 G) (𝓝 (G a b)) := fun a b =>
    (continuous_id.matrix_elem a b).tendsto G
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
  show Tendsto (fun G' : Matrix U U ℝ => G' a b - G' a u * G' u b / G' u u) (𝓝 G)
    (𝓝 (G a b - G a u * G u b / G u u))
  exact (el a b).sub (((el a u).mul (el u b)).div (el u u) hu.ne')

omit [Fintype U] [DecidableEq U] in
theorem linkMatrix_symm {G : Matrix U U ℝ} (h : ∀ a b, G a b = G b a) (u a b : U) :
    linkMatrix G u a b = linkMatrix G u b a := by
  show G a b - G a u * G u b / G u u = G b a - G b u * G u a / G u u
  rw [h a b, h a u, h u b, mul_comm (G u a)]

/-- The step of the induction: if the links of the vertices are CAT(1) for all matrices near `G`, then so
is `L`. -/
theorem spherical_nearby_step (h2 : LinkMetricExists) (h4 : SphericalOfLocal) {L : Cx U}
    {G : Matrix U U ℝ} (hG : IsGram L G) (hno : NoCircles L G)
    (links : ∀ u, {u} ∈ L.faces → ∀ᶠ G' in 𝓝 (linkMatrix G u), (∀ a b, G' a b = G' b a) →
      LinkIsSpherical (linkCx L u) G') :
    ∀ᶠ G' in 𝓝 G, (∀ a b, G' a b = G' b a) → LinkIsSpherical L G' := by
  obtain ⟨κ, hκ, M, hM, ev⟩ := hG.exists_good
  have H : Good L κ M G := ev.self_of_nhds hG.symm
  obtain ⟨r, hr⟩ : ∃ r, r = ballRadius U κ M := ⟨_, rfl⟩
  have r0 : 0 < r := by
    rw [hr]
    exact ballRadius_pos hκ hM
  have ev2 : ∀ᶠ G' in 𝓝 G, ∀ u, {u} ∈ L.faces → (∀ a b, G' a b = G' b a) →
      LinkIsSpherical (linkCx L u) (linkMatrix G' u) := by
    refine eventually_all.2 fun u => ?_
    by_cases hu : {u} ∈ L.faces
    · have k := (tendsto_linkMatrix (H.vertex_pos hκ hu)).eventually (links u hu)
      exact k.mono fun _ h _ hs => h fun a b => linkMatrix_symm hs u a b
    · exact Eventually.of_forall fun _ h => absurd h hu
  have ev3 : ∀ᶠ G' in 𝓝 G,
      ¬ (Good L κ M G' ∧ ∃ l ∈ Set.Icc r (2 * π), ∃ f, IsCircleOf L G' l f) := by
    by_contra n
    obtain ⟨d, hd, -⟩ := h2 U L G hG
    obtain ⟨l, hl, hc⟩ := exists_circle_of_frequently hκ H r0 n d hd
    exact hno L G IsLinkOf.refl d hd l (r0.trans_le hl.1) hl.2 hc
  filter_upwards [ev, ev2, ev3] with G' g1 g2 g3 hs d hd
  have H' := g1 hs
  have k : CompactSpace (Sph L G') ∧ ∀ x y : Sph L G', dist x y < π → ∀ s ∈ Set.Icc 0 (dist x y),
      ∃ p, dist x p = s ∧ dist p y = dist x y - s := by
    obtain ⟨_, hd₀, comp, seg⟩ := h2 U L G' (H'.isGram hκ)
    rw [IsCutChainMetric.eq hd hd₀]
    exact ⟨comp, seg⟩
  obtain ⟨_, seg⟩ := k
  have balls : ∀ x : Sph L G', IsSpherical (Metric.ball x r) := by
    intro x
    rw [hr]
    exact isSpherical_ball h2 H' hκ hM (fun u hu => g2 u hu hs) d hd x
  refine h4 (Sph L G') hd.le_pi seg (fun x => ⟨r, r0, balls x⟩) fun l l0 l1 hc => ?_
  rcases lt_or_ge l r with k | k
  · exact not_hasCircle_of_ball balls l0 l1 (by linarith) hc
  · exact g3 ⟨H', l, ⟨k, l1.le⟩, isCircleOf_of_hasCircle hd l0 hc⟩

/-- **PART M6** follows from the parts M2 and M4. -/
theorem sphericalNearby (h2 : LinkMetricExists) (h4 : SphericalOfLocal) : SphericalNearby := by
  have key : ∀ n : ℕ, ∀ (U : Type) [Fintype U] [DecidableEq U] (L : Cx U) (G : Matrix U U ℝ),
      (∀ s ∈ L.faces, s.card ≤ n) → IsGram L G → NoCircles L G →
        ∀ᶠ G' in 𝓝 G, (∀ a b, G' a b = G' b a) → LinkIsSpherical L G' := by
    intro n
    induction n with
    | zero =>
      intro U _ _ L G hn hG hno
      refine spherical_nearby_step h2 h4 hG hno fun u hu => ?_
      have k := hn {u} hu
      rw [Finset.card_singleton] at k
      exact absurd k (by norm_num)
    | succ _ ih =>
      intro U _ _ L G hn hG hno
      refine spherical_nearby_step h2 h4 hG hno fun u hu => ?_
      obtain ⟨κ, hκ, M, -, ev⟩ := hG.exists_good
      have H : Good L κ M G := ev.self_of_nhds hG.symm
      refine ih U (linkCx L u) (linkMatrix G u) (fun _ ht => ?_) (hG.link (H.vertex_pos hκ hu))
        (hno.link hu)
      obtain ⟨-, h1, h3⟩ := ht
      have k := hn _ h3
      rw [Finset.card_insert_of_notMem h1] at k
      exact Nat.le_of_succ_le_succ k
  intro U _ _ L G hG hno
  exact key (Fintype.card U) U L G (fun s _ => Finset.card_le_univ s) hG hno

end Nearby

end SmoothCAT
