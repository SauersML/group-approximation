import GroupApproximation.SmoothCAT.ConePoint
import GroupApproximation.SmoothCAT.ConicPieces
import GroupApproximation.SmoothCAT.LinkCondition
import GroupApproximation.SmoothCAT.SphericalComplex
import GroupApproximation.SmoothCAT.SphericalNearby

/-!
# Spherical complexes with CAT(1) links are conic

Let `L` be a complex of spherical simplices that is a piecewise linear sphere of dimension `m`, and let `L` and all
its links be CAT(1). Then `L` is conic of dimension `m` (`conicLinks_of`). Two parts from piecewise linear topology are
hypotheses here: the link of a vertex is again a piecewise linear sphere, and such a complex is a sphere.

The proof is an induction on `m`. A point `y` of `L` has a positive coordinate at some vertex `u`. Near `y` the space
is isometric to a piece of the suspension of the link of `u` (`isConic_sph`). The link of `u` is conic by induction,
so its suspension is conic (`IsSuspension.isConic`), and the isometry carries the cone at the image of `y` back to `y`
(`IsConeAt.of_local`). It makes no difference whether `y` is a vertex.

In dimension 0 there are two points. Their distance is `π`, because there is no point between them.
-/

open Real

namespace SmoothCAT

/-! ### Cones and isometries -/

/-- If `f` maps the ball of radius `r` around `y` isometrically onto the ball around `f y`, then a cone at `f y` gives
a cone at `y`. -/
theorem IsConeAt.of_local {Y S Λ : Type} [MetricSpace Y] [MetricSpace S] [MetricSpace Λ]
    {D : ℝ → ℝ → ℝ → ℝ} {y : Y} {R r : ℝ} {f : Y → S} {dir : S → Λ} (h : IsConeAt D (f y) R dir)
    (r0 : 0 < r) (iso : ∀ v w, dist y v < r → dist y w < r → dist (f v) (f w) = dist v w)
    (sur : ∀ s, dist (f y) s < r → ∃ v, dist y v < r ∧ f v = s) :
    IsConeAt D y (min R r) fun v => dir (f v) := by
  have c : ∀ v, dist y v < r → dist (f y) (f v) = dist y v := fun v =>
    iso y v (by rw [dist_self]; exact r0)
  refine ⟨lt_min h.pos r0, fun v w hv hw => ?_, fun ξ t t0 t1 => ?_⟩
  · have v0 := hv.trans_le (min_le_right R r)
    have w0 := hw.trans_le (min_le_right R r)
    have k := h.dist_eq (f v) (f w) (by rw [c v v0]; exact hv.trans_le (min_le_left R r))
      (by rw [c w w0]; exact hw.trans_le (min_le_left R r))
    rw [iso v w v0 w0, c v v0, c w w0] at k
    exact k
  · obtain ⟨s, s1, s2⟩ := h.point ξ t t0 (t1.trans_le (min_le_left R r))
    obtain ⟨v, v1, rfl⟩ := sur s (by rw [s1]; exact t1.trans_le (min_le_right R r))
    exact ⟨v, (c v v1).symm.trans s1, s2⟩

/-- The suspension of a conic sphere is conic. -/
theorem IsSuspension.isConic {m : ℕ} {S L : Type} [MetricSpace S] [iL : MetricSpace L] {rad : S → ℝ}
    {dir : S → L} (h : IsSuspension True rad dir) (hL : IsConicSphere m L) :
    IsConic (m + 1) sphLaw S := by
  obtain ⟨k1, k2, k3, k4⟩ := hL
  have cv : IsCurved sphLaw S := Or.inr ⟨rfl, h.isSpherical k2⟩
  intro z
  obtain ⟨z0, z1⟩ := h.rad_mem z
  rcases z0.eq_or_lt with z0 | z0
  · exact ⟨L, iL, π, dir, k1, k2, k3, k4, h.isConeAt_first z0.symm⟩
  rcases z1.eq_or_lt with z1 | z1
  · exact ⟨L, iL, π, dir, k1, k2, k3, k4, h.isConeAt_last z1⟩
  obtain ⟨N, hN, -⟩ := h.point 0 ⟨le_rfl, pi_pos.le⟩ (fun _ => trivial) (dir z)
  obtain ⟨C, -, hC⟩ := hasCone_of_isConeAt m cv k1 k2 k3 k4 (h.isConeAt_first hN) z0 z1
  obtain ⟨r, r0, r1, hr⟩ := k3.exists_hasCone (dir z)
  have dz := h.dist_first hN z
  obtain ⟨Λ, iΛ, δ, q1, q2, q3, q4, q5⟩ := hC z dz.ge dz.le r r0 r1 hr
  exact ⟨Λ, iΛ, r / C, δ, q1, q2, q3, q4, q5⟩

/-! ### Dimension 0 -/

/-- A sphere of dimension 0 has two points. -/
theorem IsRound.exists_pair {L : Type} [TopologicalSpace L] (h : IsRound 0 L) :
    ∃ a b : L, a ≠ b ∧ ∀ y, y = a ∨ y = b := by
  obtain ⟨e⟩ := h
  have un : ∀ t : ℝ, t ^ 2 = 1 → t ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin 0))‖ ^ 2 = 1 := fun _ ht => by
    rw [norm_zero, ht]
    norm_num
  obtain ⟨P, hP⟩ : ∃ P : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1,
      (P : EuclideanSpace ℝ (Fin (0 + 1))) = consVec 1 0 :=
    ⟨⟨consVec 1 0, consVec_mem (un 1 (one_pow 2))⟩, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1,
      (Q : EuclideanSpace ℝ (Fin (0 + 1))) = consVec (-1) 0 :=
    ⟨⟨consVec (-1) 0, consVec_mem (un (-1) (by norm_num))⟩, rfl⟩
  have ne : P ≠ Q := fun k => by
    have k1 : consVec 1 (0 : EuclideanSpace ℝ (Fin 0)) = consVec (-1) 0 :=
      hP.symm.trans ((congrArg Subtype.val k).trans hQ)
    have k2 : (1 : ℝ) = -1 := (consVec_zero 1 (0 : EuclideanSpace ℝ (Fin 0))).symm.trans
      ((congrArg (fun w : EuclideanSpace ℝ (Fin (0 + 1)) => w 0) k1).trans
        (consVec_zero (-1) (0 : EuclideanSpace ℝ (Fin 0))))
    norm_num at k2
  have two : ∀ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1, w = P ∨ w = Q := by
    rintro ⟨w, hw⟩
    have n1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
    obtain ⟨t, v, rfl⟩ : ∃ (t : ℝ) (v : EuclideanSpace ℝ (Fin 0)), consVec t v = w :=
      ⟨w 0, WithLp.toLp 2 fun i => w i.succ, by
        ext i
        induction i using Fin.cases with
        | zero => rfl
        | succ _ => rfl⟩
    have v0 : v = 0 := by
      ext i
      exact i.elim0
    have n2 := norm_consVec t v
    rw [n1, v0, norm_zero] at n2
    have n3 : (t - 1) * (t + 1) = 0 := by linear_combination (-1 : ℝ) * n2
    rcases mul_eq_zero.1 n3 with k | k
    · have k' : consVec t v = consVec 1 0 := by rw [v0, sub_eq_zero.1 k]
      exact Or.inl (Subtype.ext (k'.trans hP.symm))
    · have k' : consVec t v = consVec (-1) 0 := by rw [v0, eq_neg_of_add_eq_zero_left k]
      exact Or.inr (Subtype.ext (k'.trans hQ.symm))
  refine ⟨e.symm P, e.symm Q, fun k => ne (e.symm.injective k), fun y => ?_⟩
  rcases two (e y) with k | k
  · exact Or.inl ((e.symm_apply_apply y).symm.trans (congrArg (fun w => e.symm w) k))
  · exact Or.inr ((e.symm_apply_apply y).symm.trans (congrArg (fun w => e.symm w) k))

/-- A CAT(1) sphere of dimension 0 is conic: its two points have the distance `π`. -/
theorem IsSpherical.isConic_zero {L : Type} [MetricSpace L] (h : IsSpherical L) (hr : IsRound 0 L)
    (D : ℝ → ℝ → ℝ → ℝ) : IsConic 0 D L := by
  obtain ⟨a, b, ne, two⟩ := hr.exists_pair
  have p : 0 < dist a b := dist_pos.2 ne
  have key : dist a b = π := by
    by_contra hn
    obtain ⟨w, w1, w2⟩ := h.seg a b (lt_of_le_of_ne (h.le_pi a b) hn) (dist a b / 2)
      ⟨by linarith, by linarith⟩
    rcases two w with k | k
    · rw [k, dist_self] at w1
      linarith
    · rw [k, dist_self] at w2
      linarith
  exact ⟨a, b, key, two⟩

/-! ### The suspension of a link -/

section Local

variable {U : Type} [Fintype U] [DecidableEq U] {L : Cx U} {G : Matrix U U ℝ} {u : U}

/-- The height `T` and the length `ρ` are the cosine and the sine of the same angle. -/
theorem Pt.polar (p : Pt L G u) : cos (arccos p.T) = p.T ∧ sin (arccos p.T) = p.ρ := by
  have h := p.unit
  have b : -1 ≤ p.T ∧ p.T ≤ 1 := abs_le_of_sq_le_sq' (by linarith [sq_nonneg p.ρ]) zero_le_one
  have e : 1 - p.T ^ 2 = p.ρ ^ 2 := by linarith
  exact ⟨cos_arccos b.1 b.2, by rw [sin_arccos, e, sqrt_sq p.nonneg]⟩

/-- The coordinates of `VertexStar.lean` are coordinates of the suspension. -/
theorem Pt.exists_point [MetricSpace (Lk L G u)] {S : Type} [MetricSpace S] {rad : S → ℝ}
    {dir : S → Lk L G u} (hS : IsSuspension True rad dir) :
    ∃ σ : Pt L G u → S, (∀ p q, dist (σ p) (σ q) = p.ang q) ∧ ∀ s, ∃ p, σ p = s := by
  have ex : ∀ p : Pt L G u, ∃ s, rad s = arccos p.T ∧ (sin (arccos p.T) ≠ 0 → dir s = p.ζ) := fun p =>
    hS.point (arccos p.T) ⟨arccos_nonneg _, arccos_le_pi _⟩ (fun _ => trivial) p.ζ
  choose σ hσ using ex
  refine ⟨σ, fun p q => ?_, fun s => ?_⟩
  · rw [hS.dist_point (hσ p) (hσ q)]
    unfold sphLaw Pt.ang Pt.cosAng
    rw [p.polar.1, p.polar.2, q.polar.1, q.polar.2]
  · obtain ⟨s0, s1⟩ := hS.rad_mem s
    have e : arccos (cos (rad s)) = rad s := arccos_cos s0 s1
    obtain ⟨p, p1, p2⟩ : ∃ p : Pt L G u, p.T = cos (rad s) ∧ p.ζ = dir s :=
      ⟨⟨cos (rad s), sin (rad s), dir s, sin_nonneg_of_nonneg_of_le_pi s0 s1,
        cos_sq_add_sin_sq (rad s)⟩, rfl, rfl⟩
    obtain ⟨k1, k2⟩ := hσ p
    rw [p1, e] at k1 k2
    rw [p2] at k2
    exact ⟨p, hS.eq_of k1 k2⟩

/-- **If the link of each vertex is a conic sphere, then the complex is conic.** Near a point with a positive
coordinate at `u` the complex is isometric to the suspension of the link of `u`. -/
theorem isConic_sph (m : ℕ) (hG : IsGram L G) (e : MetricSpace (Sph L G)) (he : IsLinkMetric L G e)
    (links : ∀ u, {u} ∈ L.faces → ∃ d : MetricSpace (Lk L G u),
      IsLinkMetric (linkCx L u) (linkMatrix G u) d ∧ @IsConicSphere m (Lk L G u) d) :
    IsConic (m + 1) sphLaw (Sph L G) := by
  obtain ⟨κ, hκ, M, hM, ev⟩ := hG.exists_good
  have H : Good L κ M G := ev.self_of_nhds hG.symm
  have sκ : 0 < √κ := sqrt_pos.2 hκ
  intro y
  obtain ⟨u, hy⟩ := H.exists_coord hM y.2.1.1 y.2.2
  have y0 : 0 < y.1 u := (coordBound_pos hM).trans_le hy
  have huL : {u} ∈ L.faces := by
    obtain ⟨-, -, s, hs, hus, -⟩ := Sph.mem_star y0
    exact (L.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 hus)
      (Finset.singleton_nonempty u)
  have hu : 0 < G u u := H.vertex_pos hκ huL
  obtain ⟨d, hd, hc⟩ := links u huL
  haveI : Nonempty (Lk L G u) := nonempty_of_sphere (m := m) hc.round
  obtain ⟨S, iS, rad, dir, hS⟩ := exists_isSuspension (Lk L G u) hd.le_pi
  obtain ⟨σ, σ1, σ2⟩ := Pt.exists_point hS
  -- the map to the suspension
  obtain ⟨p₀, -⟩ := Pt.exists_star hu H hκ ⟨y.1, Sph.mem_star y0⟩
  have ex : ∀ v : Sph L G, ∃ s : S, 0 < v.1 u →
      ∃ p : Pt L G u, (p.star H.symm hu).1 = v.1 ∧ σ p = s := fun v => by
    by_cases k : 0 < v.1 u
    · obtain ⟨p, hp⟩ := Pt.exists_star hu H hκ ⟨v.1, Sph.mem_star k⟩
      exact ⟨σ p, fun _ => ⟨p, congrArg Subtype.val hp, rfl⟩⟩
    · exact ⟨σ p₀, fun k' => absurd k' k⟩
  choose f hf using ex
  -- the radius
  obtain ⟨r, hr⟩ : ∃ r, r = min (√κ * y.1 u / 4) 1 := ⟨_, rfl⟩
  have r0 : 0 < r := by
    rw [hr]
    exact lt_min (div_pos (mul_pos sκ y0) (by norm_num)) one_pos
  have r1 : 4 * r ≤ √κ * y.1 u := by
    have k : r ≤ √κ * y.1 u / 4 := by
      rw [hr]
      exact min_le_left _ _
    linarith
  have r2 : 2 * r ≤ π := by
    have k : r ≤ 1 := by
      rw [hr]
      exact min_le_right _ _
    linarith [pi_gt_three]
  have far : ∀ v, dist y v < r → 3 * r ≤ √κ * v.1 u := by
    intro v hv
    have k := Sph.coord_dist H hκ he (y := y) (z := v) (by linarith) u
    linarith
  have pos : ∀ v, dist y v < r → 0 < v.1 u := fun v hv =>
    pos_of_lt_sqrt_mul (κ := κ) le_rfl (by linarith [far v hv])
  -- it is an isometry onto a ball
  have iso : ∀ v w, dist y v < r → dist y w < r → dist (f v) (f w) = dist v w := by
    intro v w hv hw
    obtain ⟨p, p1, p2⟩ := hf v (pos v hv)
    obtain ⟨q, q1, q2⟩ := hf w (pos w hw)
    have k : dist v w < 2 * r := by linarith [dist_triangle_left v w y]
    rw [← p2, ← q2, σ1]
    exact (dist_eq_ang H hκ hu hd he p1 q1 (R := 2 * r) r2 (by linarith [far v hv]) (Or.inl k)).symm
  have sur : ∀ s, dist (f y) s < r → ∃ v, dist y v < r ∧ f v = s := by
    intro s hs
    obtain ⟨p, p1, p2⟩ := hf y y0
    obtain ⟨q, rfl⟩ := σ2 s
    rw [← p2, σ1] at hs
    obtain ⟨v, hv⟩ := exists_sph H hκ hu hd p1 (R := r) (by linarith) hs
    have k : dist y v = p.ang q :=
      dist_eq_ang H hκ hu hd he p1 hv (R := r) (by linarith) (by linarith) (Or.inr hs)
    have k' : dist y v < r := by
      rw [k]
      exact hs
    obtain ⟨q', q1, q2⟩ := hf v (pos v k')
    refine ⟨v, k', ?_⟩
    rw [← q2]
    refine eq_of_dist_eq_zero ?_
    rw [σ1]
    exact Pt.ang_eq_zero H.symm hu (Subtype.ext (q1.trans hv.symm))
  have cS : IsConic (m + 1) sphLaw S := hS.isConic hc
  obtain ⟨Λ, iΛ, R, δ, k1, k2, k3, k4, k5⟩ := cS (f y)
  exact ⟨Λ, iΛ, min R r, fun v => δ (f v), k1, k2, k3, k4, k5.of_local r0 iso sur⟩

omit [DecidableEq U] in
/-- The metric of lengths on a complex of spherical simplices is compact. -/
theorem IsGram.compactSpace (hG : IsGram L G) (d : MetricSpace (Sph L G)) (hd : IsLinkMetric L G d) :
    CompactSpace (Sph L G) := by
  obtain ⟨d', hd', c, -⟩ := linkMetricExists U L G hG
  rw [IsCutChainMetric.eq hd hd']
  exact c

end Local

/-! ### The theorem -/

/-- **A spherical complex is conic if it is a piecewise linear sphere and all its links are CAT(1).** -/
theorem conicLinks_of (h1 : PLLinkOfVertex) (h2 : SphereOfPLCone) : ConicLinks := by
  intro m
  induction m with
  | zero =>
    intro U _ _ L G hG hL hs d hd
    have sp : IsSpherical (Sph L G) := hs L G IsLinkOf.refl d hd
    have ro : IsRound 0 (Sph L G) := h2 0 U L G hG hL d hd
    exact ⟨hG.compactSpace d hd, sp, sp.isConic_zero ro sphLaw, ro⟩
  | succ m ih =>
    intro U _ _ L G hG hL hs d hd
    refine ⟨hG.compactSpace d hd, hs L G IsLinkOf.refl d hd, isConic_sph m hG d hd fun u hu => ?_,
      h2 (m + 1) U L G hG hL d hd⟩
    obtain ⟨κ, hκ, M, -, ev⟩ := hG.exists_good
    have H : Good L κ M G := ev.self_of_nhds hG.symm
    have hG' : IsGram (linkCx L u) (linkMatrix G u) := hG.link (H.vertex_pos hκ hu)
    obtain ⟨d', hd', -⟩ := linkMetricExists U (linkCx L u) (linkMatrix G u) hG'
    exact ⟨d', hd', ih U (linkCx L u) (linkMatrix G u) hG' (h1 m U L hL u hu)
      (fun L₁ G₁ h => hs L₁ G₁ (h.of_link hu)) d' hd'⟩

end SmoothCAT
