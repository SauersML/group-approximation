import GroupApproximation.SmoothCAT.ChartData
import GroupApproximation.SmoothCAT.SmoothFlow

/-!
# Geodesics in an open set of a vector space, and Jacobi fields in nonpositive curvature

`U` is an open set of a finite dimensional space `E`, with a Riemannian metric `G`, its Christoffel
symbols `Γ`, and nonpositive curvature. All of this is collected in `ChartData U G Γ`. In the
application `U` is the image of a chart of a Riemannian manifold.

The main result is `ChartData.exists_isChartExp`: near each point `z₀` of `U` there is an
exponential map `e z v`, for `z` near `z₀` and small `v`, with the following properties
(`IsChartExp`).

* `t ↦ e z (t v)` is a geodesic of constant speed.
* If one starts again at a point `m = e z (t v)` in the direction of the geodesic, one stays on it.
* `e z` is injective, its image contains a fixed ball, and the inverse is `C¹`.
* The derivative of `e z` does not shrink vectors. This is where nonpositive curvature is used.

The last point is the usual computation with a Jacobi field `J` along a geodesic with velocity `T`:
`(|J|²)'' = 2 |∇J|² - 2 ⟨R(J, T) T, J⟩ ≥ 2 |∇J|²`, so `|J|` is convex. The field `J` comes from the
linearized equation of the flow (`IsSmoothFlow.hasDerivAt_D`), so everything is calculus in one
variable: no second derivatives of the exponential map are needed.
-/

open Metric Set Topology
open scoped NNReal ContDiff

namespace SmoothCAT

/-! ### A convexity lemma -/

/-- If `u ≥ 0`, `u 0 = 0`, `u' = 2 m`, `m' ≥ g ≥ 0` and `m² ≤ u g`, then `√u` is convex on
`[0, 1]`, and so `u t ≤ t² u 1`. -/
theorem le_sq_mul_of_convex {u m m' g : ℝ → ℝ}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (2 * m t) t)
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt m (m' t) t) (g0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t)
    (gm : ∀ t ∈ Icc (0 : ℝ) 1, g t ≤ m' t) (cs : ∀ t ∈ Icc (0 : ℝ) 1, m t ^ 2 ≤ u t * g t)
    (u0 : u 0 = 0) (up : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ u t) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    u t ≤ t ^ 2 * u 1 := by
  have key : ∀ η : ℝ, 0 < η → √(u t) ≤ t * √(u 1) + η := by
    intro η hη
    let f : ℝ → ℝ := fun s => √(u s + η ^ 2)
    have pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < u s + η ^ 2 := fun s hs => by
      exact add_pos_of_nonneg_of_pos (up s hs) (pow_pos hη 2)
    have fpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < f s := fun s hs => Real.sqrt_pos.2 (pos s hs)
    have fsq : ∀ s ∈ Icc (0 : ℝ) 1, f s ^ 2 = u s + η ^ 2 := fun s hs => Real.sq_sqrt (pos s hs).le
    have d1 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (m s / f s) s := by
      intro s hs
      have k := ((hu s hs).add_const (η ^ 2)).sqrt (pos s hs).ne'
      refine k.congr_deriv ?_
      show 2 * m s / (2 * f s) = m s / f s
      rw [mul_div_mul_left _ _ two_ne_zero]
    have d2 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x => m x / f x)
        ((m' s * f s - m s * (m s / f s)) / f s ^ 2) s := fun s hs =>
      (hm s hs).div (d1 s hs) (fpos s hs).ne'
    have cx : ConvexOn ℝ (Icc 0 1) f := by
      refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
        (fun s hs => (d1 s hs).continuousAt.continuousWithinAt)
        (fun s hs => (d1 s (interior_subset hs)).hasDerivWithinAt)
        (fun s hs => (d2 s (interior_subset hs)).hasDerivWithinAt) (fun s hs => ?_)
      have hs' := interior_subset hs
      have p := fpos s hs'
      refine div_nonneg ?_ (sq_nonneg _)
      have e : m s * (m s / f s) = m s ^ 2 / f s := by ring
      rw [e, sub_nonneg, div_le_iff₀ p]
      have a1 := cs s hs'
      have a2 := mul_le_mul_of_nonneg_right (gm s hs') (pos s hs').le
      have a3 := mul_nonneg (g0 s hs') (sq_nonneg η)
      have a4 : m' s * f s * f s = m' s * (u s + η ^ 2) := by
        rw [← fsq s hs']
        ring
      rw [a4]
      linarith
    have k := cx.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      (sub_nonneg.2 ht.2) ht.1 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at k
    have f0 : f 0 = η := by
      show √(u 0 + η ^ 2) = η
      rw [u0, zero_add, Real.sqrt_sq hη.le]
    have f1 : f 1 ≤ √(u 1) + η := by
      have h1 := up 1 (right_mem_Icc.2 zero_le_one)
      have h2 := Real.sqrt_nonneg (u 1)
      refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
      nlinarith [Real.sq_sqrt h1, mul_nonneg h2 hη.le]
    have ft : √(u t) ≤ f t := Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
    have k2 := mul_le_mul_of_nonneg_left f1 ht.1
    rw [f0] at k
    linarith
  have k : √(u t) ≤ t * √(u 1) := le_of_forall_pos_le_add key
  calc u t = √(u t) ^ 2 := (Real.sq_sqrt (up t ht)).symm
    _ ≤ (t * √(u 1)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) k 2
    _ = t ^ 2 * u 1 := by rw [mul_pow, Real.sq_sqrt (up 1 (right_mem_Icc.2 zero_le_one))]

/-! ### The data in a chart -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! The chain rule for maps into any normed space `W`. Below `W` is a space of bilinear maps. There
the instances are not found on their own, so they are given by hand. -/

theorem hasFDerivAt_along_fst {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {B : E → W}
    {B' : E →L[ℝ] W} {p : E × E} (h : HasFDerivAt B B' p.1) :
    HasFDerivAt (fun q : E × E => B q.1) (B'.comp (ContinuousLinearMap.fst ℝ E E)) p :=
  h.comp p hasFDerivAt_fst

theorem hasDerivAt_along {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {B : E → W}
    {B' : E →L[ℝ] W} {c : ℝ → E} {T : E} {t : ℝ} (h : HasFDerivAt B B' (c t))
    (dc : HasDerivAt c T t) : HasDerivAt (fun s => B (c s)) (B' T) t :=
  h.comp_hasDerivAt t dc

/-- The vector field on `U × E` whose integral curves are the geodesics with their velocities. -/
noncomputable def geoField (Γ : E → E →L[ℝ] E →L[ℝ] E) (p : E × E) : E × E :=
  (p.2, -Γ p.1 p.2 p.2)

section Field

variable {Γ : E → E →L[ℝ] E →L[ℝ] E}

theorem contDiffAt_geoField {p : E × E} (h : ContDiffAt ℝ 2 Γ p.1) :
    ContDiffAt ℝ 2 (geoField Γ) p := by
  have h1 : ContDiffAt ℝ 2 (fun q : E × E => Γ q.1) p := h.comp p contDiffAt_fst
  exact contDiffAt_snd.prodMk ((h1.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).neg

theorem fderiv_geoField {p : E × E} (h : DifferentiableAt ℝ Γ p.1) (q : E × E) :
    fderiv ℝ (geoField Γ) p q =
      (q.2, -(fderiv ℝ Γ p.1 q.1 p.2 p.2 + Γ p.1 q.2 p.2 + Γ p.1 p.2 q.2)) := by
  have h1 : HasFDerivAt (fun q : E × E => Γ q.1)
      ((fderiv ℝ Γ p.1).comp (ContinuousLinearMap.fst ℝ E E)) p :=
    @hasFDerivAt_along_fst E _ _ (E →L[ℝ] E →L[ℝ] E) inferInstance inferInstance Γ _ p
      h.hasFDerivAt
  have h2 := ((h1.clm_apply hasFDerivAt_snd).clm_apply hasFDerivAt_snd).neg
  have h3 : HasFDerivAt (geoField Γ) _ p := hasFDerivAt_snd.prodMk h2
  rw [h3.fderiv]
  refine Prod.ext rfl ?_
  simp only [ContinuousLinearMap.prod_apply, neg_apply,
    add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  abel

end Field

namespace ChartData

variable {U : Set E} {G : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E}

theorem nonneg (h : ChartData U G Γ) {z : E} (hz : z ∈ U) (a : E) : 0 ≤ G z a a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · exact (h.pos z hz a ha).le

theorem sq_le (h : ChartData U G Γ) {z : E} (hz : z ∈ U) (a b : E) :
    G z a b ^ 2 ≤ G z a a * G z b b := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have hp := h.pos z hz b hb
    have k := h.nonneg hz (G z b b • a - G z a b • b)
    have e : G z (G z b b • a - G z a b • b) (G z b b • a - G z a b • b) =
        G z b b * (G z a a * G z b b - G z a b ^ 2) := by
      simp only [map_sub, map_smul, sub_apply, smul_apply,
        smul_eq_mul, h.symm_G z hz b a]
      ring
    rw [e] at k
    linarith [(mul_nonneg_iff_of_pos_left hp).1 k]

theorem contDiffAt_Γ (h : ChartData U G Γ) {z : E} (hz : z ∈ U) : ContDiffAt ℝ 2 Γ z :=
  h.smooth_Γ.contDiffAt (h.isOpen.mem_nhds hz)

theorem differentiableAt_Γ (h : ChartData U G Γ) {z : E} (hz : z ∈ U) : DifferentiableAt ℝ Γ z :=
  (h.contDiffAt_Γ hz).differentiableAt two_ne_zero

/-- The derivatives of the Christoffel symbols are symmetric, too. -/
theorem symm_fderiv (h : ChartData U G Γ) {z : E} (hz : z ∈ U) (c a b : E) :
    fderiv ℝ Γ z c a b = fderiv ℝ Γ z c b a := by
  have d : ∀ a b : E, HasFDerivAt (fun y => Γ y a b) (((fderiv ℝ Γ z).flip a).flip b) z := by
    intro a b
    have k := ((h.differentiableAt_Γ hz).hasFDerivAt.clm_apply (hasFDerivAt_const a z)).clm_apply
      (hasFDerivAt_const b z)
    refine k.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp
  have e : (fun y => Γ y a b) =ᶠ[𝓝 z] fun y => Γ y b a := by
    filter_upwards [h.isOpen.mem_nhds hz] with y hy using h.symm_Γ y hy a b
  exact congrArg (fun L : E →L[ℝ] E => L c) ((d a b).unique ((d b a).congr_of_eventuallyEq e))

/-- The product rule for `⟨X, Y⟩` along a curve, with covariant derivatives. -/
theorem hasDerivAt_inner (h : ChartData U G Γ) {c X Y : ℝ → E} {T X' Y' : E} {t : ℝ}
    (hc : c t ∈ U) (dc : HasDerivAt c T t) (dX : HasDerivAt X X' t) (dY : HasDerivAt Y Y' t) :
    HasDerivAt (fun s => G (c s) (X s) (Y s))
      (G (c t) (X' + Γ (c t) T (X t)) (Y t) + G (c t) (X t) (Y' + Γ (c t) T (Y t))) t := by
  have dG : HasFDerivAt G (fderiv ℝ G (c t)) (c t) :=
    ((h.smooth_G.contDiffAt (h.isOpen.mem_nhds hc)).differentiableAt one_ne_zero).hasFDerivAt
  have d1 : HasDerivAt (fun s => G (c s)) (fderiv ℝ G (c t) T) t :=
    @hasDerivAt_along E _ _ (E →L[ℝ] E →L[ℝ] ℝ) inferInstance inferInstance G _ c T t dG dc
  refine ((d1.clm_apply dX).clm_apply dY).congr_deriv ?_
  simp only [add_apply, map_add, h.compat (c t) hc]
  ring

end ChartData

/-! ### The geodesic flow for times up to `2` -/

/-- The flow of the geodesic field for initial values in `B(z₀, ρ) × B(0, ρ)` and times in
`(-2, 2)`. -/
structure IsGeodesicFlow (U : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (z₀ : E) (a b ρ : ℝ) (K : ℝ≥0) (α : E × E → ℝ → E × E)
    (D : E × E → ℝ → E × E →L[ℝ] E × E) : Prop where
  data : ChartData U G Γ
  sub : ball z₀ a ⊆ U
  pos : 0 < ρ
  lip : LipschitzOnWith K (geoField Γ) (ball z₀ a ×ˢ ball 0 b)
  flow : IsSmoothFlow (geoField Γ) (ball z₀ a ×ˢ ball 0 b) (ball z₀ ρ ×ˢ ball 0 ρ) 2 α D

theorem ChartData.exists_isGeodesicFlow [CompleteSpace E] {U : Set E}
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E} (h : ChartData U G Γ) {z₀ : E}
    (hz : z₀ ∈ U) : ∃ a b ρ K α D, IsGeodesicFlow U G Γ z₀ a b ρ K α D := by
  have nb : U ×ˢ (univ : Set E) ∈ 𝓝 ((z₀, 0) : E × E) :=
    prod_mem_nhds (h.isOpen.mem_nhds hz) Filter.univ_mem
  obtain ⟨a, -, r, r0, ε, ε0, α, D, hU, ⟨K, hK⟩, fl⟩ :=
    exists_isSmoothFlow (contDiffAt_geoField (p := (z₀, 0)) (h.contDiffAt_Γ hz)) nb
  obtain ⟨c, hc⟩ : ∃ c, c = ε / 2 := ⟨_, rfl⟩
  have c0 : 0 < c := by linarith
  have c1 : c ≠ 0 := c0.ne'
  let S : (E × E) ≃L[ℝ] (E × E) := (ContinuousLinearEquiv.refl ℝ E).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 c c1)⁻¹)
  have hS1 : ∀ p : E × E, S p = (p.1, c⁻¹ • p.2) := fun p => rfl
  have hS2 : ∀ p : E × E, S.symm p = (p.1, c • p.2) := fun p => by
    rw [ContinuousLinearEquiv.symm_apply_eq, hS1]
    exact Prod.ext rfl (inv_smul_smul₀ c1 p.2).symm
  have conj : ∀ p, S.symm (c • geoField Γ (S p)) = geoField Γ p := by
    intro p
    rw [hS1, hS2]
    refine Prod.ext ?_ ?_
    · show c • c⁻¹ • p.2 = p.2
      exact smul_inv_smul₀ c1 _
    · show c • c • -(Γ p.1 (c⁻¹ • p.2) (c⁻¹ • p.2)) = -(Γ p.1 p.2 p.2)
      simp only [map_smul, smul_apply, smul_neg, smul_inv_smul₀ c1]
  have dif : ∀ p ∈ ball ((z₀, 0) : E × E) a, DifferentiableAt ℝ (geoField Γ) p := fun p hp =>
    (contDiffAt_geoField (h.contDiffAt_Γ (hU hp).1)).differentiableAt two_ne_zero
  have fl2 := fl.conj S c0 conj dif
  have lip2 : LipschitzOnWith (‖(S.symm : E × E →L[ℝ] E × E)‖₊ * (‖c‖₊ *
      (K * ‖(S : E × E →L[ℝ] E × E)‖₊))) (geoField Γ) (S ⁻¹' ball ((z₀, 0) : E × E) a) := by
    have k1 : LipschitzOnWith (K * ‖(S : E × E →L[ℝ] E × E)‖₊) (geoField Γ ∘ S)
        (S ⁻¹' ball ((z₀, 0) : E × E) a) :=
      hK.comp S.lipschitz.lipschitzOnWith (fun p hp => hp)
    have k2 := S.symm.lipschitz.comp_lipschitzOnWith
      ((lipschitzWith_smul c).comp_lipschitzOnWith k1)
    intro p hp q hq
    have k3 := k2 hp hq
    rw [← conj p, ← conj q]
    exact k3
  have mem : ∀ (s : ℝ) (p : E × E), p ∈ S ⁻¹' ball ((z₀, 0) : E × E) s ↔
      p ∈ ball z₀ s ×ˢ ball (0 : E) (c * s) := by
    intro s p
    show max (dist p.1 z₀) (dist (c⁻¹ • p.2) 0) < s ↔ p.1 ∈ ball z₀ s ∧ p.2 ∈ ball (0 : E) (c * s)
    rw [max_lt_iff, mem_ball, mem_ball_zero_iff, dist_zero_right, norm_smul, norm_inv,
      Real.norm_eq_abs, abs_of_pos c0, inv_mul_lt_iff₀ c0]
  have ec : ε / c = 2 := by
    rw [div_eq_iff c1]
    linarith
  have sub : ball z₀ a ⊆ U := fun z hz' => (hU (show (z, (0 : E)) ∈ ball ((z₀, 0) : E × E) a by
    rw [mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hz')).1
  have sets : S ⁻¹' ball ((z₀, 0) : E × E) a = ball z₀ a ×ˢ ball (0 : E) (c * a) :=
    Set.ext (mem a)
  rw [sets] at lip2
  rw [ec, sets] at fl2
  exact ⟨a, c * a, min r (c * r), _, _, _, h, sub, lt_min r0 (mul_pos c0 r0), lip2,
    fl2.mono fun p hp => (mem r p).2
      ⟨ball_subset_ball (min_le_left _ _) hp.1, ball_subset_ball (min_le_right _ _) hp.2⟩⟩

namespace IsGeodesicFlow

variable {U : Set E} {G : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E} {z₀ : E}
  {a b ρ : ℝ} {K : ℝ≥0} {α : E × E → ℝ → E × E} {D : E × E → ℝ → E × E →L[ℝ] E × E}

theorem time {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t ∈ Ioo (-2 : ℝ) 2 :=
  ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem mem_U (h : IsGeodesicFlow U G Γ z₀ a b ρ K α D) {p : E × E}
    (hp : p ∈ ball z₀ ρ ×ˢ ball (0 : E) ρ) {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) : (α p t).1 ∈ U :=
  h.sub (h.flow.mem p hp t ht).1

theorem hasDerivAt_fst (h : IsGeodesicFlow U G Γ z₀ a b ρ K α D) {p : E × E}
    (hp : p ∈ ball z₀ ρ ×ˢ ball (0 : E) ρ) {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    HasDerivAt (fun s => (α p s).1) (α p t).2 t :=
  (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t (h.flow.hasDerivAt p hp t ht)

theorem hasDerivAt_snd (h : IsGeodesicFlow U G Γ z₀ a b ρ K α D) {p : E × E}
    (hp : p ∈ ball z₀ ρ ×ˢ ball (0 : E) ρ) {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    HasDerivAt (fun s => (α p s).2) (-Γ (α p t).1 (α p t).2 (α p t).2) t :=
  (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t (h.flow.hasDerivAt p hp t ht)

/-- A geodesic with a shorter initial vector is the same geodesic, run through more slowly. -/
theorem smul_eq (h : IsGeodesicFlow U G Γ z₀ a b ρ K α D) {z v : E} (hz : z ∈ ball z₀ ρ)
    (hv : v ∈ ball (0 : E) ρ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (α (z, t • v) 1).1 = (α (z, v) t).1 := by
  have hp : (z, v) ∈ ball z₀ ρ ×ˢ ball (0 : E) ρ := ⟨hz, hv⟩
  have at1 : |t| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
  let γ : ℝ → E × E := fun s => ((α (z, v) (t * s)).1, t • (α (z, v) (t * s)).2)
  have tm : ∀ s ∈ Icc (0 : ℝ) 1, t * s ∈ Ioo (-2 : ℝ) 2 := fun s hs =>
    time ⟨mul_nonneg ht.1 hs.1, mul_le_one₀ ht.2 hs.1 hs.2⟩
  have γ0 : γ 0 = (z, t • v) := by simp only [γ, mul_zero, h.flow.init _ hp]
  have shrink : ∀ (s : ℝ) (w : E), w ∈ ball (0 : E) s → t • w ∈ ball (0 : E) s := by
    intro s w hw
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) at1).trans_lt hw
  have lin : ∀ s : ℝ, HasDerivAt (fun τ : ℝ => t * τ) t s := fun s => by
    simpa using (hasDerivAt_id s).const_mul t
  have k := h.flow.eq_of_hasDerivAt h.lip (γ := γ) (τ := 1) one_lt_two
    (by rw [γ0]; exact ⟨hz, shrink ρ v hv⟩)
    (fun s hs => ⟨(h.flow.mem _ hp _ (tm s hs)).1, shrink b _ (h.flow.mem _ hp _ (tm s hs)).2⟩)
    (fun s hs => by
      have d1 := (h.hasDerivAt_fst hp (tm s hs)).scomp s (lin s)
      have d2 := ((h.hasDerivAt_snd hp (tm s hs)).scomp s (lin s)).const_smul t
      refine (d1.prodMk d2).congr_deriv ?_
      simp only [geoField, γ, map_smul, smul_apply, smul_neg])
    (right_mem_Icc.2 zero_le_one)
  rw [γ0] at k
  rw [← k]
  simp only [γ, mul_one]

/-- Geodesics have constant speed. -/
theorem speed (h : IsGeodesicFlow U G Γ z₀ a b ρ K α D) {z v : E} (hz : z ∈ ball z₀ ρ)
    (hv : v ∈ ball (0 : E) ρ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    G (α (z, v) t).1 (α (z, v) t).2 (α (z, v) t).2 = G z v v := by
  have hp : (z, v) ∈ ball z₀ ρ ×ˢ ball (0 : E) ρ := ⟨hz, hv⟩
  have d : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => G (α (z, v) s).1 (α (z, v) s).2 (α (z, v) s).2) 0 s := by
    intro s hs
    have hs' := time hs
    refine (h.data.hasDerivAt_inner (t := s) (h.mem_U hp hs') (h.hasDerivAt_fst hp hs')
      (h.hasDerivAt_snd hp hs') (h.hasDerivAt_snd hp hs')).congr_deriv ?_
    simp
  have k := constant_of_has_deriv_right_zero
    (fun s hs => (d s hs).continuousAt.continuousWithinAt)
    (fun s hs => (d s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht
  rw [k, h.flow.init _ hp]

/-- If one starts again at a point of a geodesic, in its direction, one stays on it. -/
theorem restart (h : IsGeodesicFlow U G Γ z₀ a b ρ K α D) {z v : E} (hz : z ∈ ball z₀ ρ)
    (hv : v ∈ ball (0 : E) ρ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hm : (α (z, v) t).1 ∈ ball z₀ ρ)
    (hT : (α (z, v) t).2 ∈ ball (0 : E) ρ) :
    (α ((α (z, v) t).1, (1 - t) • (α (z, v) t).2) 1).1 = (α (z, v) 1).1 := by
  have hp : (z, v) ∈ ball z₀ ρ ×ˢ ball (0 : E) ρ := ⟨hz, hv⟩
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩
  rw [h.smul_eq hm hT ht']
  have tm : ∀ s ∈ Icc (0 : ℝ) (1 - t), t + s ∈ Ioo (-2 : ℝ) 2 := fun s hs =>
    time ⟨add_nonneg ht.1 hs.1, by linarith [hs.2]⟩
  have k := h.flow.eq_of_hasDerivAt h.lip (γ := fun s => α (z, v) (t + s)) (τ := 1 - t)
    (by linarith [ht.1]) (by simp only [add_zero]; exact ⟨hm, hT⟩)
    (fun s hs => h.flow.mem _ hp _ (tm s hs))
    (fun s hs => (h.flow.hasDerivAt _ hp _ (tm s hs)).comp_const_add t s)
    (right_mem_Icc.2 ht'.1)
  simp only [add_zero, add_sub_cancel] at k
  exact congrArg Prod.fst k.symm

/-- The same in the opposite direction. -/
theorem restart_neg (h : IsGeodesicFlow U G Γ z₀ a b ρ K α D) {z v : E} (hz : z ∈ ball z₀ ρ)
    (hv : v ∈ ball (0 : E) ρ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hm : (α (z, v) t).1 ∈ ball z₀ ρ)
    (hT : (α (z, v) t).2 ∈ ball (0 : E) ρ) :
    (α ((α (z, v) t).1, -(t • (α (z, v) t).2)) 1).1 = z := by
  have hp : (z, v) ∈ ball z₀ ρ ×ˢ ball (0 : E) ρ := ⟨hz, hv⟩
  have neg : ∀ (s : ℝ) (w : E), w ∈ ball (0 : E) s → -w ∈ ball (0 : E) s := fun s w hw => by
    rw [mem_ball_zero_iff, norm_neg]
    exact mem_ball_zero_iff.1 hw
  rw [← smul_neg, h.smul_eq hm (neg _ _ hT) ht]
  have tm : ∀ s ∈ Icc (0 : ℝ) t, t - s ∈ Ioo (-2 : ℝ) 2 := fun s hs =>
    time ⟨sub_nonneg.2 hs.2, by linarith [hs.1, ht.2]⟩
  have k := h.flow.eq_of_hasDerivAt h.lip
    (γ := fun s => ((α (z, v) (t - s)).1, -(α (z, v) (t - s)).2)) (τ := t)
    (by linarith [ht.2]) (by simp only [sub_zero]; exact ⟨hm, neg _ _ hT⟩)
    (fun s hs => ⟨(h.flow.mem _ hp _ (tm s hs)).1, neg _ _ (h.flow.mem _ hp _ (tm s hs)).2⟩)
    (fun s hs => by
      have d1 := (h.hasDerivAt_fst hp (tm s hs)).comp_const_sub t s
      have d2 := ((h.hasDerivAt_snd hp (tm s hs)).comp_const_sub t s).neg
      refine (d1.prodMk d2).congr_deriv ?_
      simp [geoField])
    (right_mem_Icc.2 ht.1)
  simp only [sub_zero, sub_self, h.flow.init _ hp] at k
  exact congrArg Prod.fst k.symm

/-! ### Jacobi fields -/

/-- **In nonpositive curvature the exponential map does not shrink vectors.** Here
`J t = (D (z, v) t (0, w)).1` is the Jacobi field along the geodesic with initial vector `v`, with
`J 0 = 0` and `∇J 0 = w`. -/
theorem jacobi (h : IsGeodesicFlow U G Γ z₀ a b ρ K α D) {z v : E} (hz : z ∈ ball z₀ ρ)
    (hv : v ∈ ball (0 : E) ρ) (w : E) :
    G z w w ≤ G (α (z, v) 1).1 (D (z, v) 1 (0, w)).1 (D (z, v) 1 (0, w)).1 := by
  have hp : (z, v) ∈ ball z₀ ρ ×ˢ ball (0 : E) ρ := ⟨hz, hv⟩
  let c : ℝ → E := fun t => (α (z, v) t).1
  let T : ℝ → E := fun t => (α (z, v) t).2
  let q : ℝ → E × E := fun t => D (z, v) t (0, w)
  let J : ℝ → E := fun t => (q t).1
  let L : ℝ → E := fun t => (q t).2
  let P : ℝ → E := fun t => L t + Γ (c t) (T t) (J t)
  have cU : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ U := fun t ht => h.mem_U hp (time ht)
  have dc : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt c (T t) t := fun t ht => h.hasDerivAt_fst hp (time ht)
  have dT : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt T (-Γ (c t) (T t) (T t)) t := fun t ht =>
    h.hasDerivAt_snd hp (time ht)
  have dq : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt q (L t, -(fderiv ℝ Γ (c t) (J t) (T t) (T t) +
      Γ (c t) (L t) (T t) + Γ (c t) (T t) (L t))) t := by
    intro t ht
    have d1 := (h.flow.hasDerivAt_D _ hp t (time ht)).clm_apply (hasDerivAt_const t ((0 : E), w))
    refine d1.congr_deriv ?_
    rw [map_zero, add_zero, ContinuousLinearMap.comp_apply]
    exact fderiv_geoField (p := α (z, v) t) (h.data.differentiableAt_Γ (cU t ht)) (q t)
  have dJ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt J (L t) t := fun t ht =>
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t (dq t ht)
  have dL : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt L (-(fderiv ℝ Γ (c t) (J t) (T t) (T t) +
      Γ (c t) (L t) (T t) + Γ (c t) (T t) (L t))) t := fun t ht =>
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t (dq t ht)
  -- the covariant derivative of `P` is `R(T, J) T`
  have dP : ∀ t ∈ Icc (0 : ℝ) 1, ∃ P', HasDerivAt P P' t ∧
      P' + Γ (c t) (T t) (P t) = -chartCurv Γ (c t) (J t) (T t) (T t) := by
    intro t ht
    have dΓ : HasDerivAt (fun s => Γ (c s)) (fderiv ℝ Γ (c t) (T t)) t :=
      @hasDerivAt_along E _ _ (E →L[ℝ] E →L[ℝ] E) inferInstance inferInstance Γ _ c (T t) t
        (h.data.differentiableAt_Γ (cU t ht)).hasFDerivAt (dc t ht)
    refine ⟨_, (dL t ht).add ((dΓ.clm_apply (dT t ht)).clm_apply (dJ t ht)), ?_⟩
    have s1 := h.data.symm_Γ (c t) (cU t ht)
    simp only [chartCurv, P, add_apply, map_add, map_neg,
      neg_apply]
    rw [s1 (L t) (T t), s1 (Γ (c t) (T t) (T t)) (J t), s1 (J t) (T t),
      h.data.symm_fderiv (cU t ht) (T t) (T t) (J t)]
    abel
  choose! P' hP' hP'' using dP
  have g0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ G (c t) (P t) (P t) := fun t ht => h.data.nonneg (cU t ht) _
  have q0 : q 0 = (0, w) := by
    show D (z, v) 0 (0, w) = (0, w)
    rw [h.flow.init_D _ hp, ContinuousLinearMap.id_apply]
  have J0 : J 0 = 0 := by
    show (q 0).1 = 0
    rw [q0]
  have L0 : L 0 = w := by
    show (q 0).2 = w
    rw [q0]
  have c0 : c 0 = z := by
    show (α (z, v) 0).1 = z
    rw [h.flow.init _ hp]
  have du : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => G (c s) (J s) (J s))
      (2 * G (c t) (J t) (P t)) t := by
    intro t ht
    refine (h.data.hasDerivAt_inner (cU t ht) (dc t ht) (dJ t ht) (dJ t ht)).congr_deriv ?_
    show G (c t) (P t) (J t) + G (c t) (J t) (P t) = 2 * G (c t) (J t) (P t)
    rw [h.data.symm_G _ (cU t ht) (P t) (J t)]
    ring
  have dm : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => G (c s) (J s) (P s))
      (G (c t) (P t) (P t) - G (c t) (chartCurv Γ (c t) (J t) (T t) (T t)) (J t)) t := by
    intro t ht
    refine (h.data.hasDerivAt_inner (cU t ht) (dc t ht) (dJ t ht) (hP' t ht)).congr_deriv ?_
    show G (c t) (P t) (P t) + G (c t) (J t) (P' t + Γ (c t) (T t) (P t)) = _
    rw [hP'' t ht, map_neg, h.data.symm_G _ (cU t ht) (J t) (chartCurv Γ (c t) (J t) (T t) (T t)),
      ← sub_eq_add_neg]
  have grow : ∀ t ∈ Icc (0 : ℝ) 1, G (c t) (J t) (J t) ≤ t ^ 2 * G (c 1) (J 1) (J 1) := fun t ht =>
    le_sq_mul_of_convex du dm g0 (fun s hs => by linarith [h.data.curv _ (cU s hs) (J s) (T s)])
      (fun s hs => h.data.sq_le (cU s hs) _ _) (by simp only [J0, map_zero])
      (fun s hs => h.data.nonneg (cU s hs) _) ht
  -- the limit `t → 0`
  have zero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have lim1 : Filter.Tendsto (fun t : ℝ => t⁻¹ • J t) (𝓝[>] 0) (𝓝 w) := by
    have k := hasDerivAt_iff_tendsto_slope_zero.1 (dJ 0 zero)
    simp only [zero_add, J0, sub_zero, L0] at k
    exact k.mono_left (nhdsWithin_mono _ fun t (ht : 0 < t) => ht.ne')
  have lim2 : Filter.Tendsto (fun t : ℝ => G (c t)) (𝓝[>] 0) (𝓝 (G z)) := by
    have k1 : ContinuousAt G (c 0) :=
      (h.data.smooth_G.contDiffAt (h.data.isOpen.mem_nhds (cU 0 zero))).continuousAt
    have k2 : ContinuousAt (fun t => G (c t)) 0 :=
      ContinuousAt.comp (g := G) k1 (dc 0 zero).continuousAt
    have k3 := k2.tendsto
    rw [c0] at k3
    exact k3.mono_left nhdsWithin_le_nhds
  have lim3 : Filter.Tendsto (fun t : ℝ => G (c t) (t⁻¹ • J t)) (𝓝[>] 0) (𝓝 (G z w)) :=
    ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E →L[ℝ] ℝ)).continuous.tendsto
      (G z, w)).comp (lim2.prodMk_nhds lim1)
  have lim : Filter.Tendsto (fun t : ℝ => G (c t) (t⁻¹ • J t) (t⁻¹ • J t)) (𝓝[>] 0) (𝓝 (G z w w)) :=
    ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℝ)).continuous.tendsto
      (G z w, w)).comp (lim3.prodMk_nhds lim1)
  refine le_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t h1 h2
  have ht : 0 < t ∧ t ≤ 1 := ⟨h1, le_of_lt h2⟩
  have k := grow t ⟨ht.1.le, ht.2⟩
  have t0 : t ≠ 0 := ht.1.ne'
  simp only [map_smul, smul_apply, smul_eq_mul]
  calc t⁻¹ * (t⁻¹ * G (c t) (J t) (J t)) = (t⁻¹) ^ 2 * G (c t) (J t) (J t) := by ring
    _ ≤ (t⁻¹) ^ 2 * (t ^ 2 * G (c 1) (J 1) (J 1)) := mul_le_mul_of_nonneg_left k (sq_nonneg _)
    _ = G (c 1) (J 1) (J 1) := by field_simp

/-- The derivative of the flow at the constant geodesic `z₀` and time `1`. -/
theorem D_center (h : IsGeodesicFlow U G Γ z₀ a b ρ K α D) (p : E × E) :
    (D (z₀, 0) 1 p).1 = p.1 + p.2 := by
  have hp : ((z₀, 0) : E × E) ∈ ball z₀ ρ ×ˢ ball (0 : E) ρ :=
    ⟨mem_ball_self h.pos, mem_ball_self h.pos⟩
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have ab := h.flow.mem _ hp 0 ⟨by norm_num, by norm_num⟩
  rw [h.flow.init _ hp] at ab
  have cst : ∀ t ∈ Icc (0 : ℝ) 1, α (z₀, 0) t = (z₀, 0) := by
    intro t ht
    have k := h.flow.eq_of_hasDerivAt h.lip (γ := fun _ => ((z₀, 0) : E × E)) (τ := 1) one_lt_two hp
      (fun _ _ => ab) (fun s _ => by
        have e : geoField Γ ((z₀, 0) : E × E) = 0 := by simp [geoField]
        have e1 : HasDerivAt (fun _ : ℝ => ((z₀, 0) : E × E)) (geoField Γ (z₀, 0)) s := by
          rw [e]
          exact hasDerivAt_const s _
        exact e1) ht
    exact k.symm
  have dq : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => D (z₀, 0) s p) ((D (z₀, 0) t p).2, 0) t := by
    intro t ht
    have d1 := (h.flow.hasDerivAt_D _ hp t (time ht)).clm_apply (hasDerivAt_const t p)
    refine d1.congr_deriv ?_
    rw [map_zero, add_zero, ContinuousLinearMap.comp_apply, cst t ht,
      fderiv_geoField (p := (z₀, 0)) (h.data.differentiableAt_Γ (h.sub ab.1))]
    simp
  have q0 : D (z₀, 0) 0 p = p := by
    rw [h.flow.init_D _ hp, ContinuousLinearMap.id_apply]
  have s1 : ∀ t ∈ Icc (0 : ℝ) 1, (D (z₀, 0) t p).2 = p.2 := by
    intro t ht
    have d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => (D (z₀, 0) s p).2) 0 s := fun s hs =>
      (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt s (dq s hs)
    have k := constant_of_has_deriv_right_zero
      (fun s hs => (d s hs).continuousAt.continuousWithinAt)
      (fun s hs => (d s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht
    rw [k, q0]
  have d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => (D (z₀, 0) s p).1 - s • p.2) 0 s := by
    intro s hs
    have d1 : HasDerivAt (fun s => (D (z₀, 0) s p).1) (D (z₀, 0) s p).2 s :=
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt s (dq s hs)
    have d2 : HasDerivAt (fun s : ℝ => s • p.2) p.2 s := by
      simpa using (hasDerivAt_id s).smul_const p.2
    refine (d1.sub d2).congr_deriv ?_
    rw [s1 s hs, sub_self]
  have k := constant_of_has_deriv_right_zero
    (fun s hs => (d s hs).continuousAt.continuousWithinAt)
    (fun s hs => (d s (Ico_subset_Icc_self hs)).hasDerivWithinAt) 1 one
  simp only [one_smul, zero_smul, sub_zero, q0] at k
  exact sub_eq_iff_eq_add.1 k

end IsGeodesicFlow

/-! ### The exponential map -/

/-- **The exponential map near a point**, for a metric of nonpositive curvature. -/
theorem ChartData.exists_isChartExp [FiniteDimensional ℝ E] {U : Set E}
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E} (hd : ChartData U G Γ) {z₀ : E}
    (hz₀ : z₀ ∈ U) : ∃ ρ δ e A, IsChartExp U G z₀ ρ δ e A := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨_, _, r, _, α, D, h⟩ := hd.exists_isGeodesicFlow hz₀
  let O : Set (E × E) := ball z₀ r ×ˢ ball (0 : E) r
  have Oo : IsOpen O := isOpen_ball.prod isOpen_ball
  have pO : ((z₀, 0) : E × E) ∈ O := ⟨mem_ball_self h.pos, mem_ball_self h.pos⟩
  have one2 : (1 : ℝ) ∈ Ico (0 : ℝ) 2 := ⟨zero_le_one, one_lt_two⟩
  let i1 : E × E →L[ℝ] E := ContinuousLinearMap.fst ℝ E E
  let Ψ : E × E → E × E := fun p => (p.1, (α p 1).1)
  let Ψ' : E × E → E × E →L[ℝ] E × E := fun p => i1.prod (i1.comp (D p 1))
  have dΨ : ∀ p ∈ O, HasFDerivAt Ψ (Ψ' p) p := fun p hp =>
    hasFDerivAt_fst.prodMk (i1.hasFDerivAt.comp p (h.flow.hasFDerivAt p hp 1 one2))
  have cΨ : ContinuousOn Ψ' O := by
    have k1 : ContinuousOn (fun p => i1.comp (D p 1)) O :=
      continuousOn_const.clm_comp (h.flow.continuousOn_D 1 one2)
    have cp : Continuous fun q : (E × E →L[ℝ] E) × (E × E →L[ℝ] E) => q.1.prod q.2 :=
      (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := E × E) (F := E) (G := E) ℝ).continuous
    exact cp.comp_continuousOn (continuousOn_const.prodMk k1)
  have sΨ : ∀ p ∈ O, ContDiffAt ℝ 1 Ψ p := fun p hp =>
    contDiffAt_one_iff.2 ⟨Ψ', O, Oo.mem_nhds hp, cΨ, dΨ⟩
  -- the derivative at the centre
  let S : (E × E) ≃L[ℝ] (E × E) := ContinuousLinearEquiv.equivOfInverse
    (i1.prod (i1 + ContinuousLinearMap.snd ℝ E E)) (i1.prod (ContinuousLinearMap.snd ℝ E E - i1))
    (fun p => by simp [i1]) (fun p => by simp [i1])
  have hS : (S : E × E →L[ℝ] E × E) = Ψ' (z₀, 0) :=
    ContinuousLinearMap.ext fun p => Prod.ext rfl (h.D_center p).symm
  have d0 : HasFDerivAt Ψ (S : E × E →L[ℝ] E × E) (z₀, 0) := by
    rw [hS]
    exact dΨ _ pO
  let Φ : OpenPartialHomeomorph (E × E) (E × E) :=
    (sΨ _ pO).toOpenPartialHomeomorph Ψ d0 one_ne_zero
  have Φcoe : ∀ p, Φ p = Ψ p := fun p =>
    congrFun (ContDiffAt.toOpenPartialHomeomorph_coe (sΨ _ pO) d0 one_ne_zero) p
  have Φsrc : ((z₀, 0) : E × E) ∈ Φ.source :=
    (sΨ _ pO).mem_toOpenPartialHomeomorph_source d0 one_ne_zero
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (Φ.open_source.mem_nhds Φsrc)
    (Oo.mem_nhds pO))
  have ρsub : ball z₀ ρ ×ˢ ball (0 : E) ρ ⊆ Φ.source ∩ O := by
    rw [ball_prod_same]
    exact hρ
  have imo : IsOpen (Φ '' (ball z₀ ρ ×ˢ ball (0 : E) ρ)) :=
    Φ.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_ball) fun p hp => (ρsub hp).1
  have zz : ((z₀, z₀) : E × E) ∈ Φ '' (ball z₀ ρ ×ˢ ball (0 : E) ρ) := by
    refine ⟨(z₀, 0), ⟨mem_ball_self ρ0, mem_ball_self ρ0⟩, ?_⟩
    have k := h.smul_eq (mem_ball_self h.pos) (mem_ball_self h.pos) (left_mem_Icc.2 zero_le_one)
    rw [smul_zero, h.flow.init _ pO] at k
    rw [Φcoe]
    exact Prod.ext rfl k
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 (imo.mem_nhds zz)
  have δsub : ball z₀ (min δ ρ) ×ˢ ball z₀ (min δ ρ) ⊆
      Φ '' (ball z₀ ρ ×ˢ ball (0 : E) ρ) := by
    refine Subset.trans ?_ hδ
    rw [ball_prod_same]
    exact ball_subset_ball (min_le_left _ _)
  have inO : ∀ z ∈ ball z₀ ρ, ∀ v ∈ ball (0 : E) ρ,
      ((z, v) : E × E) ∈ ball z₀ r ×ˢ ball (0 : E) r :=
    fun z hz v hv => (ρsub (mk_mem_prod hz hv)).2
  let i2 : E →L[ℝ] E × E := ContinuousLinearMap.inr ℝ E E
  have der : ∀ z ∈ ball z₀ ρ, ∀ v ∈ ball (0 : E) ρ,
      HasFDerivAt (fun v => (α (z, v) 1).1) (i1.comp ((D (z, v) 1).comp i2)) v := by
    intro z hz v hv
    have k1 : HasFDerivAt (fun v : E => (z, v)) i2 v := hasFDerivAt_prodMk_right z v
    exact i1.hasFDerivAt.comp v ((h.flow.hasFDerivAt (z, v) (inO z hz v hv) 1 one2).comp v k1)
  have exp : ∀ z ∈ ball z₀ ρ, ∀ v ∈ ball (0 : E) ρ, ∀ w, G z w w ≤
      G (α (z, v) 1).1 (i1.comp ((D (z, v) 1).comp i2) w) (i1.comp ((D (z, v) 1).comp i2) w) :=
    fun z hz v hv w => h.jacobi (inO z hz v hv).1 (inO z hz v hv).2 w
  refine ⟨ρ, min δ ρ, fun z v => (α (z, v) 1).1, fun z v => i1.comp ((D (z, v) 1).comp i2),
    ρ0, lt_min δ0 ρ0, min_le_right _ _, ?_, der, exp, ?_, ?_, ?_⟩
  · intro z hz
    have hz' := inO z hz 0 (mem_ball_self ρ0)
    have k := h.smul_eq (z := z) (v := (0 : E)) hz'.1 hz'.2 (left_mem_Icc.2 zero_le_one)
    rw [smul_zero, h.flow.init _ hz'] at k
    exact k
  · intro z hz v hv w hw hvw
    have k : Φ (z, v) = Φ (z, w) := by
      rw [Φcoe, Φcoe]
      exact Prod.ext rfl hvw
    exact congrArg Prod.snd (Φ.injOn (ρsub (mk_mem_prod hz hv)).1 (ρsub (mk_mem_prod hz hw)).1 k)
  · intro z hz
    have good : ∀ y ∈ ball z₀ (min δ ρ), (z, y) ∈ Φ.target ∧
        Φ.symm (z, y) ∈ ball z₀ ρ ×ˢ ball (0 : E) ρ ∧ (Φ.symm (z, y)).1 = z ∧
        (α (Φ.symm (z, y)) 1).1 = y := by
      intro y hy
      obtain ⟨p, hp, hpy⟩ := δsub (mk_mem_prod hz hy)
      have k1 : Φ.symm (z, y) = p := by rw [← hpy, Φ.left_inv (ρsub hp).1]
      have k2 : Ψ p = (z, y) := by rw [← Φcoe, hpy]
      refine ⟨by rw [← hpy]; exact Φ.map_source (ρsub hp).1, by rw [k1]; exact hp, ?_, ?_⟩
      · rw [k1]
        exact congrArg Prod.fst k2
      · rw [k1]
        exact congrArg Prod.snd k2
    refine ⟨fun y => (Φ.symm (z, y)).2, fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨g1, g2, -, -⟩ := good y hy
      obtain ⟨p, hpdef⟩ : ∃ p, p = Φ.symm (z, y) := ⟨_, rfl⟩
      rw [← hpdef] at g2
      have pO' : p ∈ O := (ρsub g2).2
      -- the derivative is injective, by `exp`
      have inj : Function.Injective (Ψ' p : E × E →ₗ[ℝ] E × E) := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro x hx
        have x1 : x.1 = 0 := congrArg Prod.fst hx
        have x2 : (D p 1 x).1 = 0 := congrArg Prod.snd hx
        have xe : x = (0, x.2) := Prod.ext x1 rfl
        have k := exp p.1 g2.1 p.2 g2.2 x.2
        have k0 : i1.comp ((D (p.1, p.2) 1).comp i2) x.2 = 0 := by
          show (D p 1 (0, x.2)).1 = 0
          rw [← xe]
          exact x2
        rw [k0, map_zero] at k
        have pU : p.1 ∈ U := by
          have := h.mem_U pO' (t := 0) ⟨by norm_num, by norm_num⟩
          rwa [h.flow.init _ pO'] at this
        have x3 : x.2 = 0 := by
          by_contra hne
          exact absurd (hd.pos p.1 pU x.2 hne) (not_lt.2 k)
        exact Prod.ext x1 x3
      let B : (E × E) ≃L[ℝ] (E × E) :=
        (LinearEquiv.ofInjectiveEndo (Ψ' p : E × E →ₗ[ℝ] E × E) inj).toContinuousLinearEquiv
      have hB : (B : E × E →L[ℝ] E × E) = Ψ' p := ContinuousLinearMap.ext fun x => rfl
      have Φfun : (Φ : E × E → E × E) = Ψ := funext Φcoe
      have k1 : ContDiffAt ℝ 1 Φ.symm (z, y) := by
        refine Φ.contDiffAt_symm (f₀' := B) g1 ?_ ?_
        · rw [hB, ← hpdef, Φfun]
          exact dΨ p pO'
        · rw [← hpdef, Φfun]
          exact sΨ p pO'
      have k2 : ContDiffAt ℝ 1 (fun y : E => (z, y)) y := contDiffAt_const.prodMk contDiffAt_id
      exact (ContDiffAt.snd (k1.comp y k2)).contDiffWithinAt
    · obtain ⟨-, g2, g3, g4⟩ := good y hy
      refine ⟨g2.2, ?_⟩
      have k : ((z, (Φ.symm (z, y)).2) : E × E) = Φ.symm (z, y) := Prod.ext g3.symm rfl
      rw [k]
      exact g4
  · intro z hz v hv
    have hzv := inO z hz v hv
    refine ⟨fun t => (α (z, v) t).2, fun t ht =>
      (h.hasDerivAt_snd hzv (IsGeodesicFlow.time ht)).continuousAt.continuousWithinAt,
      fun t ht => ?_⟩
    have e1 : ∀ t ∈ Icc (0 : ℝ) 1, (α (z, t • v) 1).1 = (α (z, v) t).1 := fun t ht =>
      h.smul_eq hzv.1 hzv.2 ht
    have key : (α (z, t • v) 1).1 ∈ U ∧
        HasDerivWithinAt (fun s : ℝ => (α (z, s • v) 1).1) (α (z, v) t).2 (Icc 0 1) t ∧
        G (α (z, t • v) 1).1 (α (z, v) t).2 (α (z, v) t).2 = G z v v ∧
        ((α (z, t • v) 1).1 ∈ ball z₀ ρ → (α (z, v) t).2 ∈ ball (0 : E) ρ →
          (α ((α (z, t • v) 1).1, (1 - t) • (α (z, v) t).2) 1).1 = (α (z, v) 1).1 ∧
          (α ((α (z, t • v) 1).1, -(t • (α (z, v) t).2)) 1).1 = z) := by
      rw [e1 t ht]
      refine ⟨h.mem_U hzv (IsGeodesicFlow.time ht), ?_, h.speed hzv.1 hzv.2 ht, fun hm hT => ?_⟩
      · exact (h.hasDerivAt_fst hzv (IsGeodesicFlow.time ht)).hasDerivWithinAt.congr
          (fun s hs => e1 s hs) (e1 t ht)
      · have hmT := inO _ hm _ hT
        exact ⟨h.restart hzv.1 hzv.2 ht hmT.1 hmT.2, h.restart_neg hzv.1 hzv.2 ht hmT.1 hmT.2⟩
    exact key

end SmoothCAT
