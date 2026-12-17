import GroupApproximation.SmoothCAT.FirstVariation
import GroupApproximation.SmoothCAT.Outer
import GroupApproximation.SmoothCAT.Shape

/-!
# The faces of a lens in a chart

Let `pr` be the coordinate of a chart in the sphere `Ω`, let `y₀` be a point of the segment from `z` to `o` with
`pr y₀ ≠ pr z`, and let `o'` be a point of the segment from `pr z` to `pr y₀`. The faces of a lens at `pr z` are
given by the functions `dist o' + j * dist (pr z)` with small numbers `j`, on the sphere. Two things are shown about
their compositions with `pr`.

* They decrease at a positive rate on the segments to `o` that start near `z` (`exists_sphereRate`, `exists_face`). The
  segments to `o` and to `y₀` have almost the same direction, `pr` maps the second one to a segment to `pr y₀`, and
  this has almost the same direction as the segment to `o'`.
* A translation of the chart and a motion of `Ω` have a composition. It decreases the functions that are served by
  the translation, if the motion of `Ω` is slow, and also the functions on `Ω` that are served by the motion of `Ω`
  (`exists_motion`, `exists_served`).
-/

open Set Metric Filter Topology

namespace SmoothCAT

variable {D : ℝ → ℝ → ℝ → ℝ} {m n k : ℕ} {Y V Ω : Type} [MetricSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MetricSpace Ω] {U : Set Y} {v : Y → V} {pr : Y → Ω} {C : ℝ}

/-! ### The rate -/

theorem rate_core (hU : IsChart D m k U v pr C) {x y₀ p p₁ : Y} {o' p' : Ω} {s s₀ d δ σ : ℝ} (xU : x ∈ U)
    (yU : y₀ ∈ U) (pU₁ : p₁ ∈ U) (s0 : 0 ≤ s) (s00 : 0 < s₀) (h1 : dist x p = s) (h2 : Between x p y₀)
    (d1 : d / 2 ≤ dist (pr x) (pr y₀)) (d2 : dist x y₀ ≤ 2 * s₀) (hσ : σ * (4 * C * s₀) = d)
    (hδ : C * δ ≤ σ / 4) (f1 : dist p₁ p ≤ δ * s) (f2 : dist (pr p) p' ≤ 1 / 2 * dist (pr x) (pr p))
    (f3 : dist p' o' = dist (pr x) o' - dist (pr x) (pr p)) :
    dist o' (pr p₁) ≤ dist o' (pr x) - σ / 4 * s := by
  have C0 : 0 < C := one_pos.trans_le hU.one_le
  have pU := hU.convex x xU _ yU _ h2
  have ev := hU.even x xU _ yU _ h2
  rw [h1] at ev
  have a1 := mul_le_mul_of_nonneg_left d1 s0
  have a2 : C * (dist (pr x) (pr p) * dist x y₀) ≤ C * (dist (pr x) (pr p) * (2 * s₀)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d2 dist_nonneg) C0.le
  have a3 : 2 * C * s₀ * (σ * s) ≤ 2 * C * s₀ * dist (pr x) (pr p) := by
    have e : 2 * C * s₀ * (σ * s) = s * (d / 2) := by
      rw [← hσ]
      ring
    rw [e]
    linarith only [ev, a1, a2]
  have a4 := le_of_mul_le_mul_left a3 (mul_pos (mul_pos two_pos C0) s00)
  have b1 := hU.pr_le _ pU₁ _ pU
  have b2 := mul_le_mul_of_nonneg_left f1 C0.le
  have b3 := mul_le_mul_of_nonneg_right hδ s0
  have t : dist (pr p₁) o' ≤ dist (pr p₁) (pr p) + dist (pr p) p' + dist p' o' := dist_triangle4 _ _ _ _
  rw [dist_comm o' (pr p₁), dist_comm o' (pr x)]
  linarith only [t, a4, b1, b2, b3, f2, f3]

/-- The distance from `o'` in the sphere decreases on the segments to `o`. -/
theorem exists_sphereRate (hU : IsChart D m k U v pr C) (hY : IsCurved D Y) {o : Y} {R : ℝ} {c : ℝ → Y → Y}
    (h : IsRadial o R c) (hR : D = sphLaw → R < Real.pi / 2) {z : Y} (hz : dist z o < R) (zU : z ∈ U) {s₀ : ℝ}
    (s0 : 0 < s₀) (s1 : s₀ ≤ dist z o) (s2 : s₀ ≤ 1 / 2) (yU : c s₀ z ∈ U) {o' : Ω}
    (hb : Between (pr z) o' (pr (c s₀ z))) (ne : pr (c s₀ z) ≠ pr z) (t0 : 0 < dist (pr z) o')
    (t1 : dist (pr z) o' ≤ 1 / 2) :
    ∃ κ₃ > 0, ∃ W ∈ 𝓝 z, ∀ x ∈ W, dist x o ≤ R → ∃ η > 0, ∀ s, 0 ≤ s → s ≤ η → s ≤ dist x o →
      c s x ∈ U ∧ dist o' (pr (c s x)) ≤ dist o' (pr x) - κ₃ * s := by
  obtain ⟨e, S, K, M, he⟩ := hY.exists_model
  have hΩ : IsCurved sphLaw Ω := Or.inr ⟨rfl, hU.spherical⟩
  obtain ⟨e', S', K', M', -⟩ := IsCurved.exists_model hΩ
  have C0 : 0 < C := one_pos.trans_le hU.one_le
  have p3 := Real.pi_gt_three
  have dzy := h.dist_left z s₀ hz.le s0.le s1
  have dyo := h.dist_right z s₀ hz.le s0.le s1
  obtain ⟨y₀, hy⟩ : ∃ y₀, y₀ = c s₀ z := ⟨_, rfl⟩
  rw [← hy] at yU hb ne dzy dyo
  have hby : Between z y₀ o := by
    unfold Between
    rw [dzy, dyo]
    ring
  obtain ⟨d, hd⟩ : ∃ d, d = dist (pr z) (pr y₀) := ⟨_, rfl⟩
  have d0 : 0 < d := by
    rw [hd]
    exact dist_pos.2 ne.symm
  have q0 : 0 < 4 * C * s₀ := mul_pos (mul_pos four_pos C0) s0
  obtain ⟨σ, σ0, hσ⟩ : ∃ σ > 0, σ * (4 * C * s₀) = d := ⟨d / (4 * C * s₀), div_pos d0 q0, div_mul_cancel₀ d q0.ne'⟩
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > 0, C * δ = σ / 4 :=
    ⟨σ / 4 / C, div_pos (by linarith only [σ0]) C0, by rw [mul_comm, div_mul_cancel₀ (σ / 4) C0.ne']⟩
  obtain ⟨ε1, ε10, f1⟩ := M.fan hby (by rw [dzy]; exact s0) (by rw [dzy]; exact s2)
    (fun q => by linarith only [hR (he q), hz, p3]) δ0
  obtain ⟨ε2, ε20, f2⟩ := M'.fan hb t0 t1 (fun _ => hU.lt_pi z zU _ yU) one_half_pos
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.isOpen_iff.1 hU.isOpen z zU
  have cpr : ContinuousAt pr z := hU.continuousOn_pr.continuousAt (hU.isOpen.mem_nhds zU)
  obtain ⟨t, ht⟩ : ∃ t, t = dist (pr z) o' := ⟨_, rfl⟩
  rw [← ht] at t0 t1 f2
  -- the radii
  obtain ⟨μ, μ0, m1, m2, m3⟩ : ∃ μ > 0, μ ≤ ε1 ∧ μ ≤ ρ / 2 ∧ μ ≤ s₀ / 2 :=
    ⟨min ε1 (min (ρ / 2) (s₀ / 2)), lt_min ε10 (lt_min (half_pos ρ0) (half_pos s0)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨ν, ν0, n1, n2, n3⟩ : ∃ ν > 0, ν ≤ ε2 ∧ ν ≤ d / 2 ∧ ν ≤ t / 2 :=
    ⟨min ε2 (min (d / 2) (t / 2)), lt_min ε20 (lt_min (half_pos d0) (half_pos t0)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨η, η0, l1, l2, l3⟩ : ∃ η > 0, η ≤ s₀ / 2 ∧ η ≤ ρ / 2 ∧ η * (2 * C) ≤ t := by
    have q1 : 0 < 2 * C := mul_pos two_pos C0
    refine ⟨min (s₀ / 2) (min (ρ / 2) (t / (2 * C))), lt_min (half_pos s0) (lt_min (half_pos ρ0) (div_pos t0 q1)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    exact (le_div_iff₀ q1).1 ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨σ / 4, by linarith only [σ0], (U ∩ ball z μ) ∩ pr ⁻¹' ball (pr z) ν,
    inter_mem (inter_mem (hU.isOpen.mem_nhds zU) (ball_mem_nhds z μ0))
      (cpr.preimage_mem_nhds (ball_mem_nhds _ ν0)), ?_⟩
  rintro x ⟨⟨xU, x1⟩, x2⟩ xR
  have x1' : dist x z < μ := x1
  have x2' : dist (pr x) (pr z) < ν := x2
  refine ⟨η, η0, fun s s0' sη sx => ?_⟩
  -- the distances from `y₀`
  have u1 := dist_triangle x z y₀
  have u2 := dist_triangle_left z y₀ x
  rw [dzy] at u1 u2
  obtain ⟨p, p1, p2⟩ := M.seg x y₀ (fun _ => by linarith only [u1, x1', m3, s2, p3]) s s0'
    (by linarith only [u2, x1', m3, sη, l1])
  have bet : Between x p y₀ := by
    unfold Between
    rw [p1, p2]
    ring
  have pU := hU.convex x xU _ yU _ bet
  have c1 := h.dist_left x s xR s0' sx
  have c2 := h.dist_right x s xR s0' sx
  have cU : c s x ∈ U := hρ (by
    have k := dist_triangle_left (c s x) z x
    rw [c1] at k
    rw [mem_ball]
    linarith only [k, x1', m2, sη, l2])
  have g1 := f1 x (x1'.trans_le m1) s s0' (by rw [dzy]; exact sη.trans l1) (c s x) p c1 c2 p1 p2
  -- the images in the sphere
  have b : dist (pr x) (pr p) + dist (pr p) (pr y₀) = dist (pr x) (pr y₀) := hU.between x xU _ yU _ bet
  have w1 := hU.pr_le x xU _ pU
  rw [p1] at w1
  have w2 := mul_le_mul_of_nonneg_left sη C0.le
  have w3 := dist_triangle_left (pr z) o' (pr x)
  have w4 := dist_triangle (pr x) (pr z) o'
  have w5 := dist_triangle_left (pr z) (pr y₀) (pr x)
  rw [← ht] at w3 w4
  rw [← hd] at w5
  have w6 : dist (pr x) (pr p) ≤ t / 2 := by linarith only [w1, w2, l3]
  obtain ⟨p', q1, q2⟩ := M'.seg (pr x) o' (fun _ => by linarith only [w4, x2', n3, t1, p3]) (dist (pr x) (pr p))
    dist_nonneg (by linarith only [w3, w6, x2', n3])
  have g2 := f2 (pr x) (x2'.trans_le n1) (dist (pr x) (pr p)) dist_nonneg w6 (pr p) p' rfl (by linarith only [b]) q1 q2
  exact ⟨cU, rate_core hU xU yU cU s0' s0 p1 bet (by linarith only [w5, x2', n2])
    (by linarith only [u1, x1', m3, s0]) hσ hδ.le g1 g2 q2⟩

/-- A Lipschitz function on a part of the space has an extension. -/
theorem exists_extension {f : Y → ℝ} {Λ : ℝ} (Λ0 : 0 ≤ Λ) (hf : ∀ x ∈ U, ∀ y ∈ U, |f x - f y| ≤ Λ * dist x y) :
    ∃ g : Y → ℝ, (∀ x y, |g x - g y| ≤ Λ * dist x y) ∧ ∀ x ∈ U, g x = f x := by
  have k : LipschitzOnWith (Real.toNNReal Λ) f U := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [Real.dist_eq]
    exact (hf x hx y hy).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal Λ) dist_nonneg)
  obtain ⟨g, g1, g2⟩ := k.extend_real
  refine ⟨g, fun x y => ?_, fun x hx => (g2 hx).symm⟩
  have k1 := g1.dist_le_mul x y
  rwa [Real.dist_eq, Real.coe_toNNReal Λ Λ0] at k1

/-- The function that belongs to a face of a lens. -/
theorem exists_face (hU : IsChart D m k U v pr C) {z' o' : Ω} {F : Ω → ℝ} {j d : ℝ}
    (hF : ∀ ω, F ω = dist o' ω + j * dist z' ω + d) (j1 : |j| ≤ 1) {κ κ₃ Λ : ℝ} (j2 : C * |j| ≤ κ₃ / 2)
    (hκ : κ ≤ κ₃ / 2) (hΛ : 2 * C ≤ Λ) {B : Set Y} (BU : B ⊆ U) {o : Y} {R : ℝ} {c : ℝ → Y → Y}
    (h : IsRadial o R c) (rt : ∀ x ∈ B, dist x o ≤ R → ∃ η > 0, ∀ s, 0 ≤ s → s ≤ η → s ≤ dist x o →
      c s x ∈ U ∧ dist o' (pr (c s x)) ≤ dist o' (pr x) - κ₃ * s) :
    ∃ f : Y → ℝ, (∀ x y, |f x - f y| ≤ Λ * dist x y) ∧ (∀ x ∈ U, f x = F (pr x)) ∧
      ∀ x ∈ B, dist x o ≤ R → ∃ η > 0, ∀ s, 0 ≤ s → s ≤ η → s ≤ dist x o → f (c s x) ≤ f x - κ * s := by
  have C0 : 0 < C := one_pos.trans_le hU.one_le
  have j0 := abs_nonneg j
  have one : ∀ a b : Ω, |j * dist z' a - j * dist z' b| ≤ |j| * dist a b := fun a b => by
    rw [← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ j0
    rw [dist_comm z' a, dist_comm z' b]
    exact abs_dist_sub_le a b z'
  obtain ⟨f, f1, f2'⟩ := exists_extension (f := fun x => F (pr x)) (U := U) (Λ := Λ) (by linarith only [C0, hΛ])
    fun x hx y hy => by
      have k1 := hU.pr_le x hx y hy
      have k2 := one (pr x) (pr y)
      have k3 := abs_dist_sub_le (pr x) (pr y) o'
      rw [dist_comm (pr x) o', dist_comm (pr y) o'] at k3
      have k4 : |j| * dist (pr x) (pr y) ≤ dist (pr x) (pr y) := mul_le_of_le_one_left dist_nonneg j1
      have k5 := mul_le_mul_of_nonneg_right hΛ (dist_nonneg : 0 ≤ dist x y)
      obtain ⟨a1, a2⟩ := abs_le.1 k2
      obtain ⟨a3, a4⟩ := abs_le.1 k3
      show |F (pr x) - F (pr y)| ≤ Λ * dist x y
      rw [hF, hF]
      exact abs_le.2 ⟨by linarith only [a1, a3, k1, k4, k5], by linarith only [a2, a4, k1, k4, k5]⟩
  have f2 : ∀ x ∈ U, f x = F (pr x) := f2'
  refine ⟨f, f1, f2, fun x hx xR => ?_⟩
  obtain ⟨η, η0, k⟩ := rt x hx xR
  refine ⟨η, η0, fun s s0 s1 s2 => ?_⟩
  obtain ⟨cU, k1⟩ := k s s0 s1 s2
  have xU := BU hx
  have k2 := (abs_le.1 (one (pr (c s x)) (pr x))).2
  have k3 := hU.pr_le _ cU x xU
  rw [dist_comm (c s x) x, h.dist_left x s xR s0 s2] at k3
  have k4 := mul_le_mul_of_nonneg_left k3 j0
  have k5 := mul_le_mul_of_nonneg_right j2 s0
  have k6 := mul_le_mul_of_nonneg_right hκ s0
  rw [f2 _ cU, f2 x xU, hF, hF]
  linarith only [k1, k2, k4, k5, k6]

/-! ### The motions -/

/-- The composition of a translation of the chart and a motion of the sphere. -/
theorem exists_motion (hU : IsChart D m k U v pr C) {x : Y} (hx : x ∈ U) {u : V} {g : ℝ → Y → Y}
    (hg : IsShift U v pr u g x) {g' : ℝ → Ω → Ω} (hg' : g' ∈ Translations k k sphLaw Ω (pr x)) {r r' Λ : ℝ}
    (r0 : 0 < r) (r0' : 0 < r') (Λ0 : 0 ≤ Λ) :
    ∃ G ∈ Translations m k D Y x, ∃ r₁ > 0,
      (∀ φ : Y → ℝ, (∀ x y, |φ x - φ y| ≤ Λ * dist x y) → Serves g x r φ → Serves G x r₁ φ) ∧
      ∀ F : Ω → ℝ, Serves g' (pr x) r' F → Serves G x r₁ fun y => F (pr y) := by
  obtain ⟨j, V', Ω', i1, i2, i3, U', v', pr', C', u', hj, hU', hx', hs'⟩ := hg'
  have H := hU.comp hU'
  have C0 : 0 < C := one_pos.trans_le hU.one_le
  have H0 : 0 < 2 * C * C' := one_pos.trans_le H.one_le
  have cpr : ContinuousAt pr x := hU.continuousOn_pr.continuousAt (hU.isOpen.mem_nhds hx)
  -- the two speeds
  obtain ⟨e, e0, he⟩ : ∃ e > 0, Λ * C * e ≤ r / 2 := by
    have q0 : 0 < Λ * C + 1 := by
      have := mul_nonneg Λ0 C0.le
      linarith only [this]
    refine ⟨r / 2 / (Λ * C + 1), div_pos (half_pos r0) q0, ?_⟩
    have k := div_mul_cancel₀ (r / 2) q0.ne'
    have k1 := div_pos (half_pos r0) q0
    linarith only [k, k1]
  obtain ⟨N, hN⟩ : ∃ N, N = ‖((u, e • u') : V × V')‖ := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by
    rw [hN]
    exact norm_nonneg _
  obtain ⟨l, l0, l1, l2⟩ : ∃ l > 0, l ≤ 1 ∧ 2 * C * C' * (l * N) ≤ 1 := by
    have q1 : 0 ≤ 2 * C * C' * N := mul_nonneg H0.le N0
    have q0 : 0 < 2 * C * C' * N + 1 := by linarith only [q1]
    have k := div_mul_cancel₀ 1 q0.ne'
    have k1 : 0 < 1 / (2 * C * C' * N + 1) := div_pos one_pos q0
    have k2 := mul_nonneg k1.le q1
    exact ⟨1 / (2 * C * C' * N + 1), k1, by linarith only [k, k2], by linarith only [k, k1]⟩
  obtain ⟨G, hG⟩ := H.exists_shift (u := l • ((u, e • u') : V × V')) (by
    rw [norm_smul, Real.norm_of_nonneg l0.le, ← hN]
    exact l2)
  have le0 : 0 < l * e := mul_pos l0 e0
  -- the two coordinates of the composition
  obtain ⟨η, η0, key⟩ : ∃ η > 0, ∀ᶠ y in 𝓝 x, ∀ s, 0 ≤ s → s ≤ η →
      pr (G s y) = g' (s * (l * e)) (pr y) ∧ dist (G s y) (g (s * l) y) ≤ C * (s * (l * e)) := by
    obtain ⟨η1, p1, k1⟩ := hG x ⟨hx, hx'⟩
    obtain ⟨η2, p2, k2⟩ := hg
    obtain ⟨η3, p3, k3⟩ := hs'
    refine ⟨min η1 (min η2 (η3 / (l * e))), lt_min p1 (lt_min p2 (div_pos p3 le0)), ?_⟩
    filter_upwards [k1, k2, cpr.eventually k3] with y y1 y2 y3 s s0 s1
    have t1 := s1.trans (min_le_left _ _)
    have t2 := s1.trans ((min_le_right _ _).trans (min_le_left _ _))
    have t3 := (le_div_iff₀ le0).1 (s1.trans ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨⟨a1, a2⟩, a3, a4, -⟩ := y1 s s0 t1
    obtain ⟨b1, b2, b3, -⟩ := y2 (s * l) (mul_nonneg s0 l0.le) ((mul_le_of_le_one_right s0 l1).trans t2)
    obtain ⟨d1, d2, d3, d4⟩ := y3 (s * (l * e)) (mul_nonneg s0 le0.le) t3
    have a5 : v (G s y) = v y + s • (l • u) := congrArg Prod.fst a3
    have a6 : v' (pr (G s y)) = v' (pr y) + s • (l • (e • u')) := congrArg Prod.snd a3
    have e1 : pr (G s y) = g' (s * (l * e)) (pr y) := by
      have q := hU'.le _ a2 _ d1
      have q1 : v' (pr (G s y)) = v' (g' (s * (l * e)) (pr y)) := by rw [a6, d2, smul_smul, smul_smul, mul_assoc]
      have q2 : pr' (pr (G s y)) = pr' (g' (s * (l * e)) (pr y)) := a4.trans d3.symm
      rw [q1, q2, sub_self, norm_zero, dist_self, add_zero, mul_zero] at q
      exact dist_le_zero.1 q
    refine ⟨e1, ?_⟩
    have q := hU.le _ a1 _ b1
    have q1 : v (G s y) = v (g (s * l) y) := by rw [a5, b2, smul_smul]
    rw [q1, sub_self, norm_zero, zero_add, e1, b3] at q
    exact q.trans (mul_le_mul_of_nonneg_left d4 C0.le)
  refine ⟨G, ⟨j, V × V', Ω', inferInstance, inferInstance, i3, _, _, _, _, _, hj, H, ⟨hx, hx'⟩, hG x ⟨hx, hx'⟩⟩,
    min (r * l / 2) (r' * (l * e)), lt_min (half_pos (mul_pos r0 l0)) (mul_pos r0' le0), fun φ lφ sφ => ?_,
    fun F sF => ?_⟩
  · refine Serves.mono ?_ (min_le_left _ _)
    obtain ⟨η2, p2, k2⟩ := sφ
    refine ⟨min η η2, lt_min η0 p2, ?_⟩
    filter_upwards [key, k2] with y y1 y2 s s0 s1
    have a1 := (y1 s s0 (s1.trans (min_le_left _ _))).2
    have a2 := y2 (s * l) (mul_nonneg s0 l0.le)
      ((mul_le_of_le_one_right s0 l1).trans (s1.trans (min_le_right _ _)))
    have a3 := (abs_le.1 (lφ (G s y) (g (s * l) y))).2
    have a4 := mul_le_mul_of_nonneg_left a1 Λ0
    have a5 := mul_le_mul_of_nonneg_right he (mul_nonneg s0 l0.le)
    linarith only [a2, a3, a4, a5]
  · refine Serves.mono ?_ (min_le_right _ _)
    obtain ⟨η2, p2, k2⟩ := sF
    refine ⟨min η (η2 / (l * e)), lt_min η0 (div_pos p2 le0), ?_⟩
    filter_upwards [key, cpr.eventually k2] with y y1 y2 s s0 s1
    have a1 := (y1 s s0 (s1.trans (min_le_left _ _))).1
    have a2 := y2 (s * (l * e)) (mul_nonneg s0 le0.le) ((le_div_iff₀ le0).1 (s1.trans (min_le_right _ _)))
    show F (pr (G s y)) ≤ F (pr y) - r' * (l * e) * s
    rw [a1]
    linarith only [a2]

/-- At a point that is not over the apex of the lens, one motion decreases the two bodies and the functions of the
faces. -/
theorem exists_served (hU : IsChart D m k U v pr C) (hk : k ≤ n) {z' o' ζ : Ω} {k₁ k₂ b t₀ ρ₀ : ℝ}
    (hL : LensIsServed k sphLaw z' o' ζ k₁ k₂ b t₀ ρ₀) (b0 : 0 < b) {h1 h2 φ' φ : Y → ℝ}
    (e1 : ∀ x ∈ U, h1 x = dist o' (pr x) - dist o' z' - k₁ * dist z' (pr x) + b)
    (e2 : ∀ x ∈ U, h2 x = dist o' (pr x) - dist o' z' + k₂ * dist z' (pr x) - b) {x : Y} (hx : x ∈ U)
    (hd : dist z' (pr x) ≤ ρ₀) {u : V} {g : ℝ → Y → Y} (hg : IsShift U v pr u g x) {r Λ : ℝ} (r0 : 0 < r)
    (Λ0 : 0 ≤ Λ) (lip' : ∀ x y, |φ' x - φ' y| ≤ Λ * dist x y) (lip : ∀ x y, |φ x - φ y| ≤ Λ * dist x y)
    (s' : Serves g x r φ') (s : Serves g x r φ) (hh : 0 ≤ h2 x ∨ h1 x ≤ 0) :
    ∃ G ∈ Translations m n D Y x, ∃ r > 0, Serves G x r φ' ∧ Serves G x r φ ∧ Serves G x r h2 ∧
      (h1 x ≤ t₀ → Serves G x r h1) := by
  have ne : pr x ≠ z' := fun q => by
    rw [e1 x hx, e2 x hx, q, dist_self, mul_zero, mul_zero] at hh
    rcases hh with q1 | q1
    · linarith only [q1, b0]
    · linarith only [q1, b0]
  obtain ⟨g', hg', r', r0', -, s2, s3⟩ := hL (pr x) ne hd
  obtain ⟨G, hG, r₁, r1, m1, m2⟩ := exists_motion hU hx hg hg' r0 r0' Λ0
  have hG' := translations_mono hk D Y x hG
  have hM := isMoves_translations m n D Y
  refine ⟨G, hG', r₁, r1, m1 φ' lip' s', m1 φ lip s, ?_, fun q => ?_⟩
  · refine (serves_add (m2 _ s2) (-dist o' z' - b)).congr hM hG' ?_
    filter_upwards [hU.isOpen.mem_nhds hx] with y hy
    rw [e2 y hy]
    ring
  · rw [e1 x hx] at q
    refine (serves_add (m2 _ (s3 (by linarith only [q]))) (b - dist o' z')).congr hM hG' ?_
    filter_upwards [hU.isOpen.mem_nhds hx] with y hy
    rw [e1 y hy]
    ring

/-! ### Numbers -/

/-- The width of a small lens. -/
theorem exists_width {a c₀ L A ε : ℝ} (a0 : 0 < a) (c0 : 0 ≤ c₀) (L0 : 0 < L) (A0 : 0 < A) (ε0 : 0 < ε) :
    ∃ q > 0, q ≤ a ∧ c₀ * (2 * q) ≤ a / 4 ∧ A * (L * (4 * (c₀ * (2 * q)) + 6 * q + 2 * q)) ≤ ε := by
  have p0 : 0 < 8 * c₀ + 8 := by linarith only [c0]
  have P0 : 0 < A * (L * (8 * c₀ + 8)) := mul_pos A0 (mul_pos L0 p0)
  have q0 : 0 < min a (min (a / (8 * c₀ + 8)) (ε / (A * (L * (8 * c₀ + 8))))) :=
    lt_min a0 (lt_min (div_pos a0 p0) (div_pos ε0 P0))
  refine ⟨_, q0, min_le_left _ _, ?_, ?_⟩
  · have k := (le_div_iff₀ p0).1 ((min_le_right a _).trans
      (min_le_left (a / (8 * c₀ + 8)) (ε / (A * (L * (8 * c₀ + 8))))))
    linarith only [k, q0]
  · have k := (le_div_iff₀ P0).1 ((min_le_right a _).trans
      (min_le_right (a / (8 * c₀ + 8)) (ε / (A * (L * (8 * c₀ + 8))))))
    linarith only [k]

/-- The errors of the steps. -/
theorem exists_errors {κ Λ δ : ℝ} (κ0 : 0 < κ) (Λ0 : 0 < Λ) (δ0 : 0 < δ) :
    ∃ δ₃ > 0, ∃ δ₂ > 0, 2 * (1 + Λ / κ) * δ₃ ≤ δ ∧ (1 + Λ / κ) * δ₃ ≤ 1 / 2 ∧
      (2 * (1 + 2 * Λ / (κ / 2))) ^ 3 * δ₂ ≤ 1 ∧ (2 * (1 + 2 * Λ / (κ / 2))) ^ 3 * δ₂ ≤ δ₃ := by
  have A0 : 0 < 2 * (1 + Λ / κ) := by
    have := div_pos Λ0 κ0
    linarith only [this]
  have Q0 : 0 < (2 * (1 + 2 * Λ / (κ / 2))) ^ 3 := by
    have := div_pos (mul_pos two_pos Λ0) (half_pos κ0)
    exact pow_pos (by linarith only [this]) 3
  obtain ⟨δ₃, d0, d1, d2⟩ : ∃ δ₃ > 0, δ₃ ≤ δ / (2 * (1 + Λ / κ)) ∧ δ₃ ≤ 1 / (2 * (1 + Λ / κ)) :=
    ⟨min (δ / (2 * (1 + Λ / κ))) (1 / (2 * (1 + Λ / κ))), lt_min (div_pos δ0 A0) (div_pos one_pos A0),
      min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δ₂, t0, t1, t2⟩ : ∃ δ₂ > 0, δ₂ ≤ 1 / (2 * (1 + 2 * Λ / (κ / 2))) ^ 3 ∧
      δ₂ ≤ δ₃ / (2 * (1 + 2 * Λ / (κ / 2))) ^ 3 :=
    ⟨min (1 / (2 * (1 + 2 * Λ / (κ / 2))) ^ 3) (δ₃ / (2 * (1 + 2 * Λ / (κ / 2))) ^ 3),
      lt_min (div_pos one_pos Q0) (div_pos d0 Q0), min_le_left _ _, min_le_right _ _⟩
  rw [le_div_iff₀ A0] at d1 d2
  rw [le_div_iff₀ Q0] at t1 t2
  refine ⟨δ₃, d0, δ₂, t0, ?_, by linarith only [d2], ?_, ?_⟩
  · rw [mul_comm]
    exact d1
  · rw [mul_comm]
    exact t1
  · rw [mul_comm]
    exact t2

end SmoothCAT
