import GroupApproximation.SmoothCAT.Charts
import GroupApproximation.SmoothCAT.FirstVariation

/-!
# Points near the rim

Let `Y` be a cone near `z` over the link `L`, let `o` be another point and `ξ` the direction of the
segment from `z` to `o`. Let `x` be a point near `z` whose direction has the angle `θ` with `ξ`.

* If `cos θ` is not small, then the motion away from `z` decreases the distance from `o`.
* If `cos θ` is positive and small, then the direction of `x` lies near the points of `L` at
  distance `π / 2` from `ξ`. By induction on the dimension a translation of a chart of `L` decreases
  the distance from `ξ`. Its lift to `Y` decreases the distance from `o` (`exists_lifted_motion`).

`rimIsServed` is proved in this way from the chart of a cone. The points with `cos θ ≤ 0` are
treated in `LensMotion`.
-/

open Set Metric Filter Topology

namespace SmoothCAT

/-! ### Numbers -/

theorem quarter_le_sin {t : ℝ} (h0 : 1 / 2 ≤ t) (h1 : t ≤ 2) : 1 / 4 ≤ Real.sin t := by
  have p3 := Real.pi_gt_three
  rcases le_total t (Real.pi / 2) with h | h
  · linarith [half_le_sin (by linarith) h]
  · have k := half_le_sin (t := Real.pi - t) (by linarith) (by linarith)
    rw [Real.sin_pi_sub] at k
    linarith

theorem cos_gain {θ θ' h : ℝ} (θ1 : 1 ≤ θ) (θ2 : θ ≤ 2) (h0 : 0 ≤ h) (h1 : h ≤ 1) (θ0 : 0 ≤ θ')
    (h2 : θ' ≤ θ - h) : Real.cos θ + h / 8 ≤ Real.cos θ' := by
  have p3 := Real.pi_gt_three
  have k1 := Real.cos_le_cos_of_nonneg_of_le_pi θ0 (by linarith : θ - h ≤ Real.pi) h2
  have k2 := isTrig_sin.diff θ (θ - h)
  have k3 := quarter_le_sin (t := (θ + (θ - h)) / 2) (by linarith) (by linarith)
  have k4 := half_le_sin (t := (θ - (θ - h)) / 2) (by linarith) (by linarith)
  have k5 : 1 / 4 * ((θ - (θ - h)) / 2 / 2) ≤
      Real.sin ((θ + (θ - h)) / 2) * Real.sin ((θ - (θ - h)) / 2) :=
    mul_le_mul k3 k4 (by linarith) (by linarith)
  linarith

theorem lt_pi_div_two_of_cos {t : ℝ} (t1 : t ≤ Real.pi) (h : 0 < Real.cos t) :
    t < Real.pi / 2 := by
  by_contra hn
  have k := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hn) (by linarith [Real.pi_pos])
  linarith

/-- The law of cosines for the motion away from the apex. -/
theorem IsTrig.outward {e : ℝ} {S K : ℝ → ℝ} (T : IsTrig e S K) {a s t c c₀ : ℝ} (a0 : 0 ≤ a)
    (a1 : 256 * a ≤ S t * c₀) (s0 : 0 ≤ s) (s1 : 256 * s ≤ S t * c₀) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (h0 : 0 < c₀) (h1 : c₀ ≤ c) (h2 : c ≤ 1) :
    e * (K a * K t) + S a * S t * c + S t * c₀ / 16 * s ≤
      e * (K (a + s) * K t) + S (a + s) * S t * c := by
  have p3 := Real.pi_gt_three
  have st := T.S_nonneg t0 fun _ => by linarith
  have st2 := T.S_le t0 t1
  have B1 : S t * c₀ ≤ S t * c := mul_le_mul_of_nonneg_left h1 st
  have B2 : S t * c₀ ≤ 2 * t * 1 := mul_le_mul st2 (h1.trans h2) h0.le (by linarith)
  obtain ⟨B, hB⟩ : ∃ B, B = S t * c₀ := ⟨_, rfl⟩
  rw [← hB] at a1 s1 B1 B2 ⊢
  have a2 : a ≤ 1 / 128 := by linarith
  have s2 : s ≤ 1 / 128 := by linarith
  have u1 := T.half s
  have x1 := T.S_half_sq s0 (by linarith)
  obtain ⟨X, hX⟩ : ∃ X, X = S (s / 2) ^ 2 := ⟨_, rfl⟩
  have x0 : 0 ≤ X := by
    rw [hX]
    exact sq_nonneg _
  rw [← hX] at u1 x1
  have sa := T.S_nonneg a0 fun _ => by linarith
  have sa2 := T.S_le a0 (by linarith)
  have ss := T.S_nonneg s0 fun _ => by linarith
  have ss2 := T.S_le s0 (by linarith)
  have ss1 := T.le_S s0 fun _ => by linarith
  have ka := T.K_le a0 (by linarith)
  have ka1 := T.half_le_K a0 (by linarith)
  have kt := T.K_le t0 t1
  have u2 : 1 - K s = e * (2 * X) := by
    rw [← u1]
    linear_combination (-(1 - K s)) * T.sq
  have u3 : e * (2 * X) ≤ 1 * (2 * X) := mul_le_mul_of_nonneg_right T.le_one (by linarith)
  have A1 : K a * X ≤ 3 * s ^ 2 := mul_le_mul ka x1 x0 (by norm_num)
  have A2 : S a * S s ≤ 2 * a * (2 * s) := mul_le_mul sa2 ss2 ss (by linarith)
  have A0 : 0 ≤ K a * X := mul_nonneg (by linarith) x0
  have A3 : K t * (2 * (K a * X) + S a * S s) ≤ 3 * (6 * s ^ 2 + 4 * (a * s)) :=
    mul_le_mul kt (by linarith) (by linarith [mul_nonneg sa ss]) (by norm_num)
  have A4 : 1 / 2 * (s / 2) ≤ K a * S s := mul_le_mul ka1 ss1 (by linarith) (by linarith)
  have A5 : S a * (1 - K s) ≤ S a * (2 * s ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) sa
  have A5' : S a * (2 * s ^ 2) ≤ 2 * a * (2 * s ^ 2) :=
    mul_le_mul_of_nonneg_right sa2 (by linarith [sq_nonneg s])
  have n1 : 0 ≤ a * s := mul_nonneg a0 s0
  have n2 : 0 ≤ a * s * s := mul_nonneg n1 s0
  have n3 : a * s ≤ 1 / 128 * s := mul_le_mul_of_nonneg_right a2 s0
  have n4 : a * s * s ≤ a * s * 1 := mul_le_mul_of_nonneg_left (by linarith) n1
  have A6 : B * (s / 4 - 4 * (a * s * s)) ≤ S t * c * (K a * S s - S a * (1 - K s)) :=
    mul_le_mul B1 (by linarith) (by linarith) (by linarith)
  have A7 : B * (a * s * s) ≤ 2 * (a * s * s) := mul_le_mul_of_nonneg_right (by linarith) n2
  have z1 := mul_le_mul_of_nonneg_right s1 s0
  have z2 := mul_le_mul_of_nonneg_right a1 s0
  have key : e * ((K a * K s - e * (S a * S s)) * K t) + (S a * K s + K a * S s) * S t * c =
      e * (K a * K t) + S a * S t * c - K t * (2 * (K a * X) + S a * S s) +
        S t * c * (K a * S s - S a * (1 - K s)) := by
    linear_combination (-(K a * K t)) * u1 - S a * S s * K t * T.sq
  rw [T.K_add, T.S_add, key]
  linarith

/-! ### Motions -/

theorem mem_translations {m n k : ℕ} {D : ℝ → ℝ → ℝ → ℝ} {Y V Λ : Type} [MetricSpace Y]
    [iV : NormedAddCommGroup V] [iS : NormedSpace ℝ V] [iL : MetricSpace Λ] {U : Set Y}
    {v : Y → V} {pr : Y → Λ} {C : ℝ} {u : V} {g : ℝ → Y → Y} {x : Y} (hk : k < n)
    (hU : IsChart D m k U v pr C) (hx : x ∈ U) (h : IsShift U v pr u g x) :
    g ∈ Translations m n D Y x :=
  ⟨k, V, Λ, iV, iS, iL, U, v, pr, C, u, hk, hU, hx, h⟩

theorem exists_small_smul {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ}
    (C0 : 0 < C) (u : V) : ∃ c : ℝ, 0 < c ∧ C * ‖c • u‖ ≤ 1 := by
  have h : 0 < C * (‖u‖ + 1) := mul_pos C0 (by linarith [norm_nonneg u])
  obtain ⟨c, hc⟩ : ∃ c, c = 1 / (C * (‖u‖ + 1)) := ⟨_, rfl⟩
  have c0 : 0 < c := by
    rw [hc]
    exact one_div_pos.2 h
  have k : c * (C * (‖u‖ + 1)) = 1 := by
    rw [hc]
    exact div_mul_cancel₀ 1 h.ne'
  refine ⟨c, c0, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg c0.le]
  linarith [mul_pos c0 C0]

/-- A translation at a higher speed, if the speed in `Y` is still at most 1. -/
theorem IsShift.rescale {Y V Λ : Type} [MetricSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MetricSpace Λ] {U : Set Y} {v : Y → V} {pr : Y → Λ} {u : V} {g : ℝ → Y → Y} {x : Y}
    (h : IsShift U v pr u g x) {c : ℝ} (c0 : 0 < c)
    (hs : ∃ η > 0, ∀ᶠ y in 𝓝 x, ∀ s, 0 ≤ s → s ≤ η → dist (g (c * s) y) y ≤ s) :
    IsShift U v pr (c • u) (fun s => g (c * s)) x := by
  obtain ⟨η, η0, h1⟩ := h
  obtain ⟨η', η0', h2⟩ := hs
  refine ⟨min (η / c) η', lt_min (div_pos η0 c0) η0', ?_⟩
  filter_upwards [h1, h2] with y y1 y2 s s0 s1
  obtain ⟨s2, s3⟩ := le_min_iff.1 s1
  have k := (le_div_iff₀ c0).1 s2
  obtain ⟨a1, a2, a3, -⟩ := y1 (c * s) (mul_nonneg c0.le s0) (by linarith)
  refine ⟨a1, ?_, a3, y2 s s0 s3⟩
  show v (g (c * s) y) = v y + s • c • u
  rw [a2, smul_smul, mul_comm s c]

/-- Along the motion `g` with speed at most 1 the distance from `z` changes at the speed `w`. -/
def Drifts {Y : Type} [MetricSpace Y] (z : Y) (g : ℝ → Y → Y) (x : Y) (w : ℝ) : Prop :=
  ∃ η > 0, ∀ᶠ y in 𝓝 x, ∀ s, 0 ≤ s → s ≤ η →
    dist (g s y) y ≤ s ∧ dist z (g s y) = dist z y + s * w

theorem Drifts.speed {Y : Type} [MetricSpace Y] {z x : Y} {g : ℝ → Y → Y} {w : ℝ}
    (h : Drifts z g x w) :
    ∃ η > 0, ∀ᶠ y in 𝓝 x, ∀ s, 0 ≤ s → s ≤ η → dist (g s y) y ≤ s := by
  obtain ⟨η, η0, k⟩ := h
  exact ⟨η, η0, k.mono fun y hy s s0 s1 => (hy s s0 s1).1⟩

/-- `Y` is a cone near `z` over the conic CAT(1) sphere `L`. -/
structure IsGoodCone (D : ℝ → ℝ → ℝ → ℝ) (m : ℕ) {Y L : Type} [MetricSpace Y] [MetricSpace L]
    (z : Y) (R : ℝ) (dir : Y → L) : Prop where
  curved : IsCurved D Y
  spherical : IsSpherical L
  conic : IsConic m sphLaw L
  round : Nonempty (L ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
  cone : IsConeAt D z R dir

section

variable {D : ℝ → ℝ → ℝ → ℝ} {m : ℕ} {Y L : Type} [MetricSpace Y] [MetricSpace L]
  {z : Y} {R : ℝ} {dir : Y → L} {e : ℝ} {S K : ℝ → ℝ}

theorem IsGoodCone.exists_chart [ProperSpace Y] [CompactSpace L] (H : IsGoodCone D m z R dir)
    (HC : ChartOfCone) {x : Y} (hx : x ≠ z) (hR : dist z x < R) : ∃ (U : Set Y) (C : ℝ),
      x ∈ U ∧ U ⊆ ball z R ∧ IsChart D (m + 1) m U (fun y => dist z y) dir C :=
  HC m D Y L H.curved H.spherical H.conic H.round z R dir H.cone x hx hR

theorem IsGoodCone.continuousAt_dir [ProperSpace Y] [CompactSpace L]
    (H : IsGoodCone D m z R dir) (HC : ChartOfCone) {x : Y} (hx : x ≠ z) (hR : dist z x < R) :
    ContinuousAt dir x := by
  obtain ⟨U, C, xU, -, ch⟩ := H.exists_chart HC hx hR
  exact ch.continuousOn_pr.continuousAt (ch.isOpen.mem_nhds xU)

/-- The motion with speed 1 away from `z`, for `w = 1`, or towards `z`, for `w = -1`. -/
theorem IsGoodCone.exists_radial_motion [ProperSpace Y] [CompactSpace L]
    (H : IsGoodCone D m z R dir) (HC : ChartOfCone) (M : HasLaw e S K D Y) {x : Y} (hx : x ≠ z)
    (hR : dist z x < R) {w : ℝ} (hw : |w| = 1) :
    ∃ g ∈ Translations (m + 1) (m + 1) D Y x, ∃ η > 0, ∀ᶠ y in 𝓝 x, ∀ s, 0 ≤ s → s ≤ η →
      dist (g s y) y ≤ s ∧ dist z (g s y) = dist z y + s * w ∧ dir (g s y) = dir y ∧
        dist z y < R ∧ dist z (g s y) < R := by
  obtain ⟨U, C, xU, sub, ch⟩ := H.exists_chart HC hx hR
  have C0 : 0 < C := one_pos.trans_le ch.one_le
  have hu : C * ‖C⁻¹ * w‖ ≤ 1 := le_of_eq (by
    rw [norm_mul, Real.norm_eq_abs w, hw, mul_one, Real.norm_of_nonneg (inv_nonneg.2 C0.le),
      mul_inv_cancel₀ C0.ne'])
  obtain ⟨g, hg⟩ := ch.exists_shift hu
  have sh := hg x xU
  obtain ⟨η, η0, h⟩ := hg x xU
  have all : ∃ η > 0, ∀ᶠ y in 𝓝 x, ∀ s, 0 ≤ s → s ≤ η → dist (g (C * s) y) y ≤ s ∧
      dist z (g (C * s) y) = dist z y + s * w ∧ dir (g (C * s) y) = dir y ∧ dist z y < R ∧
        dist z (g (C * s) y) < R := by
    refine ⟨η / C, div_pos η0 C0, ?_⟩
    filter_upwards [h, ch.isOpen.mem_nhds xU] with y y1 y2 s s0 s1
    have k := (le_div_iff₀ C0).1 s1
    obtain ⟨a1, a2, a3, -⟩ := y1 (C * s) (mul_nonneg C0.le s0) (by linarith)
    have b1 : dist z (g (C * s) y) = dist z y + s * w := by
      have a4 : dist z (g (C * s) y) = dist z y + C * s * (C⁻¹ * w) := a2
      rw [a4]
      linear_combination s * w * mul_inv_cancel₀ C0.ne'
    have b2 : dist z (g (C * s) y) < R := by
      rw [dist_comm]
      exact mem_ball.1 (sub a1)
    have b3 : dist z y < R := by
      rw [dist_comm]
      exact mem_ball.1 (sub y2)
    have b4 : dist (g (C * s) y) y = s := by
      rw [H.cone.dist_eq _ _ b2 b3, a3, dist_self,
        M.law_zero (a := dist z (g (C * s) y)) (b := dist z y) dist_nonneg dist_nonneg
          fun he => ⟨M.dist_le he _ _, M.dist_le he _ _⟩,
        b1, add_sub_cancel_left, abs_mul, hw, mul_one, abs_of_nonneg s0]
    exact ⟨b4.le, b1, a3, b3, b2⟩
  obtain ⟨η', η0', h'⟩ := all
  exact ⟨fun s => g (C * s), mem_translations (Nat.lt_succ_self m) ch xU
    (sh.rescale C0 ⟨η', η0', h'.mono fun y hy s s0 s1 => (hy s s0 s1).1⟩), η', η0', h'⟩

/-- A translation in the link that decreases the distance from `ξ` has a lift to the cone. Its speed
is chosen to be at most 1, so the speed in the link is large. -/
theorem IsGoodCone.exists_lifted_motion [ProperSpace Y] [CompactSpace L]
    (H : IsGoodCone D m z R dir) (HC : ChartOfCone) (M : HasLaw e S K D Y) {x : Y} (hx : x ≠ z)
    (hR : dist z x < R) (ha : dist z x ≤ 1 / 4) {ξ : L} {r₀ : ℝ} {g₁ : ℝ → L → L}
    (hg₁ : g₁ ∈ Translations m m sphLaw L (dir x))
    (hs : Serves g₁ (dir x) r₀ fun ω => dist ω ξ) :
    ∃ g ∈ Translations (m + 1) (m + 1) D Y x, ∃ η > 0, ∀ᶠ y in 𝓝 x, ∀ s, 0 ≤ s → s ≤ η →
      dist (g s y) y ≤ s ∧ dist z (g s y) = dist z y ∧
        dist (dir (g s y)) ξ ≤ dist (dir y) ξ - r₀ * (s / (8 * dist z x)) ∧ dist z y < R ∧
          dist z (g s y) < R := by
  have T := M.trig
  have p3 := Real.pi_gt_three
  obtain ⟨U, C, xU, sub, ch⟩ := H.exists_chart HC hx hR
  have cd := H.continuousAt_dir HC hx hR
  obtain ⟨k, V, Λ, i1, i2, i3, U', v', pr', C', u', hk, ch', xU', η₁, η1, h1⟩ := hg₁
  obtain ⟨η₂, η2, h2⟩ := hs
  have comp := ch.comp ch'
  have C0 : 0 < 2 * C * C' := one_pos.trans_le comp.one_le
  obtain ⟨c, c0, hc⟩ := exists_small_smul C0 ((0 : ℝ), u')
  obtain ⟨g, hg⟩ := comp.exists_shift hc
  have sh := hg x ⟨xU, xU'⟩
  obtain ⟨η₃, η3, h3⟩ := hg x ⟨xU, xU'⟩
  obtain ⟨a, ha'⟩ : ∃ a, a = dist z x := ⟨_, rfl⟩
  have a0 : 0 < a := by
    rw [ha']
    exact dist_pos.2 (Ne.symm hx)
  rw [← ha'] at ha ⊢
  have a8 : 0 < 8 * a := by linarith
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = 1 / (8 * a) := ⟨_, rfl⟩
  have μ0 : 0 < μ := by
    rw [hμ]
    exact one_div_pos.2 a8
  have hμ' : μ * (8 * a) = 1 := by
    rw [hμ]
    exact div_mul_cancel₀ 1 a8.ne'
  have c0' : 0 < μ / c := div_pos μ0 c0
  have cc : μ / c * c = μ := div_mul_cancel₀ μ c0.ne'
  have all : ∃ η > 0, ∀ᶠ y in 𝓝 x, ∀ s, 0 ≤ s → s ≤ η → dist (g (μ / c * s) y) y ≤ s ∧
      dist z (g (μ / c * s) y) = dist z y ∧
        dist (dir (g (μ / c * s) y)) ξ ≤ dist (dir y) ξ - r₀ * (s / (8 * a)) ∧ dist z y < R ∧
          dist z (g (μ / c * s) y) < R := by
    refine ⟨min (η₃ / (μ / c)) (min (η₁ / μ) (η₂ / μ)),
      lt_min (div_pos η3 c0') (lt_min (div_pos η1 μ0) (div_pos η2 μ0)), ?_⟩
    filter_upwards [h3, cd.eventually h1, cd.eventually h2, ch.isOpen.mem_nhds xU,
      ball_mem_nhds x a0] with y y1 y2 y3 y4 y5 s s0 s1
    obtain ⟨s2, s3⟩ := le_min_iff.1 s1
    obtain ⟨s4, s5⟩ := le_min_iff.1 s3
    have k1 := (le_div_iff₀ c0').1 s2
    have k2 := (le_div_iff₀ μ0).1 s4
    have k3 := (le_div_iff₀ μ0).1 s5
    have μs : 0 ≤ μ * s := mul_nonneg μ0.le s0
    obtain ⟨b1, b2, b3, -⟩ := y1 (μ / c * s) (mul_nonneg c0'.le s0) (by linarith)
    obtain ⟨d1, d2, d3, d4⟩ := y2 (μ * s) μs (by linarith)
    have d5 : dist (g₁ (μ * s) (dir y)) ξ ≤ dist (dir y) ξ - r₀ * (μ * s) :=
      y3 (μ * s) μs (by linarith)
    have b4 : dist z (g (μ / c * s) y) = dist z y := by
      have b5 : dist z (g (μ / c * s) y) = dist z y + μ / c * s * (c * 0) := congrArg Prod.fst b2
      rw [b5]
      ring
    have b6 : v' (dir (g (μ / c * s) y)) = v' (dir y) + (μ * s) • u' := by
      have b7 : v' (dir (g (μ / c * s) y)) = v' (dir y) + (μ / c * s) • c • u' :=
        congrArg Prod.snd b2
      have b8 : μ / c * s * c = μ * s := by linear_combination s * cc
      rw [b7, smul_smul, b8]
    have b7 : pr' (dir (g (μ / c * s) y)) = pr' (dir y) := b3
    have b8 : dir (g (μ / c * s) y) = g₁ (μ * s) (dir y) := by
      have k := ch'.le (dir (g (μ / c * s) y)) b1.2 (g₁ (μ * s) (dir y)) d1
      rw [b6, d2, sub_self, norm_zero, b7, d3, dist_self, add_zero, mul_zero] at k
      exact dist_le_zero.1 k
    have R1 : dist z y < R := by
      rw [dist_comm]
      exact mem_ball.1 (sub y4)
    have R2 : dist z (g (μ / c * s) y) < R := by
      rw [b4]
      exact R1
    have y6 : dist z y < 2 * a := by
      linarith [dist_triangle z x y, dist_comm x y, mem_ball.1 y5]
    have b9 : dist (g (μ / c * s) y) y ≤ s := by
      rw [H.cone.dist_eq _ _ R2 R1, b4, b8]
      have q1 := M.diag_le (a := dist z y) (θ := dist (g₁ (μ * s) (dir y)) (dir y)) dist_nonneg
        (T.S_nonneg dist_nonneg fun _ => by linarith) dist_nonneg (H.spherical.le_pi _ _)
      have q2 := T.S_le (t := dist z y) dist_nonneg (by linarith)
      have q3 : S (dist z y) * dist (g₁ (μ * s) (dir y)) (dir y) ≤ 4 * a * (μ * s) :=
        mul_le_mul (by linarith) d4 dist_nonneg (by linarith)
      have q4 : 2 * (4 * a * (μ * s)) = s := by linear_combination s * hμ'
      linarith
    refine ⟨b9, b4, ?_, R1, R2⟩
    have b10 : s / (8 * a) = μ * s := by
      rw [hμ]
      ring
    rw [b8, b10]
    exact d5
  obtain ⟨η, η0, h⟩ := all
  exact ⟨fun s => g (μ / c * s), mem_translations (hk.trans (Nat.lt_succ_self m)) comp ⟨xU, xU'⟩
    (sh.rescale c0' ⟨η, η0, h.mono fun y hy s s0 s1 => (hy s s0 s1).1⟩), η, η0, h⟩

end

/-! ### The points near the rim of the link -/

/-- By compactness there are one band around the rim and one rate. -/
theorem RimIsServed.band {m : ℕ} (h : RimIsServed m) {L : Type} [MetricSpace L] [CompactSpace L]
    (hL : IsSpherical L) (hm : IsConic m sphLaw L) (ξ : L) :
    ∃ η > 0, ∃ r > 0, ∀ ω : L, 0 < Real.cos (dist ω ξ) → Real.cos (dist ω ξ) < η →
      ∃ g ∈ Translations m m sphLaw L ω, Serves g ω r fun y => dist y ξ := by
  have cont : Continuous fun ω : L => dist ω ξ := continuous_id.dist continuous_const
  have comp : IsCompact {ω : L | dist ω ξ = Real.pi / 2} :=
    (isClosed_eq cont continuous_const).isCompact
  obtain ⟨W, hW, sub, r, r0, hr⟩ : ∃ W : Set L, IsOpen W ∧ {ω : L | dist ω ξ = Real.pi / 2} ⊆ W ∧
      ∃ r > 0, ∀ ω ∈ W, dist ω ξ < Real.pi / 2 →
        ∃ g ∈ Translations m m sphLaw L ω, Serves g ω r fun y => dist y ξ := by
    refine comp.induction_on (p := fun A => ∃ W : Set L, IsOpen W ∧ A ⊆ W ∧
      ∃ r > 0, ∀ ω ∈ W, dist ω ξ < Real.pi / 2 →
        ∃ g ∈ Translations m m sphLaw L ω, Serves g ω r fun y => dist y ξ) ?_ ?_ ?_ ?_
    · exact ⟨∅, isOpen_empty, Subset.rfl, 1, one_pos, fun ω hω => False.elim hω⟩
    · rintro A B AB ⟨W, h1, h2, h3⟩
      exact ⟨W, h1, AB.trans h2, h3⟩
    · rintro A B ⟨W, h1, h2, r, r0, h3⟩ ⟨W', h1', h2', r', r0', h3'⟩
      refine ⟨W ∪ W', h1.union h1', union_subset_union h2 h2', min r r', lt_min r0 r0',
        fun ω hω hl => ?_⟩
      rcases hω with hω | hω
      · obtain ⟨g, g1, g2⟩ := h3 ω hω hl
        exact ⟨g, g1, g2.mono (min_le_left _ _)⟩
      · obtain ⟨g, g1, g2⟩ := h3' ω hω hl
        exact ⟨g, g1, g2.mono (min_le_right _ _)⟩
    · intro z hz
      obtain ⟨W, hW, r, r0, h3⟩ := h L hL hm ξ z hz
      obtain ⟨W', sub, op, zW⟩ := _root_.mem_nhds_iff.1 hW
      exact ⟨W', mem_nhdsWithin_of_mem_nhds (op.mem_nhds zW), W', op, Subset.rfl, r, r0,
        fun ω hω => h3 ω (sub hω)⟩
  rcases (Wᶜ).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, r, r0, fun ω h1 _ => hr ω ?_ (lt_pi_div_two_of_cos (hL.le_pi ω ξ) h1)⟩
    by_contra hn
    have k : ω ∈ Wᶜ := hn
    rw [he] at k
    exact k
  · obtain ⟨u, hu, hmin⟩ := hW.isClosed_compl.isCompact.exists_isMinOn hne
      (Real.continuous_cos.comp cont).abs.continuousOn
    refine ⟨|Real.cos (dist u ξ)|, abs_pos.2 fun h0 => ?_, r, r0,
      fun ω h1 h2 => hr ω ?_ (lt_pi_div_two_of_cos (hL.le_pi ω ξ) h1)⟩
    · have k := Real.arccos_cos dist_nonneg (hL.le_pi u ξ)
      rw [h0, Real.arccos_zero] at k
      exact hu (sub k.symm)
    · by_contra hn
      have k : |Real.cos (dist u ξ)| ≤ |Real.cos (dist ω ξ)| := isMinOn_iff.1 hmin ω hn
      rw [abs_of_pos h1] at k
      linarith

/-! ### Points on the side of `o` -/

section

variable {D : ℝ → ℝ → ℝ → ℝ} {m : ℕ} {Y L : Type} [MetricSpace Y] [MetricSpace L]
  {z : Y} {R : ℝ} {dir : Y → L} {e : ℝ} {S K : ℝ → ℝ}

/-- A point near `z` on the way from `z` to `o`. -/
theorem HasLaw.exists_inner (M : HasLaw e S K D Y) {o : Y} (R0 : 0 < R) (d0 : 0 < dist z o)
    (d1 : e = 1 → dist z o < Real.pi) : ∃ o₁, Between z o₁ o ∧ 0 < dist z o₁ ∧
      dist z o₁ ≤ 1 / 2 ∧ dist z o₁ ≤ R / 2 := by
  obtain ⟨t, t0, t1, t2, t3⟩ : ∃ t > 0, t ≤ 1 / 2 ∧ t ≤ dist z o ∧ t ≤ R / 2 :=
    ⟨min (1 / 2) (min (dist z o) (R / 2)), lt_min (by norm_num) (lt_min d0 (half_pos R0)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨o₁, hz, ho⟩ := M.seg z o d1 t t0.le t2
  refine ⟨o₁, ?_, ?_, ?_, ?_⟩
  · unfold Between
    rw [hz, ho]
    ring
  · rw [hz]
    exact t0
  · rw [hz]
    exact t1
  · rw [hz]
    exact t3

/-- The distance from `o` is at least as large as in the model cone, if `o₁` is on the way from `z`
to `o`. -/
theorem IsGoodCone.compare (H : IsGoodCone D m z R dir) (M : HasLaw e S K D Y) {o o₁ x : Y}
    (hB : Between z o₁ o) (t0 : 0 < dist z o₁) (t1 : dist z o₁ ≤ 1 / 2) (oR : dist z o₁ < R)
    (d1 : e = 1 → dist z o < Real.pi) (hx : dist z x < R) :
    e * K (dist x o) ≤ e * (K (dist z x) * K (dist z o)) +
      S (dist z x) * S (dist z o) * Real.cos (dist (dir x) (dir o₁)) := by
  refine M.compare hB t0 (by linarith) d1 ?_
  rw [dist_comm o₁ x, H.cone.dist_eq x o₁ hx oR]
  exact M.law _ _ _ dist_nonneg dist_nonneg

/-- The points near `z` whose direction has an angle less than `π / 2` with the direction of a point
`o₁` near `z` are served for the distance from `o₁`, with one rate. On the way the distance from `z`
grows at a speed between `0` and `1`. -/
theorem IsGoodCone.exists_rate [ProperSpace Y] [CompactSpace L] (H : IsGoodCone D m z R dir)
    (HC : ChartOfCone) (hr : RimIsServed m) (M : HasLaw e S K D Y) {o₁ : Y} (t0 : 0 < dist z o₁)
    (t1 : dist z o₁ ≤ 1 / 2) (t3 : dist z o₁ ≤ R / 2) :
    ∃ ε > 0, ∃ r > 0, ε ≤ 1 / 4 ∧ ε ≤ R / 2 ∧ r ≤ 1 ∧
      ∀ x, dist x z < ε → x ≠ z → 0 < Real.cos (dist (dir x) (dir o₁)) →
        ∃ g ∈ Translations (m + 1) (m + 1) D Y x, Serves g x r (fun y => dist y o₁) ∧
          ∃ w, 0 ≤ w ∧ w ≤ 1 ∧ Drifts z g x w := by
  have T := M.trig
  have p3 := Real.pi_gt_three
  have R0 := H.cone.pos
  obtain ⟨t, ht⟩ : ∃ t, t = dist z o₁ := ⟨_, rfl⟩
  rw [← ht] at t0 t1 t3
  have hz := ht.symm
  have oR : dist z o₁ < R := by
    rw [hz]
    linarith
  -- the constants
  obtain ⟨η, η0, r₀, r00, band⟩ := hr.band H.spherical H.conic (dir o₁)
  obtain ⟨c₀, c0, c1, c2⟩ : ∃ c₀ > 0, c₀ ≤ η / 2 ∧ c₀ ≤ 1 / 4 :=
    ⟨min (η / 2) (1 / 4), lt_min (half_pos η0) (by norm_num), min_le_left _ _, min_le_right _ _⟩
  have st := T.S_pos t0 fun _ => by linarith
  have st2 := T.S_le t0.le (by linarith)
  obtain ⟨B, hB'⟩ : ∃ B, B = S t * c₀ := ⟨_, rfl⟩
  have B0 : 0 < B := by
    rw [hB']
    exact mul_pos st c0
  have B1 : B ≤ 1 * (1 / 4) := by
    rw [hB']
    exact mul_le_mul (by linarith) c2 c0.le zero_le_one
  obtain ⟨r, r0, r1, r2, r3⟩ : ∃ r > 0, r ≤ 1 ∧ r ≤ B / 64 ∧ r ≤ S t * r₀ / 1024 :=
    ⟨min 1 (min (B / 64) (S t * r₀ / 1024)),
      lt_min one_pos (lt_min (by linarith) (div_pos (mul_pos st r00) (by norm_num))),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨ε, ε0, e2, e3⟩ : ∃ ε > 0, ε ≤ B / 256 ∧ ε ≤ R / 2 :=
    ⟨min (B / 256) (R / 2), lt_min (by linarith) (half_pos R0), min_le_left _ _, min_le_right _ _⟩
  have law : ∀ y, dist z y < R → e * K (dist y o₁) = e * (K (dist z y) * K t) +
      S (dist z y) * S t * Real.cos (dist (dir y) (dir o₁)) := by
    intro y hy
    rw [H.cone.dist_eq y o₁ hy oR, hz]
    exact M.law' dist_nonneg t0.le _
  have near : ∀ y, dist z y < 1 / 4 → dist y o₁ ≤ 1 := fun y hy => by
    linarith [dist_triangle y z o₁, dist_comm y z]
  refine ⟨ε, ε0, r, r0, by linarith, e3, r1, fun x hx hne hθ => ?_⟩
  have a0 : 0 < dist z x := dist_pos.2 (Ne.symm hne)
  have ax : dist z x < ε := by
    rw [dist_comm]
    exact hx
  have hxR : dist z x < R := by linarith
  have cθ : ContinuousAt (fun y => dist (dir y) (dir o₁)) x :=
    (H.continuousAt_dir HC hne hxR).dist continuousAt_const
  have ca : ContinuousAt (fun y => dist z y) x := (continuous_const.dist continuous_id).continuousAt
  have θπ := lt_pi_div_two_of_cos (H.spherical.le_pi (dir x) (dir o₁)) hθ
  by_cases hc : 2 * c₀ ≤ Real.cos (dist (dir x) (dir o₁))
  · -- away from `z`
    obtain ⟨g, hg, η₁, η1, h⟩ := H.exists_radial_motion HC M hne hxR (w := 1) abs_one
    refine ⟨g, hg, ?_, 1, zero_le_one, le_rfl, η₁, η1,
      h.mono fun y hy s s0 s1 => ⟨(hy s s0 s1).1, (hy s s0 s1).2.1⟩⟩
    have n1 : ∀ᶠ y in 𝓝 x, dist z y < B / 256 :=
      ca.eventually (gt_mem_nhds (by linarith : dist z x < B / 256))
    have n2 : ∀ᶠ y in 𝓝 x, c₀ < Real.cos (dist (dir y) (dir o₁)) :=
      (Real.continuous_cos.continuousAt.comp cθ).eventually
        (lt_mem_nhds (by linarith : c₀ < Real.cos (dist (dir x) (dir o₁))))
    refine ⟨min η₁ (B / 256), lt_min η1 (by linarith), ?_⟩
    filter_upwards [h, n1, n2] with y y1 y2 y3 s s0 s1
    obtain ⟨s2, s3⟩ := le_min_iff.1 s1
    obtain ⟨-, b1, b2, b3, b4⟩ := y1 s s0 s2
    show dist (g s y) o₁ ≤ dist y o₁ - r * s
    rw [mul_one] at b1
    have l1 := law y b3
    have l2 := law (g s y) b4
    rw [b1, b2] at l2
    have k := T.outward (a := dist z y) (s := s) (t := t)
      (c := Real.cos (dist (dir y) (dir o₁))) (c₀ := c₀) dist_nonneg
      (by rw [← hB']; linarith) s0 (by rw [← hB']; linarith) t0.le (by linarith) c0 y3.le
      (Real.cos_le_one _)
    rw [← hB'] at k
    have w0 : 0 ≤ B / 16 * s := mul_nonneg (by linarith) s0
    have k2 := T.gap (u := dist y o₁) (v := dist (g s y) o₁) dist_nonneg (near y (by linarith))
      dist_nonneg w0 (by rw [l1, l2]; exact k) (near (g s y) (by linarith))
    have k3 := mul_le_mul_of_nonneg_right r2 s0
    linarith
  · -- along the link
    have hc' := not_le.1 hc
    obtain ⟨g₁, hg₁, hs₁⟩ := band (dir x) hθ (by linarith)
    obtain ⟨g, hg, η₁, η1, h⟩ := H.exists_lifted_motion HC M hne hxR (by linarith) hg₁ hs₁
    have θ1 : 1 < dist (dir x) (dir o₁) := by
      by_contra hn
      have k1 : 1 - dist (dir x) (dir o₁) ^ 2 / 2 ≤ Real.cos (dist (dir x) (dir o₁)) :=
        Real.one_sub_sq_div_two_le_cos
      have k2 : dist (dir x) (dir o₁) ^ 2 ≤ 1 := pow_le_one₀ dist_nonneg (not_lt.1 hn)
      linarith
    refine ⟨g, hg, ?_, 0, le_rfl, zero_le_one, η₁, η1, h.mono fun y hy s s0 s1 =>
      ⟨(hy s s0 s1).1, by rw [mul_zero, add_zero]; exact (hy s s0 s1).2.1⟩⟩
    have n1 : ∀ᶠ y in 𝓝 x, 1 < dist (dir y) (dir o₁) := cθ.eventually (lt_mem_nhds θ1)
    have n2 : ∀ᶠ y in 𝓝 x, dist (dir y) (dir o₁) < 2 :=
      cθ.eventually (gt_mem_nhds
        (by linarith [Real.pi_le_four] : dist (dir x) (dir o₁) < 2))
    have n3 : ∀ᶠ y in 𝓝 x, dist z x / 2 < dist z y :=
      ca.eventually (lt_mem_nhds (by linarith : dist z x / 2 < dist z x))
    have n4 : ∀ᶠ y in 𝓝 x, dist z y < 1 / 4 :=
      ca.eventually (gt_mem_nhds (by linarith : dist z x < 1 / 4))
    have a8 : 0 < 8 * dist z x := by linarith
    refine ⟨min η₁ (8 * dist z x / r₀), lt_min η1 (div_pos a8 r00), ?_⟩
    filter_upwards [h, n1, n2, n3, n4] with y y1 y2 y3 y4 y5 s s0 s1
    obtain ⟨s2, s3⟩ := le_min_iff.1 s1
    obtain ⟨-, b1, b2, b3, b4⟩ := y1 s s0 s2
    show dist (g s y) o₁ ≤ dist y o₁ - r * s
    obtain ⟨q, hq⟩ : ∃ q, q = r₀ * (s / (8 * dist z x)) := ⟨_, rfl⟩
    rw [← hq] at b2
    have q0 : 0 ≤ q := by
      rw [hq]
      exact mul_nonneg r00.le (div_nonneg s0 a8.le)
    have q1 : q * (8 * dist z x) = r₀ * s := by
      rw [hq, mul_assoc, div_mul_cancel₀ _ a8.ne']
    have q2 : q ≤ 1 := by
      by_contra hn
      have k1 := (le_div_iff₀ r00).1 s3
      have k2 := mul_lt_mul_of_pos_right (not_le.1 hn) a8
      linarith
    have l1 := law y b3
    have l2 := law (g s y) b4
    rw [b1] at l2
    have k := cos_gain y2.le y3.le q0 q2 dist_nonneg b2
    have sy := T.le_S (t := dist z y) dist_nonneg fun _ => by linarith
    have z1 := mul_le_mul_of_nonneg_right (by linarith : dist z x / 4 ≤ S (dist z y))
      (mul_nonneg st.le (by linarith : 0 ≤ q / 8))
    have z2 : dist z x / 4 * (S t * (q / 8)) = S t * r₀ / 256 * s := by
      linear_combination S t / 256 * q1
    have w0 : 0 ≤ S t * r₀ / 256 * s :=
      mul_nonneg (div_nonneg (mul_pos st r00).le (by norm_num)) s0
    have w1 := mul_le_mul_of_nonneg_left k (mul_nonneg (by linarith : 0 ≤ S (dist z y)) st.le)
    have k2 := T.gap (u := dist y o₁) (v := dist (g s y) o₁) dist_nonneg (near y y5) dist_nonneg
      w0 (by rw [l1, l2]; linarith) (near (g s y) (by rw [b1]; exact y5))
    have k3 := mul_le_mul_of_nonneg_right r3 s0
    linarith

end

/-! ### The rim -/

/-- PART B4.3. In a CAT(1) sphere the points near a point at distance `π / 2` from `o`, and closer
to `o`, are served, with one rate. -/
theorem rimIsServed (HC : ChartOfCone) (m : ℕ) : RimIsServed m := by
  induction m with
  | zero =>
    intro Y _ _ _ hY o z hz
    obtain ⟨a, b, hab, h⟩ := hY
    have p0 := Real.pi_pos
    have k : dist z o = 0 ∨ dist z o = Real.pi := by
      rcases h z with h1 | h1 <;> rcases h o with h2 | h2 <;> rw [h1, h2]
      · exact Or.inl (dist_self a)
      · exact Or.inr hab
      · exact Or.inr ((dist_comm b a).trans hab)
      · exact Or.inl (dist_self b)
    exfalso
    rcases k with k | k <;> linarith
  | succ m ih =>
    intro Y _ _ hY hc o z hz
    obtain ⟨L, dL, R, dir, k1, k2, k3, k4, k5⟩ := hc z
    haveI := k1
    have p0 := Real.pi_pos
    have R0 := k5.pos
    have H : IsGoodCone sphLaw m z R dir := ⟨Or.inr ⟨rfl, hY⟩, k2, k3, k4, k5⟩
    have M := hY.hasLaw
    have d1 : (1 : ℝ) = 1 → dist z o < Real.pi := fun _ => by linarith
    obtain ⟨o₁, hB, t0, t1, t3⟩ := M.exists_inner R0 (by linarith) d1
    obtain ⟨ε₁, ε1, r, r0, -, e3, r1, h⟩ := H.exists_rate HC ih M t0 t1 t3
    obtain ⟨ε₂, ε2, tr⟩ := M.transfer hB t0 t1 d1 r0 r1
    refine ⟨ball z (min ε₁ ε₂), ball_mem_nhds z (lt_min ε1 ε2), r / 4, by linarith,
      fun x hx hl => ?_⟩
    obtain ⟨hx1, hx2⟩ := lt_min_iff.1 (mem_ball.1 hx)
    have hne : x ≠ z := fun h => by
      rw [h, hz] at hl
      exact lt_irrefl _ hl
    have hR : dist z x < R := by
      rw [dist_comm]
      linarith
    have k := H.compare M hB t0 t1 (by linarith) d1 hR
    rw [hz, Real.cos_pi_div_two, Real.sin_pi_div_two] at k
    have c0 : 0 < Real.cos (dist x o) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [dist_nonneg (x := x) (y := o)], hl⟩
    have s0 := Real.sin_nonneg_of_nonneg_of_le_pi dist_nonneg (hY.le_pi z x)
    have hθ : 0 < Real.cos (dist (dir x) (dir o₁)) := by
      by_contra hn
      linarith [mul_nonneg s0 (neg_nonneg.2 (not_lt.1 hn))]
    obtain ⟨g, hg, hs, w, -, -, hw⟩ := h x hx1 hne hθ
    exact ⟨g, hg, tr x hx2 g hw.speed hs⟩

end SmoothCAT
