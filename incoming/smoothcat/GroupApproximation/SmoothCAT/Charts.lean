import GroupApproximation.SmoothCAT.ConicParts
import GroupApproximation.SmoothCAT.Divide

/-!
# Charts of a conic space

A CHART of a conic space `Y` of dimension `m` is an open set `U` with coordinates `v` in a normed space `V` and `pr`
in a conic CAT(1) sphere `Λ` of dimension `k < m`. It maps segments to segments of `Λ`, and each cone chart of `Λ` at
`pr y` gives a cone chart of `Y` at `y`, whose radius is smaller by a fixed factor. The translations of `V` are
motions of `U` (`IsChart.exists_shift`).

If `Y` is a cone near `y₀`, over the link `L`, then near each other point the distance from `y₀` and the direction
in `L` are a chart, with `V = ℝ` and `Λ = L` (`ChartOfCone`). A chart of `Y` with values in `Λ` and a chart of `Λ`
have a composition, which is a chart of `Y` (`IsChart.comp`).

A point is CRITICAL if no motion decreases the distance from `o` at a positive rate. `CriticalIsolated` says that
critical points are isolated. It follows from `RimIsServed`: in a CAT(1) sphere the points near a point at distance
`π / 2` from `o`, and closer to `o`, are not critical, with a uniform rate.
-/

open Set Metric Filter Topology

namespace SmoothCAT

/-! ### Cone charts with their radius -/

/-- The ball of radius `R` around `z` is a cone over a conic CAT(1) sphere of dimension `m - 1`. For `m = 0` there
is no condition. -/
def HasCone : ℕ → (ℝ → ℝ → ℝ → ℝ) → {Y : Type} → [MetricSpace Y] → Y → ℝ → Prop
  | 0, _, _, _, _, _ => True
  | m + 1, D, Y, _, z, R => ∃ (L : Type) (_ : MetricSpace L) (dir : Y → L),
      CompactSpace L ∧ IsSpherical L ∧ IsConic m sphLaw L ∧
      Nonempty (L ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ∧ IsConeAt D z R dir

theorem IsConic.hasCone {m : ℕ} {D : ℝ → ℝ → ℝ → ℝ} {Y : Type} [MetricSpace Y] (h : IsConic (m + 1) D Y)
    (z : Y) : ∃ R > 0, HasCone (m + 1) D z R := by
  obtain ⟨L, dL, R, dir, k1, k2, k3, k4, k5⟩ := h z
  exact ⟨R, k5.pos, L, dL, dir, k1, k2, k3, k4, k5⟩

theorem IsConeAt.mono {Y L : Type*} [MetricSpace Y] [MetricSpace L] {D : ℝ → ℝ → ℝ → ℝ} {z : Y} {R R' : ℝ}
    {dir : Y → L} (h : IsConeAt D z R dir) (R0 : 0 < R') (hR : R' ≤ R) : IsConeAt D z R' dir where
  pos := R0
  dist_eq u v hu hv := h.dist_eq u v (hu.trans_le hR) (hv.trans_le hR)
  point ξ t t0 t1 := h.point ξ t t0 (t1.trans_le hR)

theorem HasCone.mono {m : ℕ} {D : ℝ → ℝ → ℝ → ℝ} {Y : Type} [MetricSpace Y] {z : Y} {R R' : ℝ}
    (h : HasCone m D z R) (R0 : 0 < R') (hR : R' ≤ R) : HasCone m D z R' := by
  cases m with
  | zero => exact trivial
  | succ m =>
    obtain ⟨L, dL, dir, k1, k2, k3, k4, k5⟩ := h
    exact ⟨L, dL, dir, k1, k2, k3, k4, k5.mono R0 hR⟩

/-! ### Charts -/

/-- A chart with coordinates `v` in `V` and `pr` in the conic sphere `Λ` of dimension `k`. -/
structure IsChart (D : ℝ → ℝ → ℝ → ℝ) (m k : ℕ) {Y V Λ : Type} [MetricSpace Y] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [MetricSpace Λ] (U : Set Y) (v : Y → V) (pr : Y → Λ) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  compact : CompactSpace Λ
  spherical : IsSpherical Λ
  conic : IsConic k sphLaw Λ
  round : Nonempty (Λ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
  isOpen : IsOpen U
  convex : ∀ y ∈ U, ∀ q ∈ U, ∀ p, Between y p q → p ∈ U
  image : IsOpen ((fun y => (v y, pr y)) '' U)
  v_le : ∀ y ∈ U, ∀ q ∈ U, ‖v y - v q‖ ≤ C * dist y q
  pr_le : ∀ y ∈ U, ∀ q ∈ U, dist (pr y) (pr q) ≤ C * dist y q
  le : ∀ y ∈ U, ∀ q ∈ U, dist y q ≤ C * (‖v y - v q‖ + dist (pr y) (pr q))
  lt_pi : ∀ y ∈ U, ∀ q ∈ U, dist (pr y) (pr q) < Real.pi
  between : ∀ y ∈ U, ∀ q ∈ U, ∀ p, Between y p q → Between (pr y) (pr p) (pr q)
  /-- The way in `Λ` is made at a speed that is constant up to the factor `C`. -/
  even : ∀ y ∈ U, ∀ q ∈ U, ∀ p, Between y p q →
    dist y p * dist (pr y) (pr q) ≤ C * (dist (pr y) (pr p) * dist y q)
  cone : ∀ y ∈ U, ∀ r, 0 < r → r ≤ 1 → HasCone k sphLaw (pr y) r → HasCone m D y (r / C)

section

variable {D : ℝ → ℝ → ℝ → ℝ} {m n k : ℕ} {Y V V' Λ Ω : Type} [MetricSpace Y] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [MetricSpace Λ] [MetricSpace Ω]
  {U : Set Y} {v : Y → V} {pr : Y → Λ} {C : ℝ} {U' : Set Λ} {v' : Λ → V'} {pr' : Λ → Ω} {C' : ℝ}

theorem IsChart.continuousOn_pr (h : IsChart D m k U v pr C) : ContinuousOn pr U := by
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal C) fun y hy q hq => ?_).continuousOn
  exact (h.pr_le y hy q hq).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) dist_nonneg)

/-- The composition of a chart of `Y` with a chart of `Λ`. -/
theorem IsChart.comp (h : IsChart D m n U v pr C) (h' : IsChart sphLaw n k U' v' pr' C') :
    IsChart D m k (U ∩ pr ⁻¹' U') (fun y => (v y, v' (pr y))) (fun y => pr' (pr y)) (2 * C * C') := by
  have c1 := h.one_le
  have c2 := h'.one_le
  have p1 : 0 < C := one_pos.trans_le c1
  have p2 : 0 < C' := one_pos.trans_le c2
  have up : ∀ t : ℝ, 0 ≤ t → C * t ≤ C * t * C' := fun t t0 =>
    le_mul_of_one_le_right (mul_nonneg p1.le t0) c2
  have pos : ∀ t : ℝ, 0 ≤ t → 0 ≤ C * t * C' := fun t t0 => mul_nonneg (mul_nonneg p1.le t0) p2.le
  refine
    { one_le := ?_
      compact := h'.compact
      spherical := h'.spherical
      conic := h'.conic
      round := h'.round
      isOpen := h.continuousOn_pr.isOpen_inter_preimage h.isOpen h'.isOpen
      convex := fun y hy q hq p hp => ⟨h.convex y hy.1 q hq.1 p hp,
        h'.convex _ hy.2 _ hq.2 _ (h.between y hy.1 q hq.1 p hp)⟩
      image := ?_
      v_le := fun y hy q hq => ?_
      pr_le := fun y hy q hq => ?_
      le := fun y hy q hq => ?_
      lt_pi := fun y hy q hq => h'.lt_pi _ hy.2 _ hq.2
      between := fun y hy q hq p hp => h'.between _ hy.2 _ hq.2 _ (h.between y hy.1 q hq.1 p hp)
      even := fun y hy q hq p hp => ?_
      cone := fun y hy r r0 r1 hr => ?_ }
  · have k1 := up 1 zero_le_one
    linarith
  · -- the image is open
    rw [Metric.isOpen_iff]
    rintro _ ⟨y₀, ⟨y1, y2⟩, rfl⟩
    obtain ⟨ε', e0', s'⟩ := Metric.isOpen_iff.1 h'.image _ ⟨pr y₀, y2, rfl⟩
    obtain ⟨ε, e0, s⟩ := Metric.isOpen_iff.1 h.image _ ⟨y₀, y1, rfl⟩
    obtain ⟨η, hη⟩ : ∃ η, η = ε / (2 * C') := ⟨_, rfl⟩
    have η1 : η * (2 * C') = ε := by
      rw [hη]
      exact div_mul_cancel₀ ε (by linarith : 0 < 2 * C').ne'
    have η0 : 0 < η := by
      rw [hη]
      exact div_pos e0 (by linarith)
    have η2 : η ≤ ε := by
      rw [← η1]
      exact le_mul_of_one_le_right η0.le (by linarith)
    refine ⟨min ε' η, lt_min e0' η0, ?_⟩
    rintro ⟨⟨a, b⟩, w⟩ hq
    have hq' := mem_ball.1 hq
    rw [Prod.dist_eq, Prod.dist_eq] at hq'
    obtain ⟨h12, h3⟩ := max_lt_iff.1 hq'
    obtain ⟨h1, h2⟩ := max_lt_iff.1 h12
    have a1 : dist a (v y₀) < min ε' η := h1
    have b1 : dist b (v' (pr y₀)) < min ε' η := h2
    have w1 : dist w (pr' (pr y₀)) < min ε' η := h3
    have m1 : (b, w) ∈ ball (v' (pr y₀), pr' (pr y₀)) ε' := by
      rw [mem_ball, Prod.dist_eq]
      exact max_lt (b1.trans_le (min_le_left _ _)) (w1.trans_le (min_le_left _ _))
    obtain ⟨l, l1, l2⟩ := s' m1
    obtain ⟨e1, e2⟩ := Prod.mk.inj l2
    have k1 := h'.le l l1 (pr y₀) y2
    rw [e1, e2, ← dist_eq_norm] at k1
    have k2 := mul_lt_mul_of_pos_left (add_lt_add (b1.trans_le (min_le_right _ _))
      (w1.trans_le (min_le_right _ _))) p2
    have k3 : dist l (pr y₀) < ε := by linarith
    have m2 : (a, l) ∈ ball (v y₀, pr y₀) ε := by
      rw [mem_ball, Prod.dist_eq]
      exact max_lt ((a1.trans_le (min_le_right _ _)).trans_le η2) k3
    obtain ⟨y, y3, y4⟩ := s m2
    obtain ⟨f1, f2⟩ := Prod.mk.inj y4
    refine ⟨y, ⟨y3, ?_⟩, ?_⟩
    · show pr y ∈ U'
      rw [f2]
      exact l1
    · show ((v y, v' (pr y)), pr' (pr y)) = ((a, b), w)
      rw [f1, f2, e1, e2]
  · have k1 := h.v_le y hy.1 q hq.1
    have k2 := h'.v_le _ hy.2 _ hq.2
    have k3 := mul_le_mul_of_nonneg_left (h.pr_le y hy.1 q hq.1) p2.le
    have k4 := up (dist y q) dist_nonneg
    have k5 := pos (dist y q) dist_nonneg
    show ‖(v y, v' (pr y)) - (v q, v' (pr q))‖ ≤ 2 * C * C' * dist y q
    rw [Prod.mk_sub_mk, Prod.norm_mk]
    exact max_le (by linarith) (by linarith)
  · have k2 := h'.pr_le _ hy.2 _ hq.2
    have k3 := mul_le_mul_of_nonneg_left (h.pr_le y hy.1 q hq.1) p2.le
    have k5 := pos (dist y q) dist_nonneg
    linarith
  · show dist y q ≤ 2 * C * C' * (‖(v y, v' (pr y)) - (v q, v' (pr q))‖ + dist (pr' (pr y)) (pr' (pr q)))
    have k1 := h.le y hy.1 q hq.1
    have k2 := h'.le _ hy.2 _ hq.2
    obtain ⟨N, hN⟩ : ∃ N, N = ‖(v y, v' (pr y)) - (v q, v' (pr q))‖ := ⟨_, rfl⟩
    have n1 : ‖v y - v q‖ ≤ N := by
      rw [hN, Prod.mk_sub_mk, Prod.norm_mk]
      exact le_max_left _ _
    have n2 : ‖v' (pr y) - v' (pr q)‖ ≤ N := by
      rw [hN, Prod.mk_sub_mk, Prod.norm_mk]
      exact le_max_right _ _
    have n0 : 0 ≤ N := (norm_nonneg _).trans n1
    rw [← hN]
    have k3 := mul_le_mul_of_nonneg_left n2 p2.le
    have k4 : ‖v y - v q‖ + dist (pr y) (pr q) ≤ N + C' * (N + dist (pr' (pr y)) (pr' (pr q))) := by linarith
    have k5 := mul_le_mul_of_nonneg_left k4 p1.le
    have k6 := up N n0
    have k7 := pos (dist (pr' (pr y)) (pr' (pr q))) dist_nonneg
    linarith
  · -- the speed in the second chart
    have k1 := h.even y hy.1 q hq.1 p hp
    have k2 := h'.even _ hy.2 _ hq.2 _ (h.between y hy.1 q hq.1 p hp)
    have k0 : 0 ≤ C * (dist (pr' (pr y)) (pr' (pr p)) * dist y q) * C' :=
      pos _ (mul_nonneg dist_nonneg dist_nonneg)
    rcases (dist_nonneg : 0 ≤ dist (pr y) (pr q)).eq_or_lt with h0 | h0
    · have e : pr y = pr q := dist_eq_zero.1 h0.symm
      rw [← e, dist_self, mul_zero]
      linarith
    · have k3 := mul_le_mul_of_nonneg_right k1 (dist_nonneg : 0 ≤ dist (pr' (pr y)) (pr' (pr q)))
      have k4 := mul_le_mul_of_nonneg_left k2 (mul_nonneg p1.le (dist_nonneg : 0 ≤ dist y q))
      have k5 : dist y p * dist (pr' (pr y)) (pr' (pr q)) * dist (pr y) (pr q) ≤
          C * (dist (pr' (pr y)) (pr' (pr p)) * dist y q) * C' * dist (pr y) (pr q) := by linarith
      have k6 := le_of_mul_le_mul_right k5 h0
      linarith
  · have q1 : 0 < r / C' := div_pos r0 p2
    have q2 : r / C' ≤ 1 := (div_le_one p2).2 (r1.trans c2)
    have k1 := h.cone y hy.1 (r / C') q1 q2 (h'.cone _ hy.2 r r0 r1 hr)
    have q3 : 0 < r / C' / C := div_pos q1 p1
    have e : r / (2 * C * C') = r / C' / C / 2 := by ring
    rw [e]
    exact k1.mono (half_pos q3) (half_le_self q3.le)

/-! ### Translations -/

/-- Near `x` the motion `g` is the translation by the vector `u` of the chart, and its speed is at most 1. -/
def IsShift (U : Set Y) (v : Y → V) (pr : Y → Λ) (u : V) (g : ℝ → Y → Y) (x : Y) : Prop :=
  ∃ η > 0, ∀ᶠ y in 𝓝 x, ∀ s, 0 ≤ s → s ≤ η →
    g s y ∈ U ∧ v (g s y) = v y + s • u ∧ pr (g s y) = pr y ∧ dist (g s y) y ≤ s

/-- The translation by a small vector is a motion. -/
theorem IsChart.exists_shift (h : IsChart D m k U v pr C) {u : V} (hu : C * ‖u‖ ≤ 1) :
    ∃ g : ℝ → Y → Y, ∀ x ∈ U, IsShift U v pr u g x := by
  have p1 : 0 < C := one_pos.trans_le h.one_le
  have ex : ∀ (s : ℝ) (y : Y), ∃ q, (∃ q' ∈ U, v q' = v y + s • u ∧ pr q' = pr y) →
      q ∈ U ∧ v q = v y + s • u ∧ pr q = pr y := fun s y => by
    by_cases hq : ∃ q' ∈ U, v q' = v y + s • u ∧ pr q' = pr y
    · obtain ⟨q, k⟩ := hq
      exact ⟨q, fun _ => k⟩
    · exact ⟨y, fun k => absurd k hq⟩
  choose g hg using ex
  refine ⟨g, fun x hx => ?_⟩
  obtain ⟨ε, e0, s⟩ := Metric.isOpen_iff.1 h.image _ ⟨x, hx, rfl⟩
  have d0 : 0 < ε / 2 / C := div_pos (half_pos e0) p1
  have nU : ∀ᶠ y in 𝓝 x, y ∈ U := h.isOpen.mem_nhds hx
  have near : ∀ᶠ y in 𝓝 x, y ∈ U ∧ dist y x < ε / 2 / C := nU.and (ball_mem_nhds x d0)
  refine ⟨ε / 2, half_pos e0, near.mono fun y hy t t0 t1 => ?_⟩
  have k1 : C * dist y x < ε / 2 := by
    have := (lt_div_iff₀ p1).1 hy.2
    linarith
  have k2 : ‖t • u‖ ≤ t := by
    rw [norm_smul, Real.norm_of_nonneg t0]
    have : ‖u‖ ≤ 1 := (le_mul_of_one_le_left (norm_nonneg u) h.one_le).trans hu
    exact mul_le_of_le_one_right t0 this
  have mem : (v y + t • u, pr y) ∈ ball (v x, pr x) ε := by
    rw [mem_ball, Prod.dist_eq]
    refine max_lt ?_ ?_
    · show dist (v y + t • u) (v x) < ε
      have e : v y + t • u - v x = (v y - v x) + t • u := by abel
      rw [dist_eq_norm, e]
      have k3 := norm_add_le (v y - v x) (t • u)
      have k4 := h.v_le y hy.1 x hx
      linarith
    · have k4 := h.pr_le y hy.1 x hx
      show dist (pr y) (pr x) < ε
      linarith
  obtain ⟨q', q1, q2⟩ := s mem
  obtain ⟨f1, f2⟩ := Prod.mk.inj q2
  obtain ⟨g1, g2, g3⟩ := hg t y ⟨q', q1, f1, f2⟩
  refine ⟨g1, g2, g3, ?_⟩
  have k5 := h.le (g t y) g1 y hy.1
  rw [g2, g3, dist_self, add_zero, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t0] at k5
  have k6 := mul_le_mul_of_nonneg_left hu t0
  linarith

end

/-- The translations of the charts of a conic space of dimension `m`, for charts with values in spheres of dimension
less than `n`. For `n = m` these are all charts. -/
def Translations (m n : ℕ) (D : ℝ → ℝ → ℝ → ℝ) (Y : Type) [MetricSpace Y] (x : Y) : Set (ℝ → Y → Y) :=
  {g | ∃ (k : ℕ) (V Λ : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : MetricSpace Λ) (U : Set Y)
    (v : Y → V) (pr : Y → Λ) (C : ℝ) (u : V), k < n ∧ IsChart D m k U v pr C ∧ x ∈ U ∧ IsShift U v pr u g x}

theorem isMoves_translations (m n : ℕ) (D : ℝ → ℝ → ℝ → ℝ) (Y : Type) [MetricSpace Y] :
    IsMoves (Translations m n D Y) where
  speed := by
    rintro x g ⟨k, V, Λ, i1, i2, i3, U, v, pr, C, u, hk, hU, hx, η, η0, h⟩
    exact ⟨η, η0, h.mono fun y hy s s0 s1 => (hy s s0 s1).2.2.2⟩
  near := by
    rintro x g ⟨k, V, Λ, i1, i2, i3, U, v, pr, C, u, hk, hU, hx, η, η0, h⟩
    filter_upwards [hU.isOpen.mem_nhds hx, eventually_eventually_nhds.2 h] with y y1 y2
    exact ⟨k, V, Λ, i1, i2, i3, U, v, pr, C, u, hk, hU, y1, η, η0, y2⟩

theorem translations_mono {m n n' : ℕ} (hn : n ≤ n') (D : ℝ → ℝ → ℝ → ℝ) (Y : Type) [MetricSpace Y] (x : Y) :
    Translations m n D Y x ⊆ Translations m n' D Y x := by
  rintro g ⟨k, V, Λ, i1, i2, i3, U, v, pr, C, u, hk, h⟩
  exact ⟨k, V, Λ, i1, i2, i3, U, v, pr, C, u, hk.trans_le hn, h⟩

/-! ### The parts -/

/-- PART B5.4. If `Y` is a cone near `y₀`, over the link `L`, then a cone chart of `L` at the direction of `y` gives
a cone chart of `Y` at `y`. Its radius is smaller by a factor that is the same for all `y` whose distance from `y₀`
is between two bounds. -/
def ConeOfPoint : Prop :=
  ∀ (n : ℕ) (D : ℝ → ℝ → ℝ → ℝ) (Y L : Type) [MetricSpace Y] [MetricSpace L] [ProperSpace Y] [CompactSpace L],
    IsCurved D Y → IsSpherical L → IsConic n sphLaw L →
    Nonempty (L ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
    ∀ (y₀ : Y) (R : ℝ) (dir : Y → L), IsConeAt D y₀ R dir → ∀ a b, 0 < a → b < R → ∃ C : ℝ, 1 ≤ C ∧
      ∀ y, a ≤ dist y₀ y → dist y₀ y ≤ b → ∀ r, 0 < r → r ≤ 1 →
        HasCone n sphLaw (dir y) r → HasCone (n + 1) D y (r / C)

/-- PART B4.1. The distance from the apex and the direction are a chart of a cone. -/
def ChartOfCone : Prop :=
  ∀ (n : ℕ) (D : ℝ → ℝ → ℝ → ℝ) (Y L : Type) [MetricSpace Y] [MetricSpace L] [ProperSpace Y] [CompactSpace L],
    IsCurved D Y → IsSpherical L → IsConic n sphLaw L →
    Nonempty (L ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
    ∀ (y₀ : Y) (R : ℝ) (dir : Y → L), IsConeAt D y₀ R dir → ∀ x, x ≠ y₀ → dist y₀ x < R →
      ∃ (U : Set Y) (C : ℝ), x ∈ U ∧ U ⊆ ball y₀ R ∧ IsChart D (n + 1) n U (fun y => dist y₀ y) dir C

/-- PART B4.3. In a CAT(1) sphere the points near a point at distance `π / 2` from `o`, and closer to `o`, are not
critical, with a uniform rate. -/
def RimIsServed (m : ℕ) : Prop :=
  ∀ (Y : Type) [MetricSpace Y] [CompactSpace Y], IsSpherical Y → IsConic m sphLaw Y →
    ∀ o z : Y, dist z o = Real.pi / 2 → ∃ W ∈ 𝓝 z, ∃ r > 0, ∀ x ∈ W, dist x o < Real.pi / 2 →
      ∃ g ∈ Translations m m sphLaw Y x, Serves g x r fun y => dist y o

/-- PART B4.4. Critical points are isolated. -/
def CriticalIsolated (m : ℕ) : Prop :=
  ∀ (D : ℝ → ℝ → ℝ → ℝ) (Y : Type) [MetricSpace Y] [ProperSpace Y], IsCurved D Y → IsConic m D Y →
    ∀ o z : Y, (D = sphLaw → dist z o < Real.pi / 2) → ∃ W ∈ 𝓝 z, ∀ x ∈ W, x ≠ z →
      ∃ g ∈ Translations m m D Y x, ∃ r > 0, Serves g x r fun y => dist y o

/-- PART B7 and B9. The steps near a point that is served by a translation, by induction on `n`. All radii are less
than `R`, and `c s x` is the point of the segment from `x` to `o` at the distance `s` from `x`. -/
def TranslationsAreEasy (m n : ℕ) : Prop :=
  ∀ (D : ℝ → ℝ → ℝ → ℝ) (Y : Type) [MetricSpace Y] [ProperSpace Y], IsCurved D Y → IsConic m D Y →
    ∀ (o : Y) (R : ℝ) (c : ℝ → Y → Y), (D = sphLaw → R < Real.pi / 2) → IsRadial o R c →
    ∀ z : Y, z ≠ o → dist z o < R → ∀ g ∈ Translations m n D Y z, ∀ N ∈ 𝓝 z, ∀ δ κ Λ : ℝ, 0 < δ → 0 < κ →
      0 < Λ → ∃ W, IsOpen W ∧ z ∈ W ∧ IsEasy o R c δ κ Λ g N W

end SmoothCAT
