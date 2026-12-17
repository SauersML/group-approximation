import GroupApproximation.SmoothCAT.ConeChart

/-!
# Local isometries of a metric of lengths

* `IsHyperbolic.ball`: balls in a CAT(-1) space are CAT(-1), because they are convex.
* `IsNearChainMetric.exists_isometry`: let `Φ` map a neighbourhood of `x` to a neighbourhood of `x'`,
  with inverse `Ψ`, such that both preserve the cells and the distances in the cells. Then `Φ` maps small
  balls around `x` isometrically onto balls around `x'`, for the metric of lengths.
* `IsNearChainMetric.isHyperbolic_ball`: so small balls around `x` are CAT(-1) if those around `x'` are.
-/

namespace SmoothCAT

/-! ### Balls and isometries -/

theorem IsHyperbolic.dist_lt {X : Type*} [MetricSpace X] (h : IsHyperbolic X) {c x y p : X} {r : ℝ}
    (hx : dist x c < r) (hy : dist y c < r) (hp : Between x p y) : dist p c < r := by
  have r0 : 0 < r := dist_nonneg.trans_lt hx
  have k := h.stewart x y p c hp
  have e : dist x p + dist p y = dist x y := hp
  have a0 : 0 ≤ dist x p := dist_nonneg
  have b0 : 0 ≤ dist p y := dist_nonneg
  rcases (dist_nonneg : 0 ≤ dist x y).eq_or_lt with l0 | l0
  · have z : dist x p = 0 := by linarith
    rw [← dist_eq_zero.1 z]
    exact hx
  · by_contra hn
    push Not at hn
    have cr : ∀ {t : ℝ}, 0 ≤ t → t < r → Real.cosh t < Real.cosh r := fun {t} h0 h1 =>
      Real.cosh_lt_cosh.2 (by rwa [abs_of_nonneg h0, abs_of_pos r0])
    have c1 := cr dist_nonneg hx
    have c2 := cr dist_nonneg hy
    have c3 : Real.cosh r ≤ Real.cosh (dist p c) :=
      Real.cosh_le_cosh.2 (by rwa [abs_of_pos r0, abs_of_nonneg dist_nonneg])
    have sa := Real.sinh_nonneg_iff.2 a0
    have sb := Real.sinh_nonneg_iff.2 b0
    have sl := Real.sinh_pos_iff.2 l0
    have ca := Real.one_le_cosh (dist x p)
    have cb := Real.one_le_cosh (dist p y)
    have cr0 := Real.cosh_pos r
    have s1 : Real.sinh (dist x p) + Real.sinh (dist p y) ≤ Real.sinh (dist x y) := by
      rw [← e, Real.sinh_add]
      have t1 := mul_le_mul_of_nonneg_left cb sa
      have t2 := mul_le_mul_of_nonneg_right ca sb
      linarith
    have m1 := mul_le_mul_of_nonneg_right c3 sl.le
    have m2 := mul_le_mul_of_nonneg_left c1.le sb
    have m3 := mul_le_mul_of_nonneg_left c2.le sa
    have m4 := mul_le_mul_of_nonneg_left s1 cr0.le
    -- all inequalities are equalities, so both sines vanish
    have z1 : Real.sinh (dist p y) * (Real.cosh r - Real.cosh (dist x c)) ≤ 0 := by linarith
    have z2 : Real.sinh (dist x p) * (Real.cosh r - Real.cosh (dist y c)) ≤ 0 := by linarith
    have y1 : Real.sinh (dist p y) ≤ 0 := by
      by_contra hs
      push Not at hs
      exact absurd (mul_pos hs (sub_pos.2 c1)) (not_lt.2 z1)
    have y2 : Real.sinh (dist x p) ≤ 0 := by
      by_contra hs
      push Not at hs
      exact absurd (mul_pos hs (sub_pos.2 c2)) (not_lt.2 z2)
    have b1 : dist p y ≤ 0 := by
      by_contra hs
      push Not at hs
      exact absurd (Real.sinh_pos_iff.2 hs) (not_lt.2 y1)
    have a1 : dist x p ≤ 0 := by
      by_contra hs
      push Not at hs
      exact absurd (Real.sinh_pos_iff.2 hs) (not_lt.2 y2)
    linarith

/-- Balls in a CAT(-1) space are CAT(-1). -/
theorem IsHyperbolic.ball {X : Type*} [MetricSpace X] (h : IsHyperbolic X) (c : X) (r : ℝ) :
    IsHyperbolic (Metric.ball c r) where
  geodesic x y := by
    classical
    obtain ⟨γ, g0, g1, g2⟩ := h.geodesic x.1 y.1
    have hd : 0 ≤ dist x.1 y.1 := dist_nonneg
    have mem : ∀ s ∈ Set.Icc 0 (dist x.1 y.1), γ s ∈ Metric.ball c r := by
      intro s hs
      refine h.dist_lt x.2 y.2 ?_
      have e1 := g2 0 ⟨le_rfl, hd⟩ s hs
      have e2 := g2 s hs _ ⟨hd, le_rfl⟩
      rw [g0, zero_sub, abs_neg, abs_of_nonneg hs.1] at e1
      rw [g1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs.2)] at e2
      unfold Between
      rw [e1, e2]
      ring
    refine ⟨fun s => if hs : γ s ∈ Metric.ball c r then ⟨γ s, hs⟩ else x, ?_, ?_, ?_⟩
    · have k := mem 0 ⟨le_rfl, hd⟩
      refine (dif_pos k).trans (Subtype.ext g0)
    · have k := mem _ ⟨hd, le_rfl⟩
      exact (dif_pos k).trans (Subtype.ext g1)
    · intro s hs t ht
      have e1 : (if hs : γ s ∈ Metric.ball c r then (⟨γ s, hs⟩ : Metric.ball c r) else x) =
        ⟨γ s, mem s hs⟩ := dif_pos (mem s hs)
      have e2 : (if ht : γ t ∈ Metric.ball c r then (⟨γ t, ht⟩ : Metric.ball c r) else x) =
        ⟨γ t, mem t ht⟩ := dif_pos (mem t ht)
      show dist (if hs : γ s ∈ Metric.ball c r then (⟨γ s, hs⟩ : Metric.ball c r) else x)
        (if ht : γ t ∈ Metric.ball c r then (⟨γ t, ht⟩ : Metric.ball c r) else x) = |s - t|
      rw [e1, e2]
      exact g2 s hs t ht
  stewart x y p z hp := h.stewart x.1 y.1 p.1 z.1 hp

/-- A space with a distance preserving map onto a CAT(-1) space is CAT(-1). -/
theorem IsHyperbolic.of_surjective {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (h : IsHyperbolic X) (f : Y → X) (hf : ∀ u v, dist (f u) (f v) = dist u v)
    (hs : Function.Surjective f) : IsHyperbolic Y where
  geodesic x y := by
    choose g hg using hs
    have inj : ∀ {u v : Y}, f u = f v → u = v := fun {u v} e =>
      dist_eq_zero.1 (by rw [← hf, e, dist_self])
    obtain ⟨γ, g0, g1, g2⟩ := h.geodesic (f x) (f y)
    rw [hf] at g1 g2
    refine ⟨fun s => g (γ s), inj ?_, inj ?_, fun s h1 t h2 => ?_⟩
    · rw [hg, g0]
    · rw [hg, g1]
    · rw [← hf, hg, hg]
      exact g2 s h1 t h2
  stewart x y p z hp := by
    have k := h.stewart (f x) (f y) (f p) (f z) (by
      unfold Between
      rw [hf, hf, hf]
      exact hp)
    rwa [hf, hf, hf, hf, hf, hf] at k

/-! ### Maps that preserve the cells -/

section Local

variable {P : Type*} [d : MetricSpace P] {cell : P → P → Prop} {len : P → P → ℝ}

theorem IsNearChainMetric.dist_le (h : IsNearChainMetric d cell len) {x y : P} {a : ℝ}
    (k : Chain cell len x y a) : dist x y ≤ a := by
  induction k with
  | nil x => exact (dist_self x).le
  | cons h1 _ ih => exact (dist_triangle _ _ _).trans (add_le_add (h.le _ _ h1) ih)

/-- A map that preserves the cells near `x` maps short chains to chains. -/
theorem IsNearChainMetric.map_chain (h : IsNearChainMetric d cell len) {x : P} {R : ℝ} {Φ : P → P}
    (hΦ : ∀ u v, dist x u < R → dist x v < R → cell u v →
      cell (Φ u) (Φ v) ∧ len (Φ u) (Φ v) = len u v) {u v : P} {a : ℝ}
    (k : Chain cell len u v a) : dist x u + a < R → Chain cell len (Φ u) (Φ v) a := by
  induction k with
  | nil u => exact fun _ => Chain.nil _
  | @cons u w v a c1 k1 ih =>
    intro lt
    have n1 := h.le _ _ c1
    have n2 : 0 ≤ dist u w := dist_nonneg
    have n3 := dist_triangle x u w
    have n4 : 0 ≤ a := dist_nonneg.trans (h.dist_le k1)
    obtain ⟨e1, e2⟩ := hΦ u w (by linarith) (by linarith) c1
    rw [← e2]
    exact Chain.cons e1 (ih (by linarith))

theorem IsNearChainMetric.dist_map_le (h : IsNearChainMetric d cell len) {x : P} {R : ℝ}
    (R1 : R ≤ 1) {Φ : P → P} (hΦ : ∀ u v, dist x u < R → dist x v < R → cell u v →
      cell (Φ u) (Φ v) ∧ len (Φ u) (Φ v) = len u v) {u v : P} (hu : dist x u < R / 3)
    (hv : dist x v < R / 3) : dist (Φ u) (Φ v) ≤ dist u v := by
  have x0 := dist_nonneg (x := x) (y := u)
  have uv : dist u v < 2 * (R / 3) := by
    have t := dist_triangle u x v
    rw [dist_comm u x] at t
    linarith
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨b, hb, k⟩ := h.chain u v (by linarith [Real.pi_gt_three]) (min a (2 * (R / 3)))
    (lt_min ha uv)
  have b1 := hb.trans_le (min_le_right _ _)
  exact (h.dist_le (h.map_chain hΦ k (by linarith))).trans (hb.le.trans (min_le_left _ _))

/-- A map that preserves the cells near `x`, with an inverse that preserves the cells near `x'`, maps small
balls around `x` onto balls around `x'` and preserves the distances. -/
theorem IsNearChainMetric.exists_isometry (h : IsNearChainMetric d cell len) {x x' : P} {R r : ℝ}
    (R1 : R ≤ 1) (hr0 : 0 < r) (hr : r ≤ R / 3) {Φ Ψ : P → P}
    (hΦ : ∀ u v, dist x u < R → dist x v < R → cell u v →
      cell (Φ u) (Φ v) ∧ len (Φ u) (Φ v) = len u v)
    (hΨ : ∀ u v, dist x' u < R → dist x' v < R → cell u v →
      cell (Ψ u) (Ψ v) ∧ len (Ψ u) (Ψ v) = len u v)
    (e1 : Φ x = x') (e2 : Ψ x' = x) (e3 : ∀ u, dist x u < R → Ψ (Φ u) = u)
    (e4 : ∀ u, dist x' u < R → Φ (Ψ u) = u) :
    ∃ f : Metric.ball x r → Metric.ball x' r, (∀ u v, dist (f u) (f v) = dist u v) ∧
      Function.Surjective f := by
  have R3 : 0 < R / 3 := hr0.trans_le hr
  have lt : ∀ {t : ℝ}, t < r → t < R := fun ht => by linarith
  have m1 : ∀ u, dist x u < r → dist x' (Φ u) < r := fun u hu => by
    have k := h.dist_map_le R1 hΦ (u := x) (v := u) (by rwa [dist_self]) (hu.trans_le hr)
    rw [e1] at k
    exact k.trans_lt hu
  have m2 : ∀ u, dist x' u < r → dist x (Ψ u) < r := fun u hu => by
    have k := h.dist_map_le R1 hΨ (u := x') (v := u) (by rwa [dist_self]) (hu.trans_le hr)
    rw [e2] at k
    exact k.trans_lt hu
  have b : ∀ {c : P} (u : Metric.ball c r), dist c u.1 < r := fun {c} u => by
    rw [dist_comm]
    exact u.2
  refine ⟨fun u => ⟨Φ u.1, by
    rw [Metric.mem_ball, dist_comm]
    exact m1 _ (b u)⟩, fun u v => ?_, fun v => ?_⟩
  · show dist (Φ u.1) (Φ v.1) = dist u.1 v.1
    refine le_antisymm (h.dist_map_le R1 hΦ ((b u).trans_le hr) ((b v).trans_le hr)) ?_
    have k := h.dist_map_le R1 hΨ ((m1 _ (b u)).trans_le hr) ((m1 _ (b v)).trans_le hr)
    rwa [e3 _ (lt (b u)), e3 _ (lt (b v))] at k
  · refine ⟨⟨Ψ v.1, ?_⟩, Subtype.ext (e4 _ (lt (b v)))⟩
    rw [Metric.mem_ball, dist_comm]
    exact m2 _ (b v)

/-- Small balls around `x` are CAT(-1) if those around `x'` are, if a neighbourhood of `x` has the same
cells as a neighbourhood of `x'`. -/
theorem IsNearChainMetric.isHyperbolic_ball (h : IsNearChainMetric d cell len) {x x' : P} {R r : ℝ}
    (R1 : R ≤ 1) (hr0 : 0 < r) (hr : r ≤ R / 3) {Φ Ψ : P → P}
    (hΦ : ∀ u v, dist x u < R → dist x v < R → cell u v →
      cell (Φ u) (Φ v) ∧ len (Φ u) (Φ v) = len u v)
    (hΨ : ∀ u v, dist x' u < R → dist x' v < R → cell u v →
      cell (Ψ u) (Ψ v) ∧ len (Ψ u) (Ψ v) = len u v)
    (e1 : Φ x = x') (e2 : Ψ x' = x) (e3 : ∀ u, dist x u < R → Ψ (Φ u) = u)
    (e4 : ∀ u, dist x' u < R → Φ (Ψ u) = u) (hX : IsHyperbolic (Metric.ball x' r)) :
    IsHyperbolic (Metric.ball x r) := by
  obtain ⟨f, f1, f2⟩ := h.exists_isometry R1 hr0 hr hΦ hΨ e1 e2 e3 e4
  exact hX.of_surjective f f1 f2

end Local

end SmoothCAT
