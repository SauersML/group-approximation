import GroupApproximation.SmoothCAT.LocalConvexity
import GroupApproximation.SmoothCAT.Spherical

/-!
# The Euclidean cone without its apex

Let `L` be a metric space with distances at most `π`. The cone `OpenCone L` consists of the vectors
`(a, ξ)` of length `a > 0` in a direction `ξ` in `L`, with the metric of the law of cosines.

* `OpenCone.exists_div`: where `L` is CAT(1), the cone is CAT(0).
* `OpenCone.polar`: a point that divides a distance in the cone lies where it lies in the plane.
* `OpenCone.near`: such points depend continuously on the end points, if segments are unique.
* `smallTriangles_cone`: let `L` be compact and locally CAT(1), and let the segments of length less
  than `R ≤ π` be unique. Then the pairs of vectors with angle less than `R` satisfy
  `SmallTriangles`. So the theorems of `LocalConvexity.lean` apply to them.
-/

open Set Filter Real
open scoped Topology

namespace SmoothCAT

/-- Distances are at most `π`. -/
class CutOff (L : Type*) [MetricSpace L] : Prop where
  le_pi : ∀ x y : L, dist x y ≤ π

/-! ### The law of cosines -/

/-- The square of the third side of a triangle with the sides `a`, `b`, if `c` is the cosine of the
angle. -/
def coneSq (a b c : ℝ) : ℝ := a ^ 2 + b ^ 2 - 2 * a * b * c

theorem coneSq_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ 1) : 0 ≤ coneSq a b c := by
  have k := mul_nonneg (mul_nonneg ha hb) (sub_nonneg.2 hc)
  unfold coneSq
  linarith [sq_nonneg (a - b)]

theorem coneSq_mono {a b c c' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : c ≤ c') :
    coneSq a b c' ≤ coneSq a b c := by
  have k := mul_nonneg (mul_nonneg ha hb) (sub_nonneg.2 h)
  unfold coneSq
  linarith

theorem coneSq_comm (a b c : ℝ) : coneSq a b c = coneSq b a c := by
  unfold coneSq
  ring

/-- The triangle inequality in the plane. -/
theorem sqrt_coneSq_add (a b c α β : ℝ) :
    √(coneSq a c (cos (α + β))) ≤ √(coneSq a b (cos α)) + √(coneSq b c (cos β)) := by
  obtain ⟨X, hX⟩ : ∃ X, X = b - a * cos α := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = a * sin α := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = c * cos β - b := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = c * sin β := ⟨_, rfl⟩
  have e1 : coneSq a b (cos α) = X ^ 2 + Y ^ 2 := by
    unfold coneSq
    rw [hX, hY]
    linear_combination (-a ^ 2) * sin_sq_add_cos_sq α
  have e2 : coneSq b c (cos β) = Z ^ 2 + W ^ 2 := by
    unfold coneSq
    rw [hZ, hW]
    linear_combination (-c ^ 2) * sin_sq_add_cos_sq β
  have e3 : coneSq a c (cos (α + β)) = X ^ 2 + Y ^ 2 + (Z ^ 2 + W ^ 2) + 2 * (X * Z + Y * W) := by
    unfold coneSq
    rw [cos_add, hX, hY, hZ, hW]
    linear_combination (-a ^ 2) * sin_sq_add_cos_sq α - c ^ 2 * sin_sq_add_cos_sq β
  have p1 : 0 ≤ X ^ 2 + Y ^ 2 := by positivity
  have p2 : 0 ≤ Z ^ 2 + W ^ 2 := by positivity
  have cs : X * Z + Y * W ≤ √(X ^ 2 + Y ^ 2) * √(Z ^ 2 + W ^ 2) := by
    rw [← sqrt_mul p1]
    refine (le_abs_self _).trans (abs_le_sqrt ?_)
    linarith [sq_nonneg (X * W - Y * Z)]
  rw [e1, e2, e3, sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have s1 := sq_sqrt p1
  have s2 := sq_sqrt p2
  linarith

/-- The triangle inequality in the cone, in a sharp form. -/
theorem cone_triangle {a b c α β : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hα : α ≤ π)
    (hβ : β ≤ π) :
    √(coneSq a c (cos (min (α + β) π))) ≤ √(coneSq a b (cos α)) + √(coneSq b c (cos β)) := by
  rcases le_total (α + β) π with h | h
  · rw [min_eq_left h]
    exact sqrt_coneSq_add a b c α β
  · rw [min_eq_right h]
    have k := sqrt_coneSq_add a b c α (π - α)
    rw [add_sub_cancel] at k
    refine k.trans (add_le_add le_rfl (sqrt_le_sqrt (coneSq_mono hb hc ?_)))
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) hβ (by linarith)

/-! ### The metric of the cone -/

/-- The Euclidean cone over `L` without its apex. -/
@[ext]
structure OpenCone (L : Type*) where
  rad : ℝ
  pos : 0 < rad
  dir : L

namespace OpenCone

variable {L : Type*} [MetricSpace L] [CutOff L]

noncomputable instance : MetricSpace (OpenCone L) where
  dist u v := √(coneSq u.rad v.rad (cos (dist u.dir v.dir)))
  dist_self u := by
    have k : coneSq u.rad u.rad 1 = 0 := by
      unfold coneSq
      ring
    show √(coneSq u.rad u.rad (cos (dist u.dir u.dir))) = 0
    rw [dist_self, cos_zero, k, sqrt_zero]
  dist_comm u v := by
    show √(coneSq u.rad v.rad (cos (dist u.dir v.dir))) =
      √(coneSq v.rad u.rad (cos (dist v.dir u.dir)))
    rw [coneSq_comm, dist_comm]
  dist_triangle u v w := by
    show √(coneSq u.rad w.rad (cos (dist u.dir w.dir))) ≤
      √(coneSq u.rad v.rad (cos (dist u.dir v.dir))) +
        √(coneSq v.rad w.rad (cos (dist v.dir w.dir)))
    refine (sqrt_le_sqrt (coneSq_mono u.pos.le w.pos.le ?_)).trans
      (cone_triangle v.pos.le w.pos.le (CutOff.le_pi u.dir v.dir)
        (CutOff.le_pi v.dir w.dir))
    exact cos_le_cos_of_nonneg_of_le_pi dist_nonneg (min_le_right _ _)
      (le_min (dist_triangle _ _ _) (CutOff.le_pi _ _))
  eq_of_dist_eq_zero := by
    intro u v h
    have h : √(coneSq u.rad v.rad (cos (dist u.dir v.dir))) = 0 := h
    rw [sqrt_eq_zero (coneSq_nonneg u.pos.le v.pos.le (cos_le_one _))] at h
    unfold coneSq at h
    have p := mul_pos u.pos v.pos
    have c1 := cos_le_one (dist u.dir v.dir)
    have k := mul_nonneg p.le (sub_nonneg.2 c1)
    have r : u.rad = v.rad := by
      have : (u.rad - v.rad) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this)
    have c : cos (dist u.dir v.dir) = cos 0 := by
      have : u.rad * v.rad * (1 - cos (dist u.dir v.dir)) = 0 :=
        le_antisymm (by linarith [sq_nonneg (u.rad - v.rad)]) k
      have := (mul_eq_zero.1 this).resolve_left p.ne'
      rw [cos_zero]
      linarith
    have d := injOn_cos ⟨dist_nonneg, CutOff.le_pi u.dir v.dir⟩ ⟨le_rfl, pi_pos.le⟩ c
    exact OpenCone.ext r (dist_eq_zero.1 d)

theorem dist_def (u v : OpenCone L) :
    dist u v = √(coneSq u.rad v.rad (cos (dist u.dir v.dir))) := rfl

theorem sq_dist (u v : OpenCone L) :
    dist u v ^ 2 = u.rad ^ 2 + v.rad ^ 2 - 2 * u.rad * v.rad * cos (dist u.dir v.dir) :=
  sq_sqrt (coneSq_nonneg u.pos.le v.pos.le (cos_le_one _))

theorem abs_rad_sub_le (u v : OpenCone L) : |u.rad - v.rad| ≤ dist u v := by
  refine abs_le_of_sq_le_sq ?_ dist_nonneg
  have k := mul_nonneg (mul_pos u.pos v.pos).le (sub_nonneg.2 (cos_le_one (dist u.dir v.dir)))
  rw [sq_dist]
  linarith

/-- Convergence in the cone is convergence of the length and of the direction. -/
theorem tendsto_iff {ι : Type*} {l : Filter ι} {f : ι → OpenCone L} {u : OpenCone L} :
    Tendsto f l (𝓝 u) ↔ Tendsto (fun i => (f i).rad) l (𝓝 u.rad) ∧
      Tendsto (fun i => (f i).dir) l (𝓝 u.dir) := by
  constructor
  · intro h
    have h0 := tendsto_iff_dist_tendsto_zero.1 h
    have r : Tendsto (fun i => (f i).rad) l (𝓝 u.rad) := by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h0)
      rw [Real.dist_eq]
      exact abs_rad_sub_le (f i) u
    refine ⟨r, tendsto_iff_dist_tendsto_zero.2 ?_⟩
    have e : ∀ i, dist (f i).dir u.dir = arccos (((f i).rad ^ 2 + u.rad ^ 2 - dist (f i) u ^ 2) /
        (2 * (f i).rad * u.rad)) := by
      intro i
      have p1 := (f i).pos
      have p2 := u.pos
      have k : ((f i).rad ^ 2 + u.rad ^ 2 - dist (f i) u ^ 2) / (2 * (f i).rad * u.rad) =
          cos (dist (f i).dir u.dir) := by
        rw [sq_dist, div_eq_iff (by positivity)]
        ring
      rw [k, arccos_cos dist_nonneg (CutOff.le_pi _ _)]
    have lim : Tendsto (fun i => ((f i).rad ^ 2 + u.rad ^ 2 - dist (f i) u ^ 2) /
        (2 * (f i).rad * u.rad)) l
        (𝓝 ((u.rad ^ 2 + u.rad ^ 2 - 0 ^ 2) / (2 * u.rad * u.rad))) := by
      have p2 := u.pos
      exact (((r.pow 2).add tendsto_const_nhds).sub (h0.pow 2)).div
        ((r.const_mul 2).mul tendsto_const_nhds) (by positivity)
    have one : (u.rad ^ 2 + u.rad ^ 2 - 0 ^ 2) / (2 * u.rad * u.rad) = 1 := by
      have p2 := u.pos
      rw [div_eq_one_iff_eq (by positivity)]
      ring
    have k := (continuous_arccos.tendsto _).comp lim
    rw [one, arccos_one] at k
    exact k.congr fun i => (e i).symm
  · rintro ⟨r, d⟩
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    have d0 := tendsto_iff_dist_tendsto_zero.1 d
    have lim : Tendsto (fun i => √((f i).rad ^ 2 + u.rad ^ 2 -
        2 * (f i).rad * u.rad * cos (dist (f i).dir u.dir))) l
        (𝓝 √(u.rad ^ 2 + u.rad ^ 2 - 2 * u.rad * u.rad * cos 0)) :=
      (continuous_sqrt.tendsto _).comp (((r.pow 2).add tendsto_const_nhds).sub
        (((r.const_mul 2).mul tendsto_const_nhds).mul ((continuous_cos.tendsto _).comp d0)))
    have z : u.rad ^ 2 + u.rad ^ 2 - 2 * u.rad * u.rad * cos 0 = 0 := by
      rw [cos_zero]
      ring
    rw [z, sqrt_zero] at lim
    exact lim

theorem continuous_dir : Continuous (OpenCone.dir : OpenCone L → L) :=
  continuous_iff_continuousAt.2 fun u =>
    (tendsto_iff.1 (show Tendsto id (𝓝 u) (𝓝 u) from tendsto_id)).2

/-! ### Dividing a distance in the cone -/

theorem eq_of_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) : x = y :=
  (pow_left_inj₀ hx hy two_ne_zero).1 h

theorem eq_zero_of_sq_add_sq {x y : ℝ} (h : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 :=
  ⟨(pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith [sq_nonneg y]) (sq_nonneg x)),
    (pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith [sq_nonneg x]) (sq_nonneg y))⟩

theorem neg_one_lt_cos {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < π) : -1 < cos θ := by
  have k := cos_lt_cos_of_nonneg_of_le_pi h0 le_rfl h1
  rwa [cos_pi] at k

/-- The sum of two vectors with an angle less than `π` is not `0`. -/
theorem sum_pos {A B c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : 0 < A + B) (hc : -1 < c) :
    0 < A ^ 2 + B ^ 2 + 2 * A * B * c := by
  rcases eq_or_ne A B with e | e
  · have : 0 < B := by linarith
    have k := mul_pos (mul_pos this this) (by linarith : 0 < 1 + c)
    rw [e]
    linarith
  · have k1 : 0 < (A - B) ^ 2 := by
      have := sub_ne_zero.2 e
      positivity
    have k2 := mul_nonneg (mul_nonneg hA hB) (by linarith : 0 ≤ 1 + c)
    linarith

theorem combination_pos {t a b : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - t) * a + t * b := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h]
    linarith
  · have k1 := mul_nonneg (sub_nonneg.2 ht.2) ha.le
    have k2 := mul_pos h hb
    linarith

/-- **Where `L` is CAT(1), the cone is CAT(0).** -/
theorem exists_div {u v : OpenCone L} (hl : dist u.dir v.dir < π) {T : Set L}
    (H : ∀ s ∈ Icc 0 (dist u.dir v.dir), ∃ p, dist u.dir p = s ∧
      dist p v.dir = dist u.dir v.dir - s ∧ ∀ ω ∈ T,
        sin (dist u.dir v.dir - s) * cos (dist u.dir ω) + sin s * cos (dist v.dir ω) ≤
        sin (dist u.dir v.dir) * cos (dist p ω)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ m : OpenCone L, Divides t u m v ∧ ∀ w : OpenCone L, w.dir ∈ T →
      dist w m ^ 2 ≤ (1 - t) * dist w u ^ 2 + t * dist w v ^ 2 - t * (1 - t) * dist u v ^ 2 := by
  have t1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have A0 : 0 ≤ (1 - t) * u.rad := mul_nonneg t1 u.pos.le
  have B0 : 0 ≤ t * v.rad := mul_nonneg ht.1 v.pos.le
  obtain ⟨r, ζ, r0, e1, -, e2, e3, e4⟩ :=
    exists_add (T := T) CutOff.le_pi (fun _ => H) A0 B0
  have rpos : 0 < r := by
    have k := sum_pos A0 B0 (combination_pos ht u.pos v.pos) (neg_one_lt_cos dist_nonneg hl)
    rw [← e1] at k
    exact lt_of_le_of_ne r0 fun h => k.ne (by rw [← h, zero_pow two_ne_zero])
  refine ⟨⟨r, rpos, ζ⟩, ⟨?_, ?_⟩, fun w hw => ?_⟩
  · refine eq_of_sq dist_nonneg (mul_nonneg ht.1 dist_nonneg) ?_
    rw [mul_pow, sq_dist, sq_dist]
    dsimp only
    linear_combination e1 - 2 * u.rad * e2
  · refine eq_of_sq dist_nonneg (mul_nonneg t1 dist_nonneg) ?_
    rw [mul_pow, sq_dist, sq_dist]
    dsimp only
    rw [dist_comm ζ v.dir]
    linear_combination e1 - 2 * v.rad * e3
  · rw [sq_dist, sq_dist, sq_dist, sq_dist]
    dsimp only
    rw [dist_comm w.dir ζ, dist_comm w.dir u.dir, dist_comm w.dir v.dir]
    have k := mul_le_mul_of_nonneg_left (e4 w.dir hw) (mul_pos two_pos w.pos).le
    linear_combination e1 + k

/-- A point that divides a distance in the cone lies where it lies in the plane. -/
theorem polar {u m v : OpenCone L} {t : ℝ} (hl : dist u.dir v.dir < π) (hm : Divides t u m v) :
    Between u.dir m.dir v.dir ∧
      m.rad ^ 2 = ((1 - t) * u.rad) ^ 2 + (t * v.rad) ^ 2 +
        2 * ((1 - t) * u.rad) * (t * v.rad) * cos (dist u.dir v.dir) ∧
      m.rad * cos (dist u.dir m.dir) = (1 - t) * u.rad + t * v.rad * cos (dist u.dir v.dir) := by
  have bt : Between u.dir m.dir v.dir := by
    have k : √(coneSq u.rad v.rad (cos (min (dist u.dir m.dir + dist m.dir v.dir) π))) ≤
        dist u m + dist m v :=
      cone_triangle m.pos.le v.pos.le (CutOff.le_pi u.dir m.dir) (CutOff.le_pi m.dir v.dir)
    have hb : dist u m + dist m v = dist u v := hm.between
    rw [hb, dist_def u v,
      sqrt_le_sqrt_iff (coneSq_nonneg u.pos.le v.pos.le (cos_le_one _))] at k
    have k1 : cos (dist u.dir v.dir) ≤ cos (min (dist u.dir m.dir + dist m.dir v.dir) π) := by
      unfold coneSq at k
      have p := mul_pos u.pos v.pos
      by_contra hn
      have := mul_pos p (sub_pos.2 (not_le.1 hn))
      linarith
    have k2 : min (dist u.dir m.dir + dist m.dir v.dir) π ≤ dist u.dir v.dir := by
      by_contra hn
      exact absurd (cos_lt_cos_of_nonneg_of_le_pi dist_nonneg (min_le_right _ _) (not_le.1 hn))
        (not_lt.2 k1)
    rcases min_le_iff.1 k2 with k3 | k3
    · exact le_antisymm k3 (dist_triangle _ _ _)
    · exact absurd k3 (not_le.2 hl)
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = dist u.dir v.dir := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = dist u.dir m.dir := ⟨_, rfl⟩
  have e0 : dist m.dir v.dir = θ - φ := by
    unfold Between at bt
    linarith
  have d1 : dist u m ^ 2 = (t * dist u v) ^ 2 := by rw [hm.1]
  have d2 : dist m v ^ 2 = ((1 - t) * dist u v) ^ 2 := by rw [hm.2]
  have d3 := sq_dist u v
  rw [mul_pow, sq_dist, ← hφ] at d1
  rw [mul_pow, sq_dist, e0, cos_sub] at d2
  rw [← hθ] at d3
  refine ⟨bt, ?_⟩
  rw [← hθ, ← hφ]
  have z : (m.rad * cos φ - (1 - t) * u.rad - t * v.rad * cos θ) ^ 2 +
      (m.rad * sin φ - t * v.rad * sin θ) ^ 2 = 0 := by
    linear_combination (1 - t) * d1 + t * d2 + t * (1 - t) * d3 +
      m.rad ^ 2 * sin_sq_add_cos_sq φ + (t * v.rad) ^ 2 * sin_sq_add_cos_sq θ
  obtain ⟨z1, z2⟩ := eq_zero_of_sq_add_sq z
  refine ⟨?_, by linear_combination z1⟩
  linear_combination (-m.rad ^ 2) * sin_sq_add_cos_sq φ +
    (m.rad * cos φ + (1 - t) * u.rad + t * v.rad * cos θ) * z1 +
    (m.rad * sin φ + t * v.rad * sin θ) * z2 + (t * v.rad) ^ 2 * sin_sq_add_cos_sq θ

/-- A point on a segment divides it in some ratio. -/
theorem _root_.SmoothCAT.Between.divides {Y : Type*} [MetricSpace Y] {x m y : Y}
    (h : Between x m y) : ∃ t ∈ Icc (0 : ℝ) 1, Divides t x m y := by
  unfold Between at h
  have h1 : 0 ≤ dist x m := dist_nonneg
  have h2 : 0 ≤ dist m y := dist_nonneg
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x y) with h0 | h0
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩ <;> rw [← h0] <;> linarith
  · refine ⟨dist x m / dist x y, ⟨by positivity, (div_le_one h0).2 (by linarith)⟩, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ h0.ne']
    · rw [sub_mul, div_mul_cancel₀ _ h0.ne']
      linarith

theorem between_dir {u m v : OpenCone L} (hl : dist u.dir v.dir < π) (h : Between u m v) :
    Between u.dir m.dir v.dir := by
  obtain ⟨t, -, ht⟩ := h.divides
  exact (polar hl ht).1

end OpenCone

/-! ### Small triangles in the cone -/

/-- The points of segments of length less than `R` are unique. -/
def UniqueBelow (L : Type*) [MetricSpace L] (R : ℝ) : Prop :=
  ∀ x y : L, dist x y < R → ∀ p q, Between x p y → Between x q y → dist x p = dist x q → p = q

theorem exists_lim {X : Type*} [TopologicalSpace X] [CompactSpace X] (f : ℕ → X) :
    ∃ a, Tendsto f (hyperfilter ℕ) (𝓝 a) := by
  have k := ((hyperfilter ℕ).map f).le_nhds_lim
  rw [Ultrafilter.coe_map] at k
  exact ⟨_, k⟩

theorem lim_one_div : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (hyperfilter ℕ) (𝓝 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left
    (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)

variable {L : Type*} [MetricSpace L] [CutOff L]

/-- The points that divide a distance in the cone in a given ratio are unique, if the points of the
segments between the two directions are unique. -/
theorem OpenCone.div_unique {u v m m' : OpenCone L} {t : ℝ} (hl : dist u.dir v.dir < π)
    (hU : ∀ p q, Between u.dir p v.dir → Between u.dir q v.dir →
      dist u.dir p = dist u.dir q → p = q)
    (hm : Divides t u m v) (hm' : Divides t u m' v) : m = m' := by
  obtain ⟨b, e1, e2⟩ := OpenCone.polar hl hm
  obtain ⟨b', e1', e2'⟩ := OpenCone.polar hl hm'
  have r : m.rad = m'.rad := OpenCone.eq_of_sq m.pos.le m'.pos.le (e1.trans e1'.symm)
  have d : cos (dist u.dir m.dir) = cos (dist u.dir m'.dir) := by
    refine mul_left_cancel₀ m.pos.ne' ?_
    rw [e2, r, e2']
  exact OpenCone.ext r (hU _ _ b b'
    (injOn_cos ⟨dist_nonneg, CutOff.le_pi _ _⟩ ⟨dist_nonneg, CutOff.le_pi _ _⟩ d))

/-- Points `m n` that divide distances in the cone converge, if the end points, the ratios and the
directions of `m n` converge. The limit divides the limit distance. -/
theorem OpenCone.exists_limit {l : Filter ℕ} [l.NeBot] {u' v' m : ℕ → OpenCone L} {u v : OpenCone L}
    {t : ℕ → ℝ} {T : ℝ} {ζ : L} (hθ : dist u.dir v.dir < π)
    (hθ' : ∀ n, dist (u' n).dir (v' n).dir < π) (lu : Tendsto u' l (𝓝 u)) (lv : Tendsto v' l (𝓝 v))
    (lt : Tendsto t l (𝓝 T)) (hT : T ∈ Icc (0 : ℝ) 1)
    (hm : ∀ n, Divides (t n) (u' n) (m n) (v' n)) (lζ : Tendsto (fun n => (m n).dir) l (𝓝 ζ)) :
    ∃ m₀ : OpenCone L, Tendsto m l (𝓝 m₀) ∧ Divides T u m₀ v := by
  obtain ⟨lu1, lu2⟩ := OpenCone.tendsto_iff.1 lu
  obtain ⟨lv1, lv2⟩ := OpenCone.tendsto_iff.1 lv
  -- the square of the length of the limit
  obtain ⟨S, hS⟩ : ∃ S, S = ((1 - T) * u.rad) ^ 2 + (T * v.rad) ^ 2 +
      2 * ((1 - T) * u.rad) * (T * v.rad) * cos (dist u.dir v.dir) := ⟨_, rfl⟩
  have S0 : 0 < S := by
    rw [hS]
    exact OpenCone.sum_pos (mul_nonneg (sub_nonneg.2 hT.2) u.pos.le) (mul_nonneg hT.1 v.pos.le)
      (OpenCone.combination_pos hT u.pos v.pos) (OpenCone.neg_one_lt_cos dist_nonneg hθ)
  have lt1 : Tendsto (fun n => 1 - t n) l (𝓝 (1 - T)) := tendsto_const_nhds.sub lt
  have ld : Tendsto (fun n => cos (dist (u' n).dir (v' n).dir)) l (𝓝 (cos (dist u.dir v.dir))) :=
    (continuous_cos.tendsto _).comp (lu2.dist lv2)
  have k : Tendsto (fun n => (m n).rad ^ 2) l (𝓝 S) := by
    rw [hS]
    refine Tendsto.congr (fun n => (OpenCone.polar (hθ' n) (hm n)).2.1.symm) ?_
    exact (((lt1.mul lu1).pow 2).add ((lt.mul lv1).pow 2)).add
      ((((lt1.mul lu1).const_mul 2).mul (lt.mul lv1)).mul ld)
  have lr : Tendsto (fun n => (m n).rad) l (𝓝 √S) :=
    ((continuous_sqrt.tendsto _).comp k).congr fun n => sqrt_sq (m n).pos.le
  have lm : Tendsto m l (𝓝 (⟨√S, sqrt_pos.2 S0, ζ⟩ : OpenCone L)) :=
    OpenCone.tendsto_iff.2 ⟨lr, lζ⟩
  refine ⟨_, lm, ?_, ?_⟩
  · exact tendsto_nhds_unique (lu.dist lm)
      (Tendsto.congr (fun n => (hm n).1.symm) (lt.mul (lu.dist lv)))
  · exact tendsto_nhds_unique (lm.dist lv)
      (Tendsto.congr (fun n => (hm n).2.symm) (lt1.mul (lu.dist lv)))

/-- Where segments are unique, the points that divide a distance in the cone depend continuously on
the end points, uniformly in the ratio. -/
theorem OpenCone.near [CompactSpace L] {R : ℝ} (hR : R ≤ π) (hU : UniqueBelow L R)
    {u v : OpenCone L} (huv : dist u.dir v.dir < R) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ δ > 0, ∀ u' v' : OpenCone L, dist u'.dir v'.dir < R → dist u u' < δ → dist v v' < δ →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ m m', Divides t u m v → Divides t u' m' v' → dist m m' < ε := by
  by_contra hcon
  push Not at hcon
  have d0 : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  choose u' v' huv' hu hv t ht m m' hm hm' hε using fun n : ℕ => hcon _ (d0 n)
  have tend : ∀ (f : ℕ → OpenCone L) (w : OpenCone L), (∀ n, dist w (f n) < 1 / ((n : ℝ) + 1)) →
      Tendsto f (hyperfilter ℕ) (𝓝 w) := fun f w h =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => by rw [dist_comm]; exact (h n).le) lim_one_div)
  obtain ⟨T, lT⟩ := exists_lim fun n => (⟨t n, ht n⟩ : Icc (0 : ℝ) 1)
  have lt : Tendsto t (hyperfilter ℕ) (𝓝 (T : ℝ)) := (continuous_subtype_val.tendsto T).comp lT
  obtain ⟨ζ, lζ⟩ := exists_lim fun n => (m n).dir
  obtain ⟨ζ', lζ'⟩ := exists_lim fun n => (m' n).dir
  have hθ : dist u.dir v.dir < π := huv.trans_le hR
  obtain ⟨p, lp, hp⟩ := OpenCone.exists_limit (u' := fun _ => u) (v' := fun _ => v) hθ
    (fun _ => hθ) tendsto_const_nhds tendsto_const_nhds lt T.2 hm lζ
  obtain ⟨p', lp', hp'⟩ := OpenCone.exists_limit hθ (fun n => (huv' n).trans_le hR) (tend u' u hu)
    (tend v' v hv) lt T.2 hm' lζ'
  have l3 := lp.dist lp'
  rw [OpenCone.div_unique hθ (hU _ _ huv) hp hp', dist_self] at l3
  exact absurd (ge_of_tendsto l3 (Eventually.of_forall hε)) (not_le.2 ε0)

/-- Small balls in the cone over a locally CAT(1) space satisfy the inequality of CAT(0). -/
theorem OpenCone.small (loc : IsLocallySpherical L) {R : ℝ} (R0 : 0 < R) (hR : R ≤ π)
    (y : OpenCone L) : ∃ ρ > 0,
      (∀ u ∈ Metric.ball y ρ, ∀ v ∈ Metric.ball y ρ, dist u.dir v.dir < R) ∧
        MidOn (Metric.ball y ρ) := by
  obtain ⟨r₀, r0, hS⟩ := loc y.dir
  have hmem : OpenCone.dir ⁻¹' Metric.ball y.dir (min r₀ (R / 2)) ∈ 𝓝 y :=
    OpenCone.continuous_dir.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds _ (lt_min r0 (half_pos R0)))
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.mem_nhds_iff.1 hmem
  have near : ∀ u ∈ Metric.ball y ρ, dist u.dir y.dir < r₀ ∧ dist u.dir y.dir < R / 2 :=
    fun u hu => by
      have k : dist u.dir y.dir < min r₀ (R / 2) := hρ hu
      exact lt_min_iff.1 k
  have pair : ∀ u ∈ Metric.ball y ρ, ∀ v ∈ Metric.ball y ρ, dist u.dir v.dir < R :=
    fun u hu v hv => by
      linarith [dist_triangle_right u.dir v.dir y.dir, (near u hu).2, (near v hv).2]
  refine ⟨ρ, ρ0, pair, fun x hx x' hx' c hc z hz hmid => ?_⟩
  have hl : dist x.dir x'.dir < π := (pair x hx x' hx').trans_le hR
  obtain ⟨m, hm, H⟩ := OpenCone.exists_div (T := Metric.ball y.dir r₀) hl (fun s hs => by
    obtain ⟨p, p1, p2⟩ := hS.seg ⟨x.dir, (near x hx).1⟩ ⟨x'.dir, (near x' hx').1⟩ hl s hs
    refine ⟨p, p1, p2, fun ω hω => ?_⟩
    have k := hS.stewart ⟨x.dir, (near x hx).1⟩ ⟨x'.dir, (near x' hx').1⟩ p hl
      (by unfold Between; rw [p1, p2]; ring) ⟨ω, hω⟩
    rw [p1, p2] at k
    exact k) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  -- the midpoint is unique
  have e : c = m := by
    have k := H c (near c hc).1
    rw [dist_comm c x, hmid.1, hmid.2] at k
    have k2 : dist c m ^ 2 ≤ 0 := by linarith
    exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm k2 (sq_nonneg _)))
  have k := H z (near z hz).1
  rw [e]
  linarith

theorem smallTriangles_cone [CompactSpace L]
    (seg : ∀ x y : L, dist x y < π → ∀ s ∈ Icc 0 (dist x y),
      ∃ p, dist x p = s ∧ dist p y = dist x y - s)
    (loc : IsLocallySpherical L) {R : ℝ} (R0 : 0 < R) (hR : R ≤ π) (hU : UniqueBelow L R) :
    SmallTriangles fun u v : OpenCone L => dist u.dir v.dir < R where
  seg u v huv t ht := by
    have huv : dist u.dir v.dir < R := huv
    obtain ⟨m, hm, -⟩ := OpenCone.exists_div (T := ∅) (huv.trans_le hR) (fun s hs => by
      obtain ⟨p, p1, p2⟩ := seg _ _ (huv.trans_le hR) s hs
      exact ⟨p, p1, p2, fun _ hω => False.elim hω⟩) ht
    exact ⟨m, hm⟩
  left u v huv m hm := by
    have huv : dist u.dir v.dir < R := huv
    show dist u.dir m.dir < R
    have k := OpenCone.between_dir (huv.trans_le hR) hm
    unfold Between at k
    linarith [dist_nonneg (x := m.dir) (y := v.dir)]
  near _ _ huv _ ε0 := OpenCone.near hR hU huv ε0
  small := OpenCone.small loc R0 hR

end SmoothCAT
