import GroupApproximation.SmoothCAT.Rim
import GroupApproximation.SmoothCAT.Shape

/-!
# The motions near the apex of a cone

Let `Y` be a cone near `z`, let `o` be another point and `o'` a point near `z` on the segment from
`z` to `o`. Near `z`, except at `z`, one motion decreases the distances from `o` and from `o'`. Let
`θ` be the angle at `z` between a point `x` and `o`.

* If `cos θ > 0`, then this is the motion of `IsGoodCone.exists_rate`. The distance from `z` does
  not decrease, and grows at most at the speed 1.
* If `cos θ ≤ 0`, then `x` is farther from `o` and `o'` than `z`, and the motion towards `z`
  decreases both distances (`HasLaw.inward`). Here `dist x o' - dist z o' ≥ a ^ 2 / 64` for
  `a = dist z x` (`HasLaw.far_sq`), so `x` is not near the end `f = -b + k a` of a lens with
  `b ≥ 17 k ^ 2`.

This gives the second half of part B8, `lensesAreServed`, and `criticalIsolated`.
-/

open Set Metric Filter Topology

namespace SmoothCAT

theorem eventually_lt_of_continuousAt {Y : Type} [MetricSpace Y] {φ : Y → ℝ} {x : Y} {e c : ℝ}
    (hφ : ContinuousAt φ x) (h : e = 1 → φ x < c) : ∀ᶠ y in 𝓝 x, e = 1 → φ y < c := by
  by_cases he : e = 1
  · exact (hφ.eventually (gt_mem_nhds (h he))).mono fun y hy _ => hy
  · exact Eventually.of_forall fun y h' => absurd h' he

/-- A motion that serves for `φ` serves for `φ + c * dist z`, at another rate. -/
theorem Drifts.serves {Y : Type} [MetricSpace Y] {z x : Y} {g : ℝ → Y → Y} {w c r r' : ℝ}
    {φ ψ : Y → ℝ} (hw : Drifts z g x w) (h : Serves g x r φ)
    (hψ : ∀ y, ψ y = φ y + c * dist z y) (hr : r' ≤ r - c * w) : Serves g x r' ψ := by
  obtain ⟨η₁, η1, h1⟩ := hw
  obtain ⟨η₂, η2, h2⟩ := h
  refine ⟨min η₁ η₂, lt_min η1 η2, ?_⟩
  filter_upwards [h1, h2] with y y1 y2 s s0 s1
  obtain ⟨s2, s3⟩ := le_min_iff.1 s1
  have k1 := (y1 s s0 s2).2
  have k2 := y2 s s0 s3
  have k3 := mul_le_mul_of_nonneg_right hr s0
  rw [hψ (g s y), hψ y, k1]
  linarith

section

variable {D : ℝ → ℝ → ℝ → ℝ} {m : ℕ} {Y L : Type} [MetricSpace Y] [MetricSpace L]
  {z : Y} {R : ℝ} {dir : Y → L} {e : ℝ} {S K : ℝ → ℝ}

/-! ### Points on the other side of `z` -/

/-- A point `x` whose direction has an angle of at least `π / 2` with the direction of `o` is
farther from `o` than `z`. -/
theorem HasLaw.far (M : HasLaw e S K D Y) {x o : Y} {c : ℝ} (a0 : 0 < dist z x)
    (a1 : dist z x ≤ 1) (d0 : 0 < dist z o) (d2 : e = 1 → dist z o < Real.pi / 2)
    (h : e * K (dist x o) ≤ e * (K (dist z x) * K (dist z o)) + S (dist z x) * S (dist z o) * c)
    (hc : c ≤ 0) : dist z o < dist x o := by
  have T := M.trig
  have p3 := Real.pi_gt_three
  by_contra hn
  have q1 := T.anti dist_nonneg (not_lt.1 hn) fun he => by linarith [d2 he]
  have q2 := T.half (dist z x)
  have q3 := T.S_pos (t := dist z x / 2) (by linarith) fun _ => by linarith
  have q4 := mul_pos (T.K_pos d0.le d2) (pow_pos q3 2)
  have q5 := T.S_nonneg a0.le fun _ => by linarith
  have q6 := T.S_nonneg d0.le fun he => by linarith [d2 he]
  have q7 := mul_nonneg (mul_nonneg q5 q6) (neg_nonneg.2 hc)
  have q8 : K (dist z o) * (e * (1 - K (dist z x))) =
      K (dist z o) * (2 * S (dist z x / 2) ^ 2) := by rw [q2]
  linarith

/-- The same with a number, if `o` is near `z`. -/
theorem HasLaw.far_sq (M : HasLaw e S K D Y) {x o : Y} {c : ℝ} (a1 : dist z x ≤ 1 / 4)
    (d1 : dist z o ≤ 1 / 2)
    (h : e * K (dist x o) ≤ e * (K (dist z x) * K (dist z o)) + S (dist z x) * S (dist z o) * c)
    (hc : c ≤ 0) : dist z x ^ 2 / 64 ≤ dist x o - dist z o := by
  have T := M.trig
  have p3 := Real.pi_gt_three
  have tri := dist_triangle x z o
  rw [dist_comm x z] at tri
  have a0 : 0 ≤ dist z x := dist_nonneg
  have d0 : 0 ≤ dist z o := dist_nonneg
  have q1 := T.le_S (t := dist z x / 2) (by linarith) fun _ => by linarith
  have q2 : (dist z x / 4) ^ 2 ≤ S (dist z x / 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have q3 := T.half_le_K d0 (by linarith)
  have q4 : 1 / 2 * (2 * (dist z x / 4) ^ 2) ≤ K (dist z o) * (2 * S (dist z x / 2) ^ 2) :=
    mul_le_mul q3 (by linarith) (by linarith [sq_nonneg (dist z x / 4)]) (by linarith)
  rw [← T.half (dist z x)] at q4
  have q5 := T.S_nonneg a0 fun _ => by linarith
  have q6 := T.S_nonneg d0 fun _ => by linarith
  have q7 := mul_nonneg (mul_nonneg q5 q6) (neg_nonneg.2 hc)
  have k := T.gap (u := dist x o) (v := dist z o) (w := dist z x ^ 2 / 16) dist_nonneg
    (by linarith) d0 (by linarith [sq_nonneg (dist z x)]) (by linarith) (by linarith)
  linarith

/-- If `x` is farther from `o` than `z`, then the motion towards `z` decreases the distance from
`o`. -/
theorem HasLaw.inward (M : HasLaw e S K D Y) {x o : Y} {g : ℝ → Y → Y} (hne : x ≠ z)
    (a1 : dist z x ≤ 1 / 4) (hx : e = 1 → dist x o < Real.pi / 2) (far : dist z o < dist x o)
    (h : Drifts z g x (-1)) : ∃ κ > 0, Serves g x κ fun y => dist y o := by
  obtain ⟨η, η0, h⟩ := h
  have a0 : 0 < dist z x := dist_pos.2 (Ne.symm hne)
  obtain ⟨δ, δ0, δ1, δ2⟩ : ∃ δ > 0, δ ≤ (dist x o - dist z o) / 2 ∧ δ ≤ dist z x / 32 :=
    ⟨min ((dist x o - dist z o) / 2) (dist z x / 32), lt_min (by linarith) (by linarith),
      min_le_left _ _, min_le_right _ _⟩
  have a32 : 0 < 32 * dist z x := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = δ / (32 * dist z x) := ⟨_, rfl⟩
  have κ0 : 0 < κ := by
    rw [hκ]
    exact div_pos δ0 a32
  have κ1 : κ * (32 * dist z x) = δ := by
    rw [hκ]
    exact div_mul_cancel₀ δ a32.ne'
  have κ2 : 1024 * κ ≤ 1 := by
    have q : 1024 * κ * dist z x ≤ 1 * dist z x := by linarith
    exact le_of_mul_le_mul_right q a0
  have ca : ContinuousAt (fun y => dist z y) x := (continuous_const.dist continuous_id).continuousAt
  have co : ContinuousAt (fun y => dist y o) x := (continuous_id.dist continuous_const).continuousAt
  have m1 : ∀ᶠ y in 𝓝 x, dist z x / 2 < dist z y :=
    ca.eventually (lt_mem_nhds (by linarith : dist z x / 2 < dist z x))
  have m2 : ∀ᶠ y in 𝓝 x, dist z y < 2 * dist z x :=
    ca.eventually (gt_mem_nhds (by linarith : dist z x < 2 * dist z x))
  have m3 : ∀ᶠ y in 𝓝 x, (dist x o + dist z o) / 2 < dist y o :=
    co.eventually (lt_mem_nhds (by linarith : (dist x o + dist z o) / 2 < dist x o))
  have m4 : ∀ᶠ y in 𝓝 x, e = 1 → dist y o < Real.pi / 2 := eventually_lt_of_continuousAt co hx
  refine ⟨κ, κ0, min η (dist z x / 4), lt_min η0 (by linarith), ?_⟩
  filter_upwards [h, m1, m2, m3, m4] with y y1 y2 y3 y4 y5 s s0 s1
  obtain ⟨s2, s3⟩ := le_min_iff.1 s1
  obtain ⟨b1, b2⟩ := y1 s s0 s2
  show dist (g s y) o ≤ dist y o - κ * s
  have b3 : dist (g s y) z = dist y z - s := by
    rw [dist_comm (g s y) z, b2, dist_comm y z]
    ring
  have b4 : dist y (g s y) = s := by
    refine le_antisymm ?_ (by linarith [dist_triangle y (g s y) z])
    rw [dist_comm]
    exact b1
  have b5 := dist_comm z y
  have q := mul_le_mul_of_nonneg_left (by linarith : dist y z ≤ 2 * dist z x) κ0.le
  exact M.slope (Q := z) (l := dist y z) rfl (by linarith) (by linarith) (fun he => (y5 he).le)
    κ0.le (by linarith) (by linarith) s0 (by linarith) b4 b3

/-! ### One motion for two distances -/

/-- Near `z`, except at `z`, one motion decreases the distances from `o` and from `o'`. The distance
from `z` grows at a speed between `0` and `1` and the rate does not depend on the point, or the
motion goes towards `z` and `x` is farther from `o'` than `z`. -/
theorem IsGoodCone.exists_motions [ProperSpace Y] [CompactSpace L] (H : IsGoodCone D m z R dir)
    (HC : ChartOfCone) (M : HasLaw e S K D Y) {o o' : Y} (h : Between z o' o)
    (d0 : 0 < dist z o') (d1 : dist z o' ≤ 1 / 2) (d2 : e = 1 → dist z o < Real.pi / 2) :
    ∃ ρ > 0, ∃ r > 0, ∀ x, x ≠ z → dist z x ≤ ρ → ∃ g ∈ Translations (m + 1) (m + 1) D Y x,
      (∃ w, 0 ≤ w ∧ w ≤ 1 ∧ Drifts z g x w ∧ Serves g x r (fun y => dist y o) ∧
        Serves g x r fun y => dist y o') ∨
      (Drifts z g x (-1) ∧ dist z x ^ 2 / 64 ≤ dist x o' - dist z o' ∧ ∃ κ > 0,
        Serves g x κ (fun y => dist y o) ∧ Serves g x κ fun y => dist y o') := by
  have p3 := Real.pi_gt_three
  have R0 := H.cone.pos
  have hd : dist z o' + dist o' o = dist z o := h
  have d3 : 0 < dist z o := by linarith [dist_nonneg (x := o') (y := o)]
  have d4 : e = 1 → dist z o < Real.pi := fun he => by linarith [d2 he]
  have d5 : e = 1 → dist z o' < Real.pi := fun _ => by linarith
  obtain ⟨o₁, hB', t0, t1, t3⟩ := M.exists_inner R0 d0 d5
  have hB : Between z o₁ o := by
    have k : dist z o₁ + dist o₁ o' = dist z o' := hB'
    show dist z o₁ + dist o₁ o = dist z o
    exact le_antisymm (by linarith [dist_triangle o₁ o' o]) (dist_triangle z o₁ o)
  obtain ⟨ε₁, ε1, r, r0, e2, e3, r1, hr⟩ := H.exists_rate HC (rimIsServed HC m) M t0 t1 t3
  obtain ⟨ε₂, ε2, tr⟩ := M.transfer hB t0 t1 d4 r0 r1
  obtain ⟨ε₃, ε3, tr'⟩ := M.transfer hB' t0 t1 d5 r0 r1
  obtain ⟨ζ, ζ0, hζ⟩ := exists_margin d2
  obtain ⟨ρ, ρ0, l1, l2, l3, l4⟩ : ∃ ρ > 0, ρ < ε₁ ∧ ρ < ε₂ ∧ ρ < ε₃ ∧ ρ < ζ := by
    have k : 0 < min (min ε₁ ε₂) (min ε₃ ζ) := lt_min (lt_min ε1 ε2) (lt_min ε3 ζ0)
    obtain ⟨k1, k2⟩ := lt_min_iff.1 (half_lt_self k)
    exact ⟨_, half_pos k, (lt_min_iff.1 k1).1, (lt_min_iff.1 k1).2, (lt_min_iff.1 k2).1,
      (lt_min_iff.1 k2).2⟩
  refine ⟨ρ, ρ0, r / 4, by linarith, fun x hne hx => ?_⟩
  have hx' : dist x z ≤ ρ := by
    rw [dist_comm]
    exact hx
  have hxR : dist z x < R := by linarith
  have a0 : 0 < dist z x := dist_pos.2 (Ne.symm hne)
  by_cases hθ : 0 < Real.cos (dist (dir x) (dir o₁))
  · obtain ⟨g, hg, hs, w, w0, w1, hw⟩ := hr x (by linarith) hne hθ
    exact ⟨g, hg, Or.inl ⟨w, w0, w1, hw, tr x (by linarith) g hw.speed hs,
      tr' x (by linarith) g hw.speed hs⟩⟩
  have c0 := not_lt.1 hθ
  have oR : dist z o₁ < R := by linarith
  have far := M.far a0 (by linarith) d3 d2 (H.compare M hB t0 t1 oR d4 hxR) c0
  have far₂ := M.far_sq (by linarith) d1 (H.compare M hB' t0 t1 oR d5 hxR) c0
  have far' : dist z o' < dist x o' := by
    linarith [div_pos (pow_pos a0 2) (by norm_num : (0 : ℝ) < 64)]
  obtain ⟨g, hg, η, η0, hw⟩ := H.exists_radial_motion HC M hne hxR (w := -1)
    (by rw [abs_neg, abs_one])
  have dr : Drifts z g x (-1) :=
    ⟨η, η0, hw.mono fun y hy s s0 s1 => ⟨(hy s s0 s1).1, (hy s s0 s1).2.1⟩⟩
  have tri := dist_triangle x z o
  have tri' := dist_triangle x z o'
  obtain ⟨κ, κ0, i1⟩ := M.inward hne (by linarith) (fun he => by linarith [hζ he]) far dr
  obtain ⟨κ', κ0', i2⟩ := M.inward hne (by linarith) (fun _ => by linarith) far' dr
  exact ⟨g, hg, Or.inr ⟨dr, far₂, min κ κ', lt_min κ0 κ0', i1.mono (min_le_left _ _),
    i2.mono (min_le_right _ _)⟩⟩

end

/-! ### The two parts -/

/-- SECOND HALF of part B8, from the chart of a cone. -/
theorem lensesAreServed (HC : ChartOfCone) (n : ℕ) : LensesAreServed n := by
  intro D E _ _ hD hE z o _ ho
  obtain ⟨L, dL, R, dir, k1, k2, k3, k4, k5⟩ := hE z
  haveI := k1
  obtain ⟨e, S, K, M, he⟩ := hD.exists_model
  have H : IsGoodCone D n z R dir := ⟨hD, k2, k3, k4, k5⟩
  refine ⟨1 / 2, one_half_pos, fun o' hB hne' hd => ?_⟩
  obtain ⟨ρ, ρ0, r, r0, h⟩ := H.exists_motions HC M hB (dist_pos.2 (Ne.symm hne')) hd
    fun e1 => ho (he e1)
  refine ⟨ρ, ρ0, fun x hne hx => ?_, 17, by norm_num, fun M' hM q q0 =>
    ⟨r / (2 * q), div_pos r0 (by linarith), fun k k0 hk =>
      ⟨k ^ 2 / 2, half_pos (pow_pos k0 2), fun x hne hx => ?_⟩⟩⟩
  · have v : ∀ y, dist o' y = dist y o' + 0 * dist z y := fun y => by
      rw [zero_mul, add_zero, dist_comm]
    obtain ⟨g, hg, ⟨w, -, -, hw, s1, s2⟩ | ⟨hw, -, κ, κ0, s1, s2⟩⟩ := h x hne hx
    · exact ⟨g, hg, r, r0, s1, hw.serves s2 v (by linarith)⟩
    · exact ⟨g, hg, κ, κ0, s1, hw.serves s2 v (by linarith)⟩
  · have hk' : q * k ≤ r / 2 := by
      have k1 := (le_div_iff₀ (by linarith : 0 < 2 * q)).1 hk
      linarith
    have qk : 0 < q * k := mul_pos q0 k0
    have v1 : ∀ y, dist o' y + q * k * dist z y = dist y o' + q * k * dist z y := fun y => by
      rw [dist_comm o' y]
    have v2 : ∀ y, dist o' y - k * dist z y = dist y o' + -k * dist z y := fun y => by
      rw [dist_comm o' y]
      ring
    obtain ⟨g, hg, ⟨w, w0, w1, hw, s1, s2⟩ | ⟨hw, far, κ, κ0, s1, s2⟩⟩ := h x hne hx
    · have m1 : q * k * w ≤ q * k * 1 := mul_le_mul_of_nonneg_left w1 qk.le
      have m2 : 0 ≤ k * w := mul_nonneg k0.le w0
      exact ⟨g, hg, r / 2, half_pos r0, s1.mono (by linarith), hw.serves s2 v1 (by linarith),
        fun _ => hw.serves s2 v2 (by linarith)⟩
    · refine ⟨g, hg, κ, κ0, s1, hw.serves s2 v1 (by linarith), fun hf => ?_⟩
      exfalso
      rw [dist_comm o' x, dist_comm o' z] at hf
      have m1 := mul_le_mul_of_nonneg_right hM (sq_nonneg k)
      have m2 := sq_nonneg (dist z x / 8 - 4 * k)
      have m3 := pow_pos k0 2
      linarith

/-- PART B4.4. Critical points are isolated. -/
theorem criticalIsolated (HC : ChartOfCone) (m : ℕ) : CriticalIsolated m := by
  have p3 := Real.pi_gt_three
  cases m with
  | zero =>
    intro D Y _ _ _ hY o z _
    obtain ⟨a, b, hab, h⟩ := hY
    refine ⟨ball z 1, ball_mem_nhds z one_pos, fun x hx hne => ?_⟩
    have hx' := mem_ball.1 hx
    exfalso
    rcases h x with h1 | h1 <;> rcases h z with h2 | h2
    · exact hne (h1.trans h2.symm)
    · rw [h1, h2, hab] at hx'
      linarith
    · rw [h1, h2, dist_comm, hab] at hx'
      linarith
    · exact hne (h1.trans h2.symm)
  | succ m =>
    intro D Y _ _ hD hY o z hz
    obtain ⟨e, S, K, M, he⟩ := hD.exists_model
    by_cases hzo : z = o
    · -- the point `o` itself
      obtain ⟨L, dL, R, dir, k1, k2, k3, k4, k5⟩ := hY z
      haveI := k1
      have H : IsGoodCone D m z R dir := ⟨hD, k2, k3, k4, k5⟩
      rw [← hzo]
      refine ⟨ball z R, ball_mem_nhds z k5.pos, fun x hx hne => ?_⟩
      have hxR : dist z x < R := by
        rw [dist_comm]
        exact mem_ball.1 hx
      obtain ⟨g, hg, η, η0, h⟩ := H.exists_radial_motion HC M hne hxR (w := -1)
        (by rw [abs_neg, abs_one])
      refine ⟨g, hg, 1, one_pos, η, η0, h.mono fun y hy s s0 s1 => ?_⟩
      show dist (g s y) z ≤ dist y z - 1 * s
      rw [dist_comm (g s y) z, (hy s s0 s1).2.1, dist_comm y z]
      linarith
    obtain ⟨R₀, R0, h⟩ := lensesAreServed HC m D Y hD hY z o hzo hz
    obtain ⟨o', hB, t0, -, t2⟩ := M.exists_inner (R := 2 * R₀) (by linarith) (dist_pos.2 hzo)
      fun e1 => by linarith [hz (he e1)]
    obtain ⟨ρ, ρ0, h1, -⟩ := h o' hB (fun h' => t0.ne' (by rw [h', dist_self])) (by linarith)
    refine ⟨ball z ρ, ball_mem_nhds z ρ0, fun x hx hne => ?_⟩
    obtain ⟨g, hg, r, r0, hs, -⟩ := h1 x hne (by
      rw [dist_comm]
      exact (mem_ball.1 hx).le)
    exact ⟨g, hg, r, r0, hs⟩

end SmoothCAT
