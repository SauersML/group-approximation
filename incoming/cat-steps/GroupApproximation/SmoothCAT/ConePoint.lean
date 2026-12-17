import GroupApproximation.SmoothCAT.Charts
import GroupApproximation.SmoothCAT.Suspension

/-!
# A cone is a cone around each of its points

`IsConeNear D y ε rad dir` says that near `y` the space has the coordinates of a cone over `L`: the distance `rad`
from the apex and the direction `dir`. The apex need not exist.

Let `L` be near the direction of `y` a cone over `L'`. Then `Y` is near `y` a cone over the suspension of `L'`
(`IsModel.isConeAt`). The point `u` has the direction `(α, λ)`, where `α` is the angle at `y` in the triangle of the
apex, `y` and `u`, and `λ` is the direction in `L'` of the direction of `u`.

The proof is one computation for the hyperbolic and the spherical law. `IsModel` lists what is needed of the
functions `cosh, sinh` and `cos, sin`. If `t` and `θ` are the coordinates of `u` seen from the apex, then the
coordinates seen from `y` come from a linear map that is its own inverse (`IsModel.exists_angle`).

`hasCone_of_isConeNear` is the theorem, by induction on the dimension: the suspension of a conic space is conic by
the theorem in one dimension less. `hasCone_of_isConeAt` is the case of a cone with an apex; it gives `ConeOfPoint`.
-/

open Set Metric Filter Topology Real

namespace SmoothCAT

/-- Near `y` the space has the coordinates `rad`, `dir` of a cone over `L`. The apex need not exist. -/
structure IsConeNear {Y L : Type*} [MetricSpace Y] [MetricSpace L] (D : ℝ → ℝ → ℝ → ℝ) (y : Y) (ε : ℝ)
    (rad : Y → ℝ) (dir : Y → L) : Prop where
  pos : 0 < ε
  rad_pos : ∀ u, dist y u < ε → 0 < rad u
  rad_lt : ∀ u, dist y u < ε → D = sphLaw → rad u < π
  dist_eq : ∀ u v, dist y u < ε → dist y v < ε → dist u v = D (rad u) (rad v) (dist (dir u) (dir v))
  point : ∀ ξ t, 0 < t → (D = sphLaw → t < π) → D (rad y) t (dist (dir y) ξ) < ε →
    ∃ u, dist y u < ε ∧ rad u = t ∧ dir u = ξ

/-! ### The two laws of cosines -/

private theorem abs_sub_le_hypLaw {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (θ : ℝ) : |b - a| ≤ hypLaw a b θ := by
  refine le_of_cosh_le (abs_nonneg _) (hypLaw_nonneg ha hb θ) ?_
  rw [cosh_abs, cosh_hypLaw ha hb, cosh_sub]
  have p := mul_nonneg (mul_nonneg (sinh_nonneg_iff.2 ha) (sinh_nonneg_iff.2 hb))
    (sub_nonneg.2 (cos_le_one θ))
  unfold hypCos
  linarith

private theorem hypLaw_ne_sphLaw : hypLaw ≠ sphLaw := fun e => by
  have k1 := abs_sub_le_hypLaw (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 5) 0
  rw [e] at k1
  linarith [(sphLaw_mem 0 5 0).2, le_abs_self ((5 : ℝ) - 0), pi_le_four]

/-- `D` is a law of cosines with the functions `c` and `s`, for sides in `I`. The curvature is `-ε`. -/
structure IsModel (D : ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (c s : ℝ → ℝ) (I : Set ℝ) : Prop where
  one : ε ^ 2 = 1
  unit : ∀ t, c t ^ 2 = 1 + ε * s t ^ 2
  zero : s 0 = 0
  mem : ∀ t, 0 < t → (D = sphLaw → t < π) → t ∈ I
  lt_pi : ∀ t ∈ I, 0 < s t → D = sphLaw → t < π
  nonneg : ∀ t ∈ I, 0 ≤ t ∧ 0 ≤ s t
  inj : InjOn c I
  small : ∀ t, 0 < t → t ≤ 1 → t ∈ I ∧ 0 < s t
  cont : Continuous s
  law : ∀ a ∈ I, ∀ b ∈ I, ∀ θ, D a b θ ∈ I ∧ c (D a b θ) = c a * c b - ε * (s a * s b * cos θ)
  near : ∀ a ∈ I, ∀ b ∈ I, ∀ θ, |b - a| ≤ D a b θ
  lower : ∀ a ∈ I, ∀ b ∈ I, ∀ θ, s a * s b * (1 - cos θ) ≤ ε * (c (D a b θ) - 1)
  upper : ∀ t, 0 ≤ t → t ≤ 1 → ε * (c t - 1) ≤ t ^ 2

theorem isModel_hypLaw : IsModel hypLaw 1 cosh sinh (Ici 0) where
  one := one_pow 2
  unit t := by
    rw [cosh_sq]
    ring
  zero := sinh_zero
  mem _ t0 _ := t0.le
  lt_pi _ _ _ e := absurd e hypLaw_ne_sphLaw
  nonneg t ht := ⟨ht, sinh_nonneg_iff.2 ht⟩
  inj _ hx _ hy e := cosh_inj_of_nonneg hx hy e
  small t t0 _ := ⟨t0.le, sinh_pos_iff.2 t0⟩
  cont := continuous_sinh
  law a ha b hb θ := by
    replace ha : 0 ≤ a := ha
    replace hb : 0 ≤ b := hb
    refine ⟨hypLaw_nonneg ha hb θ, ?_⟩
    rw [cosh_hypLaw ha hb, one_mul]
    rfl
  near _ ha _ hb θ := abs_sub_le_hypLaw ha hb θ
  lower a ha b hb θ := by
    replace ha : 0 ≤ a := ha
    replace hb : 0 ≤ b := hb
    have k := one_le_cosh (a - b)
    rw [cosh_sub] at k
    rw [cosh_hypLaw ha hb]
    unfold hypCos
    linarith
  upper t t0 t1 := by
    have v0 : 0 ≤ t ^ 2 / 2 := by positivity
    have v1 : t ^ 2 / 2 ≤ 1 := by linarith [pow_le_one₀ (n := 2) t0 t1]
    have k1 := cosh_le_exp_half_sq t
    have k2 := abs_exp_sub_one_le (x := t ^ 2 / 2) (by rwa [abs_of_nonneg v0])
    rw [abs_of_nonneg v0] at k2
    linarith [le_abs_self (exp (t ^ 2 / 2) - 1)]

theorem isModel_sphLaw : IsModel sphLaw (-1) cos sin (Icc 0 π) where
  one := by norm_num
  unit t := by linear_combination sin_sq_add_cos_sq t
  zero := sin_zero
  mem _ t0 t1 := ⟨t0.le, (t1 rfl).le⟩
  lt_pi t ht st _ := lt_of_le_of_ne ht.2 fun e => st.ne' (by rw [e, sin_pi])
  nonneg t ht := ⟨ht.1, sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2⟩
  inj := injOn_cos
  small t t0 t1 := ⟨⟨t0.le, by linarith [pi_gt_three]⟩,
    sin_pos_of_pos_of_lt_pi t0 (by linarith [pi_gt_three])⟩
  cont := continuous_sin
  law a _ b _ θ := by
    refine ⟨sphLaw_mem a b θ, ?_⟩
    rw [cos_sphLaw]
    ring
  near a ha b hb θ := by
    by_contra hn
    have k := cos_lt_cos_of_nonneg_of_le_pi (sphLaw_mem a b θ).1
      (abs_le.2 ⟨by linarith [ha.2, hb.1], by linarith [hb.2, ha.1]⟩ : |b - a| ≤ π) (not_le.1 hn)
    rw [cos_abs, cos_sphLaw, cos_sub] at k
    have p := mul_nonneg (mul_nonneg (sin_nonneg_of_nonneg_of_le_pi ha.1 ha.2)
      (sin_nonneg_of_nonneg_of_le_pi hb.1 hb.2)) (sub_nonneg.2 (cos_le_one θ))
    linarith
  lower a _ b _ θ := by
    have k := cos_le_one (a - b)
    rw [cos_sub] at k
    rw [cos_sphLaw]
    linarith
  upper t _ _ := by
    have k := one_sub_sq_div_two_le_cos (x := t)
    linarith [sq_nonneg t]

/-- The functions `c` and `s` for the law `D`, and a bound `R > b` such that `s` is positive between 0 and `R`. -/
theorem exists_isModel {D : ℝ → ℝ → ℝ → ℝ} (hD : D = hypLaw ∨ D = sphLaw) {b : ℝ} (hb : D = sphLaw → b < π) :
    ∃ (ε : ℝ) (c s : ℝ → ℝ) (I : Set ℝ) (R : ℝ), IsModel D ε c s I ∧ b < R ∧ ∀ t, 0 < t → t < R → 0 < s t := by
  rcases hD with rfl | rfl
  · exact ⟨1, cosh, sinh, Ici 0, b + 1, isModel_hypLaw, lt_add_one b, fun t t0 _ => sinh_pos_iff.2 t0⟩
  · exact ⟨-1, cos, sin, Icc 0 π, π, isModel_sphLaw, hb rfl, fun t t0 t1 => sin_pos_of_pos_of_lt_pi t0 t1⟩

/-! ### Change of the apex -/

/-- Polar coordinates in a half plane. -/
theorem exists_polar_angle {N Z W : ℝ} (N0 : 0 ≤ N) (W0 : 0 ≤ W) (h : N ^ 2 = Z ^ 2 + W ^ 2) :
    ∃ α ∈ Icc (0 : ℝ) π, N * cos α = Z ∧ N * sin α = W ∧ (W = 0 → sin α = 0) := by
  rcases N0.eq_or_lt with n0 | n0
  · have z : Z ^ 2 + W ^ 2 = 0 := by rw [← h, ← n0, zero_pow two_ne_zero]
    have z1 : Z = 0 :=
      (pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith [sq_nonneg W]) (sq_nonneg Z))
    have z2 : W = 0 :=
      (pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith [sq_nonneg Z]) (sq_nonneg W))
    refine ⟨0, ⟨le_rfl, pi_pos.le⟩, ?_, ?_, fun _ => sin_zero⟩
    · rw [← n0, zero_mul, z1]
    · rw [← n0, zero_mul, z2]
  · have b : -N ≤ Z ∧ Z ≤ N := abs_le_of_sq_le_sq' (by linarith [sq_nonneg W]) N0
    have c1 : cos (arccos (Z / N)) = Z / N :=
      cos_arccos (by rw [le_div_iff₀ n0]; linarith [b.1]) (by rw [div_le_one n0]; exact b.2)
    have s1 : sin (arccos (Z / N)) = W / N := by
      have e : 1 - (Z / N) ^ 2 = (W / N) ^ 2 := by
        field_simp
        linarith
      rw [sin_arccos, e, sqrt_sq (div_nonneg W0 N0)]
    refine ⟨arccos (Z / N), ⟨arccos_nonneg _, arccos_le_pi _⟩, ?_, ?_, fun w => ?_⟩
    · rw [c1]
      field_simp
    · rw [s1]
      field_simp
    · rw [s1, w, zero_div]

/-- The law of cosines after a change of the apex: `a` is the distance of the two apexes, with the functions `C`
and `S`. The point has the coordinates `X, T, (p, q)` and `N, (A, B)`. -/
theorem model_dist {ε C S X T p q X' T' p' q' N A B N' A' B' K K' : ℝ} (h : C ^ 2 = 1 + ε * S ^ 2)
    (h1 : N * A = S * X - C * (T * p)) (h2 : N * B = T * q) (h1' : N' * A' = S * X' - C * (T' * p'))
    (h2' : N' * B' = T' * q') (key : B * B' * K' = B * B' * K) :
    X * X' - ε * (T * T' * (p * p' + q * q' * K)) =
      (C * X - ε * (S * T * p)) * (C * X' - ε * (S * T' * p')) -
        ε * (N * N' * (A * A' + B * B' * K')) := by
  linear_combination ε * (N' * A') * h1 + ε * (S * X - C * (T * p)) * h1' + ε * (N * N') * key +
    ε * K * (N' * B') * h2 + ε * K * (T * q) * h2' - (X * X' - ε * (T * p) * (T' * p')) * h

namespace IsModel

variable {D : ℝ → ℝ → ℝ → ℝ} {ε : ℝ} {c s : ℝ → ℝ} {I : Set ℝ}

/-- The angle `α` at the end of the side `a` in the triangle with the sides `a`, `t` and the angle `θ`. -/
theorem exists_angle (M : IsModel D ε c s I) {a t θ : ℝ} (ha : a ∈ I) (ht : t ∈ I) (hθ : θ ∈ Icc (0 : ℝ) π) :
    ∃ α ∈ Icc (0 : ℝ) π, s (D a t θ) * cos α = s a * c t - c a * (s t * cos θ) ∧
      s (D a t θ) * sin α = s t * sin θ ∧ (s t * sin θ = 0 → sin α = 0) := by
  refine exists_polar_angle (M.nonneg _ (M.law a ha t ht θ).1).2
    (mul_nonneg (M.nonneg t ht).2 (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)) ?_
  have k := M.unit (D a t θ)
  rw [(M.law a ha t ht θ).2] at k
  linear_combination (-ε) * k + (-(s (D a t θ)) ^ 2 - 2 * c a * s a * c t * (s t * cos θ) +
      ε * s a ^ 2 * (s t * cos θ) ^ 2 + s a ^ 2 * c t ^ 2 + s t ^ 2) * M.one +
    (ε * c t ^ 2 - (s t * cos θ) ^ 2) * M.unit a + ε * M.unit t - s t ^ 2 * sin_sq_add_cos_sq θ

/-- **A cone is a cone around each of its points.** Near `y` the space `Y` has the coordinates `rad`, `dir` of a cone
over `L`. Near the direction of `y` the space `L` is a cone over `L'`, or a point if `full` is false. Then `Y` is,
near `y`, a cone over the suspension `S` of `L'`. -/
theorem isConeAt (M : IsModel D ε c s I) {Y L L' S : Type} [MetricSpace Y] [MetricSpace L] [MetricSpace L']
    [MetricSpace S] {y : Y} {η r ρ : ℝ} {rad : Y → ℝ} {dir : Y → L} {δ : L → L'} {full : Prop} {radS : S → ℝ}
    {dirS : S → L'} (h : IsConeNear D y η rad dir) (hL : ∀ ω ω' : L, dist ω ω' ≤ π)
    (r1 : r ≤ 1) (hS : IsSuspension full radS dirS)
    (hf : ∀ ω, dist (dir y) ω < r → dist (dir y) ω ≠ 0 → full)
    (hd : ∀ ω ω', dist (dir y) ω < r → dist (dir y) ω' < r →
      dist ω ω' = sphLaw (dist (dir y) ω) (dist (dir y) ω') (dist (δ ω) (δ ω')))
    (hp : full → ∀ ξ t, 0 < t → t < r → ∃ ω, dist (dir y) ω = t ∧ δ ω = ξ)
    (ρ0 : 0 < ρ) (ρ1 : ρ ≤ 1) (hρ : ρ ≤ η)
    (near : ∀ t ∈ I, ∀ θ ∈ Icc (0 : ℝ) π, D (rad y) t θ < ρ → 0 < s t ∧ θ < r) :
    ∃ dir' : Y → S, IsConeAt D y ρ dir' := by
  have mem : ∀ u, dist y u < η → rad u ∈ I := fun u hu => M.mem _ (h.rad_pos u hu) (h.rad_lt u hu)
  have hy : dist y y < η := by
    rw [dist_self]
    exact h.pos
  have ha : rad y ∈ I := mem y hy
  have ang : ∀ u, dist (dir y) (dir u) ∈ Icc (0 : ℝ) π := fun u => ⟨dist_nonneg, hL _ _⟩
  have tri : ∀ u, dist y u < ρ → rad u ∈ I ∧ dist y u = D (rad y) (rad u) (dist (dir y) (dir u)) :=
    fun u hu => ⟨mem u (hu.trans_le hρ), h.dist_eq y u hy (hu.trans_le hρ)⟩
  -- the direction of `u`, seen from `y`
  have ex : ∀ u, ∃ p : S, dist y u < ρ →
      s (dist y u) * cos (radS p) =
        s (rad y) * c (rad u) - c (rad y) * (s (rad u) * cos (dist (dir y) (dir u))) ∧
      s (dist y u) * sin (radS p) = s (rad u) * sin (dist (dir y) (dir u)) ∧
      (sin (radS p) ≠ 0 → dirS p = δ (dir u)) := fun u => by
    by_cases hu : dist y u < ρ
    · obtain ⟨k1, k2⟩ := tri u hu
      obtain ⟨α, hα, e1, e2, e3⟩ := M.exists_angle ha k1 (ang u)
      rw [← k2] at e1 e2
      obtain ⟨-, k4⟩ := near _ k1 _ (ang u) (k2.symm.trans_lt hu)
      obtain ⟨p, p1, p2⟩ := hS.point α hα
        (fun s0 => hf (dir u) k4 fun e => s0 (e3 (by rw [e, sin_zero, mul_zero]))) (δ (dir u))
      refine ⟨p, fun _ => ?_⟩
      rw [p1]
      exact ⟨e1, e2, p2⟩
    · obtain ⟨p, -⟩ := hS.point 0 ⟨le_rfl, pi_pos.le⟩ (fun s0 => absurd sin_zero s0) (δ (dir u))
      exact ⟨p, fun k => absurd k hu⟩
  choose f hf' using ex
  refine ⟨f, ρ0, fun u v hu hv => ?_, fun ξ τ τ0 τ1 => ?_⟩
  · -- the distances
    obtain ⟨u1, u2⟩ := tri u hu
    obtain ⟨v1, v2⟩ := tri v hv
    obtain ⟨-, u3⟩ := near _ u1 _ (ang u) (u2.symm.trans_lt hu)
    obtain ⟨-, v3⟩ := near _ v1 _ (ang v) (v2.symm.trans_lt hv)
    obtain ⟨u4, u5, u6⟩ := hf' u hu
    obtain ⟨v4, v5, v6⟩ := hf' v hv
    have u7 := (congrArg c u2).trans (M.law _ ha _ u1 _).2
    have v7 := (congrArg c v2).trans (M.law _ ha _ v1 _).2
    have duv := h.dist_eq u v (hu.trans_le hρ) (hv.trans_le hρ)
    have m1 : dist y u ∈ I := by
      rw [u2]
      exact (M.law _ ha _ u1 _).1
    have m2 : dist y v ∈ I := by
      rw [v2]
      exact (M.law _ ha _ v1 _).1
    have m3 : dist u v ∈ I := by
      rw [duv]
      exact (M.law _ u1 _ v1 _).1
    have key : sin (radS (f u)) * sin (radS (f v)) * cos (dist (dirS (f u)) (dirS (f v))) =
        sin (radS (f u)) * sin (radS (f v)) * cos (dist (δ (dir u)) (δ (dir v))) := by
      by_cases z : sin (radS (f u)) = 0
      · simp only [z, zero_mul]
      · by_cases z' : sin (radS (f v)) = 0
        · simp only [z', mul_zero, zero_mul]
        · rw [u6 z, v6 z']
    refine M.inj m3 (M.law _ m1 _ m2 _).1 ?_
    rw [(M.law _ m1 _ m2 _).2, duv, (M.law _ u1 _ v1 _).2, hd _ _ u3 v3, cos_sphLaw,
      hS.dist_eq (f u) (f v), cos_sphLaw, u7, v7]
    exact model_dist (M.unit _) u4 u5 v4 v5 key
  · -- the point at the distance `τ` in the direction `ξ`
    obtain ⟨hτ, sτ⟩ := M.small τ τ0 (τ1.le.trans ρ1)
    obtain ⟨t, et⟩ : ∃ t, t = D (rad y) τ (radS ξ) := ⟨_, rfl⟩
    obtain ⟨ht, ct⟩ := M.law _ ha τ hτ (radS ξ)
    obtain ⟨θ, hθ, e1, e2, e3⟩ := M.exists_angle ha hτ (hS.rad_mem ξ)
    rw [← et] at ht ct e1 e2
    have dτ : D (rad y) t θ = τ := by
      refine M.inj (M.law _ ha t ht θ).1 hτ ?_
      rw [(M.law _ ha t ht θ).2]
      linear_combination c (rad y) * ct - ε * s (rad y) * e1 + c τ * M.unit (rad y)
    obtain ⟨st, θr⟩ := near t ht θ hθ (dτ.trans_lt τ1)
    have t0 : 0 < t := lt_of_le_of_ne (M.nonneg t ht).1 fun e => st.ne' (by rw [← e, M.zero])
    -- the direction seen from the apex
    obtain ⟨ω, ω1, ω2⟩ : ∃ ω, dist (dir y) ω = θ ∧ (sin θ ≠ 0 → δ ω = dirS ξ) := by
      rcases hθ.1.eq_or_lt with z | z
      · exact ⟨dir y, (dist_self _).trans z, fun k => absurd (by rw [← z, sin_zero]) k⟩
      · have s1 : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi z (by linarith [pi_gt_three])).ne'
        have k : full := hS.full_of ξ fun e => s1 (e3 (by rw [e, mul_zero]))
        obtain ⟨ω, ω1, ω2⟩ := hp k (dirS ξ) θ z θr
        exact ⟨ω, ω1, fun _ => ω2⟩
    obtain ⟨u, hu, u1, u2⟩ := h.point ω t t0 (M.lt_pi t ht st) (by
      rw [ω1, dτ]
      exact τ1.trans_le hρ)
    have du : dist y u = τ := by
      rw [h.dist_eq y u hy hu, u1, u2, ω1]
      exact dτ
    obtain ⟨f1, -, f3⟩ := hf' u (du.trans_lt τ1)
    rw [du, u1, u2, ω1] at f1
    have c1 : cos (radS (f u)) = cos (radS ξ) := by
      refine mul_left_cancel₀ sτ.ne' ?_
      linear_combination f1 + s (rad y) * ct - c (rad y) * e1 +
        s τ * cos (radS ξ) * M.unit (rad y)
    have r2 : radS (f u) = radS ξ := injOn_cos (hS.rad_mem _) (hS.rad_mem _) c1
    refine ⟨u, du, hS.eq_of r2 fun k => ?_⟩
    rw [f3 (by rw [r2]; exact k), u2]
    refine ω2 fun e => k ?_
    exact (mul_eq_zero.1 (by rw [← e2, e, mul_zero])).resolve_left sτ.ne'

/-! ### The radius -/

/-- The radius of the new cone. If the distance of `y` from the apex is between two bounds, and the third side
is less than `r / C`, then the angle is less than `r`. -/
theorem exists_near (M : IsModel D ε c s I) {R a b : ℝ} (pos : ∀ t, 0 < t → t < R → 0 < s t) (a0 : 0 < a)
    (bR : b < R) : ∃ C : ℝ, 1 ≤ C ∧ ∀ d ∈ I, a ≤ d → d ≤ b → ∀ r, 0 < r → r ≤ 1 →
      0 < r / C ∧ r / C ≤ 1 ∧
        ∀ t ∈ I, ∀ θ ∈ Icc (0 : ℝ) π, D d t θ < r / C → 0 < s t ∧ θ < r := by
  -- a lower bound for the function `s`
  obtain ⟨κ, κ0, hκ⟩ : ∃ κ > 0, ∀ t ∈ Icc (a / 2) ((b + R) / 2), κ ≤ s t := by
    rcases (Icc (a / 2) ((b + R) / 2)).eq_empty_or_nonempty with e | ne
    · refine ⟨1, one_pos, fun t ht => ?_⟩
      rw [e] at ht
      exact False.elim ht
    · obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMinOn ne M.cont.continuousOn
      exact ⟨s x, pos x (by linarith [hx.1]) (by linarith [hx.2]), fun t ht => isMinOn_iff.1 hm t ht⟩
  have d0 : 0 < R - b := sub_pos.2 bR
  have p1 : 0 < 2 / a := div_pos two_pos a0
  have p2 : 0 < 2 / (R - b) := div_pos two_pos d0
  have p3 : 0 < 4 / κ := div_pos four_pos κ0
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + 2 / a + 2 / (R - b) + 4 / κ := ⟨_, rfl⟩
  have C1 : 1 ≤ C := by linarith
  have C0 : 0 < C := by linarith
  refine ⟨C, C1, fun d hd h1 h2 r r0 r1 => ?_⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = r / C := ⟨_, rfl⟩
  rw [← hρ]
  have ρC : ρ * C = r := by
    rw [hρ]
    exact div_mul_cancel₀ _ C0.ne'
  have ρ0 : 0 < ρ := by
    rw [hρ]
    exact div_pos r0 C0
  have aux : ∀ x k : ℝ, 0 < x → k / x ≤ C → k * ρ ≤ r * x := fun x k x0 hx => by
    have k1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx ρ0.le) x0.le
    rwa [ρC, mul_assoc, div_mul_cancel₀ _ x0.ne', mul_comm ρ k] at k1
  have b1 := aux 1 1 one_pos (by linarith)
  have b2 := aux a 2 a0 (by linarith)
  have b3 := aux (R - b) 2 d0 (by linarith)
  have b4 := aux κ 4 κ0 (by linarith)
  have b2' : r * a ≤ a := mul_le_of_le_one_left a0.le r1
  have b3' : r * (R - b) ≤ R - b := mul_le_of_le_one_left d0.le r1
  have ρ1 : ρ ≤ 1 := by linarith
  refine ⟨ρ0, ρ1, fun t ht θ hθ hlt => ?_⟩
  have n := M.near d hd t ht θ
  have lo := M.lower d hd t ht θ
  have σ0 := (M.nonneg _ (M.law d hd t ht θ).1).1
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = D d t θ := ⟨_, rfl⟩
  rw [← hσ] at hlt n lo σ0
  have up := M.upper σ σ0 (hlt.le.trans ρ1)
  obtain ⟨n1, n2⟩ := abs_le.1 n
  have k0 : κ ≤ s d := hκ d ⟨by linarith, by linarith⟩
  have k1 : κ ≤ s t := hκ t ⟨by linarith, by linarith⟩
  refine ⟨κ0.trans_le k1, ?_⟩
  -- the cosine of an angle
  have J : (θ / 4) ^ 2 ≤ 1 - cos θ := by
    have θ0 : 0 ≤ θ / 2 := by linarith [hθ.1]
    obtain ⟨w, hw⟩ : ∃ w, w = 2 / π * (θ / 2) := ⟨_, rfl⟩
    have j1 := mul_le_sin θ0 (by linarith [hθ.2])
    rw [← hw] at j1
    have w0 : 0 ≤ w := by
      rw [hw]
      exact mul_nonneg (div_nonneg zero_le_two pi_pos.le) θ0
    have j3 : w * π = θ := by
      rw [hw]
      field_simp
    have j4 := mul_le_mul_of_nonneg_left pi_le_four w0
    have j5 := pow_le_pow_left₀ (by linarith : 0 ≤ θ / 4) (by linarith : θ / 4 ≤ sin (θ / 2)) 2
    have j6 := cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at j6
    linarith [sin_sq_add_cos_sq (θ / 2), sq_nonneg (sin (θ / 2))]
  have q0 : κ * κ ≤ s d * s t := mul_le_mul k0 k1 κ0.le (κ0.le.trans k0)
  have q1 := mul_le_mul q0 J (sq_nonneg _) ((mul_pos κ0 κ0).le.trans q0)
  have q2 : (κ * (θ / 4)) ^ 2 ≤ σ ^ 2 := by
    refine le_trans (le_of_eq ?_) (q1.trans (lo.trans up))
    ring
  have q3 := (abs_le_of_sq_le_sq' q2 σ0).2
  by_contra hn
  have q4 := mul_le_mul_of_nonneg_left (not_lt.1 hn) κ0.le
  linarith

end IsModel

/-! ### The induction -/

theorem IsConic.exists_hasCone {m : ℕ} {D : ℝ → ℝ → ℝ → ℝ} {Y : Type} [MetricSpace Y] (h : IsConic m D Y)
    (z : Y) : ∃ r, 0 < r ∧ r ≤ 1 ∧ HasCone m D z r := by
  cases m with
  | zero => exact ⟨1, one_pos, le_rfl, trivial⟩
  | succ m =>
    obtain ⟨R, R0, hR⟩ := h.hasCone z
    exact ⟨min R 1, lt_min R0 one_pos, min_le_right _ _, hR.mono (lt_min R0 one_pos) (min_le_left _ _)⟩

/-- Two points at the distance `π` are the suspension of the empty space. -/
theorem exists_isSuspension_pair {L : Type} [MetricSpace L] {p q : L} (pq : dist p q = π)
    (hpq : ∀ y, y = p ∨ y = q) : ∃ rad : L → ℝ, IsSuspension False rad fun _ : L => () := by
  classical
  have ne : q ≠ p := fun e => pi_pos.ne' (by rw [← pq, e, dist_self])
  obtain ⟨g, gp, gq⟩ : ∃ g : L → ℝ, g p = 0 ∧ g q = π :=
    ⟨fun x => if x = p then 0 else π, if_pos rfl, if_neg ne⟩
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) π := ⟨le_rfl, pi_pos.le⟩
  have m1 : π ∈ Icc (0 : ℝ) π := ⟨pi_pos.le, le_rfl⟩
  refine ⟨g, fun x => ?_, fun x k => k ?_, fun x x' => ?_, fun t ht k _ => ?_⟩
  · rcases hpq x with e | e
    · rw [e, gp]
      exact m0
    · rw [e, gq]
      exact m1
  · rcases hpq x with e | e
    · rw [e, gp, sin_zero]
    · rw [e, gq, sin_pi]
  · show dist x x' = sphLaw (g x) (g x') (dist () ())
    rcases hpq x with e | e <;> rcases hpq x' with e' | e'
    · rw [e, e', gp, dist_self, dist_self, sphLaw_self]
    · rw [e, e', gp, gq, pq, sphLaw_zero_left m1]
    · rw [e, e', gp, gq, dist_comm q p, pq, sphLaw_pi_left m0, sub_zero]
    · rw [e, e', gq, dist_self, dist_self, sphLaw_self]
  · have k1 : sin t = 0 := not_not.1 k
    rcases ht.1.eq_or_lt with z | z
    · exact ⟨p, gp.trans z, fun k' => absurd k1 k'⟩
    · rcases ht.2.eq_or_lt with z' | z'
      · exact ⟨q, gq.trans z'.symm, fun k' => absurd k1 k'⟩
      · exact absurd k1 (sin_pos_of_pos_of_lt_pi z z').ne'

/-- A suspension over `L` has, near each point that is not a pole, the coordinates of a cone over `L`. -/
theorem IsSuspension.isConeNear {S L : Type*} [MetricSpace S] [MetricSpace L] {rad : S → ℝ} {dir : S → L}
    (h : IsSuspension True rad dir) {z : S} (z0 : 0 < rad z) (z1 : rad z < π) :
    IsConeNear sphLaw z (min (rad z) (π - rad z)) rad dir := by
  have key : ∀ u, |rad u - rad z| ≤ dist z u := fun u => by
    rw [h.dist_eq z u]
    exact isModel_sphLaw.near _ (h.rad_mem z) _ (h.rad_mem u) _
  refine ⟨lt_min z0 (sub_pos.2 z1), fun u hu => ?_, fun u hu _ => ?_, fun u v _ _ => h.dist_eq u v,
    fun ξ t t0 t1 hD => ?_⟩
  · linarith [(abs_le.1 (key u)).1, hu.trans_le (min_le_left _ _)]
  · linarith [(abs_le.1 (key u)).2, hu.trans_le (min_le_right _ _)]
  · obtain ⟨p, p1, p2⟩ := h.point t ⟨t0.le, (t1 rfl).le⟩ (fun _ => trivial) ξ
    have p3 : dir p = ξ := p2 (sin_pos_of_pos_of_lt_pi t0 (t1 rfl)).ne'
    refine ⟨p, ?_, p1, p3⟩
    rw [h.dist_eq z p, p1, p3]
    exact hD

/-- **The theorem.** Let `Y` have near `y` the coordinates of a cone over `L`. Then a cone chart of `L` at the
direction of `y` gives a cone chart of `Y` at `y`. Its radius is smaller by a factor that depends only on the two
bounds for the distance from the apex. -/
theorem hasCone_of_isConeNear (n : ℕ) : ∀ {D : ℝ → ℝ → ℝ → ℝ}, D = hypLaw ∨ D = sphLaw →
    ∀ {a b : ℝ}, 0 < a → (D = sphLaw → b < π) → ∃ C : ℝ, 1 ≤ C ∧
      ∀ {Y L : Type} [MetricSpace Y] [MetricSpace L], CompactSpace L → IsSpherical L → IsConic n sphLaw L →
        Nonempty (L ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
        ∀ {y : Y} {ε : ℝ} {rad : Y → ℝ} {dir : Y → L}, IsConeNear D y ε rad dir → a ≤ rad y → rad y ≤ b →
          ∀ r, 0 < r → r ≤ 1 → HasCone n sphLaw (dir y) r → HasCone (n + 1) D y (min ε (r / C)) := by
  induction n with
  | zero =>
    intro D hD a b a0 hb
    obtain ⟨κ, c, s, I, R, M, bR, pos⟩ := exists_isModel hD hb
    obtain ⟨C, C1, hC⟩ := M.exists_near pos a0 bR
    refine ⟨C, C1, ?_⟩
    intro Y L iY iL cL hL hc e y ε rad dir h h1 h2 r r0 r1 _
    have hy : dist y y < ε := by
      rw [dist_self]
      exact h.pos
    obtain ⟨ρ0, ρ1, near⟩ := hC _ (M.mem _ (h.rad_pos y hy) (h.rad_lt y hy)) h1 h2 r r0 r1
    have hc' := hc
    obtain ⟨p, q, pq, hpq⟩ := hc'
    obtain ⟨radS, hS⟩ := exists_isSuspension_pair pq hpq
    -- a point close to the direction of `y` is equal to it
    have same : ∀ ω, dist (dir y) ω < r → dir y = ω := fun ω hω => by
      have k : dist (dir y) ω ≠ π := fun k => by linarith [pi_gt_three]
      rcases hpq (dir y) with e1 | e1 <;> rcases hpq ω with e2 | e2
      · rw [e1, e2]
      · exact absurd (by rw [e1, e2, pq]) k
      · exact absurd (by rw [e1, e2, dist_comm, pq]) k
      · rw [e1, e2]
    obtain ⟨dir', h'⟩ := M.isConeAt (δ := fun _ : L => ()) h hL.le_pi r1 hS
      (fun ω k k' => k' (dist_eq_zero.2 (same ω k)))
      (fun ω ω' k k' => by rw [← same ω k, ← same ω' k', dist_self, dist_self, sphLaw_self])
      (fun k => False.elim k) (lt_min h.pos ρ0) ((min_le_right _ _).trans ρ1) (min_le_left _ _)
      (fun t ht θ hθ k => near t ht θ hθ (k.trans_le (min_le_right _ _)))
    exact ⟨L, iL, dir', cL, hL, hc, e, h'⟩
  | succ m ih =>
    intro D hD a b a0 hb
    obtain ⟨κ, c, s, I, R, M, bR, pos⟩ := exists_isModel hD hb
    obtain ⟨C, C1, hC⟩ := M.exists_near pos a0 bR
    refine ⟨C, C1, ?_⟩
    intro Y L iY iL _ hL _ _ y ε rad dir h h1 h2 r r0 r1 hr
    have hy : dist y y < ε := by
      rw [dist_self]
      exact h.pos
    obtain ⟨ρ0, ρ1, near⟩ := hC _ (M.mem _ (h.rad_pos y hy) (h.rad_lt y hy)) h1 h2 r r0 r1
    obtain ⟨L', iL', δ, k1, k2, k3, k4, k5⟩ := hr
    haveI := nonempty_of_sphere k4
    obtain ⟨S, iS, radS, dirS, hS⟩ := exists_isSuspension L' k2.le_pi
    have sS := hS.isSpherical k2
    obtain ⟨dir', h'⟩ := M.isConeAt h hL.le_pi r1 hS (fun _ _ _ => trivial) k5.dist_eq (fun _ => k5.point)
      (lt_min h.pos ρ0) ((min_le_right _ _).trans ρ1) (min_le_left _ _)
      (fun t ht θ hθ k => near t ht θ hθ (k.trans_le (min_le_right _ _)))
    -- the suspension is conic
    have cS : IsConic (m + 1) sphLaw S := by
      intro z
      obtain ⟨z0, z1⟩ := hS.rad_mem z
      rcases z0.eq_or_lt with z0 | z0
      · exact ⟨L', iL', π, dirS, k1, k2, k3, k4, hS.isConeAt_first z0.symm⟩
      rcases z1.eq_or_lt with z1 | z1
      · exact ⟨L', iL', π, dirS, k1, k2, k3, k4, hS.isConeAt_last z1⟩
      obtain ⟨C', -, hC'⟩ := ih (D := sphLaw) (Or.inr rfl) z0 fun _ => z1
      obtain ⟨r', r0', r1', hr'⟩ := k3.exists_hasCone (dirS z)
      obtain ⟨Λ, iΛ, d, q1, q2, q3, q4, q5⟩ :=
        hC' k1 k2 k3 k4 (hS.isConeNear z0 z1) le_rfl le_rfl r' r0' r1' hr'
      exact ⟨Λ, iΛ, _, d, q1, q2, q3, q4, q5⟩
    obtain ⟨e'⟩ := k4
    exact ⟨S, iS, dir', hS.compactSpace, sS, cS, hS.nonempty_homeomorph e', h'⟩

/-! ### Cones with an apex -/

/-- A cone with an apex `y₀` has near `y` the coordinates of a cone. -/
theorem IsConeAt.isConeNear {D : ℝ → ℝ → ℝ → ℝ} (hD : D = hypLaw ∨ D = sphLaw) {Y L : Type*} [MetricSpace Y]
    [MetricSpace L] {y₀ y : Y} {R η : ℝ} {dir : Y → L} (h : IsConeAt D y₀ R dir) (hR : D = sphLaw → R ≤ π)
    (η0 : 0 < η) (h1 : η ≤ dist y₀ y) (h2 : dist y₀ y + η ≤ R) : IsConeNear D y η (dist y₀) dir := by
  have yR : dist y₀ y < R := by linarith
  have lt : ∀ u, dist y u < η → dist y₀ u < R := fun u hu => by linarith [dist_triangle y₀ y u]
  refine ⟨η0, fun u hu => ?_, fun u hu k => (lt u hu).trans_le (hR k),
    fun u v hu hv => h.dist_eq u v (lt u hu) (lt v hv), fun ξ t t0 t1 ht => ?_⟩
  · have k := dist_triangle y₀ u y
    rw [dist_comm u y] at k
    linarith
  · obtain ⟨κ, c, s, I, -, M, -, -⟩ := exists_isModel hD fun k => yR.trans_le (hR k)
    have k := M.near _ (M.mem _ (η0.trans_le h1) fun k => yR.trans_le (hR k)) _ (M.mem t t0 t1)
      (dist (dir y) ξ)
    have tR : t < R := by linarith [le_abs_self (t - dist y₀ y)]
    obtain ⟨u, u1, u2⟩ := h.point ξ t t0 tR
    refine ⟨u, ?_, u1, u2⟩
    rw [h.dist_eq y u yR (u1.trans_lt tR), u1, u2]
    exact ht

/-- The theorem for a cone with an apex. -/
theorem hasCone_of_isConeAt (n : ℕ) : ∀ {D : ℝ → ℝ → ℝ → ℝ} {Y L : Type} [MetricSpace Y] [MetricSpace L],
    IsCurved D Y → CompactSpace L → IsSpherical L → IsConic n sphLaw L →
    Nonempty (L ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
    ∀ {y₀ : Y} {R : ℝ} {dir : Y → L}, IsConeAt D y₀ R dir → ∀ {a b : ℝ}, 0 < a → b < R → ∃ C : ℝ, 1 ≤ C ∧
      ∀ y, a ≤ dist y₀ y → dist y₀ y ≤ b → ∀ r, 0 < r → r ≤ 1 →
        HasCone n sphLaw (dir y) r → HasCone (n + 1) D y (r / C) := by
  intro D Y L _ _ hY cL hL hc e y₀ R dir h a b a0 bR
  -- in the spherical case the radius is at most `π`
  obtain ⟨hD, hR⟩ : (D = hypLaw ∨ D = sphLaw) ∧ (D = sphLaw → R ≤ π) := by
    rcases hY with ⟨e1, -⟩ | ⟨e1, hY⟩
    · exact ⟨Or.inl e1, fun e2 => absurd (e1.symm.trans e2) hypLaw_ne_sphLaw⟩
    · refine ⟨Or.inr e1, fun _ => ?_⟩
      by_contra hn
      have k := not_le.1 hn
      obtain ⟨ξ⟩ := nonempty_of_sphere e
      obtain ⟨u, u1, -⟩ := h.point ξ ((R + π) / 2) (by linarith [pi_pos]) (by linarith)
      linarith [hY.le_pi y₀ u]
  obtain ⟨C, C1, hC⟩ := hasCone_of_isConeNear n hD a0 fun k => bR.trans_le (hR k)
  obtain ⟨η, hη⟩ : ∃ η, η = min (R - b) a := ⟨_, rfl⟩
  have η0 : 0 < η := by
    rw [hη]
    exact lt_min (sub_pos.2 bR) a0
  have η1 : η ≤ R - b := hη.trans_le (min_le_left _ _)
  have η2 : η ≤ a := hη.trans_le (min_le_right _ _)
  have p0 : 0 < 1 / η := one_div_pos.2 η0
  have C0 : 0 < C := one_pos.trans_le C1
  have C2 : 0 < C + 1 / η := add_pos C0 p0
  refine ⟨C + 1 / η, by linarith, fun y h1 h2 r r0 r1 hr => ?_⟩
  have near := h.isConeNear hD hR η0 (η2.trans h1) (by linarith)
  refine (hC cL hL hc e near h1 h2 r r0 r1 hr).mono (div_pos r0 C2) (le_min ?_ ?_)
  · rw [div_le_iff₀ C2, mul_add, mul_one_div_cancel η0.ne']
    linarith [mul_pos η0 C0]
  · rw [div_le_div_iff₀ C2 C0]
    exact mul_le_mul_of_nonneg_left (by linarith) r0.le

/-- **Part B5.4.** -/
theorem coneOfPoint : ConeOfPoint := by
  intro n D Y L _ _ _ _ hY hL hc e y₀ R dir h a b a0 bR
  exact hasCone_of_isConeAt n hY inferInstance hL hc e h a0 bR

end SmoothCAT
