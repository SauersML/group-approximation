import GroupApproximation.SmoothCAT.Conic
import GroupApproximation.SmoothCAT.SphericalConeTheorem

/-!
# The suspension of a metric space

Let `L` be a metric space with distances at most `π`. A point of the suspension of `L` has a distance `rad p` in
`[0, π]` from the first pole and a direction `dir p` in `L`, and the distance of two points is given by the law of
cosines of the unit sphere. At the two poles the direction has no meaning.

* `IsSuspension`: these properties. The parameter `full` is there for the suspension of the empty space, which
  consists of the two poles only.
* `exists_isSuspension`: the suspension exists.
* `IsSuspension.isSpherical`: if `L` is CAT(1), then so is the suspension.
* `IsSuspension.nonempty_homeomorph`: the suspension of a sphere is a sphere.
* `IsSuspension.isConeAt_first`, `IsSuspension.isConeAt_last`: around its poles the suspension is a cone over `L`.
-/

open Set Filter Topology Real

namespace SmoothCAT

/-! ### The law of cosines, for all sides up to `π` -/

theorem sphLaw_mem (a b θ : ℝ) : sphLaw a b θ ∈ Icc (0 : ℝ) π := ⟨arccos_nonneg _, arccos_le_pi _⟩

theorem sphLaw_add_le (a b c α β : ℝ) : sphLaw a c (α + β) ≤ sphLaw a b α + sphLaw b c β := by
  have k := InnerProductGeometry.angle_le_angle_add_angle (sphVec a 0) (sphVec b α) (sphVec c (α + β))
  rwa [angle_sphVec, angle_sphVec, angle_sphVec, sub_zero, sub_zero, add_sub_cancel_left] at k

/-- The triangle inequality in the suspension. -/
theorem sphLaw_tri {a b c α β γ : ℝ} (ha : 0 ≤ sin a) (hb : 0 ≤ sin b) (hc : 0 ≤ sin c) (α1 : α ≤ π)
    (β1 : β ≤ π) (γ0 : 0 ≤ γ) (γ1 : γ ≤ π) (h : γ ≤ α + β) :
    sphLaw a c γ ≤ sphLaw a b α + sphLaw b c β := by
  rcases le_total (α + β) π with k | k
  · exact (sphLaw_mono (mul_nonneg ha hc) γ0 h k).trans (sphLaw_add_le a b c α β)
  · have k1 := sphLaw_add_le a b c α (π - α)
    rw [add_sub_cancel] at k1
    exact (sphLaw_mono (mul_nonneg ha hc) γ0 γ1 le_rfl).trans (k1.trans (add_le_add le_rfl
      (sphLaw_mono (mul_nonneg hb hc) (sub_nonneg.2 α1) (by linarith) β1)))

theorem sphLaw_self (a : ℝ) : sphLaw a a 0 = 0 := by
  unfold sphLaw
  rw [cos_zero, mul_one, ← arccos_one]
  exact congrArg arccos (by linarith [sin_sq_add_cos_sq a])

theorem sphLaw_comm (a b θ : ℝ) : sphLaw a b θ = sphLaw b a θ := by
  unfold sphLaw
  exact congrArg arccos (by ring)

theorem sphLaw_zero_left {b : ℝ} (hb : b ∈ Icc (0 : ℝ) π) (θ : ℝ) : sphLaw 0 b θ = b := by
  unfold sphLaw
  rw [cos_zero, sin_zero, one_mul, zero_mul, zero_mul, add_zero, arccos_cos hb.1 hb.2]

theorem sphLaw_pi_left {b : ℝ} (hb : b ∈ Icc (0 : ℝ) π) (θ : ℝ) : sphLaw π b θ = π - b := by
  unfold sphLaw
  rw [cos_pi, sin_pi, neg_one_mul, zero_mul, zero_mul, add_zero, arccos_neg, arccos_cos hb.1 hb.2]

theorem sphLaw_pi_sub (a b θ : ℝ) : sphLaw (π - a) (π - b) θ = sphLaw a b θ := by
  unfold sphLaw
  rw [cos_pi_sub, cos_pi_sub, sin_pi_sub, sin_pi_sub, neg_mul_neg]

theorem eq_of_sphLaw_eq_zero {a b θ : ℝ} (ha : a ∈ Icc (0 : ℝ) π) (hb : b ∈ Icc (0 : ℝ) π) (h0 : 0 ≤ θ)
    (h1 : θ ≤ π) (h : sphLaw a b θ = 0) : a = b ∧ (sin a ≠ 0 → θ = 0) := by
  have sa := sin_nonneg_of_nonneg_of_le_pi ha.1 ha.2
  have sb := sin_nonneg_of_nonneg_of_le_pi hb.1 hb.2
  have k := cos_sphLaw a b θ
  rw [h, cos_zero] at k
  have p := mul_nonneg (mul_nonneg sa sb) (sub_nonneg.2 (cos_le_one θ))
  have d := cos_sub a b
  have e : a = b := by
    have k1 : cos (a - b) = 1 := le_antisymm (cos_le_one _) (by linarith)
    exact sub_eq_zero.1 ((cos_eq_one_iff_of_lt_of_lt (by linarith [ha.1, hb.2, pi_pos])
      (by linarith [ha.2, hb.1, pi_pos])).1 k1)
  refine ⟨e, fun hs => ?_⟩
  have s0 : 0 < sin a := lt_of_le_of_ne sa (Ne.symm hs)
  rw [← e] at p d k
  rw [sub_self, cos_zero] at d
  have k3 : sin a * sin a * (1 - cos θ) = 0 := le_antisymm (by linarith) p
  have k4 := (mul_eq_zero.1 k3).resolve_left (mul_pos s0 s0).ne'
  exact (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])).1 (by linarith)

/-! ### Suspensions -/

/-- `S` is the suspension of `L`: the point `p` has the distance `rad p` from the first pole and the direction
`dir p`. If `full` is false, then `S` consists of the two poles only. -/
structure IsSuspension (full : Prop) {S L : Type*} [MetricSpace S] [MetricSpace L] (rad : S → ℝ)
    (dir : S → L) : Prop where
  rad_mem : ∀ p, rad p ∈ Icc (0 : ℝ) π
  full_of : ∀ p, sin (rad p) ≠ 0 → full
  dist_eq : ∀ p q, dist p q = sphLaw (rad p) (rad q) (dist (dir p) (dir q))
  point : ∀ t ∈ Icc (0 : ℝ) π, (sin t ≠ 0 → full) → ∀ ξ, ∃ p, rad p = t ∧ (sin t ≠ 0 → dir p = ξ)

/-- The points of the suspension. The poles have the direction `ξ₀`. -/
@[ext]
structure SuspPt (L : Type*) (ξ₀ : L) where
  rad : ℝ
  dir : L
  mem : rad ∈ Icc (0 : ℝ) π
  pole : sin rad = 0 → dir = ξ₀

/-- A space with distances at most `π` has a suspension. -/
theorem exists_isSuspension (L : Type) [MetricSpace L] [ne : Nonempty L] (hL : ∀ x y : L, dist x y ≤ π) :
    ∃ (S : Type) (_ : MetricSpace S) (rad : S → ℝ) (dir : S → L), IsSuspension True rad dir := by
  obtain ⟨ξ₀⟩ := ne
  have sn : ∀ p : SuspPt L ξ₀, 0 ≤ sin p.rad := fun p => sin_nonneg_of_nonneg_of_le_pi p.mem.1 p.mem.2
  let i : MetricSpace (SuspPt L ξ₀) :=
    { dist := fun p q => sphLaw p.rad q.rad (dist p.dir q.dir)
      dist_self := fun p => by
        show sphLaw p.rad p.rad (dist p.dir p.dir) = 0
        rw [dist_self, sphLaw_self]
      dist_comm := fun p q => by
        show sphLaw p.rad q.rad (dist p.dir q.dir) = sphLaw q.rad p.rad (dist q.dir p.dir)
        rw [sphLaw_comm, dist_comm]
      dist_triangle := fun p q w => by
        show sphLaw p.rad w.rad (dist p.dir w.dir) ≤
          sphLaw p.rad q.rad (dist p.dir q.dir) + sphLaw q.rad w.rad (dist q.dir w.dir)
        exact sphLaw_tri (sn p) (sn q) (sn w) (hL _ _) (hL _ _) dist_nonneg (hL _ _) (dist_triangle _ _ _)
      eq_of_dist_eq_zero := by
        intro p q h
        have h : sphLaw p.rad q.rad (dist p.dir q.dir) = 0 := h
        obtain ⟨e1, e2⟩ := eq_of_sphLaw_eq_zero p.mem q.mem dist_nonneg (hL _ _) h
        refine SuspPt.ext e1 ?_
        by_cases s0 : sin p.rad = 0
        · exact (p.pole s0).trans (q.pole (by rw [← e1]; exact s0)).symm
        · exact dist_eq_zero.1 (e2 s0) }
  refine ⟨SuspPt L ξ₀, i, SuspPt.rad, SuspPt.dir, ?_⟩
  exact
    { rad_mem := fun p => p.mem
      full_of := fun _ _ => trivial
      dist_eq := fun _ _ => rfl
      point := fun t ht _ ξ => by
        by_cases s0 : sin t = 0
        · exact ⟨⟨t, ξ₀, ht, fun _ => rfl⟩, rfl, fun k => absurd s0 k⟩
        · exact ⟨⟨t, ξ, ht, fun k => absurd k s0⟩, rfl, fun _ => rfl⟩ }

/-! ### Spheres in coordinates -/

/-- The vector with the first coordinate `t` and the other coordinates `v`. -/
noncomputable def consVec {k : ℕ} (t : ℝ) (v : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (Fin.cons t v.ofLp : Fin (k + 1) → ℝ)

theorem consVec_zero {k : ℕ} (t : ℝ) (v : EuclideanSpace ℝ (Fin k)) : consVec t v 0 = t := rfl

theorem consVec_succ {k : ℕ} (t : ℝ) (v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    consVec t v i.succ = v i := rfl

theorem norm_consVec {k : ℕ} (t : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    ‖consVec t v‖ ^ 2 = t ^ 2 + ‖v‖ ^ 2 := by
  have e : inner ℝ t t = t ^ 2 := by rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [← real_inner_self_eq_norm_sq (consVec t v), ← real_inner_self_eq_norm_sq v, PiLp.inner_apply,
    PiLp.inner_apply, Fin.sum_univ_succ, ← e]
  rfl

theorem consVec_mem {k : ℕ} {t : ℝ} {v : EuclideanSpace ℝ (Fin k)} (h : t ^ 2 + ‖v‖ ^ 2 = 1) :
    consVec t v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
  rw [mem_sphere_zero_iff_norm]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ((norm_consVec t v).trans h)

theorem continuous_consVec {k : ℕ} {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    {g : X → EuclideanSpace ℝ (Fin k)} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => consVec (f x) (g x) := by
  have c : Continuous fun x => (Fin.cons (f x) (g x).ofLp : Fin (k + 1) → ℝ) := by
    refine continuous_pi fun i => ?_
    induction i using Fin.cases with
    | zero => exact hf
    | succ j => exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp hg)
  exact (PiLp.continuous_toLp 2 _).comp c

/-- A space that is a sphere of dimension `m ≥ 0` is not empty. -/
theorem nonempty_of_sphere {L : Type*} [TopologicalSpace L] {m : ℕ}
    (e : Nonempty (L ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) : Nonempty L := by
  obtain ⟨e⟩ := e
  have h : (1 : ℝ) ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin m))‖ ^ 2 = 1 := by
    rw [norm_zero]
    norm_num
  exact ⟨e.symm ⟨consVec 1 0, consVec_mem h⟩⟩

/-! ### Properties of the suspension -/

namespace IsSuspension

variable {full : Prop} {S L : Type*} [MetricSpace S] [MetricSpace L] {rad : S → ℝ} {dir : S → L}

theorem dist_point (h : IsSuspension full rad dir) {p q : S} {t t' : ℝ} {ξ ξ' : L}
    (h1 : rad p = t ∧ (sin t ≠ 0 → dir p = ξ)) (h2 : rad q = t' ∧ (sin t' ≠ 0 → dir q = ξ')) :
    dist p q = sphLaw t t' (dist ξ ξ') := by
  rw [h.dist_eq, h1.1, h2.1]
  by_cases k : sin t = 0
  · simp only [sphLaw, k, zero_mul]
  · by_cases k' : sin t' = 0
    · simp only [sphLaw, k', mul_zero, zero_mul]
    · rw [h1.2 k, h2.2 k']

theorem eq_of (h : IsSuspension full rad dir) {p q : S} (e1 : rad p = rad q)
    (e2 : sin (rad q) ≠ 0 → dir p = dir q) : p = q := by
  have k := h.dist_point (p := p) (q := q) ⟨e1, e2⟩ ⟨rfl, fun _ => rfl⟩
  rw [dist_self, sphLaw_self] at k
  exact dist_eq_zero.1 k

/-- **The suspension of a CAT(1) space is CAT(1).** -/
theorem isSpherical (h : IsSuspension True rad dir) (hL : IsSpherical L) : IsSpherical S :=
  IsSpherical.of_cone_hull hL (fun u v => (h.dist_eq u v).trans_le (sphLaw_mem _ _ _).2) rad dir
    (fun u => (h.rad_mem u).1) (fun u => (h.rad_mem u).2) (fun u v => by rw [h.dist_eq, cos_sphLaw])
    fun _ _ t ht ζ _ => h.point t ht (fun _ => trivial) ζ

/-! ### The poles -/

theorem dist_first (h : IsSuspension full rad dir) {p : S} (hp : rad p = 0) (u : S) : dist p u = rad u := by
  rw [h.dist_eq, hp, sphLaw_zero_left (h.rad_mem u)]

theorem dist_last (h : IsSuspension full rad dir) {p : S} (hp : rad p = π) (u : S) : dist p u = π - rad u := by
  rw [h.dist_eq, hp, sphLaw_pi_left (h.rad_mem u)]

/-- Around the first pole the suspension is a cone over `L`. -/
theorem isConeAt_first (h : IsSuspension True rad dir) {p : S} (hp : rad p = 0) : IsConeAt sphLaw p π dir where
  pos := pi_pos
  dist_eq u v _ _ := by rw [h.dist_first hp, h.dist_first hp, h.dist_eq u v]
  point ξ t t0 t1 := by
    obtain ⟨u, u1, u2⟩ := h.point t ⟨t0.le, t1.le⟩ (fun _ => trivial) ξ
    exact ⟨u, (h.dist_first hp u).trans u1, u2 (sin_pos_of_pos_of_lt_pi t0 t1).ne'⟩

/-- Around the last pole the suspension is a cone over `L`. -/
theorem isConeAt_last (h : IsSuspension True rad dir) {p : S} (hp : rad p = π) : IsConeAt sphLaw p π dir where
  pos := pi_pos
  dist_eq u v _ _ := by rw [h.dist_last hp, h.dist_last hp, sphLaw_pi_sub, h.dist_eq u v]
  point ξ t t0 t1 := by
    obtain ⟨u, u1, u2⟩ := h.point (π - t) ⟨by linarith, by linarith⟩ (fun _ => trivial) ξ
    refine ⟨u, by rw [h.dist_last hp, u1, sub_sub_cancel], u2 ?_⟩
    rw [sin_pi_sub]
    exact (sin_pos_of_pos_of_lt_pi t0 t1).ne'

/-! ### The topology -/

/-- The suspension is a quotient of `[0, π] × L`. -/
theorem exists_map (h : IsSuspension True rad dir) : ∃ q : Icc (0 : ℝ) π × L → S,
    Function.Surjective q ∧ Continuous q ∧
      ∀ x, rad (q x) = (x.1 : ℝ) ∧ (sin (x.1 : ℝ) ≠ 0 → dir (q x) = x.2) := by
  choose q hq using fun x : Icc (0 : ℝ) π × L => h.point x.1 x.1.2 (fun _ => trivial) x.2
  refine ⟨q, fun p => ⟨(⟨rad p, h.rad_mem p⟩, dir p), ?_⟩, ?_, hq⟩
  · obtain ⟨k1, k2⟩ := hq (⟨rad p, h.rad_mem p⟩, dir p)
    exact h.eq_of k1 k2
  · refine continuous_iff_continuousAt.2 fun x₀ => tendsto_iff_dist_tendsto_zero.2 ?_
    have e : ∀ x, dist (q x) (q x₀) = sphLaw x.1 x₀.1 (dist x.2 x₀.2) := fun x => h.dist_point (hq x) (hq x₀)
    have c1 : Continuous fun x : Icc (0 : ℝ) π × L => (x.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have c2 : Continuous fun x : Icc (0 : ℝ) π × L => dist x.2 x₀.2 := continuous_snd.dist continuous_const
    have c3 : Continuous fun x : Icc (0 : ℝ) π × L => cos (x.1 : ℝ) * cos (x₀.1 : ℝ) +
        sin (x.1 : ℝ) * sin (x₀.1 : ℝ) * cos (dist x.2 x₀.2) :=
      ((continuous_cos.comp c1).mul continuous_const).add
        (((continuous_sin.comp c1).mul continuous_const).mul (continuous_cos.comp c2))
    have c : Continuous fun x : Icc (0 : ℝ) π × L => sphLaw x.1 x₀.1 (dist x.2 x₀.2) :=
      continuous_arccos.comp c3
    have t : Tendsto (fun x : Icc (0 : ℝ) π × L => sphLaw x.1 x₀.1 (dist x.2 x₀.2)) (𝓝 x₀)
        (𝓝 (sphLaw x₀.1 x₀.1 (dist x₀.2 x₀.2))) := c.tendsto x₀
    rw [dist_self, sphLaw_self] at t
    exact t.congr fun x => (e x).symm

theorem compactSpace [CompactSpace L] (h : IsSuspension True rad dir) : CompactSpace S := by
  obtain ⟨q, qs, qc, -⟩ := h.exists_map
  rw [← isCompact_univ_iff, ← qs.range_eq]
  exact isCompact_range qc

/-- **The suspension of a sphere is a sphere.** -/
theorem nonempty_homeomorph [CompactSpace L] [ne : Nonempty L] (h : IsSuspension True rad dir) {k : ℕ}
    (e : L ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) := by
  obtain ⟨ξ₀⟩ := ne
  obtain ⟨q, qs, qc, hq⟩ := h.exists_map
  haveI := h.compactSpace
  have en : ∀ ξ, ‖(e ξ : EuclideanSpace ℝ (Fin k))‖ = 1 := fun ξ => mem_sphere_zero_iff_norm.1 (e ξ).2
  obtain ⟨F, hF⟩ : ∃ F : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, ∀ p,
      (F p : EuclideanSpace ℝ (Fin (k + 1))) =
        consVec (cos (rad p)) (sin (rad p) • (e (dir p) : EuclideanSpace ℝ (Fin k))) :=
    ⟨fun p => ⟨consVec (cos (rad p)) (sin (rad p) • (e (dir p) : EuclideanSpace ℝ (Fin k))), consVec_mem (by
      rw [norm_smul, en, mul_one, Real.norm_eq_abs, sq_abs]
      linarith [sin_sq_add_cos_sq (rad p)])⟩, fun _ => rfl⟩
  have cF : Continuous F := by
    have qq : IsQuotientMap q := qc.isClosedMap.isQuotientMap qc qs
    refine qq.continuous_iff.2 (continuous_induced_rng.2 ?_)
    have c1 : Continuous fun x : Icc (0 : ℝ) π × L => (x.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have c2 : Continuous fun x : Icc (0 : ℝ) π × L => (e x.2 : EuclideanSpace ℝ (Fin k)) :=
      continuous_subtype_val.comp (e.continuous.comp continuous_snd)
    refine (continuous_consVec (continuous_cos.comp c1) ((continuous_sin.comp c1).smul c2)).congr fun x => ?_
    show consVec (cos (x.1 : ℝ)) (sin (x.1 : ℝ) • (e x.2 : EuclideanSpace ℝ (Fin k))) =
      (F (q x) : EuclideanSpace ℝ (Fin (k + 1)))
    rw [hF, (hq x).1]
    by_cases k0 : sin (x.1 : ℝ) = 0
    · rw [k0, zero_smul, zero_smul]
    · rw [(hq x).2 k0]
  have iF : Function.Injective F := fun p p' hp => by
    have k1 : consVec (cos (rad p)) (sin (rad p) • (e (dir p) : EuclideanSpace ℝ (Fin k))) =
        consVec (cos (rad p')) (sin (rad p') • (e (dir p') : EuclideanSpace ℝ (Fin k))) :=
      (hF p).symm.trans ((congrArg Subtype.val hp).trans (hF p'))
    have k2 : cos (rad p) = cos (rad p') := (consVec_zero _ _).symm.trans
      ((congrArg (fun w : EuclideanSpace ℝ (Fin (k + 1)) => w 0) k1).trans (consVec_zero _ _))
    have k3 := injOn_cos (h.rad_mem p) (h.rad_mem p') k2
    refine h.eq_of k3 fun s0 => ?_
    have k4 : sin (rad p) • (e (dir p) : EuclideanSpace ℝ (Fin k)) =
        sin (rad p') • (e (dir p') : EuclideanSpace ℝ (Fin k)) := by
      ext i
      exact (consVec_succ _ _ i).symm.trans
        ((congrArg (fun w : EuclideanSpace ℝ (Fin (k + 1)) => w i.succ) k1).trans (consVec_succ _ _ i))
    rw [k3] at k4
    exact e.injective (Subtype.ext (smul_right_injective _ s0 k4))
  have sF : Function.Surjective F := by
    rintro ⟨w, hw⟩
    have n1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
    obtain ⟨t, v, rfl⟩ : ∃ (t : ℝ) (v : EuclideanSpace ℝ (Fin k)), consVec t v = w :=
      ⟨w 0, WithLp.toLp 2 fun i => w i.succ, by
        ext i
        induction i using Fin.cases with
        | zero => rfl
        | succ j => rfl⟩
    have n2 : t ^ 2 + ‖v‖ ^ 2 = 1 := by rw [← norm_consVec, n1, one_pow]
    have t1 : -1 ≤ t ∧ t ≤ 1 := abs_le_of_sq_le_sq' (by linarith [sq_nonneg ‖v‖]) zero_le_one
    have cT : cos (arccos t) = t := cos_arccos t1.1 t1.2
    have sT : sin (arccos t) = ‖v‖ := by
      have n3 : 1 - t ^ 2 = ‖v‖ ^ 2 := by linarith
      rw [sin_arccos, n3, sqrt_sq (norm_nonneg v)]
    -- the direction of `v`
    obtain ⟨ξ, hξ⟩ : ∃ ξ, ‖v‖ • (e ξ : EuclideanSpace ℝ (Fin k)) = v := by
      by_cases h0 : ‖v‖ = 0
      · refine ⟨ξ₀, ?_⟩
        rw [h0, zero_smul]
        exact (norm_eq_zero.1 h0).symm
      · have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
        refine ⟨e.symm ⟨_, hu⟩, ?_⟩
        rw [e.apply_symm_apply]
        exact smul_inv_smul₀ h0 v
    obtain ⟨p, p1, p2⟩ := h.point (arccos t) ⟨arccos_nonneg t, arccos_le_pi t⟩ (fun _ => trivial) ξ
    refine ⟨p, Subtype.ext ((hF p).trans ?_)⟩
    show consVec (cos (rad p)) (sin (rad p) • (e (dir p) : EuclideanSpace ℝ (Fin k))) = consVec t v
    rw [p1, cT, sT]
    by_cases s0 : ‖v‖ = 0
    · rw [s0, zero_smul, norm_eq_zero.1 s0]
    · rw [p2 (by rw [sT]; exact s0), hξ]
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨iF, sF⟩) cF⟩

end IsSuspension

end SmoothCAT
