import GroupApproximation.SmoothCAT.Shape
import GroupApproximation.SmoothCAT.TwoLaws

/-!
# The lens at the apex of a cone is a double cone over a disc

`lensesAreDiscs`: if the balls of the link are discs, then the small lenses of `Shape` are discs times an interval,
with the segments over the boundary contracted.

Let `z` be the apex, `d = dist z o'`, and let `c` be the cosine of the angle at `z` between `o'` and a point `x` with
`dist z x = a`. By the law of cosines both conditions for `x` are linear in `c`: they say that `lensFun` is
nonnegative or nonpositive (`IsConeAt.law_iff`). As functions of `a` these functions have a bounded second derivative,
and at `a = 0` they are larger than the bound times `a₁ ^ 2`, where `a₁` is the distance at which the two faces meet.
So on each ray the lens is an interval `[0, A ω]` (`pos_of_second`, `exists_lens_radius`). It ends on the lower face
if the angle is at most `θ₁`, and on the upper face if it is at least `θ₁`. The angle `θ₁` is a little smaller than
`π / 2`, so both parts of the link are discs, and they have the same boundary.

* `exists_ball_map`, `exists_split`: the two discs get charts that agree on the boundary, by the extension of a map of
  the sphere to the ball along the rays.
* `exists_lens`: the cone over the union of the two discs is the ball times an interval, with the segments over the
  boundary contracted. The map sends `(p, s)` to the point with the radius `r = ‖p‖ + |s| * (1 - ‖p‖)` and the direction
  `p / r` in the first disc if `s ≤ 0`, and in the second disc if `0 ≤ s`.
-/

open Set Metric Filter Topology

namespace SmoothCAT

set_option linter.unusedSectionVars false

/-! ### From the sphere to the ball -/

section Ball

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem norm_inv_smul_self {v : V} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

/-- A map of the unit sphere extends to the ball, along the rays. -/
theorem exists_ball_map {g : V → V} (hc : ContinuousOn g (sphere 0 1))
    (hn : ∀ v, ‖v‖ = 1 → ‖g v‖ = 1) :
    ∃ G : closedBall (0 : V) 1 → closedBall (0 : V) 1, Continuous G ∧
      (∀ x, ‖(G x : V)‖ = ‖(x : V)‖) ∧
      ∀ x, (G x : V) = ‖(x : V)‖ • g (‖(x : V)‖⁻¹ • (x : V)) := by
  have n : ∀ v : V, ‖‖v‖ • g (‖v‖⁻¹ • v)‖ = ‖v‖ := fun v => by
    rcases eq_or_ne v 0 with hv | hv
    · rw [hv, norm_zero, zero_smul, norm_zero]
    · rw [norm_smul, norm_norm, hn _ (norm_inv_smul_self hv), mul_one]
  have c : Continuous fun v : V => ‖v‖ • g (‖v‖⁻¹ • v) := by
    refine continuous_iff_continuousAt.2 fun v => ?_
    rcases eq_or_ne v 0 with hv | hv
    · have k : Tendsto (fun v : V => ‖v‖ • g (‖v‖⁻¹ • v)) (𝓝 0) (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.2 (tendsto_norm_zero.congr fun v => (n v).symm)
      have k0 : ‖v‖ • g (‖v‖⁻¹ • v) = 0 := by rw [hv, norm_zero, zero_smul]
      have k1 : Tendsto (fun v : V => ‖v‖ • g (‖v‖⁻¹ • v)) (𝓝 v) (𝓝 (‖v‖ • g (‖v‖⁻¹ • v))) := by
        rw [k0, hv]
        exact k
      exact k1
    · have c0 : ContinuousOn (fun v : V => ‖v‖) {v : V | v ≠ 0} := continuous_norm.continuousOn
      have c1 : ContinuousOn (fun v : V => ‖v‖⁻¹) {v : V | v ≠ 0} :=
        c0.inv₀ fun _ hv => norm_ne_zero_iff.2 hv
      have k1 : ContinuousOn (fun v : V => ‖v‖⁻¹ • v) {v : V | v ≠ 0} := c1.smul continuousOn_id
      have k2 : ContinuousOn (fun v : V => g (‖v‖⁻¹ • v)) {v : V | v ≠ 0} :=
        hc.comp k1 fun _ hv => mem_sphere_zero_iff_norm.2 (norm_inv_smul_self hv)
      have k3 : ContinuousOn (fun v : V => ‖v‖ • g (‖v‖⁻¹ • v)) {v : V | v ≠ 0} :=
        c0.smul k2
      exact k3.continuousAt (isOpen_ne.mem_nhds hv)
  exact ⟨fun x => ⟨‖(x : V)‖ • g (‖(x : V)‖⁻¹ • (x : V)),
      mem_closedBall_zero_iff.2 ((n x).le.trans (mem_closedBall_zero_iff.1 x.2))⟩,
    (c.comp continuous_subtype_val).subtype_mk _, fun x => n x, fun _ => rfl⟩

/-- Two balls in `L` with the images `L₁` and `L₂`, that agree on the unit sphere and meet only there. -/
structure IsSplit {L : Type*} [TopologicalSpace L] (φ₁ φ₂ : closedBall (0 : V) 1 → L)
    (L₁ L₂ : Set L) : Prop where
  cont₁ : Continuous φ₁
  cont₂ : Continuous φ₂
  inj₁ : Function.Injective φ₁
  inj₂ : Function.Injective φ₂
  range₁ : range φ₁ = L₁
  range₂ : range φ₂ = L₂
  glue : ∀ y, ‖(y : V)‖ = 1 → φ₁ y = φ₂ y
  end₁ : ∀ y, φ₁ y ∈ L₂ → ‖(y : V)‖ = 1
  end₂ : ∀ y, φ₂ y ∈ L₁ → ‖(y : V)‖ = 1

/-- Two discs that meet in their boundaries have charts that agree there. -/
theorem exists_split {L : Type*} [TopologicalSpace L] {L₁ L₂ : Set L}
    (f₁ : L₁ ≃ₜ closedBall (0 : V) 1) (f₂ : L₂ ≃ₜ closedBall (0 : V) 1)
    (h₁ : ∀ x : L₁, (x : L) ∈ L₂ ↔ ‖(f₁ x : V)‖ = 1)
    (h₂ : ∀ x : L₂, (x : L) ∈ L₁ ↔ ‖(f₂ x : V)‖ = 1) :
    ∃ φ₁ φ₂ : closedBall (0 : V) 1 → L, IsSplit φ₁ φ₂ L₁ L₂ := by
  have bl : ∀ v : V, ‖v‖ = 1 → v ∈ closedBall (0 : V) 1 := fun _ h =>
    mem_closedBall_zero_iff.2 h.le
  have cr : ∀ (v : V) (h : ‖v‖ = 1), ((f₁.symm ⟨v, bl v h⟩ : L₁) : L) ∈ L₂ := fun _ h =>
    (h₁ _).2 (by
      rw [f₁.apply_symm_apply]
      exact h)
  -- the change of charts on the sphere
  obtain ⟨g, hg⟩ : ∃ g : V → V, ∀ v (h : ‖v‖ = 1),
      g v = (f₂ ⟨f₁.symm ⟨v, bl v h⟩, cr v h⟩ : V) :=
    ⟨fun v => if h : ‖v‖ = 1 then (f₂ ⟨f₁.symm ⟨v, bl v h⟩, cr v h⟩ : V) else 0,
      fun _ h => dif_pos h⟩
  have g1 : ∀ v, ‖v‖ = 1 → ‖g v‖ = 1 := fun v h => by
    rw [hg v h]
    exact (h₂ _).1 (f₁.symm ⟨v, bl v h⟩).2
  have g2 : ContinuousOn g (sphere 0 1) := by
    have s : ∀ v : sphere (0 : V) 1, ‖(v : V)‖ = 1 := fun v => mem_sphere_zero_iff_norm.1 v.2
    have c1 : Continuous fun v : sphere (0 : V) 1 => f₁.symm ⟨(v : V), bl v (s v)⟩ :=
      f₁.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
    have c2 : Continuous fun v : sphere (0 : V) 1 =>
        (⟨f₁.symm ⟨(v : V), bl v (s v)⟩, cr v (s v)⟩ : L₂) :=
      (continuous_subtype_val.comp c1).subtype_mk _
    have c3 : Continuous fun v : sphere (0 : V) 1 =>
        (f₂ ⟨f₁.symm ⟨(v : V), bl v (s v)⟩, cr v (s v)⟩ : V) :=
      continuous_subtype_val.comp (f₂.continuous.comp c2)
    exact continuousOn_iff_continuous_restrict.2 (c3.congr fun v => (hg v (s v)).symm)
  have g3 : ∀ v w, ‖v‖ = 1 → ‖w‖ = 1 → g v = g w → v = w := fun v w hv hw h => by
    rw [hg v hv, hg w hw] at h
    have k0 := congrArg (Subtype.val : L₂ → L) (f₂.injective (Subtype.ext h))
    have k1 : ((f₁.symm ⟨v, bl v hv⟩ : L₁) : L) = (f₁.symm ⟨w, bl w hw⟩ : L₁) := k0
    have k2 := f₁.symm.injective (Subtype.ext k1)
    exact congrArg (Subtype.val : closedBall (0 : V) 1 → V) k2
  have g4 : ∀ u, ‖u‖ = 1 → ∃ v, ‖v‖ = 1 ∧ g v = u := fun u hu => by
    have o1 : ((f₂.symm ⟨u, bl u hu⟩ : L₂) : L) ∈ L₁ := (h₂ _).2 (by
      rw [f₂.apply_symm_apply]
      exact hu)
    have o2 : ‖(f₁ ⟨f₂.symm ⟨u, bl u hu⟩, o1⟩ : V)‖ = 1 := (h₁ _).1 (f₂.symm ⟨u, bl u hu⟩).2
    have o3 := congrArg (Subtype.val : L₁ → L)
      (f₁.symm_apply_apply ⟨f₂.symm ⟨u, bl u hu⟩, o1⟩)
    have o4 : (⟨f₁.symm ⟨(f₁ ⟨f₂.symm ⟨u, bl u hu⟩, o1⟩ : V), bl _ o2⟩, cr _ o2⟩ : L₂) =
        f₂.symm ⟨u, bl u hu⟩ := Subtype.ext o3
    exact ⟨(f₁ ⟨f₂.symm ⟨u, bl u hu⟩, o1⟩ : V), o2,
      (hg _ o2).trans ((congrArg (fun t : L₂ => (f₂ t : V)) o4).trans
        (congrArg (Subtype.val : closedBall (0 : V) 1 → V) (f₂.apply_symm_apply ⟨u, bl u hu⟩)))⟩
  -- its extension to the ball
  obtain ⟨G, G1, G2, G3⟩ := exists_ball_map g2 g1
  have can : ∀ (c : ℝ) (a b : V), c ≠ 0 → c • a = c • b → a = b := fun _ a _ hc h => by
    rw [← inv_smul_smul₀ hc a, h, inv_smul_smul₀ hc]
  have G4 : Function.Injective G := fun x y h => by
    have e : (G x : V) = G y := congrArg (Subtype.val : closedBall (0 : V) 1 → V) h
    have n : ‖(x : V)‖ = ‖(y : V)‖ := by rw [← G2 x, ← G2 y, h]
    rcases eq_or_ne (x : V) 0 with hx | hx
    · have hy : (y : V) = 0 := norm_eq_zero.1 (by rw [← n, hx, norm_zero])
      exact Subtype.ext (hx.trans hy.symm)
    · have hy : (y : V) ≠ 0 := norm_ne_zero_iff.1 (by
        rw [← n]
        exact norm_ne_zero_iff.2 hx)
      have nx := norm_ne_zero_iff.2 hx
      have uy := norm_inv_smul_self hy
      rw [G3 x, G3 y, ← n] at e
      rw [← n] at uy
      have k := g3 _ _ (norm_inv_smul_self hx) uy (can _ _ _ nx e)
      exact Subtype.ext (can _ _ _ (inv_ne_zero nx) k)
  have G5 : Function.Surjective G := fun y => by
    rcases eq_or_ne (y : V) 0 with hy | hy
    · have k : (G y : V) = 0 := norm_eq_zero.1 (by rw [G2, hy, norm_zero])
      exact ⟨y, Subtype.ext (k.trans hy.symm)⟩
    · have ny := norm_ne_zero_iff.2 hy
      obtain ⟨v, v1, hv⟩ := g4 _ (norm_inv_smul_self hy)
      have nx : ‖‖(y : V)‖ • v‖ = ‖(y : V)‖ := by rw [norm_smul, norm_norm, v1, mul_one]
      obtain ⟨x, hx⟩ : ∃ x : closedBall (0 : V) 1, (x : V) = ‖(y : V)‖ • v :=
        ⟨⟨‖(y : V)‖ • v, mem_closedBall_zero_iff.2 (nx.le.trans (mem_closedBall_zero_iff.1 y.2))⟩,
          rfl⟩
      refine ⟨x, Subtype.ext ?_⟩
      rw [G3, hx, nx, inv_smul_smul₀ ny, hv, smul_inv_smul₀ ny]
  have G6 : ∀ (y : closedBall (0 : V) 1) (h : ‖(y : V)‖ = 1),
      f₂.symm (G y) = ⟨f₁.symm y, cr y h⟩ := fun y h => by
    have k : (G y : V) = g y := by rw [G3, h, inv_one, one_smul, one_smul]
    have k1 : G y = f₂ ⟨f₁.symm y, cr y h⟩ := Subtype.ext (k.trans (hg y h))
    exact (congrArg f₂.symm k1).trans (f₂.symm_apply_apply _)
  exact ⟨fun y => (f₁.symm y : L), fun y => (f₂.symm (G y) : L),
    { cont₁ := continuous_subtype_val.comp f₁.symm.continuous
      cont₂ := continuous_subtype_val.comp (f₂.symm.continuous.comp G1)
      inj₁ := fun _ _ h => f₁.symm.injective (Subtype.ext h)
      inj₂ := fun _ _ h => G4 (f₂.symm.injective (Subtype.ext h))
      range₁ := by
        refine Subset.antisymm ?_ fun ω h => ?_
        · rintro _ ⟨y, rfl⟩
          exact (f₁.symm y).2
        · exact ⟨f₁ ⟨ω, h⟩, congrArg (Subtype.val : L₁ → L) (f₁.symm_apply_apply ⟨ω, h⟩)⟩
      range₂ := by
        refine Subset.antisymm ?_ fun ω h => ?_
        · rintro _ ⟨y, rfl⟩
          exact (f₂.symm (G y)).2
        · obtain ⟨y, hy⟩ := G5 (f₂ ⟨ω, h⟩)
          exact ⟨y, congrArg (Subtype.val : L₂ → L)
            ((congrArg f₂.symm hy).trans (f₂.symm_apply_apply ⟨ω, h⟩))⟩
      glue := fun y h => (congrArg (Subtype.val : L₂ → L) (G6 y h)).symm
      end₁ := fun y h => by
        have k := (h₁ (f₁.symm y)).1 h
        rwa [f₁.apply_symm_apply] at k
      end₂ := fun y h => by
        have k := (h₂ (f₂.symm (G y))).1 h
        rwa [f₂.apply_symm_apply, G2] at k }⟩

/-! ### The ball times an interval, as a cone -/

/-- The ball times an interval. -/
abbrev Drum (V : Type*) [NormedAddCommGroup V] : Type _ :=
  closedBall (0 : V) 1 × Icc (-1 : ℝ) 1

/-- The radius `r` and the direction `δ` of the points of the ball times an interval, as a cone over the union
of two discs. `y` is the direction in the chart of the disc. -/
structure IsPolar {L : Type*} (φ₁ φ₂ : closedBall (0 : V) 1 → L) (r : Drum V → ℝ) (δ : Drum V → L)
    (y : Drum V → closedBall (0 : V) 1) : Prop where
  r_eq : ∀ q, r q = ‖(q.1 : V)‖ + |(q.2 : ℝ)| * (1 - ‖(q.1 : V)‖)
  y_eq : ∀ q, (y q : V) = (r q)⁻¹ • (q.1 : V)
  low : ∀ q, (q.2 : ℝ) ≤ 0 → δ q = φ₁ (y q)
  up : ∀ q, 0 < (q.2 : ℝ) → δ q = φ₂ (y q)

theorem drum_bounds (q : Drum V) :
    ‖(q.1 : V)‖ ≤ ‖(q.1 : V)‖ + |(q.2 : ℝ)| * (1 - ‖(q.1 : V)‖) ∧
      ‖(q.1 : V)‖ + |(q.2 : ℝ)| * (1 - ‖(q.1 : V)‖) ≤ 1 := by
  have n1 : ‖(q.1 : V)‖ ≤ 1 := mem_closedBall_zero_iff.1 q.1.2
  have s1 : |(q.2 : ℝ)| ≤ 1 := abs_le.2 q.2.2
  have k := mul_nonneg (abs_nonneg (q.2 : ℝ)) (sub_nonneg.2 n1)
  have k' := mul_le_mul_of_nonneg_right s1 (sub_nonneg.2 n1)
  constructor <;> linarith

theorem exists_drum_polar {L : Type*} (φ₁ φ₂ : closedBall (0 : V) 1 → L) :
    ∃ r δ y, IsPolar φ₁ φ₂ r δ y := by
  obtain ⟨r, hr⟩ : ∃ r : Drum V → ℝ, ∀ q, r q = ‖(q.1 : V)‖ + |(q.2 : ℝ)| * (1 - ‖(q.1 : V)‖) :=
    ⟨_, fun _ => rfl⟩
  have n : ∀ q : Drum V, ‖(r q)⁻¹ • (q.1 : V)‖ ≤ 1 := fun q => by
    have k1 : ‖(q.1 : V)‖ ≤ r q := by
      rw [hr]
      exact (drum_bounds q).1
    have k2 : 0 ≤ r q := (norm_nonneg _).trans k1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg k2]
    exact inv_mul_le_one_of_le₀ k1 k2
  obtain ⟨y, hy⟩ : ∃ y : Drum V → closedBall (0 : V) 1, ∀ q, (y q : V) = (r q)⁻¹ • (q.1 : V) :=
    ⟨fun q => ⟨(r q)⁻¹ • (q.1 : V), mem_closedBall_zero_iff.2 (n q)⟩, fun _ => rfl⟩
  exact ⟨r, fun q => if (q.2 : ℝ) ≤ 0 then φ₁ (y q) else φ₂ (y q), y,
    { r_eq := hr
      y_eq := hy
      low := fun _ h => if_pos h
      up := fun _ h => if_neg (not_le.2 h) }⟩

section Polar

variable {L : Type*} [TopologicalSpace L] {L₁ L₂ : Set L} {φ₁ φ₂ : closedBall (0 : V) 1 → L}
  {r : Drum V → ℝ} {δ : Drum V → L} {y : Drum V → closedBall (0 : V) 1} {p q : Drum V}

theorem IsPolar.le (hp : IsPolar φ₁ φ₂ r δ y) (q : Drum V) : ‖(q.1 : V)‖ ≤ r q := by
  rw [hp.r_eq]
  exact (drum_bounds q).1

theorem IsPolar.mem (hp : IsPolar φ₁ φ₂ r δ y) (q : Drum V) : r q ∈ Icc (0 : ℝ) 1 := by
  refine ⟨(norm_nonneg _).trans (hp.le q), ?_⟩
  rw [hp.r_eq]
  exact (drum_bounds q).2

theorem IsPolar.smul (hp : IsPolar φ₁ φ₂ r δ y) (h : r q ≠ 0) :
    r q • (y q : V) = (q.1 : V) := by
  rw [hp.y_eq, smul_inv_smul₀ h]

theorem IsPolar.norm_eq (hp : IsPolar φ₁ φ₂ r δ y) (h : r q ≠ 0) :
    ‖(q.1 : V)‖ = r q * ‖(y q : V)‖ := by
  have k := congrArg norm (hp.smul h)
  rw [norm_smul, Real.norm_of_nonneg (hp.mem q).1] at k
  exact k.symm

theorem IsPolar.one_iff (hp : IsPolar φ₁ φ₂ r δ y) :
    r q = 1 ↔ |(q.2 : ℝ)| = 1 ∨ ‖(q.1 : V)‖ = 1 := by
  have k : 1 - r q = (1 - |(q.2 : ℝ)|) * (1 - ‖(q.1 : V)‖) := by
    rw [hp.r_eq]
    ring
  constructor
  · intro h
    rw [h, sub_self] at k
    rcases mul_eq_zero.1 k.symm with h1 | h1
    · left
      linarith
    · right
      linarith
  · rintro (h | h)
    · rw [h, sub_self, zero_mul] at k
      linarith
    · rw [h, sub_self, mul_zero] at k
      linarith

theorem IsPolar.radial (hp : IsPolar φ₁ φ₂ r δ y) (h : ‖(q.1 : V)‖ = r q) :
    ‖(q.1 : V)‖ = 1 ∨ (q.2 : ℝ) = 0 := by
  have k : |(q.2 : ℝ)| * (1 - ‖(q.1 : V)‖) = 0 := by linarith [hp.r_eq q]
  rcases mul_eq_zero.1 k with h1 | h1
  · exact Or.inr (abs_eq_zero.1 h1)
  · left
    linarith

theorem IsPolar.unit (hp : IsPolar φ₁ φ₂ r δ y) (h : ‖(q.1 : V)‖ = 1) :
    r q = 1 ∧ (y q : V) = (q.1 : V) ∧ ‖(y q : V)‖ = 1 := by
  have h1 : r q = 1 := hp.one_iff.2 (Or.inr h)
  have h2 : (y q : V) = (q.1 : V) := by rw [hp.y_eq, h1, inv_one, one_smul]
  exact ⟨h1, h2, by rw [h2, h]⟩

theorem IsPolar.glue₁ (hp : IsPolar φ₁ φ₂ r δ y) (hs : IsSplit φ₁ φ₂ L₁ L₂)
    (h : ‖(y q : V)‖ = 1) : δ q = φ₁ (y q) := by
  rcases le_or_gt (q.2 : ℝ) 0 with k | k
  · exact hp.low q k
  · exact (hp.up q k).trans (hs.glue _ h).symm

theorem IsPolar.glue₂ (hp : IsPolar φ₁ φ₂ r δ y) (hs : IsSplit φ₁ φ₂ L₁ L₂)
    (h : ‖(y q : V)‖ = 1) : δ q = φ₂ (y q) :=
  (hp.glue₁ hs h).trans (hs.glue _ h)

theorem IsPolar.fst (hp : IsPolar φ₁ φ₂ r δ y) (e : r p = r q) (h0 : r p ≠ 0) (h : y p = y q) :
    p.1 = q.1 := by
  have k := hp.smul h0
  rw [e, h, hp.smul (q := q) fun k => h0 (e.trans k)] at k
  exact Subtype.ext k.symm

theorem IsPolar.snd (hp : IsPolar φ₁ φ₂ r δ y) (e : r p = r q) (h : p.1 = q.1) :
    ‖(p.1 : V)‖ = 1 ∨ |(p.2 : ℝ)| = |(q.2 : ℝ)| := by
  have k1 := hp.r_eq p
  have k2 := hp.r_eq q
  rw [← h] at k2
  have k : (|(p.2 : ℝ)| - |(q.2 : ℝ)|) * (1 - ‖(p.1 : V)‖) = 0 := by
    linear_combination e - k1 + k2
  rcases mul_eq_zero.1 k with h1 | h1
  · exact Or.inr (sub_eq_zero.1 h1)
  · left
    linarith

/-- Two points on different sides of the ball with the same radius and direction. -/
theorem IsPolar.mixed (hp : IsPolar φ₁ φ₂ r δ y) (hs : IsSplit φ₁ φ₂ L₁ L₂) (e : r p = r q)
    (h0 : r p ≠ 0) (hδ : δ p = δ q) (h1 : (p.2 : ℝ) ≤ 0) (h2 : 0 < (q.2 : ℝ)) :
    p.1 = q.1 ∧ ‖(p.1 : V)‖ = 1 := by
  have k1 := hp.low p h1
  have k2 := hp.up q h2
  have k3 : φ₂ (y q) ∈ L₁ := by
    rw [← hs.range₁, ← k2, ← hδ, k1]
    exact mem_range_self _
  have k4 := hs.end₂ _ k3
  have k5 : y p = y q := hs.inj₁ (k1.symm.trans (hδ.trans (k2.trans (hs.glue _ k4).symm)))
  have k6 := hp.fst e h0 k5
  have k7 : ‖(q.1 : V)‖ = r q := by
    rw [hp.norm_eq (q := q) fun k => h0 (e.trans k), k4, mul_one]
  rcases hp.radial k7 with k8 | k8
  · exact ⟨k6, by
      rw [k6]
      exact k8⟩
  · exact absurd k8 h2.ne'

theorem IsPolar.continuous_r (hp : IsPolar φ₁ φ₂ r δ y) : Continuous r := by
  have c1 : Continuous fun q : Drum V => ‖(q.1 : V)‖ :=
    (continuous_subtype_val.comp continuous_fst).norm
  have c2 : Continuous fun q : Drum V => |(q.2 : ℝ)| :=
    (continuous_subtype_val.comp continuous_snd).abs
  have c3 : Continuous fun q : Drum V => ‖(q.1 : V)‖ + |(q.2 : ℝ)| * (1 - ‖(q.1 : V)‖) :=
    c1.add (c2.mul (continuous_const.sub c1))
  exact c3.congr fun q => (hp.r_eq q).symm

/-- The direction is continuous except at the apex. -/
theorem IsPolar.continuous_dir (hp : IsPolar φ₁ φ₂ r δ y) (hs : IsSplit φ₁ φ₂ L₁ L₂) :
    Continuous fun q : ({q | r q ≠ 0} : Set (Drum V)) => δ q := by
  have c0 : Continuous fun q : ({q | r q ≠ 0} : Set (Drum V)) => r q :=
    hp.continuous_r.comp continuous_subtype_val
  have c1 : Continuous fun q : ({q | r q ≠ 0} : Set (Drum V)) => ((q : Drum V).1 : V) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have c2 : Continuous fun q : ({q | r q ≠ 0} : Set (Drum V)) => ((q : Drum V).2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have c3 : Continuous fun q : ({q | r q ≠ 0} : Set (Drum V)) =>
      (r q)⁻¹ • ((q : Drum V).1 : V) := (c0.inv₀ fun q => q.2).smul c1
  have c4 : Continuous fun q : ({q | r q ≠ 0} : Set (Drum V)) => (y q : V) :=
    c3.congr fun q => (hp.y_eq q).symm
  have c5 : Continuous fun q : ({q | r q ≠ 0} : Set (Drum V)) => y q :=
    continuous_induced_rng.2 c4
  have k := Continuous.if_le (hs.cont₁.comp c5) (hs.cont₂.comp c5) c2
    (continuous_const (y := (0 : ℝ))) fun q (hq : ((q : Drum V).2 : ℝ) = 0) => by
      refine hs.glue (y q) ?_
      have k1 := hp.r_eq q
      rw [hq, abs_zero, zero_mul, add_zero] at k1
      rw [hp.y_eq, norm_smul, norm_inv, Real.norm_of_nonneg (hp.mem q).1, ← k1]
      exact inv_mul_cancel₀ q.2
  refine k.congr fun q => ?_
  by_cases h : ((q : Drum V).2 : ℝ) ≤ 0
  · exact (if_pos h).trans (hp.low q h).symm
  · exact (if_neg h).trans (hp.up q (not_le.1 h)).symm

/-- Each radius and each direction occurs. -/
theorem IsPolar.exists_point (hp : IsPolar φ₁ φ₂ r δ y) (hs : IsSplit φ₁ φ₂ L₁ L₂)
    (cover : ∀ ω, ω ∈ L₁ ∨ ω ∈ L₂) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ω : L) :
    ∃ q, r q = t ∧ (t = 0 ∨ δ q = ω) := by
  have key : ∀ y₀ : closedBall (0 : V) 1, ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      ‖t • (y₀ : V)‖ + s * (1 - ‖t • (y₀ : V)‖) = t ∧ ‖t • (y₀ : V)‖ ≤ 1 := fun y₀ => by
    have n : ‖t • (y₀ : V)‖ ≤ t := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_right ht.1 (mem_closedBall_zero_iff.1 y₀.2)
    obtain ⟨m, hm⟩ : ∃ m, m = ‖t • (y₀ : V)‖ := ⟨_, rfl⟩
    rw [← hm] at n ⊢
    rcases eq_or_lt_of_le (n.trans ht.2) with h | h
    · exact ⟨0, le_rfl, zero_le_one, by linarith [ht.2], h.le⟩
    · have h' : 0 < 1 - m := sub_pos.2 h
      exact ⟨(t - m) / (1 - m), div_nonneg (sub_nonneg.2 n) h'.le,
        div_le_one_of_le₀ (by linarith [ht.2]) h'.le, by
          rw [div_mul_cancel₀ _ h'.ne']
          ring, h.le⟩
  have yq : ∀ (q : Drum V) (y₀ : closedBall (0 : V) 1), (q.1 : V) = t • (y₀ : V) → r q = t →
      t ≠ 0 → y q = y₀ := fun _ _ h1 h2 h3 =>
    Subtype.ext (by rw [hp.y_eq, h1, h2, inv_smul_smul₀ h3])
  rcases cover ω with hω | hω
  · rw [← hs.range₁] at hω
    obtain ⟨y₀, hy₀⟩ := hω
    obtain ⟨s, s0, s1, s2, s3⟩ := key y₀
    obtain ⟨q, q1, q2⟩ : ∃ q : Drum V, (q.1 : V) = t • (y₀ : V) ∧ (q.2 : ℝ) = -s :=
      ⟨(⟨t • (y₀ : V), mem_closedBall_zero_iff.2 s3⟩, ⟨-s, ⟨by linarith, by linarith⟩⟩), rfl, rfl⟩
    have q3 : r q = t := by
      rw [hp.r_eq, q1, q2, abs_neg, abs_of_nonneg s0]
      exact s2
    refine ⟨q, q3, ?_⟩
    rcases eq_or_ne t 0 with t0 | t0
    · exact Or.inl t0
    · right
      rw [hp.low q (by linarith), yq q y₀ q1 q3 t0]
      exact hy₀
  · rw [← hs.range₂] at hω
    obtain ⟨y₀, hy₀⟩ := hω
    obtain ⟨s, s0, s1, s2, s3⟩ := key y₀
    obtain ⟨q, q1, q2⟩ : ∃ q : Drum V, (q.1 : V) = t • (y₀ : V) ∧ (q.2 : ℝ) = s :=
      ⟨(⟨t • (y₀ : V), mem_closedBall_zero_iff.2 s3⟩, ⟨s, ⟨by linarith, s1⟩⟩), rfl, rfl⟩
    have q3 : r q = t := by
      rw [hp.r_eq, q1, q2, abs_of_nonneg s0]
      exact s2
    refine ⟨q, q3, ?_⟩
    rcases eq_or_ne t 0 with t0 | t0
    · exact Or.inl t0
    · right
      have k := yq q y₀ q1 q3 t0
      rcases s0.eq_or_lt with h | h
      · have k1 : t * ‖(y₀ : V)‖ = t * 1 := by
          rw [← h, zero_mul, add_zero, norm_smul, Real.norm_of_nonneg ht.1] at s2
          rw [s2, mul_one]
        have k2 : ‖(y q : V)‖ = 1 := by rw [k, mul_left_cancel₀ t0 k1]
        rw [hp.glue₂ hs k2, k]
        exact hy₀
      · rw [hp.up q (by rw [q2]; exact h), k]
        exact hy₀

end Polar

/-- The cone over the union of two discs with a common boundary is the ball times an interval, with the segments
over the boundary contracted. The part of its boundary over the first disc is one end, the part over the second
disc is the other end. -/
theorem exists_lens {L X : Type*} [TopologicalSpace L] [MetricSpace X] {L₁ L₂ : Set L}
    {φ₁ φ₂ : closedBall (0 : V) 1 → L} (hs : IsSplit φ₁ φ₂ L₁ L₂) (cover : ∀ ω, ω ∈ L₁ ∨ ω ∈ L₂)
    {P : ℝ → L → X} {z : X} {C : ℝ}
    (hc : ContinuousOn (fun p : ℝ × L => P p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ univ))
    (h0 : ∀ r ω, r ∈ Icc (0 : ℝ) 1 → dist (P r ω) z ≤ C * r)
    (inj : ∀ r s ω ξ, r ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 → P r ω = P s ξ →
      r = s ∧ (r = 0 ∨ ω = ξ)) :
    ∃ F : closedBall (0 : V) 1 × Icc (-1 : ℝ) 1 → X, Continuous F ∧
      (∀ x, x ∈ range F ↔ ∃ r ∈ Icc (0 : ℝ) 1, ∃ ω, P r ω = x) ∧
      (∀ p q, F p = F q ↔ p.1 = q.1 ∧ (p.2 = q.2 ∨ ‖(p.1 : V)‖ = 1)) ∧
      (∀ p, (∃ ω ∈ L₁, P 1 ω = F p) ↔ (p.2 : ℝ) = -1 ∨ ‖(p.1 : V)‖ = 1) ∧
      ∀ p, (∃ ω ∈ L₂, P 1 ω = F p) ↔ (p.2 : ℝ) = 1 ∨ ‖(p.1 : V)‖ = 1 := by
  obtain ⟨r, δ, y, hp⟩ := exists_drum_polar φ₁ φ₂
  have apex : ∀ s ω, s = 0 → P s ω = z := fun s ω h => by
    have k := h0 s ω (by
      rw [h]
      exact ⟨le_rfl, zero_le_one⟩)
    rw [h, mul_zero] at k
    rw [h]
    exact dist_le_zero.1 k
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun q => P (r q) (δ q), ?_, fun _ => ⟨?_, ?_⟩, fun p q => ⟨?_, ?_⟩, fun p => ⟨?_, ?_⟩,
    fun p => ⟨?_, ?_⟩⟩
  -- the map is continuous
  · refine continuous_iff_continuousAt.2 fun q => ?_
    rcases eq_or_ne (r q) 0 with h1 | h1
    · have k0 : Continuous fun p => C * r p := continuous_const.mul hp.continuous_r
      have k1 : Tendsto (fun p => C * r p) (𝓝 q) (𝓝 0) := k0.tendsto' q 0 (by
        change C * r q = 0
        rw [h1, mul_zero])
      have k2 : Tendsto (fun p => P (r p) (δ p)) (𝓝 q) (𝓝 z) :=
        tendsto_iff_dist_tendsto_zero.2
          (squeeze_zero (fun _ => dist_nonneg) (fun p => h0 _ _ (hp.mem p)) k1)
      have k3 : Tendsto (fun p => P (r p) (δ p)) (𝓝 q) (𝓝 (P (r q) (δ q))) := by
        rw [apex _ (δ q) h1]
        exact k2
      exact k3
    · have U : IsOpen {p | r p ≠ 0} := isOpen_ne_fun hp.continuous_r continuous_const
      have k0 : Continuous fun p : ({p | r p ≠ 0} : Set (Drum V)) => (r p, δ p) :=
        (hp.continuous_r.comp continuous_subtype_val).prodMk (hp.continuous_dir hs)
      have k1 := hc.comp_continuous k0 fun p => mk_mem_prod (hp.mem p) (mem_univ _)
      have k2 : ContinuousOn (fun p => P (r p) (δ p)) {p | r p ≠ 0} :=
        continuousOn_iff_continuous_restrict.2 k1
      exact k2.continuousAt (U.mem_nhds h1)
  -- the image
  · rintro ⟨q, hq⟩
    exact ⟨r q, hp.mem q, δ q, hq⟩
  · rintro ⟨t, ht, ω, hx⟩
    obtain ⟨q, q1, q2⟩ := hp.exists_point hs cover ht ω
    refine ⟨q, ?_⟩
    rw [← hx]
    change P (r q) (δ q) = P t ω
    rcases q2 with q2 | q2
    · rw [apex _ (δ q) (q1.trans q2), apex t ω q2]
    · rw [q1, q2]
  -- the fibres
  · intro e
    obtain ⟨er, h2⟩ := inj (r p) (r q) (δ p) (δ q) (hp.mem p) (hp.mem q) e
    rcases eq_or_ne (r p) 0 with h3 | h3
    · have n1 : ‖(p.1 : V)‖ = 0 := le_antisymm ((hp.le p).trans_eq h3) (norm_nonneg _)
      have n2 : ‖(q.1 : V)‖ = 0 :=
        le_antisymm ((hp.le q).trans_eq (er.symm.trans h3)) (norm_nonneg _)
      refine ⟨Subtype.ext ((norm_eq_zero.1 n1).trans (norm_eq_zero.1 n2).symm), Or.inl ?_⟩
      rcases hp.radial (n1.trans h3.symm) with k1 | k1
      · exact absurd (n1.symm.trans k1) zero_ne_one
      · rcases hp.radial (n2.trans (er.symm.trans h3).symm) with k2 | k2
        · exact absurd (n2.symm.trans k2) zero_ne_one
        · exact Subtype.ext (k1.trans k2.symm)
    · have h4 := h2.resolve_left h3
      rcases le_or_gt (p.2 : ℝ) 0 with s | s <;> rcases le_or_gt (q.2 : ℝ) 0 with s' | s'
      · have e1 := hp.fst er h3
          (hs.inj₁ ((hp.low p s).symm.trans (h4.trans (hp.low q s'))))
        refine ⟨e1, ?_⟩
        rcases hp.snd er e1 with h5 | h5
        · exact Or.inr h5
        · rw [abs_of_nonpos s, abs_of_nonpos s'] at h5
          exact Or.inl (Subtype.ext (neg_inj.1 h5))
      · exact (hp.mixed hs er h3 h4 s s').imp_right Or.inr
      · obtain ⟨k1, k2⟩ := hp.mixed hs er.symm (fun k => h3 (er.trans k)) h4.symm s' s
        refine ⟨k1.symm, Or.inr ?_⟩
        rw [← k1]
        exact k2
      · have e1 := hp.fst er h3
          (hs.inj₂ ((hp.up p s).symm.trans (h4.trans (hp.up q s'))))
        refine ⟨e1, ?_⟩
        rcases hp.snd er e1 with h5 | h5
        · exact Or.inr h5
        · rw [abs_of_pos s, abs_of_pos s'] at h5
          exact Or.inl (Subtype.ext h5)
  · rintro ⟨e1, e2 | e2⟩
    · rw [Prod.ext e1 e2]
    · obtain ⟨u1, u2, u3⟩ := hp.unit e2
      obtain ⟨v1, v2, v3⟩ := hp.unit (q := q) (by
        rw [← e1]
        exact e2)
      have yy : y p = y q := Subtype.ext (by rw [u2, v2, e1])
      change P (r p) (δ p) = P (r q) (δ q)
      rw [u1, v1, hp.glue₁ hs u3, hp.glue₁ hs v3, yy]
  -- the first end
  · rintro ⟨ω, hω, e⟩
    obtain ⟨e1, e2⟩ := inj 1 (r p) ω (δ p) one (hp.mem p) e
    have e3 : ω = δ p := e2.resolve_left one_ne_zero
    rcases hp.one_iff.1 e1.symm with h1 | h1
    · rcases le_or_gt (p.2 : ℝ) 0 with s | s
      · rw [abs_of_nonpos s] at h1
        left
        linarith
      · right
        have k : φ₂ (y p) ∈ L₁ := by
          rw [← hp.up p s, ← e3]
          exact hω
        have k0 : r p ≠ 0 := by
          rw [← e1]
          exact one_ne_zero
        rw [hp.norm_eq k0, hs.end₂ _ k, ← e1, mul_one]
    · exact Or.inr h1
  · intro h
    have k : r p = 1 ∧ δ p = φ₁ (y p) := by
      rcases h with h1 | h1
      · exact ⟨hp.one_iff.2 (Or.inl (by rw [h1, abs_neg, abs_one])), hp.low p (by linarith)⟩
      · obtain ⟨u1, -, u3⟩ := hp.unit h1
        exact ⟨u1, hp.glue₁ hs u3⟩
    refine ⟨φ₁ (y p), ?_, ?_⟩
    · rw [← hs.range₁]
      exact mem_range_self _
    · change P 1 (φ₁ (y p)) = P (r p) (δ p)
      rw [k.1, k.2]
  -- the second end
  · rintro ⟨ω, hω, e⟩
    obtain ⟨e1, e2⟩ := inj 1 (r p) ω (δ p) one (hp.mem p) e
    have e3 : ω = δ p := e2.resolve_left one_ne_zero
    rcases hp.one_iff.1 e1.symm with h1 | h1
    · rcases le_or_gt (p.2 : ℝ) 0 with s | s
      · right
        have k : φ₁ (y p) ∈ L₂ := by
          rw [← hp.low p s, ← e3]
          exact hω
        have k0 : r p ≠ 0 := by
          rw [← e1]
          exact one_ne_zero
        rw [hp.norm_eq k0, hs.end₁ _ k, ← e1, mul_one]
      · rw [abs_of_pos s] at h1
        exact Or.inl h1
    · exact Or.inr h1
  · intro h
    have k : r p = 1 ∧ δ p = φ₂ (y p) := by
      rcases h with h1 | h1
      · exact ⟨hp.one_iff.2 (Or.inl (by rw [h1, abs_one])), hp.up p (by linarith)⟩
      · obtain ⟨u1, -, u3⟩ := hp.unit h1
        exact ⟨u1, hp.glue₂ hs u3⟩
    refine ⟨φ₂ (y p), ?_, ?_⟩
    · rw [← hs.range₂]
      exact mem_range_self _
    · change P 1 (φ₂ (y p)) = P (r p) (δ p)
      rw [k.1, k.2]

end Ball

/-! ### The end of the lens on each ray -/

/-- `α` is the last number with `0 ≤ g` and `0 ≤ h`. It is a zero of `g` if `g` is not positive at the end `A₁`. -/
theorem lens_face {g h : ℝ → ℝ} {α A₁ a : ℝ} (gc : Continuous g) (αA : α ≤ A₁)
    (gp : ∀ a b, 0 < a → a < b → b ≤ A₁ → 0 ≤ g b → 0 < g a)
    (hp : ∀ a b, 0 < a → a < b → b ≤ A₁ → 0 ≤ h b → 0 < h a) (gα : 0 ≤ g α)
    (last : ∀ a, a ≤ A₁ → 0 ≤ g a → 0 ≤ h a → a ≤ α) (opp : h A₁ = -g A₁) (a0 : 0 < a)
    (ha : a ≤ α) : g a = 0 ↔ a = α ∧ g A₁ ≤ 0 := by
  constructor
  · intro e
    constructor
    · by_contra hn
      have k := gp a α a0 (lt_of_le_of_ne ha hn) αA gα
      linarith
    · by_contra hn
      have k := not_le.1 hn
      rcases (ha.trans αA).eq_or_lt with h1 | h1
      · rw [← h1] at k
        linarith
      · linarith [gp a A₁ a0 h1 le_rfl k.le]
  · rintro ⟨e, hA⟩
    rw [e] at a0 ⊢
    refine le_antisymm ?_ gα
    by_contra hn
    have k := not_le.1 hn
    have αA' : α < A₁ := lt_of_le_of_ne αA fun h1 => by
      rw [h1] at k
      linarith
    have k1 : ∀ᶠ b in 𝓝[>] α, 0 < g b :=
      ((gc.tendsto α).eventually_const_lt k).filter_mono nhdsWithin_le_nhds
    have k2 : ∀ᶠ b in 𝓝[>] α, b < A₁ :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds αA')
    have k3 : ∀ᶠ b in 𝓝[>] α, α < b := self_mem_nhdsWithin
    obtain ⟨b, ⟨b1, b2⟩, b3⟩ := ((k1.and k2).and k3).exists
    have k4 := hp b A₁ (a0.trans b3) b2 le_rfl (by linarith)
    linarith [last b b2.le b1.le k4.le]

/-- On each ray the lens is an interval, its length is continuous, and its end lies on one of the two faces. -/
theorem exists_lens_radius {X : Type*} [TopologicalSpace X] {g h : ℝ → X → ℝ} {m A₁ : ℝ} (m0 : 0 < m)
    (mA : m ≤ A₁) (gx : ∀ a, Continuous (g a)) (hx : ∀ a, Continuous (h a))
    (gc : ∀ x, Continuous fun a => g a x) (hc : ∀ x, Continuous fun a => h a x)
    (gp : ∀ x a b, 0 < a → a < b → b ≤ A₁ → 0 ≤ g b x → 0 < g a x)
    (hp : ∀ x a b, 0 < a → a < b → b ≤ A₁ → 0 ≤ h b x → 0 < h a x)
    (gm : ∀ x, 0 ≤ g m x) (hm : ∀ x, 0 ≤ h m x) (opp : ∀ x, h A₁ x = -g A₁ x) :
    ∃ A : X → ℝ, Continuous A ∧ (∀ x, 0 < A x ∧ A x ≤ A₁) ∧
      (∀ x a, 0 < a → a ≤ A₁ → (0 ≤ g a x ∧ 0 ≤ h a x ↔ a ≤ A x)) ∧
      (∀ x a, 0 < a → a ≤ A x → (g a x = 0 ↔ a = A x ∧ g A₁ x ≤ 0)) ∧
      ∀ x a, 0 < a → a ≤ A x → (h a x = 0 ↔ a = A x ∧ 0 ≤ g A₁ x) := by
  have ex : ∀ x, ∃ α, m ≤ α ∧ α ≤ A₁ ∧ 0 ≤ g α x ∧ 0 ≤ h α x ∧
      ∀ a, a ≤ A₁ → 0 ≤ g a x → 0 ≤ h a x → a ≤ α := fun x => by
    have k1 : IsCompact (Icc m A₁ ∩ ({a | 0 ≤ g a x} ∩ {a | 0 ≤ h a x})) :=
      isCompact_Icc.inter_right ((isClosed_le continuous_const (gc x)).inter
        (isClosed_le continuous_const (hc x)))
    obtain ⟨α, hα, k2⟩ := k1.exists_isGreatest ⟨m, ⟨le_rfl, mA⟩, gm x, hm x⟩
    refine ⟨α, hα.1.1, hα.1.2, hα.2.1, hα.2.2, fun a a1 a2 a3 => ?_⟩
    rcases le_total m a with h1 | h1
    · exact k2 ⟨⟨h1, a1⟩, a2, a3⟩
    · exact h1.trans hα.1.1
  choose A A1 A2 A3 A4 A5 using ex
  have pos : ∀ x, 0 < A x := fun x => m0.trans_le (A1 x)
  have lens : ∀ x a, 0 < a → a ≤ A₁ → (0 ≤ g a x ∧ 0 ≤ h a x ↔ a ≤ A x) := by
    intro x a a0 a1
    refine ⟨fun k => A5 x a a1 k.1 k.2, fun k => ?_⟩
    rcases k.eq_or_lt with k1 | k1
    · rw [k1]
      exact ⟨A3 x, A4 x⟩
    · exact ⟨(gp x a (A x) a0 k1 (A2 x) (A3 x)).le, (hp x a (A x) a0 k1 (A2 x) (A4 x)).le⟩
  refine ⟨A, ?_, fun x => ⟨pos x, A2 x⟩, lens, fun x _ a0 a1 => ?_, fun x _ a0 a1 => ?_⟩
  · refine continuous_iff_continuousAt.2 fun x => tendsto_order.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨b, b1, b2⟩ := exists_between (max_lt ht (pos x))
      have b0 : 0 < b := (le_max_right _ _).trans_lt b1
      have b3 : t < b := (le_max_left _ _).trans_lt b1
      have k1 := ((gx b).tendsto x).eventually_const_lt (gp x b (A x) b0 b2 (A2 x) (A3 x))
      have k2 := ((hx b).tendsto x).eventually_const_lt (hp x b (A x) b0 b2 (A2 x) (A4 x))
      filter_upwards [k1, k2] with w w1 w2
      exact b3.trans_le (A5 w b (b2.le.trans (A2 x)) w1.le w2.le)
    · have t0 : 0 < t := (pos x).trans ht
      rcases lt_or_ge A₁ t with h1 | h1
      · exact Filter.Eventually.of_forall fun w => (A2 w).trans_lt h1
      · rcases lt_or_ge (g t x) 0 with h2 | h2
        · have k1 := ((gx t).tendsto x).eventually_lt_const h2
          filter_upwards [k1] with w w1
          by_contra hn
          linarith [((lens w t t0 h1).2 (not_lt.1 hn)).1]
        · have h3 : h t x < 0 := by
            by_contra hn
            linarith [A5 x t h1 h2 (not_lt.1 hn)]
          have k1 := ((hx t).tendsto x).eventually_lt_const h3
          filter_upwards [k1] with w w1
          by_contra hn
          linarith [((lens w t t0 h1).2 (not_lt.1 hn)).2]
  · exact lens_face (g := fun a => g a x) (h := fun a => h a x) (gc x) (A2 x) (gp x) (hp x) (A3 x)
      (A5 x) (opp x) a0 a1
  · have o : g A₁ x = -h A₁ x := by rw [opp x, neg_neg]
    have k := lens_face (g := fun a => h a x) (h := fun a => g a x) (hc x) (A2 x) (hp x) (gp x)
      (A4 x) (fun a a1 a2 a3 => A5 x a a1 a3 a2) o a0 a1
    refine k.trans (and_congr_right fun _ => ?_)
    change h A₁ x ≤ 0 ↔ 0 ≤ g A₁ x
    rw [opp x]
    exact neg_nonpos

/-! ### The two faces on a ray, as functions of the distance from the apex -/

/-- A function whose second derivative is at most `2 * C`, and that is larger than `C * A ^ 2` at `0`: if it is
nonnegative at a point of `(0, A]`, then it is positive before this point. -/
theorem pos_of_second {f f' f'' : ℝ → ℝ} {A C a b : ℝ} (h1 : ∀ x, HasDerivAt f (f' x) x)
    (h2 : ∀ x, HasDerivAt f' (f'' x) x) (h3 : ∀ x, 0 < x → x < A → f'' x ≤ 2 * C) (C0 : 0 ≤ C)
    (h0 : C * A ^ 2 < f 0) (a0 : 0 < a) (ab : a < b) (bA : b ≤ A) (hb : 0 ≤ f b) : 0 < f a := by
  have q1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => C * x ^ 2) (C * (2 * x)) x := fun x =>
    ((hasDerivAt_pow 2 x).const_mul C).congr_deriv (by norm_num)
  have q2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => C * (2 * x)) (C * 2) x := fun x =>
    (((hasDerivAt_id' x).const_mul (2 : ℝ)).const_mul C).congr_deriv (by rw [mul_one])
  have d1 : ∀ x, HasDerivAt (fun x => f x - C * x ^ 2) (f' x - C * (2 * x)) x := fun x =>
    (h1 x).sub (q1 x)
  have d2 : ∀ x, HasDerivAt (fun x => f' x - C * (2 * x)) (f'' x - C * 2) x := fun x =>
    (h2 x).sub (q2 x)
  have cv : ConcaveOn ℝ (Icc 0 A) fun x => f x - C * x ^ 2 := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 A)
      (fun x _ => (d1 x).continuousAt.continuousWithinAt)
      (fun x _ => (d1 x).hasDerivWithinAt) (fun x _ => (d2 x).hasDerivWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    change f'' x - C * 2 ≤ 0
    linarith [h3 x hx.1 hx.2]
  have b0 : 0 < b := a0.trans ab
  obtain ⟨t, ht⟩ : ∃ t, t = a / b := ⟨_, rfl⟩
  have t0 : 0 < t := by
    rw [ht]
    exact div_pos a0 b0
  have t1 : t < 1 := by
    rw [ht]
    exact (div_lt_one b0).2 ab
  have l1 : t * b = a := by rw [ht, div_mul_cancel₀ a b0.ne']
  have m0 : (0 : ℝ) ∈ Icc 0 A := ⟨le_rfl, b0.le.trans bA⟩
  have mb : b ∈ Icc 0 A := ⟨b0.le, bA⟩
  have t1' : 0 ≤ 1 - t := (sub_pos.2 t1).le
  have k := cv.2 m0 mb t1' t0.le (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, zero_add, l1] at k
  have p1 := mul_nonneg t0.le hb
  have p2 : C * b ^ 2 ≤ C * A ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b0.le bA 2) C0
  have p3 : 0 < (1 - t) * (f 0 - C * A ^ 2) := mul_pos (sub_pos.2 t1) (sub_pos.2 h0)
  have p4 := mul_nonneg t1' (sub_nonneg.2 p2)
  have p5 : 0 ≤ (1 - t) * (C * b ^ 2 * (1 - t)) :=
    mul_nonneg t1' (mul_nonneg (mul_nonneg C0 (sq_nonneg b)) t1')
  have p6 : C * a ^ 2 = C * (t * b) ^ 2 := by rw [l1]
  linarith

/-- For `p + κ * a` a distance from `o'`: the difference of the values of `e * K` at `p + κ * a` and at the distance
of `o'` from the point at distance `a` from the apex, in the direction with the cosine `c`. -/
noncomputable def lensFun (e : ℝ) (S K : ℝ → ℝ) (d p κ a c : ℝ) : ℝ :=
  e * K (p + κ * a) - e * (K d * K a) - S d * S a * c

theorem continuous_lensFun (e : ℝ) (S K : ℝ → ℝ) (d p κ a : ℝ) {X : Type*} [TopologicalSpace X]
    {C : X → ℝ} (hC : Continuous C) : Continuous fun x => lensFun e S K d p κ a (C x) := by
  unfold lensFun
  exact continuous_const.sub (continuous_const.mul hC)

/-- The numbers of a lens. The distance of `o'` from the apex is `d`, the faces have the slopes `k` and `-k'` and the
height `b` at the apex, and they meet at the distance `a₁`. -/
structure IsLensData (d b k k' a₁ ε : ℝ) : Prop where
  d0 : 0 < d
  d1 : d ≤ 1 / 2
  b0 : 0 < b
  k0 : 0 < k
  k3 : 3 * k ≤ k'
  a0 : 0 < a₁
  ha : (k + k') * a₁ = 2 * b
  ε1 : ε ≤ 1
  hk : 8 * (k + k') ≤ ε
  hb : 48 * b ≤ d
  h3 : 96 * a₁ ≤ ε * d
  h4 : 56 * a₁ ^ 2 < d * b

theorem IsLensData.small {d b k k' a₁ ε : ℝ} (N : IsLensData d b k k' a₁ ε) :
    0 < k' ∧ k ≤ 1 ∧ k' ≤ 1 ∧ 0 < ε ∧ 96 * a₁ ≤ d ∧ 16 * b ≤ a₁ := by
  have k0 := N.k0
  have k3 := N.k3
  have hk := N.hk
  have ε1 := N.ε1
  have h1 := mul_le_mul_of_nonneg_right ε1 N.d0.le
  have h2 := mul_le_mul_of_nonneg_right (hk.trans ε1) N.a0.le
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith [N.h3],
    by linarith [N.ha]⟩

/-- The heights of the faces. -/
theorem IsLensData.height {d b k k' a₁ ε a : ℝ} (N : IsLensData d b k k' a₁ ε) (a0 : 0 ≤ a)
    (a1 : a ≤ a₁) : 0 ≤ k * a ∧ 2 * (k * a) ≤ b ∧ 0 ≤ k' * a ∧ k' * a ≤ 2 * b := by
  have k0 := N.k0
  have k'0 := N.small.1
  have h1 := mul_le_mul_of_nonneg_left a1 k0.le
  have h2 := mul_le_mul_of_nonneg_left a1 k'0.le
  have h3 := mul_le_mul_of_nonneg_right N.k3 N.a0.le
  have h4 := mul_nonneg k0.le a0
  have h5 := mul_nonneg k0.le N.a0.le
  have h6 := N.ha
  exact ⟨h4, by linarith, mul_nonneg k'0.le a0, by linarith⟩

section Trig

variable {e : ℝ} {S K : ℝ → ℝ} {d b k k' a₁ ε c : ℝ}

theorem IsTrig.hasDerivAt_S (T : IsTrig e S K) (x : ℝ) : HasDerivAt S (K x) x := by
  rcases T with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · exact Real.hasDerivAt_sin x
  · exact Real.hasDerivAt_sinh x

theorem IsTrig.hasDerivAt_K (T : IsTrig e S K) (x : ℝ) : HasDerivAt K (-(e * S x)) x := by
  rcases T with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩
  · rw [h, one_mul]
    exact Real.hasDerivAt_cos x
  · rw [h, neg_one_mul, neg_neg]
    exact Real.hasDerivAt_cosh x

theorem hasDerivAt_line (p κ x : ℝ) : HasDerivAt (fun a : ℝ => p + κ * a) κ x :=
  (((hasDerivAt_id' x).const_mul κ).const_add p).congr_deriv (mul_one κ)

theorem IsTrig.lens_deriv (T : IsTrig e S K) (d p κ c x : ℝ) :
    HasDerivAt (fun a => lensFun e S K d p κ a c)
      (-(κ * S (p + κ * x)) + K d * S x - S d * K x * c) x := by
  have k1 : HasDerivAt (fun a => K (p + κ * a)) (-(e * S (p + κ * x)) * κ) x :=
    HasDerivAt.comp x (T.hasDerivAt_K (p + κ * x)) (hasDerivAt_line p κ x)
  have k2 : HasDerivAt (fun a => K d * K a) (K d * -(e * S x)) x :=
    (T.hasDerivAt_K x).const_mul (K d)
  have k3 : HasDerivAt (fun a => S d * S a * c) (S d * K x * c) x :=
    ((T.hasDerivAt_S x).const_mul (S d)).mul_const c
  have k4 : HasDerivAt (fun a => e * K (p + κ * a) - e * (K d * K a) - S d * S a * c)
      (e * (-(e * S (p + κ * x)) * κ) - e * (K d * -(e * S x)) - S d * K x * c) x :=
    ((k1.const_mul e).sub (k2.const_mul e)).sub k3
  exact k4.congr_deriv (by linear_combination (-(κ * S (p + κ * x)) + K d * S x) * T.sq)

theorem IsTrig.lens_deriv_two (T : IsTrig e S K) (d p κ c x : ℝ) :
    HasDerivAt (fun a => -(κ * S (p + κ * a)) + K d * S a - S d * K a * c)
      (-(κ ^ 2 * K (p + κ * x)) + K d * K x + e * (S d * S x * c)) x := by
  have k1 : HasDerivAt (fun a => S (p + κ * a)) (K (p + κ * x) * κ) x :=
    HasDerivAt.comp x (T.hasDerivAt_S (p + κ * x)) (hasDerivAt_line p κ x)
  have k2 : HasDerivAt (fun a => K d * S a) (K d * K x) x := (T.hasDerivAt_S x).const_mul (K d)
  have k3 : HasDerivAt (fun a => S d * K a * c) (S d * -(e * S x) * c) x :=
    ((T.hasDerivAt_K x).const_mul (S d)).mul_const c
  have k4 : HasDerivAt (fun a => -(κ * S (p + κ * a)) + K d * S a - S d * K a * c)
      (-(κ * (K (p + κ * x) * κ)) + K d * K x - S d * -(e * S x) * c) x :=
    ((k1.const_mul κ).neg.add k2).sub k3
  exact k4.congr_deriv (by ring)

/-- The second derivative is bounded. -/
theorem IsTrig.lens_bound (T : IsTrig e S K) {κ u x : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1) (x0 : 0 ≤ x)
    (x1 : x ≤ 1) (u0 : 0 ≤ u) (u1 : u ≤ 1) (hκ : κ ^ 2 ≤ 1) (hc : |c| ≤ 1) :
    |-(κ ^ 2 * K u) + K d * K x + e * (S d * S x * c)| ≤ 2 * 7 := by
  have p3 := Real.pi_gt_three
  have a1 := T.half_le_K u0 u1
  have a2 := T.K_le u0 u1
  have b1 := T.half_le_K d0 d1
  have b2 := T.K_le d0 d1
  have c1 := T.half_le_K x0 x1
  have c2 := T.K_le x0 x1
  have s1 := T.S_le d0 d1
  have s2 := T.S_nonneg d0 fun _ => by linarith
  have r1 := T.S_le x0 x1
  have r2 := T.S_nonneg x0 fun _ => by linarith
  have e1 : |e| = 1 := by
    rcases T with ⟨h, -, -⟩ | ⟨h, -, -⟩
    · rw [h, abs_one]
    · rw [h, abs_neg, abs_one]
  have q1 : 0 ≤ κ ^ 2 * K u := mul_nonneg (sq_nonneg κ) (by linarith)
  have q2 : κ ^ 2 * K u ≤ 1 * 3 := mul_le_mul hκ a2 (by linarith) zero_le_one
  have q3 : 0 ≤ K d * K x := mul_nonneg (by linarith) (by linarith)
  have q4 : K d * K x ≤ 3 * 3 := mul_le_mul b2 c2 (by linarith) (by norm_num)
  have q5 : S d * S x ≤ 2 * 2 := mul_le_mul (by linarith) (by linarith) r2 (by norm_num)
  have q6 : |e * (S d * S x * c)| ≤ 2 * 2 * 1 := by
    rw [abs_mul, e1, one_mul, abs_mul, abs_of_nonneg (mul_nonneg s2 r2)]
    exact mul_le_mul q5 hc (abs_nonneg c) (by norm_num)
  obtain ⟨q7, q8⟩ := abs_le.1 q6
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem IsTrig.lens_zero (T : IsTrig e S K) (d p κ c : ℝ) :
    lensFun e S K d p κ 0 c = e * K p - e * K d := by
  unfold lensFun
  rw [mul_zero, add_zero, T.K_zero, T.S_zero, mul_one, mul_zero, zero_mul, sub_zero]

/-- The lower face: before a point of the lens the condition is strict. -/
theorem IsTrig.lens_low (T : IsTrig e S K) (N : IsLensData d b k k' a₁ ε) (hc : |c| ≤ 1) {a a' : ℝ}
    (a0 : 0 < a) (aa : a < a') (a1 : a' ≤ a₁) (h : 0 ≤ lensFun e S K d (d - b) k a' c) :
    0 < lensFun e S K d (d - b) k a c := by
  have p3 := Real.pi_gt_three
  have d0 := N.d0
  have d1 := N.d1
  have b0 := N.b0
  have hb := N.hb
  obtain ⟨-, k1, -, -, A1, -⟩ := N.small
  have h0 : 7 * a₁ ^ 2 < lensFun e S K d (d - b) k 0 c := by
    rw [T.lens_zero, T.diff d (d - b)]
    have s1 := T.le_S (t := (d + (d - b)) / 2) (by linarith) fun _ => by linarith
    have s2 := T.le_S (t := (d - (d - b)) / 2) (by linarith) fun _ => by linarith
    have s3 : (d + (d - b)) / 2 / 2 * ((d - (d - b)) / 2 / 2) ≤
        S ((d + (d - b)) / 2) * S ((d - (d - b)) / 2) :=
      mul_le_mul s1 s2 (by linarith) (by linarith)
    have s4 : 0 ≤ (d - b) * b := mul_nonneg (by linarith) b0.le
    linarith [N.h4]
  refine pos_of_second (f := fun a => lensFun e S K d (d - b) k a c)
    (T.lens_deriv d (d - b) k c) (T.lens_deriv_two d (d - b) k c) (fun _ x0 x1 => ?_)
    (by norm_num : (0 : ℝ) ≤ 7) h0 a0 aa a1 h
  obtain ⟨y1, y2, -, -⟩ := N.height x0.le x1.le
  exact (le_abs_self _).trans (T.lens_bound d0.le (by linarith) x0.le (by linarith) (by linarith)
    (by linarith) (pow_le_one₀ N.k0.le k1) hc)

/-- The upper face: before a point of the lens the condition is strict. -/
theorem IsTrig.lens_upp (T : IsTrig e S K) (N : IsLensData d b k k' a₁ ε) (hc : |c| ≤ 1) {a a' : ℝ}
    (a0 : 0 < a) (aa : a < a') (a1 : a' ≤ a₁) (h : 0 ≤ -lensFun e S K d (d + b) (-k') a' c) :
    0 < -lensFun e S K d (d + b) (-k') a c := by
  have p3 := Real.pi_gt_three
  have d0 := N.d0
  have d1 := N.d1
  have b0 := N.b0
  have hb := N.hb
  obtain ⟨k'0, -, k1, -, A1, -⟩ := N.small
  have h0 : 7 * a₁ ^ 2 < -lensFun e S K d (d + b) (-k') 0 c := by
    rw [T.lens_zero, neg_sub, T.diff (d + b) d]
    have s1 := T.le_S (t := (d + b + d) / 2) (by linarith) fun _ => by linarith
    have s2 := T.le_S (t := (d + b - d) / 2) (by linarith) fun _ => by linarith
    have s3 : (d + b + d) / 2 / 2 * ((d + b - d) / 2 / 2) ≤
        S ((d + b + d) / 2) * S ((d + b - d) / 2) :=
      mul_le_mul s1 s2 (by linarith) (by linarith)
    have s4 : 0 ≤ (d + b) * b := mul_nonneg (by linarith) b0.le
    linarith [N.h4]
  have e1 : ∀ x, HasDerivAt (fun a => -lensFun e S K d (d + b) (-k') a c)
      (-(-(-k' * S (d + b + -k' * x)) + K d * S x - S d * K x * c)) x := fun x =>
    (T.lens_deriv d (d + b) (-k') c x).neg
  have e2 : ∀ x, HasDerivAt (fun a => -(-(-k' * S (d + b + -k' * a)) + K d * S a - S d * K a * c))
      (-(-((-k') ^ 2 * K (d + b + -k' * x)) + K d * K x + e * (S d * S x * c))) x := fun x =>
    (T.lens_deriv_two d (d + b) (-k') c x).neg
  refine pos_of_second (f := fun a => -lensFun e S K d (d + b) (-k') a c) e1 e2 (fun _ x0 x1 => ?_)
    (by norm_num : (0 : ℝ) ≤ 7) h0 a0 aa a1 h
  obtain ⟨-, -, y1, y2⟩ := N.height x0.le x1.le
  exact (neg_le_abs _).trans (T.lens_bound d0.le (by linarith) x0.le (by linarith) (by linarith)
    (by linarith) (by
      rw [neg_sq]
      exact pow_le_one₀ k'0.le k1) hc)

/-- The two faces meet at the distance `a₁`. -/
theorem IsLensData.meet (N : IsLensData d b k k' a₁ ε) (e : ℝ) (S K : ℝ → ℝ) (c : ℝ) :
    -lensFun e S K d (d + b) (-k') a₁ c = -lensFun e S K d (d - b) k a₁ c := by
  unfold lensFun
  rw [show d + b + -k' * a₁ = d - b + k * a₁ by linarith [N.ha]]

/-- They meet in the directions with the cosine `c₁`, a small positive number. -/
theorem IsTrig.lens_cross (T : IsTrig e S K) (N : IsLensData d b k k' a₁ ε) :
    ∃ c₁, 0 < c₁ ∧ c₁ < ε ∧ (∀ c, lensFun e S K d (d - b) k a₁ c ≤ 0 ↔ c₁ ≤ c) ∧
      ∀ c, 0 ≤ lensFun e S K d (d - b) k a₁ c ↔ c ≤ c₁ := by
  have p3 := Real.pi_gt_three
  have d0 := N.d0
  have d1 := N.d1
  have b0 := N.b0
  have hb := N.hb
  have a0 := N.a0
  obtain ⟨-, -, -, ε0, A1, -⟩ := N.small
  obtain ⟨y1, y2, -, -⟩ := N.height a0.le le_rfl
  obtain ⟨w, hw⟩ : ∃ w, w = b - k * a₁ := ⟨_, rfl⟩
  have w0 : 0 < w := by linarith
  have w1 : w ≤ b := by linarith
  -- the sizes of the values
  have sd1 := T.le_S (t := d) d0.le fun _ => by linarith
  have sa1 := T.le_S (t := a₁) a0.le fun _ => by linarith
  have sw1 := T.le_S (t := w) w0.le fun _ => by linarith
  have sw2 := T.S_le (t := w) w0.le (by linarith)
  have kd1 := T.half_le_K (t := d) d0.le (by linarith)
  have kd2 := T.K_le (t := d) d0.le (by linarith)
  have ha2 := T.S_half_sq (t := a₁) a0.le (by linarith)
  have hw2 := T.S_half_sq (t := w) w0.le (by linarith)
  have s0 : 0 < S d * S a₁ := mul_pos (by linarith) (by linarith)
  obtain ⟨x, hx⟩ : ∃ x, x = e * K (d - b + k * a₁) - e * (K d * K a₁) := ⟨_, rfl⟩
  have hx1 : x = S d * S w + 2 * (K d * S (a₁ / 2) ^ 2) - 2 * (K d * S (w / 2) ^ 2) := by
    rw [hx, show d - b + k * a₁ = d - w by linarith, T.K_sub]
    linear_combination K d * T.half a₁ - K d * T.half w + S d * S w * T.sq
  have g1 : d / 2 * (w / 2) ≤ S d * S w := mul_le_mul sd1 sw1 (by linarith) (by linarith)
  have g2 : K d * S (w / 2) ^ 2 ≤ 3 * w ^ 2 :=
    mul_le_mul kd2 hw2 (sq_nonneg _) (by norm_num)
  have g3 : 0 ≤ K d * S (a₁ / 2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have g4 : 0 < w * (d - 24 * w) := mul_pos w0 (by linarith)
  have x0 : 0 < x := by linarith
  have m1 : S d * S w ≤ S d * (2 * w) := mul_le_mul_of_nonneg_left sw2 (by linarith)
  have m2 : K d * S (a₁ / 2) ^ 2 ≤ 3 * a₁ ^ 2 :=
    mul_le_mul kd2 ha2 (sq_nonneg _) (by norm_num)
  have m3 := mul_le_mul_of_nonneg_right N.hk a0.le
  have m4 : S d * (2 * w) ≤ S d * (ε * a₁ / 4) :=
    mul_le_mul_of_nonneg_left (by linarith [N.ha]) (by linarith)
  have m5 : ε * S d * (a₁ / 2) ≤ ε * S d * S a₁ :=
    mul_le_mul_of_nonneg_left sa1 (mul_nonneg ε0.le (by linarith))
  have m6 := mul_le_mul_of_nonneg_right N.h3 a0.le
  have m7 : ε * (d / 2 * (a₁ / 2)) ≤ ε * (S d * S a₁) :=
    mul_le_mul_of_nonneg_left (mul_le_mul sd1 sa1 (by linarith) (by linarith)) ε0.le
  have m8 : 0 < ε * (S d * S a₁) := mul_pos ε0 s0
  have m9 : 0 ≤ K d * S (w / 2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have x1 : x < ε * (S d * S a₁) := by linarith
  have hf : ∀ c, lensFun e S K d (d - b) k a₁ c = x - S d * S a₁ * c := fun _ => by
    unfold lensFun
    rw [hx]
  refine ⟨x / (S d * S a₁), div_pos x0 s0, (div_lt_iff₀ s0).2 x1, fun _ => ?_, fun _ => ?_⟩
  · rw [hf, div_le_iff₀' s0]
    exact sub_nonpos
  · rw [hf, le_div_iff₀' s0]
    exact sub_nonneg

end Trig

/-! ### The cone -/

section Cone

variable {e : ℝ} {S K : ℝ → ℝ} {D : ℝ → ℝ → ℝ → ℝ} {Y L : Type*} [MetricSpace Y] [MetricSpace L]
  {z o x : Y} {R : ℝ} {dir : Y → L} {pt : ℝ → L → Y}

/-- The point of the cone at a given distance from the apex in a given direction. -/
theorem IsConeAt.exists_points (hc : IsConeAt D z R dir) : ∃ pt : ℝ → L → Y,
    (∀ t ξ, 0 ≤ t → t < R → dist z (pt t ξ) = t) ∧
      ∀ t ξ, 0 < t → t < R → dir (pt t ξ) = ξ := by
  have ex : ∀ t ξ, ∃ u, (0 ≤ t → t < R → dist z u = t) ∧ (0 < t → t < R → dir u = ξ) := by
    intro t ξ
    by_cases h : 0 < t ∧ t < R
    · obtain ⟨u, u1, u2⟩ := hc.point ξ t h.1 h.2
      exact ⟨u, fun _ _ => u1, fun _ _ => u2⟩
    · refine ⟨z, fun t0 t1 => ?_, fun t0 t1 => absurd ⟨t0, t1⟩ h⟩
      rcases t0.eq_or_lt with t2 | t2
      · exact (dist_self z).trans t2
      · exact absurd ⟨t2, t1⟩ h
  choose pt h1 h2 using ex
  exact ⟨pt, h1, h2⟩

theorem IsConeAt.dist_points (hc : IsConeAt D z R dir) (M : HasLaw e S K D Y)
    (h1 : ∀ t ξ, 0 ≤ t → t < R → dist z (pt t ξ) = t)
    (h2 : ∀ t ξ, 0 < t → t < R → dir (pt t ξ) = ξ) {s t : ℝ} {ξ η : L} (s0 : 0 ≤ s) (sR : s < R)
    (t0 : 0 ≤ t) (tR : t < R) (hθ : dist ξ η ≤ Real.pi) :
    dist (pt s ξ) (pt t η) ≤ |s - t| + 2 * (S s * dist ξ η) := by
  have R1 := hc.radius_le M ξ
  have Ss : 0 ≤ S s := M.trig.S_nonneg s0 fun he => sR.le.trans (R1 he)
  have k0 : 0 ≤ 2 * (S s * dist ξ η) := mul_nonneg zero_le_two (mul_nonneg Ss dist_nonneg)
  have z0 : ∀ ζ, pt 0 ζ = z := fun ζ => (dist_eq_zero.1 (h1 0 ζ le_rfl hc.pos)).symm
  rcases s0.eq_or_lt with hs | hs
  · rw [← hs] at k0 ⊢
    rw [z0, h1 t η t0 tR, zero_sub, abs_neg, abs_of_nonneg t0]
    linarith
  · rcases t0.eq_or_lt with ht | ht
    · rw [← ht, z0, dist_comm (pt s ξ) z, h1 s ξ s0 sR, sub_zero, abs_of_nonneg s0]
      linarith
    · have k := hc.dist_eq (pt s ξ) (pt t η) (by
        rw [h1 s ξ s0 sR]
        exact sR) (by
        rw [h1 t η t0 tR]
        exact tR)
      rw [h1 s ξ s0 sR, h1 t η t0 tR, h2 s ξ hs sR, h2 t η ht tR] at k
      rw [k]
      exact M.le_angle s0 t0 Ss (fun he => ⟨sR.le.trans (R1 he), tR.le.trans (R1 he)⟩)
        dist_nonneg hθ

theorem IsConeAt.point_eq (hc : IsConeAt D z R dir) (M : HasLaw e S K D Y)
    (h1 : ∀ t ξ, 0 ≤ t → t < R → dist z (pt t ξ) = t)
    (h2 : ∀ t ξ, 0 < t → t < R → dir (pt t ξ) = ξ) (x0 : 0 < dist z x) (xR : dist z x < R) :
    pt (dist z x) (dir x) = x := by
  have R1 := hc.radius_le M (dir x)
  have k := hc.dist_eq (pt (dist z x) (dir x)) x (by
    rw [h1 _ _ x0.le xR]
    exact xR) xR
  rw [h1 _ _ x0.le xR, h2 _ _ x0 xR, dist_self (dir x),
    M.law_zero x0.le x0.le fun he => ⟨xR.le.trans (R1 he), xR.le.trans (R1 he)⟩, sub_self,
    abs_zero] at k
  exact dist_eq_zero.1 k

/-- The law of cosines, for the distance from `o` of a point at distance `a` from the apex. -/
theorem IsConeAt.law_iff (hc : IsConeAt D z R dir) (M : HasLaw e S K D Y) {d a u : ℝ}
    (hd : dist z o = d) (ha : dist z x = a) (dR : d < R) (aR : a < R) (u0 : 0 ≤ u) (u1 : u ≤ 1) :
    (u ≤ dist o x ↔
      0 ≤ e * K u - e * (K d * K a) - S d * S a * Real.cos (dist (dir o) (dir x))) ∧
    (dist o x ≤ u ↔
      0 ≤ -(e * K u - e * (K d * K a) - S d * S a * Real.cos (dist (dir o) (dir x)))) ∧
    (dist o x = u ↔
      e * K u - e * (K d * K a) - S d * S a * Real.cos (dist (dir o) (dir x)) = 0) := by
  have T := M.trig
  have d0 : 0 ≤ d := by
    rw [← hd]
    exact dist_nonneg
  have a0 : 0 ≤ a := by
    rw [← ha]
    exact dist_nonneg
  have q := hc.dist_eq o x (hd.trans_lt dR) (ha.trans_lt aR)
  rw [hd, ha] at q
  have l := M.law' d0 a0 (dist (dir o) (dir x))
  rw [← q] at l
  have n0 : 0 ≤ dist o x := dist_nonneg
  have n1 : e = 1 → dist o x ≤ Real.pi := fun he => M.dist_le he _ _
  have u2 : e = 1 → u ≤ Real.pi := fun _ => by linarith [Real.pi_gt_three]
  have i1 : u ≤ dist o x ↔
      0 ≤ e * K u - e * (K d * K a) - S d * S a * Real.cos (dist (dir o) (dir x)) :=
    ⟨fun h => by linarith [T.anti u0 h n1], fun h => T.le_of u0 n0 u2 (by linarith)⟩
  have i2 : dist o x ≤ u ↔
      0 ≤ -(e * K u - e * (K d * K a) - S d * S a * Real.cos (dist (dir o) (dir x))) :=
    ⟨fun h => by linarith [T.anti n0 h u2], fun h => T.le_of n0 u0 n1 (by linarith)⟩
  refine ⟨i1, i2, fun h => ?_, fun h => ?_⟩
  · rw [h] at l
    linarith
  · exact le_antisymm (i2.2 (by linarith)) (i1.2 h.ge)

end Cone

/-! ### The lens -/

/-- The lens at the apex of a cone, for given numbers. -/
theorem lens_of_cone {E L : Type} [MetricSpace E] [MetricSpace L] {D : ℝ → ℝ → ℝ → ℝ} {e : ℝ}
    {S K : ℝ → ℝ} (M : HasLaw e S K D E) (hL : IsSpherical L) {z o' : E} {R : ℝ} {dir : E → L}
    (hc : IsConeAt D z R dir) {n : ℕ} {d b k k' a₁ ε : ℝ} (N : IsLensData d b k k' a₁ ε)
    (hd : dist z o' = d) (dR : d < R)
    (disc : ∀ θ, 0 < θ → θ < Real.pi / 2 → Real.cos θ < ε →
      (∃ f : {x : L | dist x (dir o') ≤ θ} ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∀ x : {x : L | dist x (dir o') ≤ θ},
          dist (x : L) (dir o') = θ ↔ ‖(f x : EuclideanSpace ℝ (Fin n))‖ = 1) ∧
      ∃ f : {x : L | θ ≤ dist x (dir o')} ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∀ x : {x : L | θ ≤ dist x (dir o')},
          dist (x : L) (dir o') = θ ↔ ‖(f x : EuclideanSpace ℝ (Fin n))‖ = 1) :
    LensIsDisc n z o' k k' b := by
  have T := M.trig
  have b0 := N.b0
  obtain ⟨k'0, kk, kk', -, A1, B1⟩ := N.small
  have aR : a₁ < R := by linarith [N.d0]
  have hd' : dist o' z = d := (dist_comm _ _).trans hd
  obtain ⟨pt, h1, h2⟩ := hc.exists_points
  -- the cosine of the angle at the apex
  obtain ⟨C, hC⟩ : ∃ C : L → ℝ, ∀ ω, C ω = Real.cos (dist (dir o') ω) := ⟨_, fun _ => rfl⟩
  have Cc : Continuous C :=
    (Real.continuous_cos.comp (continuous_const.dist continuous_id)).congr fun ω => (hC ω).symm
  have C1 : ∀ ω, |C ω| ≤ 1 := fun _ => by
    rw [hC]
    exact Real.abs_cos_le_one _
  -- the conditions for the lens at a point
  have conv : ∀ x ω, dist z x ≤ a₁ → dir x = ω →
      (-b + k * dist z x ≤ dist o' x - d ↔
        0 ≤ lensFun e S K d (d - b) k (dist z x) (C ω)) ∧
      (dist o' x - d ≤ b - k' * dist z x ↔
        0 ≤ -lensFun e S K d (d + b) (-k') (dist z x) (C ω)) ∧
      (dist o' x - d = -b + k * dist z x ↔
        lensFun e S K d (d - b) k (dist z x) (C ω) = 0) ∧
      (dist o' x - d = b - k' * dist z x ↔
        -lensFun e S K d (d + b) (-k') (dist z x) (C ω) = 0) := by
    intro x ω x1 hω
    obtain ⟨a, ha⟩ : ∃ a, a = dist z x := ⟨_, rfl⟩
    have x0 : 0 ≤ a := by
      rw [ha]
      exact dist_nonneg
    rw [← ha] at x1 ⊢
    obtain ⟨y1, y2, y3, y4⟩ := N.height x0 x1
    obtain ⟨i1, -, i3⟩ := hc.law_iff M (o := o') (x := x) (u := d - b + k * a) hd ha.symm dR
      (x1.trans_lt aR) (by linarith [N.hb]) (by linarith [N.hb, N.d1])
    obtain ⟨-, j2, j3⟩ := hc.law_iff M (o := o') (x := x) (u := d + b + -k' * a) hd ha.symm dR
      (x1.trans_lt aR) (by linarith [N.hb]) (by linarith [N.hb, N.d1])
    rw [hω, ← hC] at i1 i3 j2 j3
    exact ⟨⟨fun h => i1.1 (by linarith), fun h => by linarith [i1.2 h]⟩,
      ⟨fun h => j2.1 (by linarith), fun h => by linarith [j2.2 h]⟩,
      ⟨fun h => i3.1 (by linarith), fun h => by linarith [i3.2 h]⟩,
      ⟨fun h => neg_eq_zero.2 (j3.1 (by linarith)),
        fun h => by linarith [j3.2 (neg_eq_zero.1 h)]⟩⟩
  -- the points close to the apex are in the lens
  have near : ∀ ω, 0 ≤ lensFun e S K d (d - b) k (b / 2) (C ω) ∧
      0 ≤ -lensFun e S K d (d + b) (-k') (b / 2) (C ω) := fun ω => by
    have bR : b / 2 < R := by linarith
    have x1 := h1 (b / 2) ω (by linarith) bR
    have x2 := h2 (b / 2) ω (by linarith) bR
    obtain ⟨i1, i2, -, -⟩ := conv (pt (b / 2) ω) ω (by linarith) x2
    have t1 := dist_triangle z (pt (b / 2) ω) o'
    have t2 := dist_triangle o' z (pt (b / 2) ω)
    rw [dist_comm (pt (b / 2) ω) o'] at t1
    rw [x1] at i1 i2 t1 t2
    have y1 := mul_le_mul_of_nonneg_right kk b0.le
    have y2 := mul_le_mul_of_nonneg_right kk' b0.le
    exact ⟨i1.1 (by linarith), i2.1 (by linarith)⟩
  -- the end of the lens on each ray
  obtain ⟨A, Ac, A0, A2, A3, A4⟩ := exists_lens_radius
    (g := fun a ω => lensFun e S K d (d - b) k a (C ω))
    (h := fun a ω => -lensFun e S K d (d + b) (-k') a (C ω)) (m := b / 2) (A₁ := a₁)
    (by linarith) (by linarith) (fun a => continuous_lensFun e S K d (d - b) k a Cc)
    (fun a => (continuous_lensFun e S K d (d + b) (-k') a Cc).neg)
    (fun ω => continuous_iff_continuousAt.2 fun a =>
      (T.lens_deriv d (d - b) k (C ω) a).continuousAt)
    (fun ω => continuous_iff_continuousAt.2 fun a =>
      (T.lens_deriv d (d + b) (-k') (C ω) a).neg.continuousAt)
    (fun ω _ _ s0 s1 s2 s3 => T.lens_low N (C1 ω) s0 s1 s2 s3)
    (fun ω _ _ s0 s1 s2 s3 => T.lens_upp N (C1 ω) s0 s1 s2 s3)
    (fun ω => (near ω).1) (fun ω => (near ω).2) fun ω => N.meet e S K (C ω)
  -- the two parts of the link
  obtain ⟨c₁, c0, c1, m1, m2⟩ := T.lens_cross N
  have c2 : c₁ < 1 := c1.trans_le N.ε1
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = Real.arccos c₁ := ⟨_, rfl⟩
  have cθ : Real.cos θ = c₁ := by
    rw [hθ]
    exact Real.cos_arccos (by linarith) c2.le
  have θ0 : 0 < θ := by
    rw [hθ]
    exact Real.arccos_pos.2 c2
  have θ1 : θ < Real.pi / 2 := by
    rw [hθ]
    exact Real.arccos_lt_pi_div_two.2 c0
  have mθ : θ ∈ Icc 0 Real.pi := ⟨θ0.le, by linarith [Real.pi_pos]⟩
  have mω : ∀ ω, dist ω (dir o') ∈ Icc 0 Real.pi := fun _ => ⟨dist_nonneg, hL.le_pi _ _⟩
  have n1 : ∀ ω, lensFun e S K d (d - b) k a₁ (C ω) ≤ 0 ↔ dist ω (dir o') ≤ θ := fun ω => by
    rw [m1, hC, ← cθ, dist_comm (dir o') ω]
    exact Real.strictAntiOn_cos.le_iff_ge mθ (mω ω)
  have n2 : ∀ ω, 0 ≤ lensFun e S K d (d - b) k a₁ (C ω) ↔ θ ≤ dist ω (dir o') := fun ω => by
    rw [m2, hC, ← cθ, dist_comm (dir o') ω]
    exact Real.strictAntiOn_cos.le_iff_ge (mω ω) mθ
  obtain ⟨⟨f₁, hf₁⟩, f₂, hf₂⟩ := disc θ θ0 θ1 (by
    rw [cθ]
    exact c1)
  obtain ⟨φ₁, φ₂, hs⟩ := exists_split f₁ f₂
    (fun x => ⟨fun h => (hf₁ x).1 (le_antisymm x.2 h), fun h => ((hf₁ x).2 h).ge⟩)
    (fun x => ⟨fun h => (hf₂ x).1 (le_antisymm h x.2), fun h => ((hf₂ x).2 h).le⟩)
  -- the points of the cone
  have t0 : ∀ r ω, r ∈ Icc (0 : ℝ) 1 → 0 ≤ r * A ω := fun _ ω hr =>
    mul_nonneg hr.1 (A0 ω).1.le
  have t1 : ∀ r ω, r ∈ Icc (0 : ℝ) 1 → r * A ω ≤ A ω := fun _ ω hr =>
    mul_le_of_le_one_left (A0 ω).1.le hr.2
  have tR : ∀ r ω, r ∈ Icc (0 : ℝ) 1 → r * A ω < R := fun r ω hr =>
    ((t1 r ω hr).trans (A0 ω).2).trans_lt aR
  have dP : ∀ r ω, r ∈ Icc (0 : ℝ) 1 → dist z (pt (r * A ω) ω) = r * A ω := fun r ω hr =>
    h1 _ ω (t0 r ω hr) (tR r ω hr)
  obtain ⟨F, F1, F2, F3, F4, F5⟩ := exists_lens hs (fun ω => le_total (dist ω (dir o')) θ)
    (P := fun r ω => pt (r * A ω) ω) (z := z) (C := a₁) (by
      intro p hp
      have g0 : Continuous fun q : ℝ × L =>
          |p.1 * A p.2 - q.1 * A q.2| + 2 * (S (p.1 * A p.2) * dist p.2 q.2) :=
        (continuous_const.sub (continuous_fst.mul (Ac.comp continuous_snd))).abs.add
          (continuous_const.mul (continuous_const.mul (continuous_const.dist continuous_snd)))
      have g1 : Tendsto (fun q : ℝ × L =>
          |p.1 * A p.2 - q.1 * A q.2| + 2 * (S (p.1 * A p.2) * dist p.2 q.2))
          (𝓝[Icc (0 : ℝ) 1 ×ˢ univ] p) (𝓝 0) :=
        (g0.tendsto' p 0 (by
          change |p.1 * A p.2 - p.1 * A p.2| + 2 * (S (p.1 * A p.2) * dist p.2 p.2) = 0
          rw [sub_self, abs_zero, dist_self, mul_zero, mul_zero, add_zero])).mono_left
          nhdsWithin_le_nhds
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero'
        (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_ g1)
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact (dist_comm _ _).trans_le (hc.dist_points M h1 h2 (t0 _ p.2 hp.1) (tR _ p.2 hp.1)
        (t0 _ q.2 hq.1) (tR _ q.2 hq.1) (hL.le_pi _ _)))
    (fun r ω hr => by
      change dist (pt (r * A ω) ω) z ≤ a₁ * r
      rw [dist_comm, dP r ω hr, mul_comm a₁ r]
      exact mul_le_mul_of_nonneg_left (A0 ω).2 hr.1)
    (fun r s ω ξ hr hs' h => by
      have q : r * A ω = s * A ξ :=
        (dP r ω hr).symm.trans ((congrArg (dist z) h).trans (dP s ξ hs'))
      rcases hr.1.eq_or_lt with r0 | r0
      · rw [← r0, zero_mul] at q
        have s0 := (mul_eq_zero.1 q.symm).resolve_right (A0 ξ).1.ne'
        exact ⟨r0.symm.trans s0.symm, Or.inl r0.symm⟩
      · have q0 : 0 < r * A ω := mul_pos r0 (A0 ω).1
        have q1 : 0 < s * A ξ := by
          rw [← q]
          exact q0
        have q2 : ω = ξ := (h2 _ ω q0 (tR r ω hr)).symm.trans
          ((congrArg dir h).trans (h2 _ ξ q1 (tR s ξ hs')))
        rw [← q2] at q
        exact ⟨mul_right_cancel₀ (A0 ω).1.ne' q, Or.inr q2⟩)
  -- the lens on the rays
  have key : ∀ x, 0 < dist z x → ((-b + k * dist z x ≤ dist o' x - d ∧
      dist o' x - d ≤ b - k' * dist z x) ↔ dist z x ≤ A (dir x)) := by
    intro x x0
    constructor
    · rintro ⟨l1, l2⟩
      have x1 : dist z x ≤ a₁ :=
        le_of_mul_le_mul_left (a := k + k') (by linarith [N.ha]) (by linarith [N.k0])
      obtain ⟨i1, i2, -, -⟩ := conv x _ x1 rfl
      exact (A2 (dir x) _ x0 x1).1 ⟨i1.1 l1, i2.1 l2⟩
    · intro l
      have x1 := l.trans (A0 (dir x)).2
      obtain ⟨i1, i2, -, -⟩ := conv x _ x1 rfl
      have l1 := (A2 (dir x) _ x0 x1).2 l
      exact ⟨i1.2 l1.1, i2.2 l1.2⟩
  have img : ∀ x, x ∈ range F ↔
      -b + k * dist z x ≤ dist o' x - d ∧ dist o' x - d ≤ b - k' * dist z x := by
    intro x
    rw [F2]
    constructor
    · rintro ⟨r, hr, ω, hx⟩
      have hx1 : dist z x = r * A ω := by
        rw [← hx]
        exact dP r ω hr
      rcases (dist_nonneg (x := z) (y := x)).eq_or_lt with x0 | x0
      · have xz : x = z := (dist_eq_zero.1 x0.symm).symm
        rw [xz, dist_self, hd']
        constructor <;> linarith
      · have hx2 : dir x = ω := by
          rw [← hx]
          exact h2 _ ω (x0.trans_eq hx1) (tR r ω hr)
        refine (key x x0).2 ?_
        rw [hx1, hx2]
        exact t1 r ω hr
    · intro l
      rcases (dist_nonneg (x := z) (y := x)).eq_or_lt with x0 | x0
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, dir z, ?_⟩
        change pt (0 * A (dir z)) (dir z) = x
        rw [zero_mul]
        exact (dist_eq_zero.1 (h1 0 _ le_rfl hc.pos)).symm.trans (dist_eq_zero.1 x0.symm)
      · have l1 := (key x x0).1 l
        have l2 := (A0 (dir x)).1
        refine ⟨dist z x / A (dir x), ⟨div_nonneg x0.le l2.le, div_le_one_of_le₀ l1 l2.le⟩,
          dir x, ?_⟩
        change pt (dist z x / A (dir x) * A (dir x)) (dir x) = x
        rw [div_mul_cancel₀ _ l2.ne']
        exact hc.point_eq M h1 h2 x0 ((l1.trans (A0 _).2).trans_lt aR)
  -- the points of the lens on one of the faces
  have pos : ∀ x, (dist o' x - d = -b + k * dist z x ∨ dist o' x - d = b - k' * dist z x) →
      0 < dist z x := by
    intro x h
    rcases (dist_nonneg (x := z) (y := x)).eq_or_lt with x0 | x0
    · have xz : x = z := (dist_eq_zero.1 x0.symm).symm
      rw [xz, dist_self, hd', mul_zero, mul_zero] at h
      rcases h with h | h <;> linarith
    · exact x0
  have back : ∀ x, 0 < dist z x → dist z x = A (dir x) → pt (1 * A (dir x)) (dir x) = x := by
    intro _ x0 h
    rw [one_mul, ← h]
    exact hc.point_eq M h1 h2 x0 ((h.trans_le (A0 _).2).trans_lt aR)
  have forth : ∀ x ω, pt (1 * A ω) ω = x → dist z x = A ω ∧ dir x = ω := by
    intro _ ω h
    have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rw [← h]
    refine ⟨(dP 1 ω one).trans (one_mul _), h2 _ ω ?_ (tR 1 ω one)⟩
    rw [one_mul]
    exact (A0 ω).1
  unfold LensIsDisc
  rw [hd']
  refine ⟨F, F1, img, F3, fun p => Iff.trans ⟨fun h => ?_, ?_⟩ (F4 p),
    fun p => Iff.trans ⟨fun h => ?_, ?_⟩ (F5 p)⟩
  · have x0 := pos _ (Or.inl h)
    have l := (key _ x0).1 ((img _).1 (mem_range_self p))
    obtain ⟨-, -, i3, -⟩ := conv (F p) _ (l.trans (A0 _).2) rfl
    obtain ⟨l1, l2⟩ := (A3 (dir (F p)) _ x0 l).1 (i3.1 h)
    exact ⟨dir (F p), (n1 _).1 l2, back _ x0 l1⟩
  · rintro ⟨ω, hω, h⟩
    obtain ⟨x1, x2⟩ := forth _ ω h
    obtain ⟨-, -, i3, -⟩ := conv (F p) ω (x1.trans_le (A0 ω).2) x2
    refine i3.2 ((A3 ω _ ?_ x1.le).2 ⟨x1, (n1 ω).2 hω⟩)
    rw [x1]
    exact (A0 ω).1
  · have x0 := pos _ (Or.inr h)
    have l := (key _ x0).1 ((img _).1 (mem_range_self p))
    obtain ⟨-, -, -, i4⟩ := conv (F p) _ (l.trans (A0 _).2) rfl
    obtain ⟨l1, l2⟩ := (A4 (dir (F p)) _ x0 l).1 (i4.1 h)
    exact ⟨dir (F p), (n2 _).1 l2, back _ x0 l1⟩
  · rintro ⟨ω, hω, h⟩
    obtain ⟨x1, x2⟩ := forth _ ω h
    obtain ⟨-, -, -, i4⟩ := conv (F p) ω (x1.trans_le (A0 ω).2) x2
    refine i4.2 ((A4 ω _ ?_ x1.le).2 ⟨x1, (n2 ω).2 hω⟩)
    rw [x1]
    exact (A0 ω).1

/-! ### The choice of the numbers -/

/-- A finite set contains no angle that is smaller than `π / 2` and very close to it. -/
theorem exists_small_cos {Q : Set ℝ} (hQ : Q.Finite) :
    ∃ ε > 0, ε ≤ 1 ∧ ∀ θ, 0 < θ → θ < Real.pi / 2 → Real.cos θ < ε → θ ∉ Q := by
  have fin : (Real.cos '' (Q ∩ Ioo 0 (Real.pi / 2))).Finite := (hQ.inter_of_left _).image _
  have pos : ∀ θ, 0 < θ → θ < Real.pi / 2 → 0 < Real.cos θ := fun _ h0 h1 =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have h0 : (0 : ℝ) ∉ Real.cos '' (Q ∩ Ioo 0 (Real.pi / 2)) := by
    rintro ⟨θ, ⟨-, h1, h2⟩, h3⟩
    exact (pos θ h1 h2).ne' h3
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 (fin.isClosed.isOpen_compl.mem_nhds (mem_compl h0))
  refine ⟨min r 1, lt_min r0 one_pos, min_le_right _ _, fun θ h1 h2 h3 h4 => ?_⟩
  have k1 : Real.cos θ ∈ ball (0 : ℝ) r := by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg (pos θ h1 h2).le]
    exact h3.trans_le (min_le_left _ _)
  have k2 : Real.cos θ ∉ Real.cos '' (Q ∩ Ioo 0 (Real.pi / 2)) := hr k1
  exact k2 (mem_image_of_mem _ ⟨h4, h1, h2⟩)

/-- For `k' = q * k` and `b = N * k ^ 2` the numbers are as in `IsLensData`, if `q` is large for `N` and `k` is
small. -/
theorem lens_numbers {d N q k ε : ℝ} (d0 : 0 < d) (d1 : d ≤ 1 / 2) (N0 : 0 < N) (ε1 : ε ≤ 1)
    (hq : 224 * N / d + 3 ≤ q) (k0 : 0 < k)
    (k1 : k ≤ min (ε / (8 * (1 + q))) (ε * d / (48 * N))) :
    ∃ a₁, IsLensData d (N * k ^ 2) k (q * k) a₁ ε := by
  have h0 : 0 < 224 * N / d := div_pos (by linarith) d0
  have q0 : 0 < 1 + q := by linarith
  have h1 : k * (8 * (1 + q)) ≤ ε :=
    (le_div_iff₀ (by linarith)).1 (k1.trans (min_le_left _ _))
  have h2 : k * (48 * N) ≤ ε * d :=
    (le_div_iff₀ (by linarith)).1 (k1.trans (min_le_right _ _))
  have h3 : 224 * N < (1 + q) * d := (div_lt_iff₀ d0).1 (by linarith)
  have h4 : 3 * k ≤ q * k := mul_le_mul_of_nonneg_right (by linarith) k0.le
  have k2 : k ≤ 1 := by linarith
  have h5 : N * k * k ≤ N * k * 1 := mul_le_mul_of_nonneg_left k2 (mul_pos N0 k0).le
  have h6 : ε * d ≤ 1 * d := mul_le_mul_of_nonneg_right ε1 d0.le
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * N * k / (1 + q) := ⟨_, rfl⟩
  have a0 : 0 < a := by
    rw [ha]
    exact div_pos (mul_pos (by linarith) k0) q0
  have a1 : a * (1 + q) = 2 * N * k := by rw [ha, div_mul_cancel₀ _ q0.ne']
  have a2 : a * 4 ≤ a * (1 + q) := mul_le_mul_of_nonneg_left (by linarith) a0.le
  have b0 : 0 < N * k ^ 2 := mul_pos N0 (pow_pos k0 2)
  refine ⟨a, d0, d1, b0, k0, h4, a0, ?_, ε1, ?_, ?_, ?_, ?_⟩
  · linear_combination k * a1
  · linarith
  · linarith
  · linarith
  · have a3 : 0 < a ^ 2 := pow_pos a0 2
    have s1 : 224 * N * a ^ 2 < (1 + q) * d * a ^ 2 := mul_lt_mul_of_pos_right h3 a3
    have s2 : (1 + q) * d * a ^ 2 * 1 ≤ (1 + q) * d * a ^ 2 * (1 + q) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_pos (mul_pos q0 d0) a3).le
    have s3 : (1 + q) * d * a ^ 2 * (1 + q) = 4 * N * (d * (N * k ^ 2)) := by
      linear_combination d * (a * (1 + q) + 2 * N * k) * a1
    refine lt_of_mul_lt_mul_left (a := 4 * N) ?_ (by linarith)
    linarith

/-- FIRST HALF OF PART B8. If the balls of the link are discs, the small lenses are discs times an interval, with the
segments over the boundary contracted. -/
theorem lensesAreDiscs (n : ℕ) (hB : BallsAreDiscs n) : LensesAreDiscs n := by
  intro D E _ _ hD hE z
  obtain ⟨L, _, R, dir, hcomp, hL, hLc, hs, hc⟩ := hE z
  obtain ⟨e, S, K, M, -⟩ := hD.exists_model
  refine ⟨min (R / 2) (1 / 2), lt_min (half_pos hc.pos) (by norm_num), fun o' ho hR N N0 => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, d = dist z o' := ⟨_, rfl⟩
  have d0 : 0 < d := by
    rw [hd]
    exact dist_pos.2 (Ne.symm ho)
  rw [← hd] at hR
  have d1 : d ≤ 1 / 2 := hR.trans (min_le_right _ _)
  have dR : d < R := by linarith [hR.trans (min_le_left _ _), hc.pos]
  obtain ⟨Q, hQ, disc⟩ := hB L hL hLc hs (dir o')
  obtain ⟨ε, ε0, ε1, hε⟩ := exists_small_cos hQ
  have h0 : 0 < 224 * N / d := div_pos (by linarith) d0
  refine ⟨224 * N / d + 3, by linarith, fun q hq => ?_⟩
  have q0 : 0 < 1 + q := by linarith
  refine ⟨min (ε / (8 * (1 + q))) (ε * d / (48 * N)), lt_min (div_pos ε0 (by linarith))
    (div_pos (mul_pos ε0 d0) (by linarith)), fun _ k0 k1 => ?_⟩
  obtain ⟨a₁, hN⟩ := lens_numbers d0 d1 N0 ε1 hq k0 k1
  exact lens_of_cone M hL hc hN hd.symm dR fun θ t0 t1 t2 => disc θ t0 t1 (hε θ t0 t1 t2)

end SmoothCAT
