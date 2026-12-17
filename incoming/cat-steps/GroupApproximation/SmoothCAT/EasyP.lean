import GroupApproximation.SmoothCAT.Charts
import GroupApproximation.SmoothCAT.FirstVariation
import GroupApproximation.SmoothCAT.Middle

/-!
# The steps near a point that is not a branch point

Let `y₀` be a point of the segment from `z` to `o`, and let a ball around `y₀` that contains `z` be a cone. Then the
segments from the points near `z` to `y₀` are rays of the cone, so they do not branch, and they have almost the same
direction as the segments to `o` (`HasLaw.fan`). For a step `φ' ≤ φ` with support near `z` the homeomorphism of the
boundaries moves each point of `{φ' = 0}` on its ray to the point of `{φ = 0}` (`isGood_of_fan`).

`exists_easy_of_fibre`: this holds at a point `z` of a chart if a point of the segment from `z` to `o` has the same
coordinate in `Λ` as `z`.

`isGood_of_param` is the general form: two families of points with the same parameters give the homeomorphism.
-/

open Set Metric Filter Topology

namespace SmoothCAT

/-! ### Homeomorphisms from parameters -/

/-- If two continuous maps on a compact space identify the same points, then their images are homeomorphic. -/
theorem exists_homeo_of_param {P Y Z : Type*} [TopologicalSpace P] [CompactSpace P] [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Z] [T2Space Z] {α : P → Y} {β : P → Z} (hα : Continuous α) (hβ : Continuous β) (ker : ∀ p q, α p = α q ↔ β p = β q) :
    ∃ T : range α ≃ₜ range β, ∀ p, (T ⟨α p, mem_range_self p⟩ : Z) = β p := by
  have qα : IsQuotientMap (rangeFactorization α) :=
    IsQuotientMap.of_surjective_continuous rangeFactorization_surjective hα.rangeFactorization
  have qβ : IsQuotientMap (rangeFactorization β) :=
    IsQuotientMap.of_surjective_continuous rangeFactorization_surjective hβ.rangeFactorization
  have ex1 : ∀ x : range α, ∃ p, α p = (x : Y) := fun x => x.2
  have ex2 : ∀ y : range β, ∃ p, β p = (y : Z) := fun y => y.2
  choose f hf using ex1
  choose g hg using ex2
  have e1 : ∀ p, β (f ⟨α p, mem_range_self p⟩) = β p := fun p => (ker _ _).1 (hf _)
  have e2 : ∀ p, α (g ⟨β p, mem_range_self p⟩) = α p := fun p => (ker _ _).2 (hg _)
  have c1 : Continuous fun x : range α => (⟨β (f x), mem_range_self _⟩ : range β) :=
    qα.continuous_iff.2 (hβ.rangeFactorization.congr fun p => Subtype.ext (e1 p).symm)
  have c2 : Continuous fun y : range β => (⟨α (g y), mem_range_self _⟩ : range α) :=
    qβ.continuous_iff.2 (hα.rangeFactorization.congr fun p => Subtype.ext (e2 p).symm)
  exact ⟨
    { toFun := fun x => ⟨β (f x), mem_range_self _⟩
      invFun := fun y => ⟨α (g y), mem_range_self _⟩
      left_inv := fun x => Subtype.ext ((e2 (f x)).trans (hf x))
      right_inv := fun y => Subtype.ext ((e1 (g y)).trans (hg y))
      continuous_toFun := c1
      continuous_invFun := c2 }, e1⟩

variable {Y : Type*} [MetricSpace Y] {o : Y} {R : ℝ} {c : ℝ → Y → Y} {κ Λ δ δ' ε : ℝ} {φ φ' : Y → ℝ}

/-- A step is good if its boundaries are equal on the closed set `C`, and the other points of the two boundaries
have the same parameters. -/
theorem isGood_of_param (h : IsRadial o R c) (κ0 : 0 < κ) (Λ0 : 0 ≤ Λ) (ε0 : 0 ≤ ε) (b : IsBody o R c κ Λ φ)
    {P : Type*} [TopologicalSpace P] [CompactSpace P] {α β : P → Y} (hα : Continuous α) (hβ : Continuous β)
    (ker : ∀ p q, α p = α q ↔ β p = β q) {C : Set Y} (hC : IsClosed C)
    (hA : ∀ x, φ' x = 0 ↔ x ∈ C ∨ x ∈ range α) (hB : ∀ x, φ x = 0 ↔ x ∈ C ∨ x ∈ range β)
    (fix : ∀ p, α p ∈ C ∨ β p ∈ C → β p = α p)
    (err : ∀ p s, IsHit o c φ (α p) s → dist (β p) (c s (α p)) ≤ δ * s + ε) : IsGood o c δ ε φ' φ := by
  obtain ⟨T, hT⟩ := exists_homeo_of_param hα hβ ker
  have hT' : ∀ p, (T.symm ⟨β p, mem_range_self p⟩ : Y) = α p := fun p => by
    have e : T ⟨α p, mem_range_self p⟩ = ⟨β p, mem_range_self p⟩ := Subtype.ext (hT p)
    rw [← e, T.symm_apply_apply]
  have fix1 : ∀ p : range α, (p : Y) ∈ C → (T p : Y) = p := by
    rintro ⟨_, p, rfl⟩ hp
    exact (hT p).trans (fix p (Or.inl hp))
  have fix2 : ∀ q : range β, (q : Y) ∈ C → (T.symm q : Y) = q := by
    rintro ⟨_, p, rfl⟩ hp
    exact (hT' p).trans (fix p (Or.inr hp)).symm
  obtain ⟨ψ, k1, k2⟩ := exists_homeo_glue (A := Zeros φ') (B := Zeros φ) hC (isCompact_range hα).isClosed
    (isCompact_range hβ).isClosed hA hB T fix1 fix2
  refine ⟨ψ, fun x s hs => ?_⟩
  rcases (hA x).1 x.2 with q | ⟨p, hp⟩
  · have q1 : φ (x : Y) = 0 := (hB x).2 (Or.inl q)
    have hx := b.inside x q1.le
    have hit : IsHit o c φ (x : Y) 0 := ⟨le_rfl, dist_nonneg, by rw [h.zero hx]; exact q1⟩
    rw [k1 x q, b.hit_unique h κ0 Λ0 hx hs hit, h.zero hx, dist_self, mul_zero, zero_add]
    exact ε0
  · have e : (⟨(x : Y), ⟨p, hp⟩⟩ : range α) = ⟨α p, mem_range_self p⟩ := Subtype.ext hp.symm
    have e' : (ψ x : Y) = β p := by
      rw [k2 x ⟨p, hp⟩, e]
      exact hT p
    have k := err p s (by rw [hp]; exact hs)
    rw [hp] at k
    rw [e']
    exact k

/-! ### Rays from a point -/

/-- The points `a` and `b` lie on one ray from `y₀`. -/
def OnRay (y₀ a b : Y) : Prop := dist a b = |dist y₀ a - dist y₀ b|

variable {y₀ x y a b : Y} {A : Set Y}

theorem OnRay.symm (h : OnRay y₀ a b) : OnRay y₀ b a := by
  unfold OnRay at h ⊢
  rw [dist_comm b a, abs_sub_comm]
  exact h

theorem OnRay.eq (h : OnRay y₀ a b) (e : dist y₀ a = dist y₀ b) : a = b := by
  unfold OnRay at h
  rw [e, sub_self, abs_zero] at h
  exact dist_eq_zero.1 h

/-- The rays from `y₀` through the points of `A` do not branch, and they have almost the same direction as the
segments to `o`. -/
structure IsRayFan (o : Y) (R : ℝ) (c : ℝ → Y → Y) (y₀ : Y) (A : Set Y) (δ : ℝ) : Prop where
  trans : ∀ a ∈ A, ∀ b ∈ A, ∀ d ∈ A, OnRay y₀ a b → OnRay y₀ a d → OnRay y₀ b d
  near : ∀ a ∈ A, ∀ b ∈ A, OnRay y₀ a b → dist y₀ b ≤ dist y₀ a →
    dist a o ≤ R ∧ dist a b ≤ dist a o ∧ dist b (c (dist a b) a) ≤ δ * dist a b

/-- The function of a body decreases on the rays to `y₀`. -/
theorem IsRayFan.rate (F : IsRayFan o R c y₀ A δ') (b : IsBody o R c κ Λ φ) (Λ0 : 0 ≤ Λ) (h1 : Λ * δ' ≤ κ / 2)
    (hx : x ∈ A) (hy : y ∈ A) (r : OnRay y₀ x y) (l : dist y₀ y ≤ dist y₀ x) :
    φ y ≤ φ x - κ / 2 * dist x y := by
  obtain ⟨k1, k2, k3⟩ := F.near x hx y hy r l
  have k4 := b.rate x (dist x y) k1 dist_nonneg k2
  have k5 := (abs_le.1 (b.lip y (c (dist x y) x))).2
  have k6 := mul_le_mul_of_nonneg_left k3 Λ0
  have k7 := mul_le_mul_of_nonneg_right h1 (dist_nonneg : 0 ≤ dist x y)
  linarith only [k4, k5, k6, k7]

theorem IsRayFan.unique (F : IsRayFan o R c y₀ A δ') (b : IsBody o R c κ Λ φ) (κ0 : 0 < κ) (Λ0 : 0 ≤ Λ)
    (h1 : Λ * δ' ≤ κ / 2) (hx : x ∈ A) (hy : y ∈ A) (r : OnRay y₀ x y) (e : φ x = φ y) : x = y := by
  rcases le_total (dist y₀ y) (dist y₀ x) with l | l
  · have k := F.rate b Λ0 h1 hx hy r l
    have k1 : κ / 2 * dist x y ≤ κ / 2 * 0 := by linarith only [k, e]
    exact dist_le_zero.1 (le_of_mul_le_mul_left k1 (half_pos κ0))
  · have k := F.rate b Λ0 h1 hy hx r.symm l
    have k1 : κ / 2 * dist y x ≤ κ / 2 * 0 := by linarith only [k, e]
    exact (dist_le_zero.1 (le_of_mul_le_mul_left k1 (half_pos κ0))).symm

/-- The way on the ray is close to the way on the segment to `o`. -/
theorem IsRayFan.error (h : IsRadial o R c) (F : IsRayFan o R c y₀ A δ') (b : IsBody o R c κ Λ φ) (κ0 : 0 < κ)
    (Λ0 : 0 ≤ Λ) (δ0 : 0 ≤ δ') (h1 : Λ * δ' ≤ κ / 2) (h2 : 2 * (1 + Λ / κ) * δ' ≤ δ) (hx : x ∈ A) (hy : y ∈ A)
    (r : OnRay y₀ x y) (l : dist y₀ y ≤ dist y₀ x) (y0 : φ y = 0) {s : ℝ} (hs : IsHit o c φ x s) :
    dist y (c s x) ≤ δ * s := by
  obtain ⟨k1, k2, k3⟩ := F.near x hx y hy r l
  obtain ⟨s0, s1, s2⟩ := hs
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = dist x y := ⟨_, rfl⟩
  rw [← hσ] at k2 k3
  have σ0 : 0 ≤ σ := by
    rw [hσ]
    exact dist_nonneg
  obtain ⟨a1, a1'⟩ := abs_le.1 (b.lip y (c σ x))
  rw [y0] at a1 a1'
  have a2 := mul_le_mul_of_nonneg_left k3 Λ0
  have a3 : κ * |s - σ| ≤ Λ * (δ' * σ) := by
    rcases le_total s σ with st | st
    · have k := b.rate (c s x) (σ - s) (h.mem k1 s0 s1) (sub_nonneg.2 st) (by
        rw [h.dist_right x s k1 s0 s1]
        linarith only [k2])
      rw [h.add x s (σ - s) k1 s0 (sub_nonneg.2 st) (by linarith only [k2]), add_sub_cancel, s2] at k
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 st)]
      linarith only [k, a1', a2]
    · have k := b.rate (c σ x) (s - σ) (h.mem k1 σ0 k2) (sub_nonneg.2 st) (by
        rw [h.dist_right x σ k1 σ0 k2]
        linarith only [s1])
      rw [h.add x σ (s - σ) k1 σ0 (sub_nonneg.2 st) (by linarith only [s1]), add_sub_cancel, s2] at k
      rw [abs_of_nonneg (sub_nonneg.2 st)]
      linarith only [k, a1, a2]
  have a4 : |s - σ| ≤ Λ / κ * (δ' * σ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ κ0]
    linarith only [a3]
  have a5 : Λ / κ * δ' ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ κ0]
    linarith only [h1]
  have a6 := mul_le_mul_of_nonneg_right a5 σ0
  have a7 : σ ≤ 2 * s := by linarith only [(abs_le.1 a4).1, a6]
  have a8 : dist (c σ x) (c s x) = |s - σ| := by
    rcases le_total s σ with st | st
    · rw [dist_comm, h.dist_same k1 s0 st k2, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 st)]
    · rw [h.dist_same k1 σ0 st s1, abs_of_nonneg (sub_nonneg.2 st)]
  have a9 := dist_triangle y (c σ x) (c s x)
  rw [a8] at a9
  have B0 : 0 ≤ (1 + Λ / κ) * δ' := mul_nonneg (add_nonneg zero_le_one (div_nonneg Λ0 κ0.le)) δ0
  have m1 := mul_le_mul_of_nonneg_left a7 B0
  have m2 := mul_le_mul_of_nonneg_right h2 s0
  linarith only [a9, a4, k3, m1, m2]

/-- A continuous function that changes its sign on a ray has a zero there. -/
theorem exists_zero_on_ray {t t' : ℝ} (tt : t ≤ t') (ex : ∀ s ∈ Icc t t', ∃ q ∈ A, dist y₀ q = s ∧ OnRay y₀ x q)
    (tr : ∀ a ∈ A, ∀ b ∈ A, OnRay y₀ x a → OnRay y₀ x b → OnRay y₀ a b) (cont : Continuous φ)
    (h0 : ∀ q ∈ A, dist y₀ q = t → OnRay y₀ x q → φ q ≤ 0)
    (h1 : ∀ q ∈ A, dist y₀ q = t' → OnRay y₀ x q → 0 ≤ φ q) :
    ∃ q ∈ A, OnRay y₀ x q ∧ φ q = 0 ∧ t ≤ dist y₀ q ∧ dist y₀ q ≤ t' := by
  have ex' : ∀ s : ℝ, ∃ q, s ∈ Icc t t' → q ∈ A ∧ dist y₀ q = s ∧ OnRay y₀ x q := fun s => by
    by_cases hs : s ∈ Icc t t'
    · obtain ⟨q, q1, q2⟩ := ex s hs
      exact ⟨q, fun _ => ⟨q1, q2⟩⟩
    · exact ⟨x, fun k => absurd k hs⟩
  choose q hq using ex'
  have cq : ContinuousOn q (Icc t t') := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs s' hs' => ?_).continuousOn
    obtain ⟨a1, a2, a3⟩ := hq s hs
    obtain ⟨b1, b2, b3⟩ := hq s' hs'
    have k : dist (q s) (q s') = |dist y₀ (q s) - dist y₀ (q s')| := tr _ a1 _ b1 a3 b3
    rw [a2, b2] at k
    show dist (q s) (q s') ≤ ((1 : NNReal) : ℝ) * dist s s'
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact k.le
  obtain ⟨a1, a2, a3⟩ := hq t ⟨le_rfl, tt⟩
  obtain ⟨b1, b2, b3⟩ := hq t' ⟨tt, le_rfl⟩
  have mem : (0 : ℝ) ∈ Icc (φ (q t)) (φ (q t')) := ⟨h0 _ a1 a2 a3, h1 _ b1 b2 b3⟩
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc tt (cont.comp_continuousOn cq) mem
  obtain ⟨d1, d2, d3⟩ := hq s hs
  exact ⟨q s, d1, d3, hs', hs.1.trans d2.symm.le, d2.le.trans hs.2⟩

/-! ### The step along the rays -/

/-- THE STEP ALONG THE RAYS. The support `K` lies between the distances `t₁` and `t₂` from `y₀`. -/
theorem isGood_of_fan (h : IsRadial o R c) (κ0 : 0 < κ) (Λ0 : 0 ≤ Λ) (δ0 : 0 ≤ δ') (h1 : Λ * δ' ≤ κ / 2)
    (h2 : 2 * (1 + Λ / κ) * δ' ≤ δ) (ε0 : 0 ≤ ε) (F : IsRayFan o R c y₀ A δ') {t₁ t₂ : ℝ} {K : Set Y}
    (hK : IsCompact K) (KA : K ⊆ A) (mid : ∀ x ∈ K, t₁ < dist y₀ x ∧ dist y₀ x < t₂)
    (ex : ∀ x ∈ K, ∀ t ∈ Icc t₁ t₂, ∃ q ∈ A, dist y₀ q = t ∧ OnRay y₀ x q) (b' : IsBody o R c κ Λ φ')
    (b : IsBody o R c κ Λ φ) (l : ∀ x, φ' x ≤ φ x) (off : ∀ x, x ∉ K → φ' x = φ x) : IsGood o c δ ε φ' φ := by
  -- from the larger body to the smaller one
  have down : ∀ x ∈ K, φ' x = 0 → ∃ y ∈ K, φ y = 0 ∧ OnRay y₀ x y ∧ dist y₀ y ≤ dist y₀ x := by
    intro x xK hx
    obtain ⟨m1, m2⟩ := mid x xK
    have low : ∀ q ∈ A, dist y₀ q = t₁ → OnRay y₀ x q → φ q ≤ 0 := fun q qA q1 r => by
      have qK : q ∉ K := fun k => absurd (mid q k).1 (by rw [q1]; exact lt_irrefl _)
      have k := F.rate b' Λ0 h1 (KA xK) qA r (by rw [q1]; exact m1.le)
      have k1 := mul_nonneg (half_pos κ0).le (dist_nonneg : 0 ≤ dist x q)
      rw [← off q qK]
      linarith only [k, k1, hx]
    have top : ∀ q ∈ A, dist y₀ q = dist y₀ x → OnRay y₀ x q → 0 ≤ φ q := fun q _ q1 r => by
      have k := l x
      rw [← r.eq q1.symm]
      linarith only [k, hx]
    obtain ⟨y, yA, r, y0, -, y2⟩ := exists_zero_on_ray m1.le (fun s hs => ex x xK s ⟨hs.1, hs.2.trans m2.le⟩)
      (F.trans x (KA xK)) b.continuous low top
    refine ⟨y, by_contra fun yK => ?_, y0, r, y2⟩
    have e : x = y := F.unique b' κ0 Λ0 h1 (KA xK) yA r (by rw [hx, off y yK, y0])
    exact yK (e ▸ xK)
  -- from the smaller body to the larger one
  have up : ∀ y ∈ K, φ y = 0 → ∃ x ∈ K, φ' x = 0 ∧ OnRay y₀ y x ∧ dist y₀ y ≤ dist y₀ x := by
    intro y yK hy
    obtain ⟨m1, m2⟩ := mid y yK
    have low : ∀ q ∈ A, dist y₀ q = dist y₀ y → OnRay y₀ y q → φ' q ≤ 0 := fun q _ q1 r => by
      have k := l y
      rw [← r.eq q1.symm]
      linarith only [k, hy]
    have top : ∀ q ∈ A, dist y₀ q = t₂ → OnRay y₀ y q → 0 ≤ φ' q := fun q qA q1 r => by
      have qK : q ∉ K := fun k => absurd (mid q k).2 (by rw [q1]; exact lt_irrefl _)
      have k := F.rate b Λ0 h1 qA (KA yK) r.symm (by rw [q1]; exact m2.le)
      have k1 := mul_nonneg (half_pos κ0).le (dist_nonneg : 0 ≤ dist q y)
      rw [off q qK]
      linarith only [k, k1, hy]
    obtain ⟨x, xA, r, x0, x1, -⟩ := exists_zero_on_ray m2.le (fun s hs => ex y yK s ⟨m1.le.trans hs.1, hs.2⟩)
      (F.trans y (KA yK)) b'.continuous low top
    refine ⟨x, by_contra fun xK => ?_, x0, r, x1⟩
    have e : y = x := F.unique b κ0 Λ0 h1 (KA yK) xA r (by rw [hy, ← off x xK, x0])
    exact xK (e ▸ yK)
  -- the pairs of points on one ray are the parameters
  obtain ⟨G, hG⟩ : ∃ G : Set (Y × Y), G = {p : Y × Y | (p.1 ∈ K ∧ φ' p.1 = 0) ∧ (p.2 ∈ K ∧ φ p.2 = 0) ∧
    OnRay y₀ p.1 p.2 ∧ dist y₀ p.2 ≤ dist y₀ p.1} := ⟨_, rfl⟩
  have memG : ∀ x y, (x, y) ∈ G ↔ (x ∈ K ∧ φ' x = 0) ∧ (y ∈ K ∧ φ y = 0) ∧ OnRay y₀ x y ∧
      dist y₀ y ≤ dist y₀ x := fun x y => by
    subst hG
    exact Iff.rfl
  have c1 : IsClosed {p : Y × Y | p.1 ∈ K ∧ φ' p.1 = 0} := (hK.isClosed.preimage continuous_fst).inter
    (isClosed_eq (b'.continuous.comp continuous_fst) continuous_const)
  have c2 : IsClosed {p : Y × Y | p.2 ∈ K ∧ φ p.2 = 0} := (hK.isClosed.preimage continuous_snd).inter
    (isClosed_eq (b.continuous.comp continuous_snd) continuous_const)
  have c3 : IsClosed {p : Y × Y | dist p.1 p.2 = |dist y₀ p.1 - dist y₀ p.2|} := isClosed_eq continuous_dist
    (continuous_abs.comp ((continuous_const.dist continuous_fst).sub (continuous_const.dist continuous_snd)))
  have c4 : IsClosed {p : Y × Y | dist y₀ p.2 ≤ dist y₀ p.1} :=
    isClosed_le (continuous_const.dist continuous_snd) (continuous_const.dist continuous_fst)
  have cG : IsCompact G := by
    refine (hK.prod hK).of_isClosed_subset ?_ ?_
    · rw [hG]
      exact c1.inter (c2.inter (c3.inter c4))
    · rintro ⟨x, y⟩ hp
      obtain ⟨p1, p2, -⟩ := (memG x y).1 hp
      exact ⟨p1.1, p2.1⟩
  haveI : CompactSpace G := isCompact_iff_compactSpace.1 cG
  refine isGood_of_param h κ0 Λ0 ε0 b (P := G) (α := fun p => (p : Y × Y).1) (β := fun p => (p : Y × Y).2)
    (continuous_fst.comp continuous_subtype_val) (continuous_snd.comp continuous_subtype_val) ?_
    (C := {x | φ' x = 0 ∧ φ x = 0})
    ((isClosed_eq b'.continuous continuous_const).inter (isClosed_eq b.continuous continuous_const)) ?_ ?_ ?_ ?_
  · rintro ⟨⟨x, y⟩, p⟩ ⟨⟨x', y'⟩, q⟩
    obtain ⟨⟨p1, p2⟩, ⟨p3, p4⟩, p5, -⟩ := (memG x y).1 p
    obtain ⟨⟨q1, q2⟩, ⟨q3, q4⟩, q5, -⟩ := (memG x' y').1 q
    show x = x' ↔ y = y'
    constructor
    · intro e
      rw [← e] at q5
      exact F.unique b κ0 Λ0 h1 (KA p3) (KA q3) (F.trans x (KA p1) y (KA p3) y' (KA q3) p5 q5) (p4.trans q4.symm)
    · intro e
      rw [← e] at q5
      exact F.unique b' κ0 Λ0 h1 (KA p1) (KA q1) (F.trans y (KA p3) x (KA p1) x' (KA q1) p5.symm q5.symm)
        (p2.trans q2.symm)
  · intro x
    constructor
    · intro hx
      by_cases xK : x ∈ K
      · obtain ⟨y, y1, y2, y3, y4⟩ := down x xK hx
        exact Or.inr ⟨⟨(x, y), (memG x y).2 ⟨⟨xK, hx⟩, ⟨y1, y2⟩, y3, y4⟩⟩, rfl⟩
      · exact Or.inl ⟨hx, (off x xK).symm.trans hx⟩
    · rintro (q | ⟨⟨⟨x, y⟩, p⟩, rfl⟩)
      · exact q.1
      · exact ((memG x y).1 p).1.2
  · intro y
    constructor
    · intro hy
      by_cases yK : y ∈ K
      · obtain ⟨x, x1, x2, x3, x4⟩ := up y yK hy
        exact Or.inr ⟨⟨(x, y), (memG x y).2 ⟨⟨x1, x2⟩, ⟨yK, hy⟩, x3.symm, x4⟩⟩, rfl⟩
      · exact Or.inl ⟨(off y yK).trans hy, hy⟩
    · rintro (q | ⟨⟨⟨x, y⟩, p⟩, rfl⟩)
      · exact q.2
      · exact ((memG x y).1 p).2.1.2
  · rintro ⟨⟨x, y⟩, p⟩ hq
    obtain ⟨⟨p1, p2⟩, ⟨p3, p4⟩, p5, -⟩ := (memG x y).1 p
    have hq' : (φ' x = 0 ∧ φ x = 0) ∨ (φ' y = 0 ∧ φ y = 0) := hq
    show y = x
    rcases hq' with q | q
    · exact (F.unique b κ0 Λ0 h1 (KA p1) (KA p3) p5 (q.2.trans p4.symm)).symm
    · exact (F.unique b' κ0 Λ0 h1 (KA p1) (KA p3) p5 (p2.trans q.1.symm)).symm
  · rintro ⟨⟨x, y⟩, p⟩ s hs
    obtain ⟨⟨p1, -⟩, ⟨p3, p4⟩, p5, p6⟩ := (memG x y).1 p
    have k : dist y (c s x) ≤ δ * s := F.error h b κ0 Λ0 δ0 h1 h2 (KA p1) (KA p3) p5 p6 p4 hs
    show dist y (c s x) ≤ δ * s + ε
    linarith only [k, ε0]

/-! ### Cones -/

/-- In a cone the points on one ray from the apex are those with the same direction. -/
theorem IsConeAt.onRay_iff {e : ℝ} {S K : ℝ → ℝ} {D : ℝ → ℝ → ℝ → ℝ} (M : HasLaw e S K D Y) {L : Type*}
    [MetricSpace L] {ρ : ℝ} {dir : Y → L} (hC : IsConeAt D y₀ ρ dir) (hρ : ρ ≤ 1)
    (hL : ∀ ξ ξ' : L, dist ξ ξ' ≤ Real.pi) (a0 : 0 < dist y₀ a) (a1 : dist y₀ a < ρ) (b0 : 0 < dist y₀ b)
    (b1 : dist y₀ b < ρ) : OnRay y₀ a b ↔ dir a = dir b := by
  have T := M.trig
  have p3 := Real.pi_gt_three
  have z := M.law_zero a0.le b0.le fun _ => ⟨by linarith only [a1, hρ, p3], by linarith only [b1, hρ, p3]⟩
  unfold OnRay
  rw [hC.dist_eq a b a1 b1]
  constructor
  · intro k
    rw [← z] at k
    have k1 := M.law (dist y₀ a) (dist y₀ b) (dist (dir a) (dir b)) a0.le b0.le
    rw [k, M.law (dist y₀ a) (dist y₀ b) 0 a0.le b0.le, Real.cos_zero] at k1
    have s1 : 0 < S (dist y₀ a) * S (dist y₀ b) := mul_pos (T.S_pos a0 fun _ => by linarith only [a1, hρ, p3])
      (T.S_pos b0 fun _ => by linarith only [b1, hρ, p3])
    have k2 : e * e * (S (dist y₀ a) * S (dist y₀ b) * (1 - Real.cos (dist (dir a) (dir b)))) = 0 := by
      linear_combination e * k1
    rw [T.sq, one_mul] at k2
    have k3 := (mul_eq_zero.1 k2).resolve_left s1.ne'
    have k4 : Real.cos (dist (dir a) (dir b)) = 1 := by linarith only [k3]
    have k5 := hL (dir a) (dir b)
    have k6 : 0 ≤ dist (dir a) (dir b) := dist_nonneg
    exact dist_eq_zero.1 ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith only [k6, p3])
      (by linarith only [k5, p3])).1 k4)
  · intro k
    rw [k, dist_self]
    exact z

/-- KIND P. A point has easy neighbourhoods if it lies in a cone whose apex is on the segment to `o`. -/
theorem exists_easy_of_cone {D : ℝ → ℝ → ℝ → ℝ} {Y : Type} [MetricSpace Y] (hY : IsCurved D Y) {o : Y} {R : ℝ}
    {c : ℝ → Y → Y} (h : IsRadial o R c) (hR : D = sphLaw → R < Real.pi / 2) {z y₀ : Y} (hz : dist z o < R)
    (hb : Between z y₀ o) (hne : y₀ ≠ z) {L : Type} [MetricSpace L] (hL : ∀ ξ ξ' : L, dist ξ ξ' ≤ Real.pi) {ρ : ℝ}
    {dir : Y → L} (hC : IsConeAt D y₀ ρ dir) (hρ : ρ ≤ 1 / 2) (hzρ : dist y₀ z < ρ) {δ κ Λ : ℝ} (δ0 : 0 < δ)
    (κ0 : 0 < κ) (Λ0 : 0 < Λ) :
    ∃ W, IsOpen W ∧ z ∈ W ∧ ∀ (g : ℝ → Y → Y) (N : Set Y), IsEasy o R c δ κ Λ g N W := by
  obtain ⟨e, S, K₀, M, he⟩ := hY.exists_model
  have hbo : dist z y₀ + dist y₀ o = dist z o := hb
  have zy : dist z y₀ = dist y₀ z := dist_comm _ _
  have t0 : 0 < dist y₀ z := dist_pos.2 hne
  have n0 : 0 ≤ dist y₀ o := dist_nonneg
  have π0 := Real.pi_pos
  obtain ⟨δ', δ0', h1, h2⟩ : ∃ δ' > 0, Λ * δ' ≤ κ / 2 ∧ 2 * (1 + Λ / κ) * δ' ≤ δ := by
    have A0 : 0 < 2 * (1 + Λ / κ) := by
      have := div_pos Λ0 κ0
      linarith only [this]
    refine ⟨min (κ / 2 / Λ) (δ / (2 * (1 + Λ / κ))), lt_min (div_pos (half_pos κ0) Λ0) (div_pos δ0 A0), ?_, ?_⟩
    · have k := (le_div_iff₀ Λ0).1 (min_le_left (κ / 2 / Λ) (δ / (2 * (1 + Λ / κ))))
      linarith only [k]
    · have k := (le_div_iff₀ A0).1 (min_le_right (κ / 2 / Λ) (δ / (2 * (1 + Λ / κ))))
      linarith only [k]
  obtain ⟨η, η0, hf⟩ := M.fan hb (by rw [zy]; exact t0) (by rw [zy]; exact hzρ.le.trans hρ)
    (fun h' => by linarith only [hR (he h'), hz, π0]) δ0'
  obtain ⟨w, w0, w1, w2, w3, w4⟩ : ∃ w > 0, 4 * w ≤ η ∧ 8 * w ≤ dist y₀ z ∧ 2 * w ≤ ρ - dist y₀ z ∧
      w ≤ R - dist z o := by
    refine ⟨min (min (η / 4) (dist y₀ z / 8)) (min ((ρ - dist y₀ z) / 2) (R - dist z o)),
      lt_min (lt_min (by linarith only [η0]) (by linarith only [t0]))
        (lt_min (by linarith only [hzρ]) (by linarith only [hz])), ?_, ?_, ?_, ?_⟩
    · have k := (min_le_left (min (η / 4) (dist y₀ z / 8)) (min ((ρ - dist y₀ z) / 2) (R - dist z o))).trans
        (min_le_left _ _)
      linarith only [k]
    · have k := (min_le_left (min (η / 4) (dist y₀ z / 8)) (min ((ρ - dist y₀ z) / 2) (R - dist z o))).trans
        (min_le_right _ _)
      linarith only [k]
    · have k := (min_le_right (min (η / 4) (dist y₀ z / 8)) (min ((ρ - dist y₀ z) / 2) (R - dist z o))).trans
        (min_le_left _ _)
      linarith only [k]
    · exact (min_le_right _ _).trans (min_le_right _ _)
  -- the distances of a point near `z`
  have rad : ∀ a s, dist a z ≤ s → dist y₀ z - s ≤ dist y₀ a ∧ dist y₀ a ≤ dist y₀ z + s ∧
      dist z o - s ≤ dist a o ∧ dist a o ≤ dist z o + s := fun a s ha => by
    have a1 := dist_triangle y₀ z a
    have a2 := dist_triangle y₀ a z
    have a3 := dist_triangle a z o
    have a4 := dist_triangle z a o
    rw [dist_comm z a] at a1 a4
    exact ⟨by linarith only [a2, ha], by linarith only [a1, ha], by linarith only [a4, ha],
      by linarith only [a3, ha]⟩
  have ray : ∀ a b, dist a z ≤ w → dist b z ≤ w → (OnRay y₀ a b ↔ dir a = dir b) := fun a b ha hb => by
    obtain ⟨a1, a2, -⟩ := rad a w ha
    obtain ⟨b1, b2, -⟩ := rad b w hb
    exact hC.onRay_iff M (by linarith only [hρ]) hL (by linarith only [a1, w2, w0]) (by linarith only [a2, w3, w0])
      (by linarith only [b1, w2, w0]) (by linarith only [b2, w3, w0])
  have F : IsRayFan o R c y₀ (closedBall z w) δ' :=
    { trans := fun a ha b hb d hd r r' =>
        (ray b d hb hd).2 (((ray a b ha hb).1 r).symm.trans ((ray a d ha hd).1 r'))
      near := fun a ha b hb r l => by
        have ha' : dist a z ≤ w := ha
        have hb' : dist b z ≤ w := hb
        obtain ⟨-, -, a3, a4⟩ := rad a w ha'
        have d1 : dist a b = dist y₀ a - dist y₀ b :=
          (r : dist a b = |dist y₀ a - dist y₀ b|).trans (abs_of_nonneg (sub_nonneg.2 l))
        have d2 := dist_triangle_right a b z
        have aR : dist a o ≤ R := by linarith only [a4, w4]
        have le : dist a b ≤ dist a o := by linarith only [d2, ha', hb', a3, w2, w0, zy, n0, hbo]
        refine ⟨aR, le, ?_⟩
        rw [dist_comm b (c (dist a b) a)]
        exact hf a (by linarith only [ha', w1, w0]) (dist a b) dist_nonneg
          (by rw [zy]; linarith only [d2, ha', hb', w2, w0]) (c (dist a b) a) b
          (h.dist_left a _ aR dist_nonneg le) (h.dist_right a _ aR dist_nonneg le) rfl
          (by rw [dist_comm b y₀, dist_comm a y₀, d1]; ring) }
  refine ⟨ball z (w / 4), isOpen_ball, mem_ball_self (by linarith only [w0]), ?_⟩
  intro _ _ φ' φ b' b l K hK KW off _ ε ε0
  have near : ∀ x ∈ K, dist x z < w / 4 := fun _ hx => KW hx
  refine isGood_of_fan h κ0 Λ0.le δ0'.le h1 h2 ε0.le F (t₁ := dist y₀ z - w / 4) (t₂ := dist y₀ z + w / 4) hK
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx t ht => ?_) b' b l off
  · show dist x z ≤ w
    linarith only [near x hx, w0]
  · have a1 := dist_triangle y₀ z x
    have a2 := dist_triangle y₀ x z
    rw [dist_comm z x] at a1
    have k := near x hx
    exact ⟨by linarith only [a2, k], by linarith only [a1, k]⟩
  · have k := near x hx
    obtain ⟨a1, a2, -⟩ := rad x (w / 4) k.le
    obtain ⟨q, q1, q2⟩ := hC.point (dir x) t (by linarith only [ht.1, w2, w0]) (by linarith only [ht.2, w3, w0])
    have r : OnRay y₀ x q := (hC.onRay_iff M (by linarith only [hρ]) hL (by linarith only [a1, w2, w0])
      (by linarith only [a2, w3, w0]) (by rw [q1]; linarith only [ht.1, w2, w0])
      (by rw [q1]; linarith only [ht.2, w3, w0])).2 q2.symm
    refine ⟨q, ?_, q1, r⟩
    have d1 : dist x q = |dist y₀ x - t| := by
      rw [← q1]
      exact r
    have d2 : |dist y₀ x - t| ≤ w / 2 :=
      abs_le.2 ⟨by linarith only [a1, ht.2], by linarith only [a2, ht.1]⟩
    have d3 := dist_triangle_left q z x
    show dist q z ≤ w
    linarith only [d1, d2, d3, k, w0]

/-! ### Charts -/

/-- KIND P IN A CHART. If a point of the segment from `z` to `o` has the same coordinate in `Λ` as `z`, then all
points between them have it, so they have cone charts of one radius, and one of these contains `z`. -/
theorem exists_easy_of_fibre {D : ℝ → ℝ → ℝ → ℝ} {m k : ℕ} {Y V Ω : Type} [MetricSpace Y] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [MetricSpace Ω] (hY : IsCurved D Y) (hm : IsConic m D Y) {o : Y} {R : ℝ} {c : ℝ → Y → Y}
    (h : IsRadial o R c) (hR : D = sphLaw → R < Real.pi / 2) {z : Y} (hz : dist z o < R) {U : Set Y} {v : Y → V}
    {pr : Y → Ω} {C : ℝ} (hU : IsChart D m k U v pr C) (zU : z ∈ U) {s₀ : ℝ} (s0 : 0 < s₀) (s1 : s₀ ≤ dist z o)
    (yU : c s₀ z ∈ U) (hpr : pr (c s₀ z) = pr z) {δ κ Λ : ℝ} (δ0 : 0 < δ) (κ0 : 0 < κ) (Λ0 : 0 < Λ) :
    ∃ W, IsOpen W ∧ z ∈ W ∧ ∀ (g : ℝ → Y → Y) (N : Set Y), IsEasy o R c δ κ Λ g N W := by
  -- the dimension of `Y` is not 0
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := by
    cases m with
    | succ m => exact ⟨m, rfl⟩
    | zero =>
      exfalso
      obtain ⟨a, b, -, ab⟩ : ∃ a b : Y, dist a b = Real.pi ∧ ∀ y, y = a ∨ y = b := hm
      have two : ∀ x y w : Y, x = y ∨ x = w ∨ y = w := fun x y w => by
        rcases ab x with e1 | e1 <;> rcases ab y with e2 | e2 <;> rcases ab w with e3 | e3 <;>
          first
          | exact Or.inl (e1.trans e2.symm)
          | exact Or.inr (Or.inl (e1.trans e3.symm))
          | exact Or.inr (Or.inr (e2.trans e3.symm))
      have d0 : 0 < dist z o := s0.trans_le s1
      have q1 := h.dist_left z (dist z o / 2) hz.le (half_pos d0).le (half_le_self d0.le)
      have q2 := h.dist_right z (dist z o / 2) hz.le (half_pos d0).le (half_le_self d0.le)
      rcases two z o (c (dist z o / 2) z) with e | e | e
      · exact d0.ne' (dist_eq_zero.2 e)
      · rw [dist_eq_zero.2 e] at q1
        linarith only [q1, d0]
      · rw [dist_eq_zero.2 e.symm] at q2
        linarith only [q2, d0]
  -- a cone chart of `Ω`
  obtain ⟨r, r0, r1, hr⟩ : ∃ r, 0 < r ∧ r ≤ 1 ∧ HasCone k sphLaw (pr z) r := by
    cases k with
    | zero => exact ⟨1, one_pos, le_rfl, trivial⟩
    | succ k =>
      obtain ⟨r, r0, hr⟩ := hU.conic.hasCone (pr z)
      exact ⟨min r 1, lt_min r0 one_pos, min_le_right _ _, hr.mono (lt_min r0 one_pos) (min_le_left _ _)⟩
  have C0 : 0 < C := one_pos.trans_le hU.one_le
  have q0 : 0 < r / C := div_pos r0 C0
  have q1 : r / C ≤ 1 := (div_le_one C0).2 (r1.trans hU.one_le)
  -- the apex
  obtain ⟨s, t0, t1, t2⟩ : ∃ s > 0, s ≤ s₀ ∧ s ≤ r / C / 4 :=
    ⟨min s₀ (r / C / 4), lt_min s0 (by linarith only [q0]), min_le_left _ _, min_le_right _ _⟩
  have dz := h.dist_left z s hz.le t0.le (t1.trans s1)
  have dzo := h.dist_right z s hz.le t0.le (t1.trans s1)
  have d1 := h.dist_left z s₀ hz.le s0.le s1
  have d2 := h.dist_same hz.le t0.le t1 s1
  have bet : Between z (c s z) (c s₀ z) := by
    unfold Between
    rw [dz, d2, d1]
    ring
  have yU' := hU.convex z zU _ yU _ bet
  have pry : pr (c s z) = pr z := by
    have k := hU.between z zU _ yU _ bet
    unfold Between at k
    rw [hpr, dist_self] at k
    have k1 : 0 ≤ dist (pr z) (pr (c s z)) := dist_nonneg
    exact dist_le_zero.1 (by linarith only [k, k1])
  have hc := hU.cone (c s z) yU' r r0 r1 (by rw [pry]; exact hr)
  obtain ⟨L, dL, dir, -, k2, -, -, k5⟩ := hc
  refine exists_easy_of_cone hY h hR hz ?_ (fun e => ?_) (fun ξ ξ' => k2.le_pi ξ ξ')
    (k5.mono (half_pos q0) (half_le_self q0.le)) (by linarith only [q1]) ?_ δ0 κ0 Λ0
  · unfold Between
    rw [dz, dzo]
    ring
  · rw [e, dist_self] at dz
    exact t0.ne dz
  · rw [dist_comm (c s z) z, dz]
    linarith only [t2, q0]

end SmoothCAT
