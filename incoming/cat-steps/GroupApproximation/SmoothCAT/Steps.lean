import Mathlib

/-!
# Steps between bodies, and the sum of the errors

Let `o` be a point of a metric space, and let `c s x` be the point at the distance `s` from `x` on a segment from
`x` to `o`. `IsRadial` says what is used about these segments: moving two points towards `o`, until they have the
same distance from `o`, does not increase their distance. This holds in CAT(0) spaces, and in CAT(1) spaces for
points at distance less than `π / 2` from `o`.

A BODY is a set `{φ ≤ 0}` around `o`, where `φ` is Lipschitz and decreases at a positive rate along the segments
to `o` (`IsBody`). For `φ' ≤ φ` the segments to `o` map the boundary `{φ' = 0}` of the larger body to the boundary
`{φ = 0}` of the smaller one. The pair is GOOD if a homeomorphism is close to this map: the error is at most
`δ s + ε` at a point that is moved by `s` (`IsGood`).

`isGood_of_chain`: if all steps of a chain of bodies are good for `δ` and all `ε > 0`, then the whole step is good
for `C δ` and all `ε > 0`. The constant `C` depends on the rate and on the Lipschitz constant only, and not on the
length of the chain.
-/

open Set Metric Filter Topology

namespace SmoothCAT

variable {Y : Type*} [MetricSpace Y] {o : Y} {R : ℝ} {c : ℝ → Y → Y}

/-! ### Segments to a point -/

/-- For `x` in the ball of radius `R` around `o`, the point `c s x` lies on a segment from `x` to `o`, at the
distance `s` from `x`. -/
structure IsRadial (o : Y) (R : ℝ) (c : ℝ → Y → Y) : Prop where
  dist_left : ∀ x s, dist x o ≤ R → 0 ≤ s → s ≤ dist x o → dist x (c s x) = s
  dist_right : ∀ x s, dist x o ≤ R → 0 ≤ s → s ≤ dist x o → dist (c s x) o = dist x o - s
  add : ∀ x s t, dist x o ≤ R → 0 ≤ s → 0 ≤ t → s + t ≤ dist x o → c t (c s x) = c (s + t) x
  contract : ∀ x y s t, dist x o ≤ R → dist y o ≤ R → 0 ≤ s → 0 ≤ t → s ≤ dist x o → t ≤ dist y o →
    dist x o - s = dist y o - t → dist (c s x) (c t y) ≤ dist x y

theorem IsRadial.zero (h : IsRadial o R c) {x : Y} (hx : dist x o ≤ R) : c 0 x = x :=
  (dist_eq_zero.1 (h.dist_left x 0 hx le_rfl dist_nonneg)).symm

theorem IsRadial.mem (h : IsRadial o R c) {x : Y} {s : ℝ} (hx : dist x o ≤ R) (s0 : 0 ≤ s)
    (s1 : s ≤ dist x o) : dist (c s x) o ≤ R := by
  rw [h.dist_right x s hx s0 s1]
  linarith

theorem IsRadial.dist_same (h : IsRadial o R c) {x : Y} {s t : ℝ} (hx : dist x o ≤ R) (s0 : 0 ≤ s)
    (st : s ≤ t) (t1 : t ≤ dist x o) : dist (c s x) (c t x) = t - s := by
  have s1 := st.trans t1
  have e := h.add x s (t - s) hx s0 (sub_nonneg.2 st) (by linarith)
  have e2 : s + (t - s) = t := by ring
  have k := h.dist_left (c s x) (t - s) (h.mem hx s0 s1) (sub_nonneg.2 st)
    (by rw [h.dist_right x s hx s0 s1]; linarith)
  rw [e, e2] at k
  exact k

/-! ### Bodies -/

/-- The body `{φ ≤ 0}`, with rate `κ` and Lipschitz constant `Λ`. -/
structure IsBody (o : Y) (R : ℝ) (c : ℝ → Y → Y) (κ Λ : ℝ) (φ : Y → ℝ) : Prop where
  neg : φ o < 0
  inside : ∀ x, φ x ≤ 0 → dist x o ≤ R
  lip : ∀ x y, |φ x - φ y| ≤ Λ * dist x y
  rate : ∀ x s, dist x o ≤ R → 0 ≤ s → s ≤ dist x o → φ (c s x) ≤ φ x - κ * s

/-- The segment from `x` to `o` meets `{φ = 0}` at the distance `s` from `x`. -/
def IsHit (o : Y) (c : ℝ → Y → Y) (φ : Y → ℝ) (x : Y) (s : ℝ) : Prop :=
  0 ≤ s ∧ s ≤ dist x o ∧ φ (c s x) = 0

variable {κ Λ δ ε : ℝ} {φ φ' : Y → ℝ}

theorem IsBody.mono {κ' Λ' : ℝ} (b : IsBody o R c κ Λ φ) (h1 : κ' ≤ κ) (h2 : Λ ≤ Λ') :
    IsBody o R c κ' Λ' φ where
  neg := b.neg
  inside := b.inside
  lip x y := (b.lip x y).trans (mul_le_mul_of_nonneg_right h2 dist_nonneg)
  rate x s hx s0 s1 := by
    have k1 := b.rate x s hx s0 s1
    have k2 := mul_le_mul_of_nonneg_right h1 s0
    linarith

theorem IsBody.exists_hit (h : IsRadial o R c) (b : IsBody o R c κ Λ φ) {x : Y} (hx : dist x o ≤ R)
    (h0 : 0 ≤ φ x) : ∃ s, IsHit o c φ x s := by
  have cont : ContinuousOn (fun s => φ (c s x)) (Icc 0 (dist x o)) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal Λ) fun s hs t ht => ?_).continuousOn
    show dist (φ (c s x)) (φ (c t x)) ≤ (Real.toNNReal Λ : ℝ) * dist s t
    have key : dist (c s x) (c t x) = dist s t := by
      rcases le_total s t with st | st
      · rw [h.dist_same hx hs.1 st ht.2, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 st)]
      · rw [dist_comm (c s x) (c t x), h.dist_same hx ht.1 st hs.2, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.2 st)]
    have k := b.lip (c s x) (c t x)
    rw [key] at k
    rw [Real.dist_eq]
    exact k.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal Λ) dist_nonneg)
  have e : c (dist x o) x = o := by
    have k := h.dist_right x (dist x o) hx dist_nonneg le_rfl
    rw [sub_self] at k
    exact dist_eq_zero.1 k
  have mem : (0 : ℝ) ∈ Icc (φ (c (dist x o) x)) (φ (c 0 x)) := by
    rw [e, h.zero hx]
    exact ⟨b.neg.le, h0⟩
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc' dist_nonneg cont mem
  exact ⟨s, hs.1, hs.2, hs'⟩

theorem IsBody.hit_aux (h : IsRadial o R c) (b : IsBody o R c κ Λ φ) (κ0 : 0 < κ) (Λ0 : 0 ≤ Λ) {u v : Y}
    {s t : ℝ} (hu : dist u o ≤ R) (hv : dist v o ≤ R) (h1 : IsHit o c φ u s) (h2 : IsHit o c φ v t)
    (le : dist v o - t ≤ dist u o - s) :
    dist (c s u) (c t v) ≤ (1 + Λ / κ) * dist u v ∧ |s - t| ≤ (1 + Λ / κ) * dist u v := by
  obtain ⟨s0, s1, s2⟩ := h1
  obtain ⟨t0, t1, t2⟩ := h2
  obtain ⟨e, he⟩ : ∃ e, e = dist u o - s - (dist v o - t) := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by linarith
  have e1 : s + e ≤ dist u o := by linarith
  have k1 := h.contract u v (s + e) t hu hv (by linarith) t0 e1 t1 (by linarith)
  have k2 := h.add u s e hu s0 e0 e1
  have k3 := b.rate (c s u) e (h.mem hu s0 s1) e0 (by rw [h.dist_right u s hu s0 s1]; linarith)
  rw [k2, s2] at k3
  have k4 := b.lip (c (s + e) u) (c t v)
  rw [t2, sub_zero] at k4
  have k5 : κ * e ≤ Λ * dist u v := by
    have a1 := neg_abs_le (φ (c (s + e) u))
    have a2 := mul_le_mul_of_nonneg_left k1 Λ0
    linarith
  have k6 : e ≤ Λ / κ * dist u v := by
    rw [div_mul_eq_mul_div, le_div_iff₀ κ0]
    linarith
  have k7 : dist (c s u) (c (s + e) u) = e := by
    rw [h.dist_same hu s0 (by linarith) e1]
    ring
  have k8 : (1 + Λ / κ) * dist u v = dist u v + Λ / κ * dist u v := by ring
  rw [k8]
  constructor
  · have k9 := dist_triangle (c s u) (c (s + e) u) (c t v)
    linarith
  · obtain ⟨a1, a2⟩ := abs_le.1 (abs_dist_sub_le u v o)
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The map to `{φ = 0}` along the segments to `o` is Lipschitz, and so is the length of the way. -/
theorem IsBody.hit_close (h : IsRadial o R c) (b : IsBody o R c κ Λ φ) (κ0 : 0 < κ) (Λ0 : 0 ≤ Λ) {u v : Y}
    {s t : ℝ} (hu : dist u o ≤ R) (hv : dist v o ≤ R) (h1 : IsHit o c φ u s) (h2 : IsHit o c φ v t) :
    dist (c s u) (c t v) ≤ (1 + Λ / κ) * dist u v ∧ |s - t| ≤ (1 + Λ / κ) * dist u v := by
  rcases le_total (dist v o - t) (dist u o - s) with le | le
  · exact b.hit_aux h κ0 Λ0 hu hv h1 h2 le
  · obtain ⟨k1, k2⟩ := b.hit_aux h κ0 Λ0 hv hu h2 h1 le
    rw [dist_comm (c s u) (c t v), abs_sub_comm s t, dist_comm u v]
    exact ⟨k1, k2⟩

theorem IsBody.hit_unique (h : IsRadial o R c) (b : IsBody o R c κ Λ φ) (κ0 : 0 < κ) (Λ0 : 0 ≤ Λ) {x : Y}
    {s t : ℝ} (hx : dist x o ≤ R) (h1 : IsHit o c φ x s) (h2 : IsHit o c φ x t) : s = t := by
  have k := (b.hit_close h κ0 Λ0 hx hx h1 h2).2
  rw [dist_self, mul_zero] at k
  exact sub_eq_zero.1 (abs_nonpos_iff.1 k)

/-! ### Good steps -/

/-- The boundary of the body `{φ ≤ 0}`. -/
def Zeros (φ : Y → ℝ) : Set Y := {x | φ x = 0}

/-- A homeomorphism of the boundaries is close to the map along the segments to `o`: if the segment from `x`
meets `{φ = 0}` at the distance `s` from `x`, then the error at `x` is at most `δ s + ε`. -/
def IsGood (o : Y) (c : ℝ → Y → Y) (δ ε : ℝ) (φ' φ : Y → ℝ) : Prop :=
  ∃ ψ : Zeros φ' ≃ₜ Zeros φ, ∀ (x : Zeros φ') (s : ℝ), IsHit o c φ (x : Y) s →
    dist (ψ x : Y) (c s (x : Y)) ≤ δ * s + ε

/-- The form of `IsGood` that is suited for induction. The number `S` is the length of the way through all
steps. -/
def IsFair (o : Y) (c : ℝ → Y → Y) (A δ ε : ℝ) (φ' φ : Y → ℝ) : Prop :=
  ∃ ψ : Zeros φ' ≃ₜ Zeros φ, ∀ (x : Zeros φ') (s : ℝ), IsHit o c φ (x : Y) s → ∃ S : ℝ, 0 ≤ S ∧
    dist (ψ x : Y) (c s (x : Y)) ≤ A * (δ * S + ε) ∧ S ≤ s + A * (δ * S + ε)

theorem IsGood.mono {δ' ε' : ℝ} (g : IsGood o c δ ε φ' φ) (h1 : δ ≤ δ') (h2 : ε ≤ ε') :
    IsGood o c δ' ε' φ' φ := by
  obtain ⟨ψ, h⟩ := g
  refine ⟨ψ, fun x s hs => (h x s hs).trans ?_⟩
  have k := mul_le_mul_of_nonneg_right h1 hs.1
  linarith

/-- One more step in front. -/
theorem IsGood.trans_isFair {φ₀ φ₁ φ₂ : Y → ℝ} {ε₁ ε₂ : ℝ} (h : IsRadial o R c) (κ0 : 0 < κ) (Λ0 : 0 ≤ Λ)
    (b0 : IsBody o R c κ Λ φ₀) (b1 : IsBody o R c κ Λ φ₁) (b2 : IsBody o R c κ Λ φ₂)
    (l1 : ∀ x, φ₀ x ≤ φ₁ x) (l2 : ∀ x, φ₁ x ≤ φ₂ x) (g1 : IsGood o c δ ε₁ φ₀ φ₁)
    (g2 : IsFair o c (1 + Λ / κ) δ ε₂ φ₁ φ₂) : IsFair o c (1 + Λ / κ) δ (ε₁ + ε₂) φ₀ φ₂ := by
  obtain ⟨ψ1, h1⟩ := g1
  obtain ⟨ψ2, h2⟩ := g2
  refine ⟨ψ1.trans ψ2, fun x s hs => ?_⟩
  have A0 : 0 ≤ 1 + Λ / κ := add_nonneg zero_le_one (div_nonneg Λ0 κ0.le)
  have hx : φ₀ (x : Y) = 0 := x.2
  have hxR : dist (x : Y) o ≤ R := b0.inside x hx.le
  obtain ⟨s1, hs1⟩ := b1.exists_hit h hxR (by have := l1 (x : Y); linarith)
  obtain ⟨y, hy⟩ : ∃ y, y = c s1 (x : Y) := ⟨_, rfl⟩
  have yR : dist y o ≤ R := by
    rw [hy]
    exact h.mem hxR hs1.1 hs1.2.1
  have yo : dist y o = dist (x : Y) o - s1 := by
    rw [hy]
    exact h.dist_right x s1 hxR hs1.1 hs1.2.1
  have y1 : φ₁ y = 0 := by
    rw [hy]
    exact hs1.2.2
  obtain ⟨s2, hs2⟩ := b2.exists_hit h yR (by have := l2 y; linarith)
  have s12 : s1 + s2 ≤ dist (x : Y) o := by
    have := hs2.2.1
    linarith
  have e1 : c s2 y = c (s1 + s2) (x : Y) := by
    rw [hy]
    exact h.add x s1 s2 hxR hs1.1 hs2.1 s12
  have hit : IsHit o c φ₂ (x : Y) (s1 + s2) := by
    refine ⟨add_nonneg hs1.1 hs2.1, s12, ?_⟩
    rw [← e1]
    exact hs2.2.2
  have e2 : s = s1 + s2 := b2.hit_unique h κ0 Λ0 hxR hs hit
  obtain ⟨z, hz⟩ : ∃ z, z = ψ1 x := ⟨_, rfl⟩
  have z1 : φ₁ (z : Y) = 0 := z.2
  have zR : dist (z : Y) o ≤ R := b1.inside z z1.le
  obtain ⟨s3, hs3⟩ := b2.exists_hit h zR (by have := l2 (z : Y); linarith)
  obtain ⟨S, S0, k1, k2⟩ := h2 z s3 hs3
  have k3 := h1 x s1 hs1
  rw [← hz, ← hy] at k3
  obtain ⟨k4, k5⟩ := b2.hit_close h κ0 Λ0 zR yR hs3 hs2
  have k6 := mul_le_mul_of_nonneg_left k3 A0
  have k7 := (abs_le.1 k5).2
  have k8 : dist ((ψ1.trans ψ2) x : Y) (c s (x : Y)) ≤
      dist (ψ2 z : Y) (c s3 (z : Y)) + dist (c s3 (z : Y)) (c s2 y) := by
    rw [e2, ← e1, hz]
    exact dist_triangle _ _ _
  have k9 : (1 + Λ / κ) * (δ * (s1 + S) + (ε₁ + ε₂)) =
      (1 + Λ / κ) * (δ * S + ε₂) + (1 + Λ / κ) * (δ * s1 + ε₁) := by ring
  refine ⟨s1 + S, add_nonneg hs1.1 S0, ?_, ?_⟩
  · rw [k9]
    linarith
  · rw [k9, e2]
    linarith

omit [MetricSpace Y] in
theorem le_of_steps (n : ℕ) (φ : ℕ → Y → ℝ) (l : ∀ i < n, ∀ x, φ i x ≤ φ (i + 1) x) (x : Y) :
    φ 0 x ≤ φ n x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (ih fun i hi => l i (by omega)).trans (l n (by omega) x)

theorem isFair_of_chain (h : IsRadial o R c) (κ0 : 0 < κ) (Λ0 : 0 ≤ Λ) (n : ℕ) (φ : ℕ → Y → ℝ)
    (b : ∀ i ≤ n, IsBody o R c κ Λ (φ i)) (l : ∀ i < n, ∀ x, φ i x ≤ φ (i + 1) x)
    (g : ∀ i < n, IsGood o c δ ε (φ i) (φ (i + 1))) :
    IsFair o c (1 + Λ / κ) δ (n * ε) (φ 0) (φ n) := by
  induction n generalizing φ with
  | zero =>
    refine ⟨Homeomorph.refl _, fun x s hs => ⟨0, le_rfl, ?_, ?_⟩⟩
    · have hx : φ 0 (x : Y) = 0 := x.2
      have hxR : dist (x : Y) o ≤ R := (b 0 le_rfl).inside x hx.le
      have e : s = 0 := by
        refine (b 0 le_rfl).hit_unique h κ0 Λ0 hxR hs ⟨le_rfl, dist_nonneg, ?_⟩
        rw [h.zero hxR]
        exact hx
      rw [e, h.zero hxR]
      simp
    · have := hs.1
      simpa using this
  | succ n ih =>
    have k := ih (fun i => φ (i + 1)) (fun i hi => b (i + 1) (by omega)) (fun i hi => l (i + 1) (by omega))
      (fun i hi => g (i + 1) (by omega))
    have e : ((n + 1 : ℕ) : ℝ) * ε = ε + n * ε := by
      push_cast
      ring
    have l2 : ∀ x, φ 1 x ≤ φ (n + 1) x :=
      le_of_steps n (fun i => φ (i + 1)) fun i hi => l (i + 1) (by omega)
    rw [e]
    exact (g 0 (by omega)).trans_isFair h κ0 Λ0 (b 0 (by omega)) (b 1 (by omega)) (b (n + 1) le_rfl)
      (l 0 (by omega)) l2 k

theorem IsFair.isGood {A η : ℝ} (A0 : 0 ≤ A) (δ0 : 0 ≤ δ) (η0 : 0 ≤ η) (hA : A * δ ≤ 1 / 2)
    (g : IsFair o c A δ η φ' φ) : IsGood o c (2 * A * δ) (2 * A * η) φ' φ := by
  obtain ⟨ψ, h⟩ := g
  refine ⟨ψ, fun x s hs => ?_⟩
  obtain ⟨S, S0, k1, k2⟩ := h x s hs
  have a1 : A * δ * S ≤ 1 / 2 * S := mul_le_mul_of_nonneg_right hA S0
  have a2 : S ≤ 2 * s + 2 * (A * η) := by linarith
  have a3 : A * δ * S ≤ A * δ * (2 * s + 2 * (A * η)) := mul_le_mul_of_nonneg_left a2 (mul_nonneg A0 δ0)
  have a4 : A * δ * (A * η) ≤ 1 / 2 * (A * η) := mul_le_mul_of_nonneg_right hA (mul_nonneg A0 η0)
  linarith

/-- THE SUM OF THE ERRORS. -/
theorem isGood_of_chain (h : IsRadial o R c) (κ0 : 0 < κ) (Λ0 : 0 ≤ Λ) (δ0 : 0 ≤ δ)
    (hδ : (1 + Λ / κ) * δ ≤ 1 / 2) (n : ℕ) (φ : ℕ → Y → ℝ) (b : ∀ i ≤ n, IsBody o R c κ Λ (φ i))
    (l : ∀ i < n, ∀ x, φ i x ≤ φ (i + 1) x)
    (g : ∀ i < n, ∀ ε > 0, IsGood o c δ ε (φ i) (φ (i + 1))) :
    ∀ ε > 0, IsGood o c (2 * (1 + Λ / κ) * δ) ε (φ 0) (φ n) := by
  intro ε ε0
  obtain ⟨A, hA⟩ : ∃ A, A = 1 + Λ / κ := ⟨_, rfl⟩
  have A0 : 0 < A := by
    rw [hA]
    exact add_pos_of_pos_of_nonneg one_pos (div_nonneg Λ0 κ0.le)
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have n1 : (0 : ℝ) < n + 1 := by linarith
  obtain ⟨p, hp⟩ : ∃ p, p = ε / (2 * A) := ⟨_, rfl⟩
  have p0 : 0 < p := by
    rw [hp]
    exact div_pos ε0 (by linarith)
  have p1 : p * (2 * A) = ε := by
    rw [hp]
    exact div_mul_cancel₀ ε (by linarith : 0 < 2 * A).ne'
  obtain ⟨q, hq⟩ : ∃ q, q = p / (n + 1) := ⟨_, rfl⟩
  have q0 : 0 < q := by
    rw [hq]
    exact div_pos p0 n1
  have q1 : q * (n + 1) = p := by
    rw [hq]
    exact div_mul_cancel₀ p n1.ne'
  have q2 : n * q ≤ p := by linarith
  have q3 : 2 * A * (n * q) ≤ ε := by
    have := mul_le_mul_of_nonneg_left q2 (by linarith : 0 ≤ 2 * A)
    linarith
  have k := isFair_of_chain h κ0 Λ0 n φ b l fun i hi => g i hi q q0
  rw [← hA] at k hδ ⊢
  exact (k.isGood A0.le δ0 (mul_nonneg n0 q0.le) hδ).mono le_rfl q3

end SmoothCAT
