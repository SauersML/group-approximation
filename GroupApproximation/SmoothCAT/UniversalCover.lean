import GroupApproximation.SmoothCAT.Development
import GroupApproximation.SmoothCAT.Hadamard

/-!
# The theorem of Cartan and Hadamard in curvature zero

Let `Y` be complete, simply connected and locally Hadamard (`Loc Y r`). Any two points `z`, `x` are
joined by exactly one local geodesic; `ell z x` is its length. We prove that `ell` is a metric, equal
to the given one at small distances, and that `Y` with `ell` is a Hadamard space.

The step from small to large triangles is `Loc.ell_mid`: if `m` is the midpoint of `x` and `y`, and
`x`, `y` are close to each other, then `ell z m ^ 2 ≤ ell z x ^ 2 / 2 + ell z y ^ 2 / 2 - d(x,y)² / 4`,
however far away `z` is. It is proved by walking from `z` along two neighbouring local geodesics in
short steps (`Loc.ladder`). Along a local geodesic from `x` to `y` this is convexity, and the maximum
principle gives the inequality of Stewart for all triangles (`Loc.ell_stewart`).

For a complete connected space `N` with `Loc N r` this gives the universal cover as a Hadamard space
(`exists_universalCover`); for compact `N` it is enough that every point has a ball that is a Hadamard
space (`exists_loc`).
-/

open Set Filter Topology

namespace SmoothCAT

variable {Y : Type*} [MetricSpace Y] {r : ℝ}

theorem ladder_step {k u v : ℝ} (hk : 0 < k) :
    v ^ 2 / (k + 1) ≤ u ^ 2 / k + (u - v) ^ 2 := by
  have k1 : 0 < k + 1 := by linarith
  rw [div_add' _ _ _ hk.ne', div_le_div_iff₀ k1 hk]
  nlinarith [sq_nonneg ((k + 1) * u - k * v)]

/-- Two walks from one point: `a` in steps of length `α`, and `c` along a local geodesic in steps of
length `β`. -/
theorem Loc.ladder (h : Loc Y r) {a c : ℕ → Y} {α β : ℝ} {n : ℕ} (h0 : a 0 = c 0)
    (ha : ∀ i, i < n → dist (a i) (a (i + 1)) = α) (hc : ∀ i, i < n → dist (c i) (c (i + 1)) = β)
    (hc2 : ∀ i, i + 2 ≤ n → dist (c i) (c (i + 2)) = 2 * β) (sα : α ≤ r / 8) (sβ : β ≤ r / 8)
    (su : ∀ i, i ≤ n → dist (a i) (c i) ≤ r / 8) (k : ℕ) : k + 1 ≤ n →
    (k : ℝ) * β ^ 2 + dist (c k) (a (k + 1)) ^ 2 +
        dist (a (k + 1)) (c (k + 1)) ^ 2 / ((k : ℝ) + 1) ≤
      ((k : ℝ) + 1) * α ^ 2 + dist (a (k + 1)) (c (k + 1)) ^ 2 := by
  have hr := h.pos
  induction k with
  | zero =>
    intro hn
    have k0 : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
    rw [← h0, ha 0 hn, k0, zero_add (1 : ℝ), div_one]
    linarith
  | succ k ih =>
    intro hn
    have IH := ih (by omega)
    have A1 := ha (k + 1) (by omega)
    have C0 := hc k (by omega)
    have C1 := hc (k + 1) (by omega)
    have C2 : dist (c k) (c (k + 1 + 1)) = 2 * β := hc2 k (by omega)
    have U1 := su (k + 1) (by omega)
    have U2 := su (k + 1 + 1) (by omega)
    have c1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_succ k
    have kp : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [c1]
    obtain ⟨a1, ea1⟩ : ∃ x, x = a (k + 1) := ⟨_, rfl⟩
    obtain ⟨a2, ea2⟩ : ∃ x, x = a (k + 1 + 1) := ⟨_, rfl⟩
    obtain ⟨c0, ec0⟩ : ∃ x, x = c k := ⟨_, rfl⟩
    obtain ⟨c1, ec1⟩ : ∃ x, x = c (k + 1) := ⟨_, rfl⟩
    obtain ⟨c2, ec2⟩ : ∃ x, x = c (k + 1 + 1) := ⟨_, rfl⟩
    rw [← ea1, ← ec0, ← ec1] at IH
    rw [← ea1, ← ea2] at A1
    rw [← ec0, ← ec1] at C0
    rw [← ec1, ← ec2] at C1
    rw [← ec0, ← ec2] at C2
    rw [← ea1, ← ec1] at U1
    rw [← ea2, ← ec2] at U2
    rw [← ea2, ← ec1, ← ec2]
    have b0 : 0 ≤ β := by
      rw [← C0]
      exact dist_nonneg
    have F := h.four (p := c1) (q := c2) (s := a2) (w := a1) (by linarith)
      (by linarith [dist_triangle_left c1 a2 a1]) (by rw [dist_comm]; linarith)
      (by rw [dist_comm]; linarith) (by linarith)
    have M := h.stewart c0 c2 c1 a1 (1 / 2) ⟨by norm_num, by norm_num⟩ (by linarith)
      (by linarith [dist_triangle_right a1 c0 c1]) (by linarith [dist_triangle a1 c1 c2])
      ⟨by rw [C0, C2]; ring, by rw [C1, C2]; ring⟩
    have S := ladder_step (u := dist a1 c1) (v := dist a2 c2) kp
    rw [C1, A1, dist_comm c1 a1, dist_comm c2 a2, dist_comm c2 a1] at F
    rw [C2, dist_comm a1 c0] at M
    obtain ⟨P, eP⟩ : ∃ P, P = dist a1 c1 ^ 2 / ((k : ℝ) + 1) := ⟨_, rfl⟩
    obtain ⟨Q, eQ⟩ : ∃ Q, Q = dist a2 c2 ^ 2 / ((k : ℝ) + 1 + 1) := ⟨_, rfl⟩
    rw [← eP] at IH
    rw [← eP, ← eQ] at S
    rw [← eQ]
    linarith

section Ell

variable [CompleteSpace Y] [SimplyConnectedSpace Y]

namespace Loc

/-- The length of the local geodesic from `z` to `x`. -/
noncomputable def ell (h : Loc Y r) (z x : Y) : ℝ := (h.exists_LG z x).choose_spec.choose

theorem exists_ell (h : Loc Y r) (z x : Y) :
    ∃ f : ℝ → Y, LG f (h.ell z x) ∧ f 0 = z ∧ f 1 = x :=
  ⟨_, (h.exists_LG z x).choose_spec.choose_spec⟩

theorem ell_eq (h : Loc Y r) {f : ℝ → Y} {L : ℝ} {z x : Y} (hf : LG f L) (h0 : f 0 = z)
    (h1 : f 1 = x) : h.ell z x = L := by
  obtain ⟨g, hg, g0, g1⟩ := h.exists_ell z x
  exact hg.speed_unique hf (h.unique_LG hg hf (g0.trans h0.symm) (g1.trans h1.symm))

theorem ell_nonneg (h : Loc Y r) (z x : Y) : 0 ≤ h.ell z x := by
  obtain ⟨f, hf, -⟩ := h.exists_ell z x
  exact hf.1

theorem dist_le_ell (h : Loc Y r) (z x : Y) : dist z x ≤ h.ell z x := by
  obtain ⟨f, hf, f0, f1⟩ := h.exists_ell z x
  have k := hf.dist_le le_rfl zero_le_one le_rfl
  rwa [f0, f1, sub_zero, mul_one] at k

theorem ell_self (h : Loc Y r) (z : Y) : h.ell z z = 0 := h.ell_eq (LG.const z) rfl rfl

theorem eq_of_ell (h : Loc Y r) {z x : Y} (e : h.ell z x = 0) : z = x :=
  dist_le_zero.1 ((h.dist_le_ell z x).trans e.le)

theorem ell_comm (h : Loc Y r) (z x : Y) : h.ell z x = h.ell x z := by
  obtain ⟨f, hf, f0, f1⟩ := h.exists_ell x z
  refine h.ell_eq hf.rev ?_ ?_
  · exact (congrArg f (sub_zero (1 : ℝ))).trans f1
  · exact (congrArg f (sub_self (1 : ℝ))).trans f0

theorem ell_eq_dist (h : Loc Y r) {z x : Y} (hd : dist z x < r) : h.ell z x = dist z x := by
  obtain ⟨g, g0, g1, Hg⟩ := h.short hd
  exact h.ell_eq (LG.of_forall dist_nonneg Hg) g0 g1

/-- The length of a piece of a local geodesic. -/
theorem ell_along (h : Loc Y r) {f : ℝ → Y} {L : ℝ} (hf : LG f L) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) : h.ell (f a) (f b) = L * (b - a) := by
  refine h.ell_eq (hf.reparam ha hab hb) ?_ ?_
  · exact congrArg f (by ring)
  · exact congrArg f (by ring)

/-- Local geodesics from one point to neighbouring points stay close. -/
theorem close (h : Loc Y r) {a c : ℝ → Y} {A C : ℝ} (ha : LG a A) (hc : LG c C) (h0 : a 0 = c 0)
    (hd : dist (a 1) (c 1) ≤ r / 32) :
    ∀ t ∈ Icc (0 : ℝ) 1, dist (a t) (c t) ≤ t * dist (a 1) (c 1) := by
  have hr := h.pos
  obtain ⟨g, L', hg, g0, g1, H⟩ := h.exists_near ha (p := c 0) (q := c 1)
    (by rw [h0, dist_self]; linarith) hd
  have e := h.unique_LG hg hc g0 g1
  have cl : ∀ t ∈ Icc (0 : ℝ) 1, dist (a t) (c t) < r / 2 := fun t ht => by
    rw [← e t ht]
    exact (H t ht).trans_lt (by linarith)
  intro t ht
  have k := h.conv ha hc cl t ht
  rwa [h0, dist_self, mul_zero, zero_add] at k

theorem ell_le_add (h : Loc Y r) {z x x' : Y} (hd : dist x x' ≤ r / 32) :
    h.ell z x ≤ h.ell z x' + dist x x' := by
  obtain ⟨a, ha, a0, a1⟩ := h.exists_ell z x
  obtain ⟨c, hc, c0, c1⟩ := h.exists_ell z x'
  have k := h.close ha hc (a0.trans c0.symm) (by rw [a1, c1]; exact hd)
  rw [a1, c1] at k
  obtain ⟨-, δ, hδ, H⟩ := ha
  obtain ⟨-, δ', hδ', H'⟩ := hc
  obtain ⟨η, e0, e1, e2, e3, -⟩ := exists_le_four hδ hδ' one_pos one_pos
  have k1 := H 0 η le_rfl e0.le e3 (by linarith)
  have k2 := H' 0 η le_rfl e0.le e3 (by linarith)
  have k3 := k η ⟨e0.le, e3⟩
  rw [a0, sub_zero] at k1
  rw [c0, sub_zero] at k2
  have k4 := dist_triangle_right z (a η) (c η)
  have k5 : h.ell z x * η ≤ (h.ell z x' + dist x x') * η := by
    rw [add_mul]
    linarith
  exact le_of_mul_le_mul_right k5 e0

theorem continuous_ell (h : Loc Y r) (z : Y) : Continuous (h.ell z) := by
  have hr := h.pos
  refine Metric.continuous_iff.2 fun b ε hε =>
    ⟨min ε (r / 32), lt_min hε (by linarith), fun a ha => ?_⟩
  have h1 := ha.trans_le (min_le_left _ _)
  have h2 := ha.trans_le (min_le_right _ _)
  have k1 := h.ell_le_add (z := z) h2.le
  rw [dist_comm] at h2
  have k2 := h.ell_le_add (z := z) h2.le
  rw [dist_comm b a] at k2
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

/-- The inequality for midpoints of short segments, seen from a point far away. -/
theorem ell_mid (h : Loc Y r) (z : Y) {x y m : Y} (hd : dist x y ≤ r / 32)
    (hm : At (1 / 2) x y m) :
    h.ell z m ^ 2 ≤ h.ell z x ^ 2 / 2 + h.ell z y ^ 2 / 2 - dist x y ^ 2 / 4 := by
  have hr := h.pos
  have hm' := hm
  obtain ⟨m1, m2⟩ := hm'
  have d0 : 0 ≤ dist x y := dist_nonneg
  have dx : dist x m = dist x y / 2 := by linarith
  have dy : dist y m = dist x y / 2 := by
    rw [dist_comm]
    linarith
  obtain ⟨a, ha, a0, a1⟩ := h.exists_ell z x
  obtain ⟨b, hb, b0, b1⟩ := h.exists_ell z y
  obtain ⟨c, hc, c0, c1⟩ := h.exists_ell z m
  obtain ⟨A, eA⟩ : ∃ A, A = h.ell z x := ⟨_, rfl⟩
  obtain ⟨B, eB⟩ : ∃ B, B = h.ell z y := ⟨_, rfl⟩
  obtain ⟨C, eC⟩ : ∃ C, C = h.ell z m := ⟨_, rfl⟩
  rw [← eA] at ha ⊢
  rw [← eB] at hb ⊢
  rw [← eC] at hc ⊢
  have kA := h.close ha hc (a0.trans c0.symm) (by rw [a1, c1]; linarith)
  have kB := h.close hb hc (b0.trans c0.symm) (by rw [b1, c1]; linarith)
  rw [a1, c1, dx] at kA
  rw [b1, c1, dy] at kB
  -- the number of steps, and their length in the parameter
  obtain ⟨N, hN⟩ := exists_nat_gt ((A + B + C) * 2 / (r / 8))
  have n0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w * ((N : ℝ) + 1) = 1 :=
    ⟨1 / ((N : ℝ) + 1), div_mul_cancel₀ _ n0.ne'⟩
  have w0 : 0 < w := by
    by_contra hn
    rw [not_lt] at hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn n0.le]
  have r8 : 0 < r / 8 := by linarith
  have hS : (A + B + C) * (2 * w) ≤ r / 8 := by
    rw [div_lt_iff₀ r8] at hN
    have e1 := mul_le_mul_of_nonneg_right hN.le w0.le
    have e2 : (N : ℝ) * (r / 8) * w = (1 - w) * (r / 8) := by linear_combination (r / 8) * hw
    have e3 := mul_nonneg w0.le r8.le
    linarith
  have A2 := mul_nonneg ha.1 (by linarith : 0 ≤ 2 * w)
  have B2 := mul_nonneg hb.1 (by linarith : 0 ≤ 2 * w)
  have C2 := mul_nonneg hc.1 (by linarith : 0 ≤ 2 * w)
  have hA : A * (2 * w) ≤ r / 8 := by linarith
  have hB : B * (2 * w) ≤ r / 8 := by linarith
  have hC : C * (2 * w) ≤ r / 8 := by linarith
  have low : ∀ i : ℕ, 0 ≤ (i : ℝ) * w := fun i => mul_nonneg (Nat.cast_nonneg i) w0.le
  have up : ∀ i : ℕ, i ≤ N + 1 → (i : ℝ) * w ≤ 1 := fun i hi => by
    have e1 : (i : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hi
    have e2 := mul_le_mul_of_nonneg_right e1 w0.le
    linarith
  have st : ∀ (f : ℝ → Y) (L : ℝ), LG f L → L * (2 * w) ≤ r / 8 →
      (∀ i : ℕ, i < N + 1 → dist (f ((i : ℝ) * w)) (f (((i + 1 : ℕ) : ℝ) * w)) = L * w) ∧
      (∀ i : ℕ, i + 2 ≤ N + 1 →
        dist (f ((i : ℝ) * w)) (f (((i + 2 : ℕ) : ℝ) * w)) = 2 * (L * w)) := by
    intro f L hf hL
    have L1 := mul_nonneg hf.1 w0.le
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have e : ((i + 1 : ℕ) : ℝ) * w - (i : ℝ) * w = w := by
        push_cast
        ring
      have k := h.unif hf (low i) (by linarith) (up (i + 1) hi) (by rw [e]; linarith)
      rw [e] at k
      exact k
    · have e : ((i + 2 : ℕ) : ℝ) * w - (i : ℝ) * w = 2 * w := by
        push_cast
        ring
      have k := h.unif hf (low i) (by linarith) (up (i + 2) hi) (by rw [e]; exact hL)
      rw [e] at k
      rw [k]
      ring
  have last : ((N + 1 : ℕ) : ℝ) * w = 1 := by
    push_cast
    linarith
  have lad : ∀ (f : ℝ → Y) (L : ℝ) (q : Y), LG f L → f 0 = z → f 1 = q → L * (2 * w) ≤ r / 8 →
      (∀ t ∈ Icc (0 : ℝ) 1, dist (f t) (c t) ≤ t * (dist x y / 2)) →
      (N : ℝ) * (C * w) ^ 2 + dist (c ((N : ℝ) * w)) q ^ 2 + dist q m ^ 2 / ((N : ℝ) + 1) ≤
        ((N : ℝ) + 1) * (L * w) ^ 2 + dist q m ^ 2 := by
    intro f L q hf f0 f1 hL hcl
    have L1 := mul_nonneg hf.1 w0.le
    have z0 : ((0 : ℕ) : ℝ) * w = 0 := by rw [Nat.cast_zero, zero_mul]
    have k : (N : ℝ) * (C * w) ^ 2 + dist (c ((N : ℝ) * w)) (f (((N + 1 : ℕ) : ℝ) * w)) ^ 2 +
        dist (f (((N + 1 : ℕ) : ℝ) * w)) (c (((N + 1 : ℕ) : ℝ) * w)) ^ 2 / ((N : ℝ) + 1) ≤
          ((N : ℝ) + 1) * (L * w) ^ 2 +
            dist (f (((N + 1 : ℕ) : ℝ) * w)) (c (((N + 1 : ℕ) : ℝ) * w)) ^ 2 :=
      h.ladder (a := fun i : ℕ => f ((i : ℝ) * w)) (c := fun i : ℕ => c ((i : ℝ) * w))
        (α := L * w) (β := C * w) (n := N + 1)
        ((congrArg f z0).trans (f0.trans (c0.symm.trans (congrArg c z0).symm)))
        (st f L hf hL).1 (st c C hc hC).1 (st c C hc hC).2 (by linarith) (by linarith)
        (fun i hi => (hcl ((i : ℝ) * w) ⟨low i, up i hi⟩).trans
          ((mul_le_of_le_one_left (by linarith) (up i hi)).trans (by linarith))) N le_rfl
    rw [last, f1, c1] at k
    exact k
  have LA := lad a A x ha a0 a1 hA kA
  have LB := lad b B y hb b0 b1 hB kB
  have cN : dist (c ((N : ℝ) * w)) m = C * w := by
    have k := (st c C hc hC).1 N (Nat.lt_succ_self N)
    rwa [last, c1] at k
  have M := h.stewart x y m (c ((N : ℝ) * w)) (1 / 2) ⟨by norm_num, by norm_num⟩ (by linarith)
    (by linarith [dist_triangle_right (c ((N : ℝ) * w)) x m])
    (by linarith [dist_triangle_right (c ((N : ℝ) * w)) y m]) hm
  rw [cN] at M
  obtain ⟨Q, eQ⟩ : ∃ Q, Q = (dist x y / 2) ^ 2 / ((N : ℝ) + 1) := ⟨_, rfl⟩
  have eD : (dist x y / 2) ^ 2 = dist x y ^ 2 / 4 := by ring
  rw [dx, ← eQ, eD] at LA
  rw [dy, ← eQ, eD] at LB
  have s1 : 2 * (((N : ℝ) + 1) * (C * w) ^ 2) + 2 * Q ≤
      ((N : ℝ) + 1) * (A * w) ^ 2 + ((N : ℝ) + 1) * (B * w) ^ 2 := by linarith
  have s2 := mul_le_mul_of_nonneg_left s1 n0.le
  have s3 : ((N : ℝ) + 1) * Q = dist x y ^ 2 / 4 := by
    rw [eQ, mul_div_cancel₀ _ n0.ne', eD]
  have s4 : ∀ X : ℝ, ((N : ℝ) + 1) * (((N : ℝ) + 1) * (X * w) ^ 2) = X ^ 2 := fun X => by
    linear_combination (X ^ 2 * (w * ((N : ℝ) + 1) + 1)) * hw
  have s5 := s4 A
  have s6 := s4 B
  have s7 := s4 C
  rw [mul_add, mul_add, s5, s6] at s2
  have s8 : ((N : ℝ) + 1) * (2 * (((N : ℝ) + 1) * (C * w) ^ 2)) = 2 * C ^ 2 := by
    rw [mul_left_comm, s7]
  have s9 : ((N : ℝ) + 1) * (2 * Q) = 2 * (dist x y ^ 2 / 4) := by
    rw [mul_left_comm, s3]
  rw [s8, s9] at s2
  linarith

/-- The inequality of Stewart for `ell`, along a local geodesic. -/
theorem ell_stewart (h : Loc Y r) (z : Y) {σ : ℝ → Y} {S : ℝ} (hσ : LG σ S) :
    ∀ t ∈ Icc (0 : ℝ) 1, h.ell z (σ t) ^ 2 ≤
      (1 - t) * h.ell z (σ 0) ^ 2 + t * h.ell z (σ 1) ^ 2 - t * (1 - t) * S ^ 2 := by
  have hr := h.pos
  have cσ := hσ.continuousOn
  obtain ⟨S0, δ, hδ, H⟩ := hσ
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun t => h.ell z (σ t) ^ 2 -
      ((1 - t) * h.ell z (σ 0) ^ 2 + t * h.ell z (σ 1) ^ 2 - t * (1 - t) * S ^ 2) := ⟨_, rfl⟩
  have eφ : ∀ t, φ t = h.ell z (σ t) ^ 2 -
      ((1 - t) * h.ell z (σ 0) ^ 2 + t * h.ell z (σ 1) ^ 2 - t * (1 - t) * S ^ 2) := fun t => by
    rw [hφ]
  have key : ∀ t ∈ Icc (0 : ℝ) 1, φ t ≤ 0 := by
    refine midpoint_max_principle ?_ ?_ ?_ ?_
    · have c1 : ContinuousOn (fun t => h.ell z (σ t)) (Icc 0 1) :=
        (h.continuous_ell z).comp_continuousOn cσ
      have c2 : Continuous fun t : ℝ => (1 - t) * h.ell z (σ 0) ^ 2 + t * h.ell z (σ 1) ^ 2 -
          t * (1 - t) * S ^ 2 := by
        fun_prop
      have c3 : ContinuousOn (fun t => h.ell z (σ t) ^ 2) (Icc 0 1) :=
        (continuous_pow 2).comp_continuousOn c1
      rw [hφ]
      exact c3.sub c2.continuousOn
    · rw [eφ]
      exact le_of_eq (by ring)
    · rw [eφ]
      exact le_of_eq (by ring)
    intro t ht
    obtain ⟨e, he, He⟩ := exists_small S0 (by linarith : 0 < r / 32)
    obtain ⟨η, h0, h1, h2, h3, h4⟩ :=
      exists_le_four ht.1 (sub_pos.2 ht.2) (half_pos hδ) (half_pos he)
    refine ⟨η, h0, h1, h2, ?_⟩
    obtain ⟨m1, m2⟩ := LG.mid H h0 h1 h2 (by linarith)
    have k := h.ell_mid z (by rw [m1]; exact He _ (by linarith)) m2
    rw [m1] at k
    rw [eφ, eφ, eφ]
    linarith
  intro t ht
  have k := key t ht
  rw [eφ] at k
  linarith

end Loc

theorem tri_aux {A B S : ℝ} (hA : 0 < A) (hB : 0 < B) (hS : 0 ≤ S)
    (H : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (1 - t) * A ^ 2 + t * B ^ 2 - t * (1 - t) * S ^ 2) :
    S ≤ A + B := by
  obtain ⟨W, eW⟩ : ∃ W, W = A + B := ⟨_, rfl⟩
  have W0 : 0 < W := by linarith
  obtain ⟨t, et⟩ : ∃ t, t = A / W := ⟨_, rfl⟩
  have e1 : t * W = A := by rw [et, div_mul_cancel₀ _ W0.ne']
  have e2 : (1 - t) * W = B := by linarith
  have t0 : 0 < t := by
    rw [et]
    exact div_pos hA W0
  have t1 : 0 < 1 - t := by
    by_contra hn
    rw [not_lt] at hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn W0.le]
  have k := H t ⟨t0.le, by linarith⟩
  have k2 : (1 - t) * A ^ 2 + t * B ^ 2 = t * (1 - t) * W ^ 2 := by
    rw [← e1, ← e2]
    ring
  have k3 : t * (1 - t) * S ^ 2 ≤ t * (1 - t) * W ^ 2 := by linarith
  have k4 := le_of_mul_le_mul_left k3 (mul_pos t0 t1)
  rw [← eW]
  exact (sq_le_sq₀ hS W0.le).1 k4

theorem Loc.ell_triangle (h : Loc Y r) (x z y : Y) : h.ell x y ≤ h.ell x z + h.ell z y := by
  rcases eq_or_lt_of_le (h.ell_nonneg x z) with e | hA
  · rw [h.eq_of_ell e.symm, h.ell_self, zero_add]
  rcases eq_or_lt_of_le (h.ell_nonneg z y) with e | hB
  · rw [h.eq_of_ell e.symm, h.ell_self, add_zero]
  obtain ⟨σ, hσ, s0, s1⟩ := h.exists_ell x y
  refine tri_aux hA hB (h.ell_nonneg x y) fun t ht => ?_
  have k := h.ell_stewart z hσ t ht
  rw [s0, s1, h.ell_comm z x] at k
  exact (sq_nonneg _).trans k

/-- The space `Y` with the metric `ell`, the length of local geodesics. -/
@[ext]
structure Straight (_h : Loc Y r) where
  /-- the point of `Y` -/
  pt : Y

noncomputable instance (h : Loc Y r) : MetricSpace (Straight h) where
  dist a b := h.ell a.pt b.pt
  dist_self a := h.ell_self a.pt
  dist_comm a b := h.ell_comm a.pt b.pt
  dist_triangle a b c := h.ell_triangle a.pt b.pt c.pt
  eq_of_dist_eq_zero e := Straight.ext (h.eq_of_ell e)

theorem Straight.dist_def {h : Loc Y r} (a b : Straight h) : dist a b = h.ell a.pt b.pt := rfl

/-- The identity from `ell` to the given metric is locally isometric with lifts. -/
theorem Straight.lifts (h : Loc Y r) : Lifts (Straight.pt : Straight h → Y) (r / 2) where
  pos := half_pos h.pos
  iso a b hd := by
    rw [Straight.dist_def] at hd ⊢
    exact (h.ell_eq_dist (by linarith [h.dist_le_ell a.pt b.pt])).symm
  lift a q hq := ⟨⟨q⟩, rfl, h.ell_eq_dist (z := a.pt) (x := q)
    (lt_of_lt_of_le hq (by linarith [h.pos]))⟩

/-- Both metrics have the same topology. -/
noncomputable def Straight.homeo (h : Loc Y r) : Straight h ≃ₜ Y where
  toFun := Straight.pt
  invFun y := ⟨y⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (Straight.lifts h).continuous
  continuous_invFun := by
    refine Metric.continuous_iff.2 fun b ε hε => ⟨min ε r, lt_min hε h.pos, fun a ha => ?_⟩
    change h.ell a b < ε
    rw [h.ell_eq_dist (ha.trans_le (min_le_right _ _))]
    exact ha.trans_le (min_le_left _ _)

/-- A simply connected complete locally Hadamard space with the length metric is Hadamard. -/
theorem Straight.isHadamard (h : Loc Y r) : IsHadamard (Straight h) where
  seg a b t ht := by
    obtain ⟨σ, hσ, s0, s1⟩ := h.exists_ell a.pt b.pt
    refine ⟨⟨σ t⟩, ?_, ?_⟩
    · have k := h.ell_along hσ le_rfl ht.1 ht.2
      rw [s0, sub_zero, mul_comm] at k
      exact k
    · have k := h.ell_along hσ ht.1 ht.2 le_rfl
      rw [s1, mul_comm] at k
      exact k
  stewart a b m z t ht e1 e2 := by
    obtain ⟨σ, hσ, s0, s1⟩ := h.exists_ell a.pt b.pt
    rw [Straight.dist_def, Straight.dist_def] at e1 e2
    have k := h.ell_stewart m.pt hσ t ht
    rw [s0, s1, h.ell_comm m.pt a.pt, e1, e2] at k
    have k2 : h.ell m.pt (σ t) ^ 2 ≤ 0 := k.trans_eq (by ring)
    have k3 : h.ell m.pt (σ t) = 0 :=
      (pow_eq_zero_iff two_ne_zero).1 (le_antisymm k2 (sq_nonneg _))
    have k4 := h.ell_stewart z.pt hσ t ht
    rw [← h.eq_of_ell k3, s0, s1] at k4
    exact k4

end Ell

theorem Lifts.comp {X E N : Type*} [MetricSpace X] [MetricSpace E] [MetricSpace N] {p : X → E}
    {q : E → N} {ρ ρ' : ℝ} (hp : Lifts p ρ) (hq : Lifts q ρ') (hρ : ρ ≤ ρ') :
    Lifts (fun x => q (p x)) ρ where
  pos := hp.pos
  iso a b hd := by
    have k := hp.iso a b hd
    exact (hq.iso (p a) (p b) (by linarith)).trans k
  lift a z hz := by
    obtain ⟨y, y1, y2⟩ := hq.lift (p a) z (lt_of_lt_of_le hz hρ)
    obtain ⟨b, b1, b2⟩ := hp.lift a y (by rw [y2]; exact hz)
    exact ⟨b, (congrArg q b1).trans y1, b2.trans y2⟩

/-- **The theorem of Cartan and Hadamard, curvature zero.** A complete connected locally Hadamard
space (with constants that do not depend on the point) has a universal cover that is a complete
Hadamard space, and the covering map preserves all distances below a positive number. -/
theorem exists_universalCover {N : Type} [MetricSpace N] [CompleteSpace N] [ConnectedSpace N]
    {r : ℝ} (h : Loc N r) :
    ∃ (X : Type) (_ : MetricSpace X) (cov : X → N) (ρ : ℝ), IsMetricUniversalCover cov ∧
      IsHadamard X ∧ CompleteSpace X ∧ 0 < ρ ∧
      ∀ x y : X, dist x y < ρ → dist (cov x) (cov y) = dist x y := by
  have hr := h.pos
  obtain ⟨x₀⟩ := (inferInstance : Nonempty N)
  have H := h.lifts x₀
  have hE : Loc (Dev x₀) (r / 32) := H.loc h (by linarith)
  haveI := H.complete
  haveI := simplyConnected_dev x₀
  have K := (Straight.lifts hE).comp H (by linarith)
  haveI : Nonempty (Straight hE) := by
    obtain ⟨c⟩ := (inferInstance : Nonempty (Dev x₀))
    exact ⟨⟨c⟩⟩
  refine ⟨Straight hE, inferInstance, fun x => dfn x.pt 1, r / 32, ⟨?_, K.isCoveringMap, K.surjective,
    fun x => ⟨r / 64, by linarith, fun y hy z hz => K.iso y z ?_⟩⟩, Straight.isHadamard hE,
    (Straight.lifts hE).complete, by linarith, fun x y hd => K.iso x y (by linarith)⟩
  · exact (Straight.homeo hE).toHomotopyEquiv.simplyConnectedSpace
  · rw [Metric.mem_ball] at hy hz
    linarith [dist_triangle_right y z x]

/-- In a compact space it is enough that every point has a ball that is a Hadamard space. -/
theorem exists_loc {N : Type*} [MetricSpace N] [CompactSpace N]
    (hN : ∀ b : N, ∃ r > 0, IsHadamard (Metric.ball b r)) : ∃ r, Loc N r := by
  choose R hR H using hN
  obtain ⟨δ, hδ, hc⟩ := lebesgue_number_lemma_of_metric (isCompact_univ : IsCompact (univ : Set N))
    (c := fun b => Metric.ball b (R b)) (fun _ => Metric.isOpen_ball)
    (fun b _ => mem_iUnion.2 ⟨b, Metric.mem_ball_self (hR b)⟩)
  refine ⟨δ / 2, half_pos hδ, fun x y hd t ht => ?_, fun x y m z t ht hd hx hy hm => ?_⟩
  · obtain ⟨b, hb⟩ := hc x (mem_univ x)
    have mx : x ∈ Metric.ball x δ := Metric.mem_ball_self hδ
    have my : y ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_comm]
      linarith
    obtain ⟨m, m1, m2⟩ := (H b).seg ⟨x, hb mx⟩ ⟨y, hb my⟩ t ht
    exact ⟨m, m1, m2⟩
  · obtain ⟨b, hb⟩ := hc z (mem_univ z)
    obtain ⟨m1, m2⟩ := hm
    have mx : x ∈ Metric.ball z δ := by
      rw [Metric.mem_ball, dist_comm]
      linarith
    have my : y ∈ Metric.ball z δ := by
      rw [Metric.mem_ball, dist_comm]
      linarith
    have t1 := mul_le_of_le_one_left (dist_nonneg (x := x) (y := y)) ht.2
    have mm : m ∈ Metric.ball z δ := by
      rw [Metric.mem_ball, dist_comm]
      linarith [dist_triangle z x m]
    exact (H b).stewart ⟨x, hb mx⟩ ⟨y, hb my⟩ ⟨m, hb mm⟩ ⟨z, hb (Metric.mem_ball_self hδ)⟩ t ht
      m1 m2

end SmoothCAT
