import GroupApproximation.SmoothCAT.Steps

/-!
# The division of a step into small steps

A step from a body to a smaller one is good if it is divided into good steps with small supports.

The small steps have to be bodies of the same kind. The kind is given by MOTIONS: at each point `x` there is a set
`M x` of motions `m s` with speed at most 1, defined near `x`, for example the translations of a chart. A pair
`φ' ≤ φ` is SERVED at `x` if one motion in `M x` decreases both functions at a positive rate, near `x`. Let `g` be a
motion and `N` a set. A set `W` is EASY for `g` and `N` if a step between bodies is good for `δ` and all `ε > 0`
whenever it is supported in a compact part of `W`, is served by `g` at all points of `N`, and is served at the points
between the two boundaries.

`isGood_of_easy`: let a step be supported in a compact set `K` and served at the points between the two boundaries.
If each of these points has easy neighbourhoods, for every motion and every `N`, then the step is good for `C δ` and
all `ε > 0`. The constant `C` depends on the rate and on the Lipschitz constant of the two bodies only.
-/

open Set Metric Filter Topology

namespace SmoothCAT

set_option linter.unusedSectionVars false

variable {Y : Type*} [MetricSpace Y] {o : Y} {R : ℝ} {c : ℝ → Y → Y} {κ Λ δ : ℝ} {φ φ' : Y → ℝ}

/-! ### Motions -/

/-- `M x` is a set of motions near `x` with speed at most 1. -/
structure IsMoves (M : Y → Set (ℝ → Y → Y)) : Prop where
  speed : ∀ x, ∀ m ∈ M x, ∃ η > 0, ∀ᶠ y in 𝓝 x, ∀ s, 0 ≤ s → s ≤ η → dist (m s y) y ≤ s
  near : ∀ x, ∀ m ∈ M x, ∀ᶠ y in 𝓝 x, m ∈ M y

/-- Near `x` the function `φ` decreases along the motion `m`, at the rate `r`. -/
def Serves (m : ℝ → Y → Y) (x : Y) (r : ℝ) (φ : Y → ℝ) : Prop :=
  ∃ η > 0, ∀ᶠ y in 𝓝 x, ∀ s, 0 ≤ s → s ≤ η → φ (m s y) ≤ φ y - r * s

/-- One motion serves for both functions. -/
def IsServed (M : Y → Set (ℝ → Y → Y)) (φ' φ : Y → ℝ) (x : Y) : Prop :=
  ∃ m ∈ M x, ∃ r > 0, Serves m x r φ' ∧ Serves m x r φ

/-- All steps with support in a compact part of `W` are good if the motion `g` serves on `N`. -/
def IsEasy (o : Y) (R : ℝ) (c : ℝ → Y → Y) (M : Y → Set (ℝ → Y → Y)) (δ κ Λ : ℝ) (g : ℝ → Y → Y)
    (N W : Set Y) : Prop :=
  ∀ φ' φ : Y → ℝ, IsBody o R c κ Λ φ' → IsBody o R c κ Λ φ → (∀ x, φ' x ≤ φ x) →
    ∀ K, IsCompact K → K ⊆ W → (∀ x, x ∉ K → φ' x = φ x) →
      (∃ r > 0, ∀ x ∈ N, Serves g x r φ' ∧ Serves g x r φ) →
        (∀ x ∈ K, φ' x ≤ 0 → 0 ≤ φ x → IsServed M φ' φ x) → ∀ ε > 0, IsGood o c δ ε φ' φ

/-- The set `W` is easy for a motion that serves the pair at the rate `r`, or it contains no point between the two
boundaries. -/
def Fits (o : Y) (R : ℝ) (c : ℝ → Y → Y) (M : Y → Set (ℝ → Y → Y)) (δ κ Λ : ℝ) (φ' φ : Y → ℝ) (r : ℝ)
    (W : Set Y) : Prop :=
  (∃ (g : ℝ → Y → Y) (N : Set Y), (∀ x ∈ N, g ∈ M x ∧ Serves g x r φ' ∧ Serves g x r φ) ∧
    IsEasy o R c M δ κ Λ g N W) ∨ ∀ x ∈ W, φ' x ≤ 0 → φ x < 0

variable {M : Y → Set (ℝ → Y → Y)} {m : ℝ → Y → Y} {x : Y} {r : ℝ}

theorem Serves.mono {r' : ℝ} (h : Serves m x r φ) (hr : r' ≤ r) : Serves m x r' φ := by
  obtain ⟨η, η0, k⟩ := h
  refine ⟨η, η0, k.mono fun y hy s s0 s1 => (hy s s0 s1).trans ?_⟩
  have := mul_le_mul_of_nonneg_right hr s0
  linarith

theorem Serves.near (h : Serves m x r φ) : ∀ᶠ y in 𝓝 x, Serves m y r φ := by
  obtain ⟨η, η0, k⟩ := h
  exact (eventually_eventually_nhds.2 k).mono fun y hy => ⟨η, η0, hy⟩

theorem exists_rate (hM : IsMoves M) {K : Set Y} (hK : IsCompact K) (h : ∀ x ∈ K, IsServed M φ' φ x) :
    ∃ r > 0, ∀ x ∈ K, ∃ m ∈ M x, Serves m x r φ' ∧ Serves m x r φ := by
  refine hK.induction_on (p := fun s => ∃ r > 0, ∀ x ∈ s, ∃ m ∈ M x, Serves m x r φ' ∧ Serves m x r φ)
    ⟨1, one_pos, fun x hx => False.elim hx⟩ ?_ ?_ ?_
  · rintro s t st ⟨r, r0, k⟩
    exact ⟨r, r0, fun x hx => k x (st hx)⟩
  · rintro s t ⟨r, r0, k⟩ ⟨r', r0', k'⟩
    refine ⟨min r r', lt_min r0 r0', fun x hx => ?_⟩
    rcases hx with hx | hx
    · obtain ⟨m, hm, k1, k2⟩ := k x hx
      exact ⟨m, hm, k1.mono (min_le_left _ _), k2.mono (min_le_left _ _)⟩
    · obtain ⟨m, hm, k1, k2⟩ := k' x hx
      exact ⟨m, hm, k1.mono (min_le_right _ _), k2.mono (min_le_right _ _)⟩
  · intro x hx
    obtain ⟨m, hm, r, r0, k1, k2⟩ := h x hx
    have k3 : ∀ᶠ y in 𝓝 x, m ∈ M y ∧ Serves m y r φ' ∧ Serves m y r φ :=
      (hM.near x m hm).and (k1.near.and k2.near)
    exact ⟨{y | m ∈ M y ∧ Serves m y r φ' ∧ Serves m y r φ}, mem_nhdsWithin_of_mem_nhds k3, r, r0,
      fun y hy => ⟨m, hy.1, hy.2⟩⟩

/-! ### Functions between `φ'` and `φ` -/

/-- The function `θ φ' + (1 - θ) φ`. -/
def blend (θ φ' φ : Y → ℝ) (x : Y) : ℝ := φ x - θ x * (φ x - φ' x)

theorem blend_core {a a' b b' t t' e σ r : ℝ} (t0 : 0 ≤ t') (t1 : t' ≤ 1) (ha : a ≤ b - r) (ha' : a' ≤ b' - r)
    (hb : 0 ≤ b - b') (hσ : b - b' ≤ σ) (ht : |t' - t| ≤ e) :
    a - t' * (a - a') ≤ b - t * (b - b') - (r - e * σ) := by
  have h1 := mul_le_mul_of_nonneg_left ha (sub_nonneg.2 t1)
  have h2 := mul_le_mul_of_nonneg_left ha' t0
  have h3 : (t - t') * (b - b') ≤ e * (b - b') :=
    mul_le_mul_of_nonneg_right (by have := (abs_le.1 ht).1; linarith) hb
  have h4 : e * (b - b') ≤ e * σ := mul_le_mul_of_nonneg_left hσ ((abs_nonneg _).trans ht)
  linarith

variable {θ : Y → ℝ} {ℓ σ : ℝ}

theorem le_blend (l : ∀ x, φ' x ≤ φ x) (t1 : ∀ x, θ x ≤ 1) (x : Y) : φ' x ≤ blend θ φ' φ x := by
  have := mul_le_mul_of_nonneg_right (t1 x) (sub_nonneg.2 (l x))
  unfold blend
  linarith

theorem blend_le (l : ∀ x, φ' x ≤ φ x) (t0 : ∀ x, 0 ≤ θ x) (x : Y) : blend θ φ' φ x ≤ φ x := by
  have := mul_nonneg (t0 x) (sub_nonneg.2 (l x))
  unfold blend
  linarith

theorem blend_mono {θ' : Y → ℝ} (l : ∀ x, φ' x ≤ φ x) {x : Y} (h : θ' x ≤ θ x) :
    blend θ φ' φ x ≤ blend θ' φ' φ x := by
  have := mul_le_mul_of_nonneg_right h (sub_nonneg.2 (l x))
  unfold blend
  linarith

theorem IsBody.blend (h : IsRadial o R c) (b' : IsBody o R c κ Λ φ') (b : IsBody o R c κ Λ φ)
    (l : ∀ x, φ' x ≤ φ x) (hσ : ∀ x, φ x - φ' x ≤ σ) (t0 : ∀ x, 0 ≤ θ x) (t1 : ∀ x, θ x ≤ 1)
    (tl : ∀ x y, |θ x - θ y| ≤ ℓ * dist x y) :
    IsBody o R c (κ - ℓ * σ) (Λ + ℓ * σ) (blend θ φ' φ) where
  neg := (blend_le l t0 o).trans_lt b.neg
  inside x hx := b'.inside x ((le_blend l t1 x).trans hx)
  lip x y := by
    have key : ∀ x y : Y, SmoothCAT.blend θ φ' φ x - SmoothCAT.blend θ φ' φ y ≤ (Λ + ℓ * σ) * dist x y := by
      intro x y
      have k1 := (abs_le.1 (b.lip x y)).2
      have k2 := (abs_le.1 (b'.lip x y)).2
      have k := blend_core (r := -(Λ * dist x y)) (t0 x) (t1 x) (by linarith : φ x ≤ φ y - -(Λ * dist x y))
        (by linarith : φ' x ≤ φ' y - -(Λ * dist x y)) (sub_nonneg.2 (l y)) (hσ y) (tl x y)
      unfold SmoothCAT.blend
      linarith
    have k1 := key x y
    have k2 := key y x
    rw [dist_comm y x] at k2
    exact abs_le.2 ⟨by linarith, k1⟩
  rate x s hx s0 s1 := by
    have k1 := tl (c s x) x
    rw [dist_comm (c s x) x, h.dist_left x s hx s0 s1] at k1
    have k := blend_core (t0 (c s x)) (t1 (c s x)) (b.rate x s hx s0 s1) (b'.rate x s hx s0 s1)
      (sub_nonneg.2 (l x)) (hσ x) k1
    unfold SmoothCAT.blend
    linarith

theorem Serves.blend (hM : IsMoves M) (hm : m ∈ M x) (h' : Serves m x r φ') (h : Serves m x r φ)
    (l : ∀ x, φ' x ≤ φ x) (hσ : ∀ x, φ x - φ' x ≤ σ) (t0 : ∀ x, 0 ≤ θ x) (t1 : ∀ x, θ x ≤ 1) (ℓ0 : 0 ≤ ℓ)
    (tl : ∀ x y, |θ x - θ y| ≤ ℓ * dist x y) : Serves m x (r - ℓ * σ) (blend θ φ' φ) := by
  obtain ⟨η1, p1, k1⟩ := hM.speed x m hm
  obtain ⟨η2, p2, k2⟩ := h'
  obtain ⟨η3, p3, k3⟩ := h
  refine ⟨min η1 (min η2 η3), lt_min p1 (lt_min p2 p3), ?_⟩
  filter_upwards [k1, k2, k3] with y q1 q2 q3 s s0 s1
  have a1 := q1 s s0 (s1.trans (min_le_left _ _))
  have a2 := q2 s s0 (s1.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have a3 := q3 s s0 (s1.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have a4 : |θ (m s y) - θ y| ≤ ℓ * s := (tl (m s y) y).trans (mul_le_mul_of_nonneg_left a1 ℓ0)
  have k := blend_core (t0 (m s y)) (t1 (m s y)) a3 a2 (sub_nonneg.2 (l y)) (hσ y) a4
  unfold SmoothCAT.blend
  linarith

/-! ### Cut-off functions -/

/-- The first `n` functions are those of `χ`, the others those of `χ'`. -/
def appendFun (n : ℕ) (χ χ' : ℕ → Y → ℝ) (i : ℕ) (x : Y) : ℝ := if i < n then χ i x else χ' (i - n) x

theorem appendFun_lt {n i : ℕ} (χ χ' : ℕ → Y → ℝ) (h : i < n) (x : Y) : appendFun n χ χ' i x = χ i x :=
  if_pos h

theorem appendFun_ge {n i : ℕ} (χ χ' : ℕ → Y → ℝ) (h : ¬ i < n) (x : Y) :
    appendFun n χ χ' i x = χ' (i - n) x :=
  if_neg h

/-- Lipschitz functions `χ 0, ..., χ (n - 1)` with values in `[0, 1]`: each has its support in a set with the
property `P`, and at each point of `K` one of them is 1. -/
def HasCutoffs (P : Set Y → Prop) (K : Set Y) : Prop :=
  ∃ (n : ℕ) (χ : ℕ → Y → ℝ) (ℓ : ℝ), 0 ≤ ℓ ∧ (∀ i x, 0 ≤ χ i x) ∧ (∀ i x, χ i x ≤ 1) ∧
    (∀ i x y, |χ i x - χ i y| ≤ ℓ * dist x y) ∧
    (∀ i < n, ∃ W C, P W ∧ IsClosed C ∧ C ⊆ W ∧ ∀ x, x ∉ C → χ i x = 0) ∧ ∀ x ∈ K, ∃ i < n, χ i x = 1

theorem hasCutoffs_ball {P : Set Y → Prop} {W : Set Y} (hP : P W) {z : Y} {ρ : ℝ} (ρ0 : 0 < ρ)
    (sub : closedBall z ρ ⊆ W) : HasCutoffs P (ball z (ρ / 2)) := by
  have q0 : 0 < 2 / ρ := div_pos two_pos ρ0
  have q1 : 2 / ρ * ρ = 2 := div_mul_cancel₀ 2 ρ0.ne'
  refine ⟨1, fun _ x => max (min (2 - 2 / ρ * dist x z) 1) 0, 2 / ρ, q0.le, fun _ x => le_max_right _ _,
    fun _ x => max_le (min_le_right _ _) zero_le_one, fun _ x y => ?_, fun _ _ => ?_, fun x hx => ?_⟩
  · have k1 := abs_max_sub_max_le_abs (min (2 - 2 / ρ * dist x z) 1) (min (2 - 2 / ρ * dist y z) 1) 0
    have k2 : |min (2 - 2 / ρ * dist x z) 1 - min (2 - 2 / ρ * dist y z) 1| ≤
        |(2 - 2 / ρ * dist x z) - (2 - 2 / ρ * dist y z)| :=
      (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl (by simp))
    have k3 : (2 - 2 / ρ * dist x z) - (2 - 2 / ρ * dist y z) = -(2 / ρ * (dist x z - dist y z)) := by ring
    have k4 : |-(2 / ρ * (dist x z - dist y z))| ≤ 2 / ρ * dist x y := by
      rw [abs_neg, abs_mul, abs_of_pos q0]
      exact mul_le_mul_of_nonneg_left (abs_dist_sub_le x y z) q0.le
    rw [k3] at k2
    exact k1.trans (k2.trans k4)
  · refine ⟨W, closedBall z ρ, hP, isClosed_closedBall, sub, fun x hx => ?_⟩
    have k1 : ρ < dist x z := by
      rw [mem_closedBall, not_le] at hx
      exact hx
    have k2 := mul_le_mul_of_nonneg_left k1.le q0.le
    exact max_eq_right ((min_le_left _ _).trans (by linarith))
  · refine ⟨0, one_pos, ?_⟩
    have k1 : dist x z ≤ ρ / 2 := (mem_ball.1 hx).le
    have k2 := mul_le_mul_of_nonneg_left k1 q0.le
    have k3 : 1 ≤ 2 - 2 / ρ * dist x z := by linarith
    show max (min (2 - 2 / ρ * dist x z) 1) 0 = 1
    rw [min_eq_right k3, max_eq_left zero_le_one]

theorem HasCutoffs.union {P : Set Y → Prop} {K L : Set Y} (hK : HasCutoffs P K) (hL : HasCutoffs P L) :
    HasCutoffs P (K ∪ L) := by
  obtain ⟨n, χ, ℓ, a0, a1, a2, a3, a4, a5⟩ := hK
  obtain ⟨n', χ', ℓ', b0, b1, b2, b3, b4, b5⟩ := hL
  refine ⟨n + n', appendFun n χ χ', max ℓ ℓ', a0.trans (le_max_left _ _), fun i x => ?_, fun i x => ?_,
    fun i x y => ?_, fun i hi => ?_, fun x hx => ?_⟩
  · by_cases h : i < n
    · rw [appendFun_lt χ χ' h]
      exact a1 i x
    · rw [appendFun_ge χ χ' h]
      exact b1 _ x
  · by_cases h : i < n
    · rw [appendFun_lt χ χ' h]
      exact a2 i x
    · rw [appendFun_ge χ χ' h]
      exact b2 _ x
  · by_cases h : i < n
    · rw [appendFun_lt χ χ' h, appendFun_lt χ χ' h]
      exact (a3 i x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    · rw [appendFun_ge χ χ' h, appendFun_ge χ χ' h]
      exact (b3 _ x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  · by_cases h : i < n
    · obtain ⟨W, C, k1, k2, k3, k4⟩ := a4 i h
      refine ⟨W, C, k1, k2, k3, fun x hx => ?_⟩
      rw [appendFun_lt χ χ' h]
      exact k4 x hx
    · obtain ⟨W, C, k1, k2, k3, k4⟩ := b4 (i - n) (by omega)
      refine ⟨W, C, k1, k2, k3, fun x hx => ?_⟩
      rw [appendFun_ge χ χ' h]
      exact k4 x hx
  · rcases hx with hx | hx
    · obtain ⟨i, hi, e⟩ := a5 x hx
      refine ⟨i, by omega, ?_⟩
      rw [appendFun_lt χ χ' hi]
      exact e
    · obtain ⟨i, hi, e⟩ := b5 x hx
      have h : ¬ n + i < n := by omega
      refine ⟨n + i, by omega, ?_⟩
      rw [appendFun_ge χ χ' h, Nat.add_sub_cancel_left]
      exact e

theorem exists_cutoffs {P : Set Y → Prop} {K : Set Y} (hK : IsCompact K)
    (h : ∀ z ∈ K, ∃ W, IsOpen W ∧ z ∈ W ∧ P W) : HasCutoffs P K := by
  refine hK.induction_on (p := HasCutoffs P) ?_ ?_ (fun s t hs ht => hs.union ht) ?_
  · exact ⟨0, fun _ _ => 0, 0, le_rfl, fun _ _ => le_rfl, fun _ _ => zero_le_one, fun _ x y => by simp,
      fun i hi => absurd hi (Nat.not_lt_zero i), fun x hx => False.elim hx⟩
  · rintro s t st ⟨n, χ, ℓ, a0, a1, a2, a3, a4, a5⟩
    exact ⟨n, χ, ℓ, a0, a1, a2, a3, a4, fun x hx => a5 x (st hx)⟩
  · intro z hz
    obtain ⟨W, hW, zW, hP⟩ := h z hz
    obtain ⟨ρ, ρ0, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds zW)
    exact ⟨ball z (ρ / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z (half_pos ρ0)),
      hasCutoffs_ball hP ρ0 sub⟩

/-- What is left after the first `i` cut-off functions. -/
def rest (χ : ℕ → Y → ℝ) : ℕ → Y → ℝ
  | 0, _ => 1
  | i + 1, x => rest χ i x * (1 - χ i x)

theorem rest_eq_zero {χ : ℕ → Y → ℝ} {i n : ℕ} {x : Y} (e : χ i x = 1) (hi : i < n) : rest χ n x = 0 := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    show rest χ n x * (1 - χ n x) = 0
    rcases (by omega : i < n ∨ i = n) with k | k
    · rw [ih k, zero_mul]
    · rw [← k, e, sub_self, mul_zero]

section Rest

variable {χ : ℕ → Y → ℝ} (h0 : ∀ i x, 0 ≤ χ i x) (h1 : ∀ i x, χ i x ≤ 1)
include h0 h1

theorem rest_mem (i : ℕ) (x : Y) : 0 ≤ rest χ i x ∧ rest χ i x ≤ 1 := by
  induction i with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ i ih =>
    have a := h0 i x
    have b := h1 i x
    show 0 ≤ rest χ i x * (1 - χ i x) ∧ rest χ i x * (1 - χ i x) ≤ 1
    exact ⟨mul_nonneg ih.1 (by linarith), mul_le_one₀ ih.2 (by linarith) (by linarith)⟩

theorem rest_succ_le (i : ℕ) (x : Y) : rest χ (i + 1) x ≤ rest χ i x := by
  have a := h0 i x
  show rest χ i x * (1 - χ i x) ≤ rest χ i x
  exact mul_le_of_le_one_right (rest_mem h0 h1 i x).1 (by linarith)

theorem rest_lip (hl : ∀ i x y, |χ i x - χ i y| ≤ ℓ * dist x y) (i : ℕ) (x y : Y) :
    |rest χ i x - rest χ i y| ≤ i * ℓ * dist x y := by
  induction i with
  | zero => simp [rest]
  | succ i ih =>
    have e : rest χ (i + 1) x - rest χ (i + 1) y =
        (rest χ i x - rest χ i y) * (1 - χ i x) + rest χ i y * (χ i y - χ i x) := by
      simp only [rest]
      ring
    have k1 : |(rest χ i x - rest χ i y) * (1 - χ i x)| ≤ i * ℓ * dist x y := by
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans ih
      have a := h0 i x
      have b := h1 i x
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have k2 : |rest χ i y * (χ i y - χ i x)| ≤ ℓ * dist x y := by
      rw [abs_mul, abs_of_nonneg (rest_mem h0 h1 i y).1, abs_sub_comm]
      exact (mul_le_of_le_one_left (abs_nonneg _) (rest_mem h0 h1 i y).2).trans (hl i x y)
    have e2 : ((i + 1 : ℕ) : ℝ) * ℓ * dist x y = i * ℓ * dist x y + ℓ * dist x y := by
      push_cast
      ring
    rw [e, e2]
    exact (abs_add_le _ _).trans (add_le_add k1 k2)

end Rest

/-! ### The division -/

theorem Fits.mono {r' : ℝ} {W : Set Y} (h : Fits o R c M δ κ Λ φ' φ r W) (hr : r' ≤ r) :
    Fits o R c M δ κ Λ φ' φ r' W := by
  rcases h with ⟨g, N, k, hW⟩ | h
  · exact Or.inl ⟨g, N, fun x hx => ⟨(k x hx).1, (k x hx).2.1.mono hr, (k x hx).2.2.mono hr⟩, hW⟩
  · exact Or.inr h

theorem exists_common {Q : ℕ → ℝ → Prop} (anti : ∀ i r r', r' ≤ r → Q i r → Q i r') (n : ℕ)
    (h : ∀ i < n, ∃ r > 0, Q i r) : ∃ r > 0, ∀ i < n, Q i r := by
  induction n with
  | zero => exact ⟨1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨r, r0, k⟩ := ih fun i hi => h i (by omega)
    obtain ⟨r', r0', k'⟩ := h n (by omega)
    refine ⟨min r r', lt_min r0 r0', fun i hi => ?_⟩
    rcases (by omega : i < n ∨ i = n) with e | e
    · exact anti i r _ (min_le_left _ _) (k i e)
    · rw [e]
      exact anti n r' _ (min_le_right _ _) k'

/-- If the two boundaries are equal, the step is good. -/
theorem isGood_of_zeros (h : IsRadial o R c) (κ0 : 0 < κ) (Λ0 : 0 ≤ Λ) (b : IsBody o R c κ Λ φ)
    (e : ∀ x, φ' x = 0 ↔ φ x = 0) {ε : ℝ} (ε0 : 0 ≤ ε) : IsGood o c δ ε φ' φ := by
  have e' : Zeros φ' = Zeros φ := Set.ext e
  refine ⟨Homeomorph.setCongr e', fun x s hs => ?_⟩
  have hx : φ (x : Y) = 0 := (e x).1 x.2
  have hxR : dist (x : Y) o ≤ R := b.inside x hx.le
  have s0 : s = 0 := by
    refine b.hit_unique h κ0 Λ0 hxR hs ⟨le_rfl, dist_nonneg, ?_⟩
    rw [h.zero hxR]
    exact hx
  have k : dist ((Homeomorph.setCongr e' x : Zeros φ) : Y) (c s (x : Y)) = 0 := by
    rw [s0, h.zero hxR]
    exact dist_self _
  rw [k, s0, mul_zero, zero_add]
  exact ε0

/-- A step with `φ - φ'` small is divided by means of cut-off functions. -/
theorem isGood_of_thin (h : IsRadial o R c) (hM : IsMoves M) (κ0 : 0 < κ) (Λ0 : 0 < Λ) (δ0 : 0 ≤ δ)
    (hδ : (1 + 2 * Λ / (κ / 2)) * δ ≤ 1 / 2) {K : Set Y} (hK : IsCompact K) {n : ℕ} {χ : ℕ → Y → ℝ}
    (ℓ0 : 0 ≤ ℓ) (h0 : ∀ i x, 0 ≤ χ i x) (h1 : ∀ i x, χ i x ≤ 1)
    (hl : ∀ i x y, |χ i x - χ i y| ≤ ℓ * dist x y)
    (hχ : ∀ i < n, ∃ W C, Fits o R c M δ (κ / 2) (2 * Λ) φ' φ r W ∧ IsClosed C ∧ C ⊆ W ∧
      ∀ x, x ∉ C → χ i x = 0)
    (cov : ∀ x ∈ K, ∃ i < n, χ i x = 1) (b' : IsBody o R c κ Λ φ') (b : IsBody o R c κ Λ φ)
    (l : ∀ x, φ' x ≤ φ x) (off : ∀ x, x ∉ K → φ' x = φ x) (σ0 : 0 ≤ σ) (hσ : ∀ x, φ x - φ' x ≤ σ)
    (small : n * ℓ * σ < r) (small1 : n * ℓ * σ ≤ κ / 2) (small2 : n * ℓ * σ ≤ Λ)
    (srv : ∀ x ∈ K, φ' x ≤ 0 → 0 ≤ φ x → ∃ m ∈ M x, Serves m x r φ' ∧ Serves m x r φ) :
    ∀ ε > 0, IsGood o c (2 * (1 + 2 * Λ / (κ / 2)) * δ) ε φ' φ := by
  have t0 : ∀ i x, 0 ≤ rest χ i x := fun i x => (rest_mem h0 h1 i x).1
  have t1 : ∀ i x, rest χ i x ≤ 1 := fun i x => (rest_mem h0 h1 i x).2
  have tl : ∀ i x y, |rest χ i x - rest χ i y| ≤ i * ℓ * dist x y := rest_lip h0 h1 hl
  have up : ∀ i ≤ n, (i : ℝ) * ℓ * σ ≤ n * ℓ * σ := fun i hi =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) ℓ0) σ0
  have body : ∀ i ≤ n, IsBody o R c (κ / 2) (2 * Λ) (blend (rest χ i) φ' φ) := fun i hi => by
    have k := up i hi
    exact (IsBody.blend h b' b l hσ (t0 i) (t1 i) (tl i)).mono (by linarith) (by linarith)
  have serve : ∀ i ≤ n, ∀ (x : Y) (g : ℝ → Y → Y), g ∈ M x → Serves g x r φ' → Serves g x r φ →
      Serves g x (r - n * ℓ * σ) (blend (rest χ i) φ' φ) := fun i hi x g hg k1 k2 => by
    have k := up i hi
    exact (Serves.blend hM hg k1 k2 l hσ (t0 i) (t1 i) (mul_nonneg (Nat.cast_nonneg i) ℓ0) (tl i)).mono
      (by linarith)
  have e0 : blend (rest χ 0) φ' φ = φ' := by
    funext x
    simp [blend, rest]
  have en : blend (rest χ n) φ' φ = φ := by
    funext x
    by_cases hx : x ∈ K
    · obtain ⟨i, hi, e⟩ := cov x hx
      simp [blend, rest_eq_zero e hi]
    · simp [blend, off x hx]
  suffices good : ∀ i < n, ∀ ε > 0,
      IsGood o c δ ε (blend (rest χ i) φ' φ) (blend (rest χ (i + 1)) φ' φ) by
    have key : ∀ ε > 0, IsGood o c (2 * (1 + 2 * Λ / (κ / 2)) * δ) ε (blend (rest χ 0) φ' φ)
        (blend (rest χ n) φ' φ) :=
      isGood_of_chain h (half_pos κ0) (by linarith : 0 ≤ 2 * Λ) δ0 hδ n
        (fun i => blend (rest χ i) φ' φ) body (fun i _ x => blend_mono l (rest_succ_le h0 h1 i x)) good
    rw [e0, en] at key
    exact key
  intro i hi
  obtain ⟨W, C, hW, hC, sub, zero⟩ := hχ i hi
  have off' : ∀ x, x ∉ K ∩ C → blend (rest χ i) φ' φ x = blend (rest χ (i + 1)) φ' φ x := fun x hx => by
    by_cases hxK : x ∈ K
    · have e : χ i x = 0 := zero x fun hxC => hx ⟨hxK, hxC⟩
      simp [blend, rest, e]
    · simp [blend, off x hxK]
  rcases hW with ⟨g, N, hg, hE⟩ | hW
  · refine hE _ _ (body i hi.le) (body (i + 1) hi) (fun x => blend_mono l (rest_succ_le h0 h1 i x)) (K ∩ C)
      (hK.inter_right hC) (inter_subset_right.trans sub) off'
      ⟨r - n * ℓ * σ, by linarith, fun x hx => ?_⟩ fun x hx h2 h3 => ?_
    · obtain ⟨k0, k1, k2⟩ := hg x hx
      exact ⟨serve i hi.le x g k0 k1 k2, serve (i + 1) hi x g k0 k1 k2⟩
    · obtain ⟨m, hm, k1, k2⟩ := srv x hx.1 ((le_blend l (t1 i) x).trans h2)
        (h3.trans (blend_le l (t0 (i + 1)) x))
      exact ⟨m, hm, r - n * ℓ * σ, by linarith, serve i hi.le x m hm k1 k2, serve (i + 1) hi x m hm k1 k2⟩
  · intro ε ε0
    refine isGood_of_zeros h (half_pos κ0) (by linarith : 0 ≤ 2 * Λ) (body (i + 1) hi) (fun x => ?_) ε0.le
    by_cases hx : x ∈ K ∩ C
    · have k := hW x (sub hx.2)
      constructor
      · intro e
        have k1 := k ((le_blend l (t1 i) x).trans e.le)
        have k2 := blend_le l (t0 i) x
        linarith
      · intro e
        have k1 := k ((le_blend l (t1 (i + 1)) x).trans e.le)
        have k2 := blend_le l (t0 (i + 1)) x
        linarith
    · rw [off' x hx]

theorem IsBody.continuous (b : IsBody o R c κ Λ φ) : Continuous φ := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal Λ) fun x y => ?_).continuous
  rw [Real.dist_eq]
  exact (b.lip x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal Λ) dist_nonneg)

/-- Every point of `K` has a neighbourhood that fits. -/
theorem exists_fits (hM : IsMoves M) {K : Set Y}
    (hE : ∀ z ∈ K, φ' z ≤ 0 → 0 ≤ φ z → ∀ g ∈ M z, ∀ N ∈ 𝓝 z, ∃ W, IsOpen W ∧ z ∈ W ∧
      IsEasy o R c M δ κ Λ g N W)
    (cont' : Continuous φ') (cont : Continuous φ)
    (srv : ∀ x ∈ K, φ' x ≤ 0 → 0 ≤ φ x → IsServed M φ' φ x) :
    ∀ z ∈ K, ∃ W, IsOpen W ∧ z ∈ W ∧ ∃ r > 0, Fits o R c M δ κ Λ φ' φ r W := by
  intro z hz
  by_cases h1 : φ' z ≤ 0
  · by_cases h2 : 0 ≤ φ z
    · obtain ⟨g, hg, r, r0, k1, k2⟩ := srv z hz h1 h2
      have k3 : ∀ᶠ y in 𝓝 z, g ∈ M y ∧ Serves g y r φ' ∧ Serves g y r φ :=
        (hM.near z g hg).and (k1.near.and k2.near)
      obtain ⟨W, hW, zW, k⟩ := hE z hz h1 h2 g hg {y | g ∈ M y ∧ Serves g y r φ' ∧ Serves g y r φ} k3
      exact ⟨W, hW, zW, r, r0, Or.inl ⟨g, _, fun x hx => hx, k⟩⟩
    · exact ⟨{x | φ x < 0}, isOpen_lt cont continuous_const, not_le.1 h2, 1, one_pos,
        Or.inr fun x hx _ => hx⟩
  · exact ⟨{x | 0 < φ' x}, isOpen_lt continuous_const cont', not_le.1 h1, 1, one_pos,
      Or.inr fun x hx k => absurd k (not_le.2 hx)⟩

/-- THE DIVISION OF A STEP. -/
theorem isGood_of_easy (h : IsRadial o R c) (hM : IsMoves M) (κ0 : 0 < κ) (Λ0 : 0 < Λ) (δ0 : 0 ≤ δ)
    (hδ : (2 * (1 + 2 * Λ / (κ / 2))) ^ 2 * δ ≤ 1) {K : Set Y} (hK : IsCompact K)
    (b' : IsBody o R c κ Λ φ') (b : IsBody o R c κ Λ φ) (l : ∀ x, φ' x ≤ φ x)
    (off : ∀ x, x ∉ K → φ' x = φ x) (srv : ∀ x ∈ K, φ' x ≤ 0 → 0 ≤ φ x → IsServed M φ' φ x)
    (hE : ∀ z ∈ K, φ' z ≤ 0 → 0 ≤ φ z → ∀ g ∈ M z, ∀ N ∈ 𝓝 z, ∃ W, IsOpen W ∧ z ∈ W ∧
      IsEasy o R c M δ (κ / 2) (2 * Λ) g N W) :
    ∀ ε > 0, IsGood o c ((2 * (1 + 2 * Λ / (κ / 2))) ^ 2 * δ) ε φ' φ := by
  obtain ⟨n, χ, ℓ, ℓ0, h0, h1, hl, hχ, cov⟩ :=
    exists_cutoffs hK (exists_fits hM hE b'.continuous b.continuous srv)
  -- the difference is bounded
  obtain ⟨σ, σ0, hσ⟩ : ∃ σ, 0 ≤ σ ∧ ∀ x, φ x - φ' x ≤ σ := by
    obtain ⟨σ, hσ⟩ := hK.bddAbove_image (b.continuous.sub b'.continuous).continuousOn
    refine ⟨max σ 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : x ∈ K
    · exact (hσ (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · rw [off x hx, sub_self]
      exact le_max_right _ _
  -- one rate for all points, and for all sets of the cover
  obtain ⟨r1, r10, hr1⟩ : ∃ r > 0, ∀ x ∈ K ∩ ({x | φ' x ≤ 0} ∩ {x | 0 ≤ φ x}),
      ∃ m ∈ M x, Serves m x r φ' ∧ Serves m x r φ :=
    exists_rate hM (hK.inter_right ((isClosed_le b'.continuous continuous_const).inter
      (isClosed_le continuous_const b.continuous))) fun x hx => srv x hx.1 hx.2.1 hx.2.2
  obtain ⟨r2, r20, hr2⟩ : ∃ r > 0, ∀ i < n, ∃ W C, Fits o R c M δ (κ / 2) (2 * Λ) φ' φ r W ∧
      IsClosed C ∧ C ⊆ W ∧ ∀ x, x ∉ C → χ i x = 0 := by
    refine exists_common (fun i r r' hr => ?_) n fun i hi => ?_
    · rintro ⟨W, C, k1, k2⟩
      exact ⟨W, C, k1.mono hr, k2⟩
    · obtain ⟨W, C, ⟨r, r0, k1⟩, k2⟩ := hχ i hi
      exact ⟨r, r0, W, C, k1, k2⟩
  obtain ⟨r, r0, rr1, rr2⟩ : ∃ r > 0, r ≤ r1 ∧ r ≤ r2 :=
    ⟨min r1 r2, lt_min r10 r20, min_le_left _ _, min_le_right _ _⟩
  -- the number of thin steps
  obtain ⟨μ, μ0, μ1, μ2, μ3⟩ : ∃ μ > 0, μ ≤ r ∧ μ ≤ κ / 2 ∧ μ ≤ Λ :=
    ⟨min r (min (κ / 2) Λ), lt_min r0 (lt_min (half_pos κ0) Λ0), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (n * ℓ * σ / μ)
  have N0 : (0 : ℝ) < N :=
    (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) ℓ0) σ0) μ0.le).trans_lt hN
  have thin : n * ℓ * (σ / N) < μ := by
    have e : n * ℓ * (σ / N) = n * ℓ * σ / N := by ring
    rw [e, div_lt_iff₀ N0]
    rw [div_lt_iff₀ μ0] at hN
    linarith
  -- the constants
  obtain ⟨A, hA⟩ : ∃ A, A = 1 + 2 * Λ / (κ / 2) := ⟨_, rfl⟩
  have A1 : 1 ≤ A := by
    rw [hA]
    have : 0 ≤ 2 * Λ / (κ / 2) := div_nonneg (by linarith) (by linarith)
    linarith
  rw [← hA] at hδ ⊢
  have c1 : 0 ≤ A * δ := mul_nonneg (by linarith) δ0
  have c2 : 0 ≤ A * δ * (A - 1) := mul_nonneg c1 (by linarith)
  have c3 : A * δ ≤ 1 / 2 := by nlinarith
  have c4 : A * (2 * A * δ) ≤ 1 / 2 := by nlinarith
  have c5 : 2 * A * (2 * A * δ) = (2 * A) ^ 2 * δ := by ring
  -- the chain of thin steps
  have t0 : ∀ j ≤ N, ∀ _ : Y, (0 : ℝ) ≤ 1 - (j : ℝ) / N := fun j hj _ => by
    have : (j : ℝ) / N ≤ 1 := (div_le_one N0).2 (Nat.cast_le.2 hj)
    linarith
  have t1 : ∀ j : ℕ, ∀ _ : Y, 1 - (j : ℝ) / N ≤ 1 := fun j _ => by
    have : (0 : ℝ) ≤ (j : ℝ) / N := div_nonneg (Nat.cast_nonneg j) N0.le
    linarith
  have tl : ∀ j : ℕ, ∀ x y : Y, |(1 - (j : ℝ) / N) - (1 - (j : ℝ) / N)| ≤ 0 * dist x y := fun j x y => by simp
  have cast_add : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) / N = (j : ℝ) / N + 1 / N := fun j => by
    push_cast
    ring
  have body : ∀ j ≤ N, IsBody o R c κ Λ (blend (fun _ => 1 - (j : ℝ) / N) φ' φ) := fun j hj =>
    (IsBody.blend h b' b l hσ (t0 j hj) (t1 j) (tl j)).mono (by linarith) (by linarith)
  have serve : ∀ j ≤ N, ∀ (x : Y) (g : ℝ → Y → Y), g ∈ M x → Serves g x r φ' → Serves g x r φ →
      Serves g x r (blend (fun _ => 1 - (j : ℝ) / N) φ' φ) := fun j hj x g hg k1 k2 =>
    (Serves.blend hM hg k1 k2 l hσ (t0 j hj) (t1 j) le_rfl (tl j)).mono (by linarith)
  have chain_le : ∀ j < N, ∀ x, blend (fun _ => 1 - (j : ℝ) / N) φ' φ x ≤
      blend (fun _ => 1 - ((j + 1 : ℕ) : ℝ) / N) φ' φ x := fun j _ x => by
    refine blend_mono l ?_
    show 1 - ((j + 1 : ℕ) : ℝ) / N ≤ 1 - (j : ℝ) / N
    have : (0 : ℝ) ≤ 1 / N := div_nonneg zero_le_one N0.le
    rw [cast_add j]
    linarith
  have e0 : blend (fun _ => 1 - ((0 : ℕ) : ℝ) / N) φ' φ = φ' := by
    funext x
    simp [blend]
  have eN : blend (fun _ => 1 - (N : ℝ) / N) φ' φ = φ := by
    funext x
    simp [blend, div_self N0.ne']
  -- each thin step is good
  have good : ∀ j < N, ∀ ε > 0, IsGood o c (2 * A * δ) ε (blend (fun _ => 1 - (j : ℝ) / N) φ' φ)
      (blend (fun _ => 1 - ((j + 1 : ℕ) : ℝ) / N) φ' φ) := by
    intro j hj
    have low : ∀ x, blend (fun _ => 1 - (j : ℝ) / N) φ' φ x ≤ 0 → φ' x ≤ 0 := fun x hx =>
      (le_blend l (t1 j) x).trans hx
    have d1 : ∀ x, blend (fun _ => 1 - ((j + 1 : ℕ) : ℝ) / N) φ' φ x -
        blend (fun _ => 1 - (j : ℝ) / N) φ' φ x ≤ σ / N := fun x => by
      have e : blend (fun _ => 1 - ((j + 1 : ℕ) : ℝ) / N) φ' φ x -
          blend (fun _ => 1 - (j : ℝ) / N) φ' φ x = (φ x - φ' x) / N := by
        simp only [blend]
        rw [cast_add j]
        ring
      rw [e]
      exact div_le_div_of_nonneg_right (hσ x) N0.le
    have d2 : ∀ x ∈ K, blend (fun _ => 1 - (j : ℝ) / N) φ' φ x ≤ 0 →
        0 ≤ blend (fun _ => 1 - ((j + 1 : ℕ) : ℝ) / N) φ' φ x →
        ∃ m ∈ M x, Serves m x r (blend (fun _ => 1 - (j : ℝ) / N) φ' φ) ∧
          Serves m x r (blend (fun _ => 1 - ((j + 1 : ℕ) : ℝ) / N) φ' φ) := fun x hx h2 h3 => by
      obtain ⟨m, hm, k1, k2⟩ := hr1 x ⟨hx, low x h2, h3.trans (blend_le l (t0 (j + 1) hj) x)⟩
      exact ⟨m, hm, serve j hj.le x m hm (k1.mono rr1) (k2.mono rr1),
        serve (j + 1) hj x m hm (k1.mono rr1) (k2.mono rr1)⟩
    have d3 : ∀ i < n, ∃ W C, Fits o R c M δ (κ / 2) (2 * Λ) (blend (fun _ => 1 - (j : ℝ) / N) φ' φ)
        (blend (fun _ => 1 - ((j + 1 : ℕ) : ℝ) / N) φ' φ) r W ∧ IsClosed C ∧ C ⊆ W ∧
          ∀ x, x ∉ C → χ i x = 0 := fun i hi => by
      obtain ⟨W, C, k1, k2⟩ := hr2 i hi
      refine ⟨W, C, ?_, k2⟩
      rcases k1.mono rr2 with ⟨g, S, hg, hS⟩ | k1
      · refine Or.inl ⟨g, S, fun x hx => ?_, hS⟩
        obtain ⟨q0, q1, q2⟩ := hg x hx
        exact ⟨q0, serve j hj.le x g q0 q1 q2, serve (j + 1) hj x g q0 q1 q2⟩
      · exact Or.inr fun x hx k => (blend_le l (t0 (j + 1) hj) x).trans_lt (k1 x hx (low x k))
    have k := isGood_of_thin (r := r) (σ := σ / N) h hM κ0 Λ0 δ0 (by rw [← hA]; exact c3) hK ℓ0 h0 h1 hl
      d3 cov (body j hj.le) (body (j + 1) hj) (chain_le j hj) (fun x hx => by simp [blend, off x hx])
      (div_nonneg σ0 N0.le) d1 (thin.trans_le μ1) (thin.le.trans μ2) (thin.le.trans μ3) d2
    rw [← hA] at k
    exact k
  have key : ∀ ε > 0, IsGood o c (2 * (1 + 2 * Λ / (κ / 2)) * (2 * A * δ)) ε
      (blend (fun _ => 1 - ((0 : ℕ) : ℝ) / N) φ' φ) (blend (fun _ => 1 - (N : ℝ) / N) φ' φ) :=
    isGood_of_chain h (half_pos κ0) (by linarith : 0 ≤ 2 * Λ) (mul_nonneg (by linarith) δ0)
      (by rw [← hA]; exact c4) N (fun j => blend (fun _ => 1 - (j : ℝ) / N) φ' φ)
      (fun j hj => (body j hj).mono (by linarith) (by linarith)) chain_le good
  rw [← hA, c5, e0, eN] at key
  exact key

end SmoothCAT
