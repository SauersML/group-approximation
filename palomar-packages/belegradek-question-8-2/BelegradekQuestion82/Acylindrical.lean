/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BelegradekQuestion82.Defs
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Group

/-!
# Acylindrical actions on hyperbolic spaces without loxodromic elements have bounded orbits

This is the part of Osin's classification of acylindrical actions (*Acylindrically hyperbolic
groups*, arXiv:1304.1246, Theorem 1.1) that says that a group cannot act acylindrically and
parabolically. We need it for groups all of whose elements are *slow*: the distance from `x` to
`gⁿ x` does not grow linearly in `n` (`IsSlow`). The proof uses only Gromov's four point condition,
and points on one geodesic segment.

* `dist_mul_le`: if all elements are slow, then `d(x, ghx) ≤ max (d(x, gx), d(x, hx)) + 3D` for all
  points `x`, where `D` is the constant of the four point condition.
* `dist_segment_le`: if `h` moves `x` far away, then every `g` moves all points of a long middle
  part of the segment from `x` to `h x` by at most `8D`.
* `bounded_orbits`: so an acylindrical action has only boundedly many elements, or bounded orbits.
* `not_isAcylindricallyHyperbolic`: a group in which every element has finite order or is conjugate
  to its square is not acylindrically hyperbolic.
-/

@[expose] public section

set_option autoImplicit false

namespace BelegradekQuestion82

open Filter

/-! ## The four point condition -/

/-- Gromov's four point condition with the constant `D`. -/
def FourPoint (X : Type*) [MetricSpace X] (D : ℝ) : Prop :=
  ∀ x y z w : X, dist x z + dist y w ≤ dist x y + dist z w + D ∨
    dist x z + dist y w ≤ dist y z + dist x w + D

theorem IsGromovHyperbolic.fourPoint {X : Type*} [MetricSpace X] (hX : IsGromovHyperbolic X) :
    ∃ D : ℝ, 0 < D ∧ FourPoint X D := by
  obtain ⟨δ, hδ⟩ := hX.hyperbolic
  refine ⟨2 * |δ| + 1, by positivity, fun x y z w => ?_⟩
  have h := hδ w x y z
  have hδ' := le_abs_self δ
  rcases min_choice (gromovProduct w x y) (gromovProduct w y z) with e | e
  · rw [e, gromovProduct, gromovProduct] at h
    left
    linarith
  · rw [e, gromovProduct, gromovProduct] at h
    right
    linarith

theorem grow {a : ℕ → ℝ} {η : ℝ} (hη : 0 < η) (h0 : a 0 ≤ a 1)
    (h : ∀ n, a (n + 1) + η ≤ a n ∨ a (n + 1) + η ≤ a (n + 2)) :
    ∀ n : ℕ, a 1 + n * η ≤ a (n + 1) := by
  have step : ∀ n, a n ≤ a (n + 1) → a (n + 1) + η ≤ a (n + 2) := fun n hn =>
    (h n).resolve_left (by linarith)
  have mono : ∀ n, a n ≤ a (n + 1) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => linarith [step n ih]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := step n (mono n)
    push_cast
    linarith

/-- A chain of points in which two steps go farther than one step runs away linearly. -/
theorem chain {X : Type*} [MetricSpace X] {D : ℝ} (hX : FourPoint X D) {q : ℕ → X} {M η : ℝ}
    (hη : 0 < η) (h1 : ∀ n, dist (q n) (q (n + 1)) ≤ M)
    (h2 : ∀ n, M + D + η ≤ dist (q n) (q (n + 2))) (n : ℕ) :
    n * η ≤ dist (q 0) (q (n + 1)) := by
  have h := grow (a := fun n => dist (q 0) (q n)) hη (by simp) (fun n => by
    have h3 := h1 n
    have h4 := h1 (n + 1)
    have h5 := h2 n
    rcases hX (q 0) (q n) (q (n + 1)) (q (n + 2)) with h6 | h6
    · left
      change dist (q (n + 1)) (q (n + 2)) ≤ M at h4
      linarith
    · right
      linarith) n
  have h7 : (0 : ℝ) ≤ dist (q 0) (q 1) := dist_nonneg
  change dist (q 0) (q 1) + n * η ≤ dist (q 0) (q (n + 1)) at h
  linarith

/-! ## Slow elements -/

section Slow

variable {G : Type*} [Group G] {X : Type*} [MetricSpace X] [MulAction G X]

variable (X) in
/-- An element is slow if the distance from `x` to `gⁿ x` does not grow linearly. An isometry of a
hyperbolic space is slow exactly if it is not loxodromic. -/
def IsSlow (g : G) : Prop :=
  ∀ (x : X) (η : ℝ), 0 < η → ∀ C : ℝ, ∃ n : ℕ, dist x (g ^ n • x) + C < n * η

theorem isSlow_of_pow_eq_one {g : G} {m : ℕ} (hm : 0 < m) (hg : g ^ m = 1) : IsSlow X g := by
  intro x η hη C
  obtain ⟨j, hj⟩ := exists_nat_gt (|C| / η)
  refine ⟨m * j, ?_⟩
  rw [pow_mul, hg, one_pow, one_smul, dist_self, zero_add]
  have h1 : |C| < j * η := (div_lt_iff₀ hη).1 hj
  have h2 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have h3 : (0 : ℝ) ≤ j * η := (abs_nonneg C).trans h1.le
  have h4 := le_abs_self C
  have h5 : 1 * (j * η) ≤ m * (j * η) := mul_le_mul_of_nonneg_right h2 h3
  push_cast
  linarith

variable [IsIsometricSMul G X]

theorem dist_inv_smul_self (g : G) (x : X) : dist x (g⁻¹ • x) = dist x (g • x) := by
  rw [← dist_smul g x (g⁻¹ • x), smul_inv_smul, dist_comm]

theorem dist_conj_le (t u : G) (x : X) :
    dist x ((t * u * t⁻¹) • x) ≤ 2 * dist x (t • x) + dist x (u • x) := by
  have h1 : dist x ((t * u * t⁻¹) • x) ≤
      dist x (t • x) + dist (t • x) ((t * u * t⁻¹) • x) := dist_triangle _ _ _
  have h2 : dist (t • x) ((t * u * t⁻¹) • x) = dist x (u • t⁻¹ • x) := by
    rw [mul_smul, mul_smul, dist_smul]
  have h3 : dist x (u • t⁻¹ • x) ≤ dist x (u • x) + dist (u • x) (u • t⁻¹ • x) :=
    dist_triangle _ _ _
  rw [dist_smul, dist_inv_smul_self] at h3
  linarith

theorem isSlow_of_conj_sq {g t : G} (h : t * g * t⁻¹ = g ^ 2) : IsSlow X g := by
  intro x η hη C
  have key : ∀ k : ℕ, dist x (g ^ 2 ^ k • x) ≤ 2 * k * dist x (t • x) + dist x (g • x) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : g ^ 2 ^ (k + 1) = t * g ^ 2 ^ k * t⁻¹ := by
        rw [pow_succ' 2 k, pow_mul, ← h, conj_pow]
      rw [e]
      have h1 := dist_conj_le t (g ^ 2 ^ k) x
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((4 * dist x (t • x) + |dist x (g • x) + C| + η) / η)
  have h1 : 4 * dist x (t • x) + |dist x (g • x) + C| + η < n * η := (div_lt_iff₀ hη).1 hn
  have hd : 0 ≤ dist x (t • x) := dist_nonneg
  have ha := abs_nonneg (dist x (g • x) + C)
  have hb := le_abs_self (dist x (g • x) + C)
  have hn1 : (1 : ℝ) ≤ n := by
    by_contra hlt
    have : (n : ℝ) * η ≤ 1 * η := mul_le_mul_of_nonneg_right (not_le.1 hlt).le hη.le
    linarith
  refine ⟨2 ^ (2 * n), ?_⟩
  have h2 := key (2 * n)
  have h3 : (n : ℝ) * n ≤ ((2 ^ (2 * n) : ℕ) : ℝ) := by
    have h4 : n ≤ 2 ^ n := (Nat.lt_two_pow_self).le
    have h5 : n * n ≤ 2 ^ (2 * n) := by
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul h4 h4
    exact_mod_cast h5
  have h6 : (n : ℝ) * n * η ≤ ((2 ^ (2 * n) : ℕ) : ℝ) * η := mul_le_mul_of_nonneg_right h3 hη.le
  have h7 : (n : ℝ) * (4 * dist x (t • x) + |dist x (g • x) + C| + η) ≤ n * (n * η) :=
    mul_le_mul_of_nonneg_left h1.le (by linarith)
  have h8 : |dist x (g • x) + C| ≤ n * |dist x (g • x) + C| := le_mul_of_one_le_left ha hn1
  have h9 : 0 < n * η := mul_pos (by linarith) hη
  push_cast at h2
  linarith

/-- A slow element moves a point about as far as its square does. -/
theorem dist_sq_le {D : ℝ} (hX : FourPoint X D) {g : G} (hg : IsSlow X g) (x : X) :
    dist x ((g * g) • x) ≤ dist x (g • x) + D := by
  by_contra hlt
  rw [not_le] at hlt
  have hη : 0 < dist x ((g * g) • x) - dist x (g • x) - D := by linarith
  have h1 := chain hX (q := fun n => g ^ n • x) (M := dist x (g • x)) hη
    (fun n => by
      rw [pow_succ, mul_smul, dist_smul])
    (fun n => by
      rw [pow_add, mul_smul (g ^ n) (g ^ 2), dist_smul, pow_two]
      linarith)
  obtain ⟨n, hn⟩ := hg x _ hη (dist x ((g * g) • x) - dist x (g • x) - D)
  cases n with
  | zero =>
    rw [pow_zero, one_smul, dist_self, Nat.cast_zero, zero_mul] at hn
    linarith
  | succ n =>
    have h2 := h1 n
    change n * _ ≤ dist (g ^ 0 • x) (g ^ (n + 1) • x) at h2
    rw [pow_zero, one_smul] at h2
    push_cast at hn
    linarith

/-- If `g`, `h` and `g h` are slow, then `g h` moves a point about as far as `g` or `h` does. -/
theorem dist_mul_le {D : ℝ} (hX : FourPoint X D) {g h : G} (hg : IsSlow X g)
    (hh : IsSlow X h) (hgh : IsSlow X (g * h)) (x : X) :
    dist x ((g * h) • x) ≤ max (dist x (g • x)) (dist x (h • x)) + 3 * D := by
  by_contra hlt
  rw [not_le] at hlt
  have ha := le_max_left (dist x (g • x)) (dist x (h • x))
  have hb := le_max_right (dist x (g • x)) (dist x (h • x))
  set m := max (dist x (g • x)) (dist x (h • x))
  have hη : 0 < dist x ((g * h) • x) - m - 3 * D := by linarith
  have e₁ : dist (g⁻¹ • x) (h • x) = dist x ((g * h) • x) := by
    rw [← dist_smul g (g⁻¹ • x), smul_inv_smul, mul_smul]
  have e₂ : dist (g⁻¹ • x) (g • x) = dist x ((g * g) • x) := by
    rw [← dist_smul g (g⁻¹ • x), smul_inv_smul, mul_smul]
  have e₃ : dist (h • x) (h⁻¹ • x) = dist x ((h * h) • x) := by
    rw [dist_comm, ← dist_smul h (h⁻¹ • x), smul_inv_smul, mul_smul]
  have e₄ : dist (g • x) (h⁻¹ • x) = dist x ((h * g) • x) := by
    rw [dist_comm, ← dist_smul h (h⁻¹ • x), smul_inv_smul, mul_smul]
  have s₁ := dist_sq_le hX hg x
  have s₂ := dist_sq_le hX hh x
  have hD : 0 ≤ D := by
    rcases hX x x x x with h1 | h1 <;> simpa using h1
  -- the points `g x` and `h x` are far from each other
  have k₁ : dist x ((g * h) • x) - D ≤ dist (g • x) (h • x) := by
    have i₁ := dist_inv_smul_self g x
    rw [dist_comm] at i₁
    rcases hX (g⁻¹ • x) x (h • x) (g • x) with h1 | h1
    · rw [e₁, i₁, dist_comm (h • x) (g • x)] at h1
      linarith
    · rw [e₁, e₂] at h1
      linarith
  -- hence so are `g x` and `h⁻¹ x`
  have k₂ : dist x ((g * h) • x) - 2 * D ≤ dist x ((h * g) • x) := by
    have i₁ := dist_inv_smul_self h x
    rcases hX (g • x) x (h • x) (h⁻¹ • x) with h1 | h1
    · rw [i₁, e₃, dist_comm (g • x) x] at h1
      linarith
    · rw [i₁, e₄] at h1
      linarith
  let q : ℕ → X := fun n => (g * h) ^ (n / 2) • g ^ (n % 2) • x
  have q₀ : ∀ k, q (2 * k) = (g * h) ^ k • x := fun k => by
    change (g * h) ^ (2 * k / 2) • g ^ (2 * k % 2) • x = _
    rw [show 2 * k / 2 = k by omega, show 2 * k % 2 = 0 by omega, pow_zero, one_smul]
  have q₁ : ∀ k, q (2 * k + 1) = (g * h) ^ k • g • x := fun k => by
    change (g * h) ^ ((2 * k + 1) / 2) • g ^ ((2 * k + 1) % 2) • x = _
    rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, pow_one]
  have h1 := chain hX (q := q) (M := m) hη
    (fun n => by
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
      · rw [q₀ k, q₁ k, dist_smul]
        exact ha
      · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, q₀ (k + 1), q₁ k, pow_succ,
          mul_smul ((g * h) ^ k) (g * h), dist_smul, mul_smul g h, dist_smul]
        exact hb)
    (fun n => by
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
      · rw [show 2 * k + 2 = 2 * (k + 1) by ring, q₀ k, q₀ (k + 1), pow_succ,
          mul_smul ((g * h) ^ k) (g * h), dist_smul]
        linarith
      · rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring, q₁ k, q₁ (k + 1), pow_succ,
          mul_smul ((g * h) ^ k) (g * h), dist_smul, mul_smul g h (g • x), dist_smul,
          ← mul_smul h g]
        linarith)
  obtain ⟨k, hk⟩ := hgh x _ hη (dist x ((g * h) • x) - m - 3 * D)
  cases k with
  | zero =>
    rw [pow_zero, one_smul, dist_self, Nat.cast_zero, zero_mul] at hk
    linarith
  | succ k =>
    have h2 := h1 (2 * k + 1)
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, q₀ (k + 1), show q 0 = x by
      change (g * h) ^ (0 / 2) • g ^ (0 % 2) • x = x
      simp] at h2
    have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h4 := mul_nonneg h3 hη.le
    push_cast at hk h2
    linarith

end Slow

/-! ## Bounded orbits -/

section Orbits

variable {G : Type*} [Group G] {X : Type*} [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]

/-- Let all elements be slow, let `y` be a point at distance `t` from `x` on a segment from `x` to
`h x`, in the first half. If `g` moves `x` by at most `2 t`, then it moves `y` by at most `8 D`. -/
theorem dist_segment_le {D : ℝ} (hD : 0 ≤ D) (hX : FourPoint X D)
    (hslow : ∀ g : G, IsSlow X g) {g h : G} {x y : X} {t : ℝ} (hgt : dist x (g • x) ≤ 2 * t)
    (ht : 2 * t ≤ dist x (h • x)) (h₁ : dist x y = t) (h₂ : dist y (h • x) = dist x (h • x) - t) :
    dist y (g • y) ≤ 8 * D := by
  have A := fun a b : G => dist_mul_le hX (hslow a) (hslow b) (hslow (a * b)) x
  have a₁ : dist x (g • h • x) ≤ dist x (h • x) + 3 * D := by
    have h1 := A g h
    rw [max_eq_right (hgt.trans ht), mul_smul] at h1
    exact h1
  have a₂ : dist (h • x) (g • h • x) ≤ dist x (h • x) + 6 * D := by
    have h1 := A h⁻¹ (g * h)
    rw [dist_inv_smul_self, mul_smul h⁻¹ (g * h), mul_smul g h] at h1
    have e : dist x (h⁻¹ • g • h • x) = dist (h • x) (g • h • x) := by
      rw [← dist_smul h x, smul_inv_smul]
    rw [e] at h1
    have h2 : max (dist x (h • x)) (dist x (g • h • x)) ≤ dist x (h • x) + 3 * D :=
      max_le (by linarith) a₁
    linarith
  have a₃ : dist (g • x) (h • x) ≤ dist x (h • x) + 3 * D := by
    have h1 := A g⁻¹ h
    rw [dist_inv_smul_self, max_eq_right (hgt.trans ht), mul_smul] at h1
    rwa [← dist_smul g x (g⁻¹ • h • x), smul_inv_smul] at h1
  have b₁ : dist (g • y) (g • x) = t := by rw [dist_smul, dist_comm, h₁]
  have b₂ : dist (g • x) (g • h • x) = dist x (h • x) := by rw [dist_smul]
  have b₃ : dist (g • y) (g • h • x) = dist x (h • x) - t := by rw [dist_smul, h₂]
  have c₁ : dist (g • y) x ≤ t + 4 * D := by
    rcases hX (g • y) (g • x) x (g • h • x) with h1 | h1
    · rw [b₁, b₂] at h1
      linarith
    · rw [b₂, b₃, dist_comm (g • x) x] at h1
      linarith
  have c₂ : dist (g • y) (h • x) ≤ dist x (h • x) - t + 7 * D := by
    rcases hX (g • y) (g • x) (h • x) (g • h • x) with h1 | h1
    · rw [b₁, b₂] at h1
      linarith
    · rw [b₂, b₃] at h1
      linarith
  rcases hX y x (g • y) (h • x) with h1 | h1
  · rw [dist_comm y x, h₁] at h1
    linarith
  · rw [h₂, dist_comm x (g • y)] at h1
    linarith

/-- An acylindrical action on a hyperbolic space for which all elements are slow has bounded
orbits. -/
theorem bounded_orbits (hX : IsGromovHyperbolic X) (hA : IsAcylindrical G X)
    (hslow : ∀ g : G, IsSlow X g) (x : X) : ∃ C : ℝ, ∀ g : G, dist x (g • x) ≤ C := by
  by_contra hbdd
  have hno : ∀ C : ℝ, ∃ g : G, C < dist x (g • x) := by
    intro C
    by_contra hc
    exact hbdd ⟨C, fun g => not_lt.1 fun hlt => hc ⟨g, hlt⟩⟩
  obtain ⟨D, hD, h4⟩ := hX.fourPoint
  obtain ⟨R, N, hN⟩ := hA (8 * D) (by linarith)
  have hinf : Infinite G := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    obtain ⟨C, hC⟩ := (Set.finite_range fun g : G => dist x (g • x)).bddAbove
    obtain ⟨g, hg⟩ := hno C
    exact absurd (hC ⟨g, rfl⟩) (not_le.2 hg)
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq G (N + 1)
  let M : ℝ := ∑ g ∈ S, dist x (g • x)
  have hM : ∀ g ∈ S, dist x (g • x) ≤ M := fun g hg =>
    Finset.single_le_sum (f := fun g : G => dist x (g • x)) (fun _ _ => dist_nonneg) hg
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hR : 0 ≤ |R| := abs_nonneg R
  obtain ⟨h, hh⟩ := hno (2 * (M + |R|))
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := hX.geodesic x (h • x)
  have hpt : ∀ t : ℝ, 0 ≤ t → 2 * t ≤ dist x (h • x) →
      dist x (γ t) = t ∧ dist (γ t) (h • x) = dist x (h • x) - t := by
    intro t ht0 ht1
    have hL : 0 ≤ dist x (h • x) := dist_nonneg
    have m₀ : (0 : ℝ) ∈ Set.Icc 0 (dist x (h • x)) := ⟨le_rfl, hL⟩
    have m₁ : dist x (h • x) ∈ Set.Icc 0 (dist x (h • x)) := ⟨hL, le_rfl⟩
    have m₂ : t ∈ Set.Icc 0 (dist x (h • x)) := ⟨ht0, by linarith⟩
    have d₁ := hγ 0 m₀ t m₂
    have d₂ := hγ t m₂ _ m₁
    rw [hγ0, zero_sub, abs_neg, abs_of_nonneg ht0] at d₁
    rw [hγ1, abs_sub_comm, abs_of_nonneg (by linarith)] at d₂
    exact ⟨d₁, d₂⟩
  have t₁ : 2 * M ≤ dist x (h • x) := by linarith
  have t₂ : 2 * (M + |R|) ≤ dist x (h • x) := hh.le
  obtain ⟨p₁, p₂⟩ := hpt M hM0 t₁
  obtain ⟨q₁, q₂⟩ := hpt (M + |R|) (by linarith) t₂
  have hdist : R ≤ dist (γ M) (γ (M + |R|)) := by
    rw [hγ M ⟨hM0, by linarith⟩ (M + |R|) ⟨by linarith, by linarith⟩]
    rw [show M - (M + |R|) = -|R| by ring, abs_neg, abs_abs]
    exact le_abs_self R
  have hsub : (S : Set G) ⊆
      {g : G | dist (γ M) (g • γ M) ≤ 8 * D ∧
        dist (γ (M + |R|)) (g • γ (M + |R|)) ≤ 8 * D} := by
    intro g hg
    have h1 := hM g (Finset.mem_coe.1 hg)
    exact ⟨dist_segment_le hD.le h4 hslow (by linarith) t₁ p₁ p₂,
      dist_segment_le hD.le h4 hslow (by linarith) t₂ q₁ q₂⟩
  have h1 := (Set.encard_le_encard hsub).trans (hN _ _ hdist)
  rw [Set.encard_coe_eq_coe_finsetCard, hS] at h1
  have h2 : N + 1 ≤ N := by exact_mod_cast h1
  omega

omit [IsIsometricSMul G X] in
/-- An action with bounded orbits has an empty limit set. -/
theorem not_isNonElementary (h : ∀ x : X, ∃ C : ℝ, ∀ g : G, dist x (g • x) ≤ C) :
    ¬ IsNonElementary G X := by
  intro hne
  have h0 : (limitSet G X).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    rw [IsNonElementary, he, Set.encard_empty] at hne
    exact absurd hne (by simp)
  obtain ⟨_, x, g, hg, -⟩ := h0
  obtain ⟨C, hC⟩ := h x
  obtain ⟨p, hp⟩ := ((hg x).eventually_ge_atTop (C + 1)).exists
  rw [gromovProduct, dist_comm (g p.1 • x) x, dist_comm (g p.2 • x) x] at hp
  have h1 := hC (g p.1)
  have h2 := hC (g p.2)
  have h3 : 0 ≤ dist (g p.1 • x) (g p.2 • x) := dist_nonneg
  linarith

end Orbits

/-- A group in which every element has finite order or is conjugate to its square is not
acylindrically hyperbolic. -/
theorem not_isAcylindricallyHyperbolic {G : Type*} [Group G]
    (hG : ∀ g : G, (∃ m : ℕ, 0 < m ∧ g ^ m = 1) ∨ ∃ t : G, t * g * t⁻¹ = g ^ 2) :
    ¬ IsAcylindricallyHyperbolic G := by
  rintro ⟨X, _, _, _, hX, hA, hne⟩
  refine not_isNonElementary (bounded_orbits hX hA fun g => ?_) hne
  rcases hG g with ⟨m, hm, h⟩ | ⟨t, h⟩
  · exact isSlow_of_pow_eq_one hm h
  · exact isSlow_of_conj_sq h

end BelegradekQuestion82
