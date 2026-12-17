/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Tactic

/-!
# The algebraic core

Everything in this file is an identity in a ring `R` that is an algebra over `ℂ`.

* `avg p x` is the average of `1, x, …, x ^ (p - 1)`; if `x ^ p = 1` it is an idempotent.
* `pair_identity`: for idempotents `X, Y` averaging two elements whose commutator is central in the
  group they generate and has order `p`, a multiple of
  `(1 - X)(1 - Y) + (1 - Y)(1 - X) + q (1 - X) + q (1 - Y)`, with `q ^ 2 = 1 / p`, is a sum of
  products `ξ' ξ`, where `ξ'` is `ξ` read backwards. In a ring with involution these are squares.
* `sub_one_mem_of_conj`: in a ring where one-sided inverses are two-sided, a projection onto the
  vectors fixed by a subgroup cannot move strictly inside itself under conjugation.
-/

@[expose] public section

set_option autoImplicit false

namespace StwX1

open scoped commutatorElement

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- The average of the powers `1, x, …, x ^ (p - 1)`. -/
noncomputable def avg (p : ℕ) (x : R) : R := (p : ℂ)⁻¹ • ∑ r ∈ Finset.range p, x ^ r

theorem avg_def (p : ℕ) (x : R) : avg p x = (p : ℂ)⁻¹ • ∑ r ∈ Finset.range p, x ^ r := rfl

theorem mul_avg {p : ℕ} {x : R} (hx : x ^ p = 1) : x * avg p x = avg p x := by
  have h : (1 - x) * ∑ r ∈ Finset.range p, x ^ r = 0 := by
    rw [mul_neg_geom_sum, hx, sub_self]
  rw [sub_mul, one_mul, sub_eq_zero] at h
  rw [avg_def, mul_smul_comm, ← h]

theorem avg_mul {p : ℕ} {x : R} (hx : x ^ p = 1) : avg p x * x = avg p x := by
  have h : (∑ r ∈ Finset.range p, x ^ r) * (1 - x) = 0 := by
    rw [geom_sum_mul_neg, hx, sub_self]
  rw [mul_sub, mul_one, sub_eq_zero] at h
  rw [avg_def, smul_mul_assoc, ← h]

theorem pow_mul_of_mul {y w : R} (h : y * w = w) (r : ℕ) : y ^ r * w = w := by
  induction r with
  | zero => rw [pow_zero, one_mul]
  | succ r ih => rw [pow_succ, mul_assoc, h, ih]

theorem avg_mul_of_mul {p : ℕ} (hp : p ≠ 0) {y w : R} (h : y * w = w) : avg p y * w = w := by
  rw [avg_def, smul_mul_assoc, Finset.sum_mul,
    Finset.sum_congr rfl fun r _ => pow_mul_of_mul h r, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp), one_smul]

theorem avg_idem {p : ℕ} (hp : p ≠ 0) {x : R} (hx : x ^ p = 1) :
    avg p x * avg p x = avg p x :=
  avg_mul_of_mul hp (mul_avg hx)

theorem commute_avg {a x : R} (h : Commute a x) (p : ℕ) : Commute a (avg p x) :=
  (Commute.sum_right _ _ _ fun r _ => h.pow_right r).smul_right _

/-- Averages of an element and of its inverse agree. -/
theorem avg_eq_of_mul_eq_one {p : ℕ} (hp : p ≠ 0) {x y : R} (hx : x ^ p = 1) (hy : y ^ p = 1)
    (hyx : y * x = 1) : avg p y = avg p x := by
  have h1 : y * avg p x = avg p x := by
    calc y * avg p x = y * (x * avg p x) := by rw [mul_avg hx]
      _ = avg p x := by rw [← mul_assoc, hyx, one_mul]
  have h2 : avg p y * x = avg p y := by
    calc avg p y * x = avg p y * y * x := by rw [avg_mul hy]
      _ = avg p y := by rw [mul_assoc, hyx, mul_one]
  have h3 : ∀ r : ℕ, avg p y * x ^ r = avg p y := by
    intro r
    induction r with
    | zero => rw [pow_zero, mul_one]
    | succ r ih => rw [pow_succ, ← mul_assoc, ih, h2]
  have h4 : avg p y * avg p x = avg p y := by
    conv_lhs => rw [avg_def p x]
    rw [mul_smul_comm, Finset.mul_sum, Finset.sum_congr rfl fun r _ => h3 r, Finset.sum_const,
      Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp), one_smul]
  rw [← h4, avg_mul_of_mul hp h1]

/-- `1 - avg p x` lies in every left ideal containing `x - 1`. -/
theorem one_sub_avg_mem (J : Ideal R) {p : ℕ} (hp : p ≠ 0) {x : R} (hx : x - 1 ∈ J) :
    1 - avg p x ∈ J := by
  have h1 : ∀ r ∈ Finset.range p, -(∑ s ∈ Finset.range r, x ^ s) * (x - 1) = 1 - x ^ r := by
    intro r _
    rw [neg_mul, geom_sum_mul, neg_sub]
  have h2 : 1 - avg p x =
      ((p : ℂ)⁻¹ • ∑ r ∈ Finset.range p, -(∑ s ∈ Finset.range r, x ^ s)) * (x - 1) := by
    rw [smul_mul_assoc, Finset.sum_mul, Finset.sum_congr rfl h1, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ, smul_sub, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp), one_smul, avg_def]
  rw [h2]
  exact J.mul_mem_left _ hx

/-- On the range of the average of a central commutator the two averages commute. -/
theorem avg_comm_on_center {p : ℕ} {x y z : R} (hxy : x * y = z * (y * x))
    (hz : z ^ p = 1) (hzx : Commute z x) (hzy : Commute z y) :
    avg p z * (avg p y * avg p x) = avg p z * (avg p x * avg p y) := by
  have hZz : avg p z * z = avg p z := avg_mul hz
  have hZy : Commute (avg p z) y := (commute_avg hzy.symm p).symm
  have key : ∀ r : ℕ, Commute (avg p z * x ^ r) y := by
    intro r
    induction r with
    | zero => rw [pow_zero, mul_one]; exact hZy
    | succ r ih =>
      have e1 : x ^ r * z = z * x ^ r := (hzx.pow_right r).eq.symm
      have e2 : avg p z * x ^ (r + 1) * y = y * (avg p z * x ^ (r + 1)) := by
        calc avg p z * x ^ (r + 1) * y = avg p z * x ^ r * (x * y) := by
              rw [pow_succ]; simp only [mul_assoc]
          _ = avg p z * (x ^ r * z) * (y * x) := by rw [hxy]; simp only [mul_assoc]
          _ = avg p z * z * x ^ r * (y * x) := by rw [e1]; simp only [mul_assoc]
          _ = avg p z * x ^ r * y * x := by rw [hZz]; simp only [mul_assoc]
          _ = y * (avg p z * x ^ (r + 1)) := by rw [ih.eq, pow_succ]; simp only [mul_assoc]
      exact e2
  have h1 : Commute (avg p z * avg p x) y := by
    have e : avg p z * avg p x = (p : ℂ)⁻¹ • ∑ r ∈ Finset.range p, avg p z * x ^ r := by
      conv_lhs => rw [avg_def p x]
      rw [mul_smul_comm, Finset.mul_sum]
    rw [e]
    exact (Commute.sum_left _ _ _ fun r _ => key r).smul_left _
  have h2 : Commute (avg p z * avg p x) (avg p y) := commute_avg h1 p
  have h3 : Commute (avg p z) (avg p y) := commute_avg hZy p
  calc avg p z * (avg p y * avg p x) = avg p y * (avg p z * avg p x) := by
        rw [← mul_assoc, h3.eq, mul_assoc]
    _ = avg p z * (avg p x * avg p y) := by rw [← h2.eq, mul_assoc]

theorem pow_mul_eq_of_comm {x y z : R} (hxy : x * y = z * (y * x)) (hzx : Commute z x) (n : ℕ) :
    x ^ n * y = z ^ n * (y * x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : x ^ n * z = z * x ^ n := (hzx.pow_right n).eq.symm
    calc x ^ (n + 1) * y = x ^ n * (x * y) := by rw [pow_succ, mul_assoc]
      _ = x ^ n * z * (y * x) := by rw [hxy, mul_assoc]
      _ = z * (x ^ n * y) * x := by rw [e1]; simp only [mul_assoc]
      _ = z * z ^ n * (y * (x ^ n * x)) := by rw [ih]; simp only [mul_assoc]
      _ = z ^ (n + 1) * (y * x ^ (n + 1)) := by rw [← pow_succ', ← pow_succ]

/-- Off the range of the average of a central commutator the compression of one average by the
other is the scalar `1 / p`. -/
theorem avg_compression {p : ℕ} (hp : p.Prime) {x y z : R} (hxy : x * y = z * (y * x))
    (hy : y ^ p = 1) (hz : z ^ p = 1) (hzx : Commute z x) (hzy : Commute z y) :
    (1 - avg p z) * (avg p y * (avg p x * avg p y)) =
      (p : ℂ)⁻¹ • ((1 - avg p z) * avg p y) := by
  have hYy : avg p y * y = avg p y := avg_mul hy
  have hyY : y * avg p y = avg p y := mul_avg hy
  have hYY : avg p y * avg p y = avg p y := avg_idem hp.ne_zero hy
  have hzY : Commute z (avg p y) := commute_avg hzy p
  have w0 : ∀ n : ℕ, z ^ n * (avg p y * (x ^ n * avg p y)) = avg p y * (x ^ n * avg p y) := by
    intro n
    have e1 : avg p y * z ^ n = z ^ n * avg p y := (hzY.pow_left n).eq.symm
    calc z ^ n * (avg p y * (x ^ n * avg p y))
        = z ^ n * (avg p y * y * (x ^ n * avg p y)) := by rw [hYy]
      _ = z ^ n * avg p y * (y * x ^ n) * avg p y := by simp only [mul_assoc]
      _ = avg p y * (z ^ n * (y * x ^ n)) * avg p y := by rw [← e1]; simp only [mul_assoc]
      _ = avg p y * (x ^ n * y) * avg p y := by rw [pow_mul_eq_of_comm hxy hzx]
      _ = avg p y * (x ^ n * (y * avg p y)) := by simp only [mul_assoc]
      _ = avg p y * (x ^ n * avg p y) := by rw [hyY]
  have w1 : ∀ n ∈ Finset.range p, n ≠ 0 →
      (1 - avg p z) * (avg p y * (x ^ n * avg p y)) = 0 := by
    intro n hn hn0
    have hcop : Nat.Coprime n p :=
      (hp.coprime_iff_not_dvd.mpr fun hd =>
        absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd)
          (not_le.mpr (Finset.mem_range.mp hn))).symm
    obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.one_lt
    have hz1 : z = (z ^ n) ^ m := by
      rw [← pow_mul, pow_eq_pow_mod (n * m) hz, hm, pow_one]
    have h1 : z * (avg p y * (x ^ n * avg p y)) = avg p y * (x ^ n * avg p y) := by
      have h2 := pow_mul_of_mul (w0 n) m
      rwa [← hz1] at h2
    rw [sub_mul, one_mul, avg_mul_of_mul hp.ne_zero h1, sub_self]
  have e : (1 - avg p z) * (avg p y * (avg p x * avg p y)) =
      (p : ℂ)⁻¹ • ∑ n ∈ Finset.range p, (1 - avg p z) * (avg p y * (x ^ n * avg p y)) := by
    conv_lhs => rw [avg_def p x]
    rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm, Finset.sum_mul, Finset.mul_sum,
      Finset.mul_sum]
  rw [e, Finset.sum_eq_single 0 (fun n hn hn0 => w1 n hn hn0)
    (fun h => absurd (Finset.mem_range.mpr hp.pos) h), pow_zero, one_mul, hYY]

/-- The identity behind the spectral gap. The five products on the right are of the form `ξ' ξ`
with `ξ'` the word `ξ` read backwards. -/
theorem pair_identity (q : ℂ) {X Y Z : R} (hX : X * X = X) (hY : Y * Y = Y) (hZ : Z * Z = Z)
    (hXZ : X * Z = Z * X) (hYZ : Y * Z = Z * Y) (h1 : Z * (Y * X) = Z * (X * Y))
    (h2 : Y * (X * Y) = Z * (X * Y) + q ^ 2 • Y - q ^ 2 • (Z * Y)) :
    ((1 + q) * q) • ((1 - X) * (1 - Y) + (1 - Y) * (1 - X) + q • (1 - X) + q • (1 - Y)) =
      (2 * q * (1 + q)) • ((1 - Y) * (1 - X) * Z * (Z * (1 - X) * (1 - Y)))
      + (q ^ 2 * (1 + q)) • ((1 - X) * Z * (Z * (1 - X)))
      + (q ^ 2 * (1 + q)) • ((1 - Y) * Z * (Z * (1 - Y)))
      + (2 * q) • (((1 + q) • (1 : R) - X - Y) * (1 - Z) *
          ((1 - Z) * ((1 + q) • (1 : R) - X - Y)))
      + (1 - q) • ((q • X - Y * X) * (1 - Z) * ((1 - Z) * (q • X - X * Y))) := by
  have hX' : ∀ w, X * (X * w) = X * w := fun w => by rw [← mul_assoc, hX]
  have hY' : ∀ w, Y * (Y * w) = Y * w := fun w => by rw [← mul_assoc, hY]
  have hZ' : ∀ w, Z * (Z * w) = Z * w := fun w => by rw [← mul_assoc, hZ]
  have hXZ' : ∀ w, X * (Z * w) = Z * (X * w) := fun w => by
    rw [← mul_assoc, hXZ, mul_assoc]
  have hYZ' : ∀ w, Y * (Z * w) = Z * (Y * w) := fun w => by
    rw [← mul_assoc, hYZ, mul_assoc]
  have h1' : ∀ w, Z * (Y * (X * w)) = Z * (X * (Y * w)) := fun w => by
    have := congrArg (· * w) h1
    simpa only [mul_assoc] using this
  have h3 : Z * (X * (Y * X)) = Z * (X * Y) := by rw [← hXZ', h1, hXZ', hX']
  have h3' : ∀ w, Z * (X * (Y * (X * w))) = Z * (X * (Y * w)) := fun w => by
    have := congrArg (· * w) h3
    simpa only [mul_assoc] using this
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    mul_assoc, hX, hY, hZ, hXZ, hYZ, h1, h2, h3, hX', hY', hZ', hXZ', hYZ', h1', h3']
  module

/-- Summing the pair terms over all ordered pairs gives `2 (T ^ 2 - (1 - (m - 1) q) T)`. -/
theorem sum_pairs {m : ℕ} (a : Fin m → R) (ha : ∀ i, a i * a i = a i) (q : ℂ) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, (a i * a j + a j * a i + q • a i + q • a j) =
      (2 : ℂ) • ((∑ i, a i) * (∑ i, a i) - (1 - ((m : ℂ) - 1) * q) • ∑ i, a i) := by
  have h1 : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, (a i * a j + a j * a i + q • a i + q • a j) =
      (a i * (∑ j, a j) + (∑ j, a j) * a i + ((m : ℂ) * q) • a i + q • ∑ j, a j)
        - ((2 + 2 * q) • a i) := by
    intro i
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), ha i]
    congr 1
    · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.smul_sum]
    · module
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.smul_sum, ← Finset.smul_sum]
  module

/-- If `x ^ p = 1` and the commutator `⁅x, y⁆` commutes with `x`, then `⁅x, y⁆ ^ p = 1`. -/
theorem commutator_pow {G : Type*} [Group G] {p : ℕ} {x y : G} (hx : x ^ p = 1)
    (h : Commute ⁅x, y⁆ x) : ⁅x, y⁆ ^ p = 1 := by
  have h1 : ∀ n : ℕ, x ^ n * y = ⁅x, y⁆ ^ n * (y * x ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e1 : x ^ n * ⁅x, y⁆ = ⁅x, y⁆ * x ^ n := (h.pow_right n).eq.symm
      have e2 : x * y = ⁅x, y⁆ * (y * x) := by rw [commutatorElement_def]; group
      calc x ^ (n + 1) * y = x ^ n * (x * y) := by rw [pow_succ, mul_assoc]
        _ = x ^ n * ⁅x, y⁆ * (y * x) := by rw [e2]; simp only [mul_assoc]
        _ = ⁅x, y⁆ * (x ^ n * y) * x := by rw [e1]; simp only [mul_assoc]
        _ = ⁅x, y⁆ * ⁅x, y⁆ ^ n * (y * (x ^ n * x)) := by rw [ih]; simp only [mul_assoc]
        _ = ⁅x, y⁆ ^ (n + 1) * (y * x ^ (n + 1)) := by rw [← pow_succ', ← pow_succ]
  have h2 := h1 p
  rw [hx, one_mul, mul_one] at h2
  exact (mul_eq_right.mp h2.symm)

/-- **Rigidity of projections under conjugation.** Let `a` be a homomorphism from a group into the
multiplicative monoid of a ring in which one-sided inverses are two-sided. Let `π` be fixed by left
multiplication by `a (h i)` for all `i`, with `1 - π` in the left ideal generated by the
`a (h i) - 1`. If `t` conjugates each `h i` into the subgroup generated by the `h i`, then
`a g - 1` lies in that left ideal whenever `t g t⁻¹` lies in that subgroup. -/
theorem sub_one_mem_of_conj {G : Type*} [Group G] {Q : Type*} [Ring Q] (a : G →* Q)
    (hfin : ∀ x y : Q, x * y = 1 → y * x = 1) {m : ℕ} (h : Fin m → G) (t g : G)
    (ht : ∀ i, t * h i * t⁻¹ ∈ Subgroup.closure (Set.range h))
    (hg : t * g * t⁻¹ ∈ Subgroup.closure (Set.range h)) (π : Q)
    (hπ : ∀ i, a (h i) * π = π)
    (hJ : 1 - π ∈ Ideal.span (Set.range fun i => a (h i) - 1)) :
    a g - 1 ∈ Ideal.span (Set.range fun i => a (h i) - 1) := by
  have fix : ∀ k ∈ Subgroup.closure (Set.range h), a k * π = π := by
    intro k hk
    induction hk using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hπ i
    | one => rw [map_one, one_mul]
    | mul x y _ _ hx hy => rw [map_mul, mul_assoc, hy, hx]
    | inv x _ hx =>
      have h1 : a x⁻¹ * (a x * π) = π := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
      rwa [hx] at h1
  have ann : ∀ w : Q, (∀ i, a (h i) * w = w) →
      ∀ j ∈ Ideal.span (Set.range fun i => a (h i) - 1), j * w = 0 := by
    intro w hw j hj
    refine Submodule.span_induction (p := fun j _ => j * w = 0) ?_ ?_ ?_ ?_ hj
    · rintro _ ⟨i, rfl⟩
      show (a (h i) - 1) * w = 0
      rw [sub_mul, hw i, one_mul, sub_self]
    · exact zero_mul w
    · intro x y _ _ hx hy
      rw [add_mul, hx, hy, add_zero]
    · intro c x _ hx
      rw [smul_eq_mul, mul_assoc, hx, mul_zero]
  have hππ : π * π = π := by
    have h1 := ann π hπ _ hJ
    rw [sub_mul, one_mul, sub_eq_zero] at h1
    exact h1.symm
  obtain ⟨b, hb⟩ : ∃ b, b = a t⁻¹ * π := ⟨_, rfl⟩
  have conj : ∀ k, t * k * t⁻¹ ∈ Subgroup.closure (Set.range h) → a k * b = b := by
    intro k hk
    have e : k * t⁻¹ = t⁻¹ * (t * k * t⁻¹) := by group
    rw [hb, ← mul_assoc, ← map_mul, e, map_mul, mul_assoc, fix _ hk]
  have hπb : π * b = b := by
    have h1 := ann b (fun i => conj _ (ht i)) _ hJ
    rw [sub_mul, one_mul, sub_eq_zero] at h1
    exact h1.symm
  have hbπ : b * π = b := by rw [hb, mul_assoc, hππ]
  obtain ⟨c, hc⟩ : ∃ c, c = π * a t * π := ⟨_, rfl⟩
  have hcπ : c * π = c := by rw [hc, mul_assoc, hππ]
  have hπc : π * c = c := by rw [hc, ← mul_assoc, ← mul_assoc, hππ]
  have hcb : c * b = π := by
    calc c * b = π * a t * (π * b) := by rw [hc, mul_assoc]
      _ = π * (a t * a t⁻¹) * π := by rw [hπb, hb]; simp only [mul_assoc]
      _ = π := by rw [← map_mul, mul_inv_cancel, map_one, mul_one, hππ]
  have key : (c + (1 - π)) * (b + (1 - π)) = 1 := by
    have e : (c + (1 - π)) * (b + (1 - π)) =
        c * b + (c - c * π) + (b - π * b) + (1 - π - (π - π * π)) := by noncomm_ring
    rw [e, hcb, hcπ, hπb, hππ]
    abel
  have key2 := hfin _ _ key
  have hbc : b * c = π := by
    have e : (b + (1 - π)) * (c + (1 - π)) =
        b * c + (b - b * π) + (c - π * c) + (1 - π - (π - π * π)) := by noncomm_ring
    rw [e, hbπ, hπc, hππ] at key2
    have e2 : b * c = b * c + (b - b) + (c - c) + (1 - π - (π - π)) - 1 + π := by abel
    rw [e2, key2]
    abel
  have hgπ : a g * π = π := by
    rw [← hbc, ← mul_assoc, conj g hg]
  have hfinal : a g - 1 = (a g - 1) * (1 - π) := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hgπ, sub_self, sub_zero]
  rw [hfinal]
  exact Ideal.mul_mem_left _ _ hJ

end StwX1
