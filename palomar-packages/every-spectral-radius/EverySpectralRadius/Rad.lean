/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EverySpectralRadius.Quad
public import Mathlib

/-!
# The radius of a symmetric walk

`IsRad L r` says that `r` is the least number with `L.prob n 1 ≤ r ^ n` for all `n`. For a symmetric
law this is the least upper bound of the quadratic form `ip (L.T f) f / ip f f` over the functions
`f` of finite support (`bdd_of_form`, `form_le`). In the second description a constant factor in the
bound on the return probabilities does not matter, and it is easy to see what laziness does.
-/

@[expose] public section

set_option autoImplicit false

open Finset Filter Topology

namespace EverySpectralRadius

variable {G H : Type*} [Group G] [Group H] {L : Law G}

/-- The return probabilities are bounded by the powers of `r`. -/
def Bdd (L : Law G) (r : ℝ) : Prop := ∀ n, L.prob n 1 ≤ r ^ n

/-- `r` is the least number whose powers bound the return probabilities. -/
structure IsRad (L : Law G) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  bdd : Bdd L r
  le : ∀ q, 0 ≤ q → Bdd L q → r ≤ q

/-! ### The quadratic form -/

/-- A bound on the return probabilities at even times, up to a constant, bounds the quadratic
form. -/
theorem form_le (hL : L.Symm) {C q : ℝ} (hq : 0 ≤ q)
    (h : ∀ n, L.prob (2 * n) 1 ≤ C * q ^ (2 * n)) {f : G → ℝ} (hf : Fin0 f) :
    ip (L.T f) f ≤ q * ip f f := by
  by_contra! h1
  have hpos : 0 < ip f f := by
    rcases (ip_self_nonneg f).lt_or_eq with h2 | h2
    · exact h2
    · exfalso
      have h3 := ip_sq_le (hf.T L) hf
      rw [← h2, mul_zero] at h3
      have h4 : ip (L.T f) f = 0 := by nlinarith [sq_nonneg (ip (L.T f) f)]
      rw [h4, ← h2, mul_zero] at h1
      exact lt_irrefl _ h1
  obtain ⟨q', hq', hle⟩ : ∃ q', q < q' ∧ q' * ip f f ≤ ip (L.T f) f :=
    ⟨ip (L.T f) f / ip f f, (lt_div_iff₀ hpos).2 h1, (div_mul_cancel₀ _ hpos.ne').le⟩
  have h0 : 0 < q' := hq.trans_lt hq'
  obtain ⟨c, hc, h2⟩ := hL.le_prob h0.le hf hpos hle
  have h3 : ∀ k : ℕ, c * q' ^ 2 ^ (k + 1) ≤ C * q ^ 2 ^ (k + 1) := by
    intro k
    have h4 := h (2 ^ k)
    rw [← pow_succ'] at h4
    exact (h2 k).trans h4
  have h5 : Tendsto (fun n : ℕ => C * (q / q') ^ n) atTop (𝓝 (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hq h0.le)
      ((div_lt_one h0).2 hq')).const_mul C
  rw [mul_zero] at h5
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h5.eventually_lt_const hc)
  have h6 := hN (2 ^ (N + 1)) ((Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_right two_pos (Nat.le_succ N)))
  have h7 : 0 < q' ^ 2 ^ (N + 1) := pow_pos h0 _
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ h7] at h6
  exact absurd (h3 N) (not_le.2 h6)

theorem abs_T_le (L : Law G) (f : G → ℝ) (x : G) : |L.T f x| ≤ L.T (fun y => |f y|) x := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun s _ => ?_)
  rw [abs_mul, abs_of_pos (L.w_pos s)]

theorem fin0_abs {X : Type*} {f : X → ℝ} (hf : Fin0 f) : Fin0 fun x => |f x| := by
  obtain ⟨S, hS⟩ := hf
  exact ⟨S, fun x hx => (congrArg abs (hS x hx)).trans abs_zero⟩

section Form

variable {q : ℝ} (h : ∀ f : G → ℝ, Fin0 f → ip (L.T f) f ≤ q * ip f f)

include h

/-- The quadratic form is bounded from below too. -/
theorem neg_form_le {f : G → ℝ} (hf : Fin0 f) : -(ip (L.T f) f) ≤ q * ip f f := by
  have ha := fin0_abs hf
  have h1 := h _ ha
  have h2 : ip (fun x => |f x|) (fun x => |f x|) = ip f f :=
    tsum_congr fun x => abs_mul_abs_self (f x)
  rw [h2] at h1
  have h3 : 0 ≤ ip (L.T fun x => |f x|) (fun x => |f x|) + ip (L.T f) f := by
    unfold ip
    rw [← ((ha.T L).summable _).tsum_add ((hf.T L).summable _)]
    refine tsum_nonneg fun x => ?_
    have h4 : |L.T f x * f x| ≤ L.T (fun y => |f y|) x * |f x| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_T_le L f x) (abs_nonneg _)
    have h5 := neg_abs_le (L.T f x * f x)
    linarith
  linarith

/-- The bilinear form. -/
theorem two_mul_ip_T_le (hL : L.Symm) {f g : G → ℝ} (hf : Fin0 f) (hg : Fin0 g) :
    2 * ip (L.T f) g ≤ q * (ip f f + ip g g) := by
  have h1 := h _ (hf.add hg)
  have h2 := neg_form_le h (hf.sub hg)
  have hTf := hf.T L
  have hTg := hg.T L
  have h3 : ip (L.T g) f = ip (L.T f) g := by rw [hL.ip_T hg hf, ip_comm]
  rw [L.T_add, ip_add_self hf hg, ip_add_left hTf hTg, ip_comm (L.T f) (f + g),
    ip_comm (L.T g) (f + g), ip_add_left hf hg, ip_add_left hf hg, ip_comm f (L.T f),
    ip_comm g (L.T f), ip_comm f (L.T g), ip_comm g (L.T g), h3] at h1
  rw [L.T_sub, ip_sub_self hf hg, ip_sub_left hTf hTg, ip_comm (L.T f) (f - g),
    ip_comm (L.T g) (f - g), ip_sub_left hf hg, ip_sub_left hf hg, ip_comm f (L.T f),
    ip_comm g (L.T f), ip_comm f (L.T g), ip_comm g (L.T g), h3] at h2
  linarith

/-- The operator norm. -/
theorem ip_T_T_le_sq (hL : L.Symm) (hq : 0 ≤ q) {f : G → ℝ} (hf : Fin0 f) :
    ip (L.T f) (L.T f) ≤ q ^ 2 * ip f f := by
  have hT := hf.T L
  rcases hq.eq_or_lt with h0 | h0
  · have h1 := two_mul_ip_T_le h hL hf hT
    rw [← h0] at h1 ⊢
    linarith
  · have h1 := two_mul_ip_T_le h hL (hf.smul q) hT
    rw [L.T_smul, ip_smul_left, ip_smul_left, ip_comm f (q • f), ip_smul_left] at h1
    have h2 : q * ip (L.T f) (L.T f) ≤ q * (q ^ 2 * ip f f) := by linarith
    exact le_of_mul_le_mul_left h2 h0

/-- A bound on the quadratic form bounds the return probabilities. -/
theorem bdd_of_form (hL : L.Symm) (hq : 0 ≤ q) : Bdd L q := by
  have key : ∀ m, ip (L.prob m) (L.prob m) ≤ q ^ (2 * m) := by
    intro m
    induction m with
    | zero => rw [L.prob_zero, ip_dirac, dirac_one, mul_zero, pow_zero]
    | succ m ih =>
      rw [L.prob_succ]
      calc ip (L.T (L.prob m)) (L.T (L.prob m)) ≤ q ^ 2 * ip (L.prob m) (L.prob m) :=
            ip_T_T_le_sq h hL hq (Fin0.prob L m)
        _ ≤ q ^ 2 * q ^ (2 * m) := mul_le_mul_of_nonneg_left ih (sq_nonneg q)
        _ = q ^ (2 * (m + 1)) := by rw [← pow_add]; congr 1; ring
  intro n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h1 := key m
    rwa [hL.ip_prob, ← two_mul] at h1
  · have h2 : 2 * m + 1 = (m + 1) + m := by omega
    calc L.prob (2 * m + 1) 1 = ip (L.T (L.prob m)) (L.prob m) := by
          rw [h2, ← hL.ip_prob, L.prob_succ]
      _ ≤ q * ip (L.prob m) (L.prob m) := h _ (Fin0.prob L m)
      _ ≤ q * q ^ (2 * m) := mul_le_mul_of_nonneg_left (key m) hq
      _ = q ^ (2 * m + 1) := (pow_succ' q (2 * m)).symm

end Form

/-- A constant factor does not matter. -/
theorem bdd_of_le_mul (hL : L.Symm) {C q : ℝ} (hq : 0 ≤ q)
    (h : ∀ n, L.prob (2 * n) 1 ≤ C * q ^ (2 * n)) : Bdd L q :=
  bdd_of_form (fun _ hf => form_le hL hq h hf) hL hq

theorem Bdd.form (hL : L.Symm) {q : ℝ} (hq : 0 ≤ q) (h : Bdd L q) {f : G → ℝ} (hf : Fin0 f) :
    ip (L.T f) f ≤ q * ip f f :=
  form_le hL (C := 1) hq (fun n => by rw [one_mul]; exact h _) hf

/-- The least bound exists. -/
theorem exists_isRad (L : Law G) : ∃ r, r ≤ 1 ∧ IsRad L r := by
  have hne : (1 : ℝ) ∈ {q : ℝ | 0 ≤ q ∧ Bdd L q} :=
    ⟨zero_le_one, fun n => by rw [one_pow]; exact L.prob_le_one n 1⟩
  have hbb : BddBelow {q : ℝ | 0 ≤ q ∧ Bdd L q} := ⟨0, fun q hq => hq.1⟩
  have h0 : 0 ≤ sInf {q : ℝ | 0 ≤ q ∧ Bdd L q} := le_csInf ⟨1, hne⟩ fun q hq => hq.1
  refine ⟨sInf {q : ℝ | 0 ≤ q ∧ Bdd L q}, csInf_le hbb hne, h0, fun n => ?_,
    fun q h1 h2 => csInf_le hbb ⟨h1, h2⟩⟩
  have h3 : Tendsto (fun q : ℝ => q ^ n) (𝓝[>] sInf {q : ℝ | 0 ≤ q ∧ Bdd L q})
      (𝓝 (sInf {q : ℝ | 0 ≤ q ∧ Bdd L q} ^ n)) :=
    ((continuous_pow n).tendsto _).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto h3 (eventually_nhdsWithin_of_forall fun q hq => ?_)
  obtain ⟨q', ⟨h1, h2⟩, h4⟩ := exists_lt_of_csInf_lt ⟨1, hne⟩ hq
  exact (h2 n).trans (pow_le_pow_left₀ h1 h4.le n)

theorem IsRad.congr {K : Law H} {r : ℝ} (h : IsRad L r) (h' : ∀ n, K.prob n 1 = L.prob n 1) :
    IsRad K r :=
  ⟨h.nonneg, fun n => (h' n).trans_le (h.bdd n), fun q h0 h1 => h.le q h0 fun n =>
    (h' n).symm.trans_le (h1 n)⟩

/-! ### Rational weights -/

/-- All weights are rational. -/
def Ratl (L : Law G) : Prop := ∀ s, ∃ q : ℚ, L.w s = q

/-! ### Laziness -/

/-- Stay with probability `p`. -/
noncomputable def slow (L : Law G) (p : ℝ) (h0 : 0 < p) (h1 : p < 1) : Law G where
  ι := Option L.ι
  w o := o.elim p fun s => (1 - p) * L.w s
  g o := o.elim 1 L.g
  w_pos o := by
    cases o with
    | none => exact h0
    | some s => exact mul_pos (sub_pos.2 h1) (L.w_pos s)
  w_sum := by
    rw [Fintype.sum_option]
    simp only [Option.elim]
    rw [← mul_sum, L.w_sum]; ring

section Slow

variable {p : ℝ} (h0 : 0 < p) (h1 : p < 1)

theorem slow_T (L : Law G) (f : G → ℝ) : (slow L p h0 h1).T f = p • f + (1 - p) • L.T f := by
  funext x
  have h : (slow L p h0 h1).T f x =
      p * f ((1 : G)⁻¹ * x) + ∑ s, (1 - p) * L.w s * f ((L.g s)⁻¹ * x) :=
    Fintype.sum_option fun o : Option L.ι =>
      (slow L p h0 h1).w o * f (((slow L p h0 h1).g o)⁻¹ * x)
  rw [h, inv_one, one_mul]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Law.T, mul_sum]
  congr 1
  exact sum_congr rfl fun s _ => by ring

theorem slow_symm (hL : L.Symm) : (slow L p h0 h1).Symm := by
  obtain ⟨e, he⟩ := hL
  refine ⟨Equiv.optionCongr e, fun o => ?_⟩
  cases o with
  | none => exact ⟨rfl, inv_one.symm⟩
  | some s =>
    refine ⟨?_, (he s).2⟩
    show (1 - p) * L.w (e s) = (1 - p) * L.w s
    rw [(he s).1]

theorem slow_ratl {q : ℚ} (hq : p = q) (hL : Ratl L) : Ratl (slow L p h0 h1) := by
  intro o
  cases o with
  | none => exact ⟨q, hq⟩
  | some s =>
    obtain ⟨t, ht⟩ := hL s
    refine ⟨(1 - q) * t, ?_⟩
    show (1 - p) * L.w s = _
    rw [ht, hq]; push_cast; ring

theorem slow_isRad (hL : L.Symm) {r : ℝ} (hr : IsRad L r) :
    IsRad (slow L p h0 h1) ((1 - p) * r + p) := by
  have h2 : 0 < 1 - p := sub_pos.2 h1
  have hT : ∀ f : G → ℝ, Fin0 f →
      ip ((slow L p h0 h1).T f) f = p * ip f f + (1 - p) * ip (L.T f) f := by
    intro f hf
    rw [slow_T, ip_add_left (hf.smul _) ((hf.T L).smul _), ip_smul_left, ip_smul_left]
  have h3 : 0 ≤ (1 - p) * r + p := add_nonneg (mul_nonneg h2.le hr.nonneg) h0.le
  refine ⟨h3, bdd_of_form (fun f hf => ?_) (slow_symm h0 h1 hL) h3, fun q hq hb => ?_⟩
  · rw [hT f hf]
    have h4 := mul_le_mul_of_nonneg_left (hr.bdd.form hL hr.nonneg hf) h2.le
    linarith
  · have h4 : ∀ f : G → ℝ, Fin0 f → ip (L.T f) f ≤ (q - p) / (1 - p) * ip f f := by
      intro f hf
      have h5 := hb.form (slow_symm h0 h1 hL) hq hf
      rw [hT f hf] at h5
      rw [div_mul_eq_mul_div, le_div_iff₀ h2]
      linarith
    have h6 : 0 ≤ (q - p) / (1 - p) := by
      have h7 := h4 dirac Fin0.dirac
      rw [ip_dirac, dirac_one, mul_one, ip_comm, ip_dirac] at h7
      exact (L.T_nonneg dirac_nonneg 1).trans h7
    have h8 := hr.le _ h6 (bdd_of_form h4 hL h6)
    rw [le_div_iff₀ h2] at h8
    linarith

end Slow

/-! ### Powers -/

/-- Independent copies of a walk: the return probabilities are raised to a power. -/
theorem exists_pow {G : Type} [Group G] (L : Law G) (hL : L.Symm) (hq : Ratl L) (j : ℕ) :
    ∃ (H : Type) (_ : Group H) (K : Law H), K.Symm ∧ Ratl K ∧
      ∀ n, K.prob n 1 = L.prob n 1 ^ (j + 1) := by
  induction j with
  | zero => exact ⟨G, _, L, hL, hq, fun n => by rw [zero_add, pow_one]⟩
  | succ j ih =>
    obtain ⟨H, _, K, h1, h2, h3⟩ := ih
    refine ⟨H × G, inferInstance, K.prod L, h1.prod hL, ?_, fun n => ?_⟩
    · rintro ⟨s, t⟩
      obtain ⟨a, ha⟩ := h2 s
      obtain ⟨b, hb⟩ := hq t
      refine ⟨a * b, ?_⟩
      show K.w s * L.w t = _
      rw [ha, hb]; push_cast; ring
    · have h4 : (K.prod L).prob n (1, 1) = K.prob n 1 * L.prob n 1 := Law.prob_prod K L n 1 1
      rw [pow_succ, ← h3]; exact h4

/-- The radius is raised to the same power. -/
theorem IsRad.pow {K : Law H} {r : ℝ} (hr : IsRad L r) {j : ℕ} (hj : j ≠ 0)
    (h : ∀ n, K.prob n 1 = L.prob n 1 ^ j) : IsRad K (r ^ j) := by
  refine ⟨pow_nonneg hr.nonneg j, fun n => ?_, fun q hq hb => ?_⟩
  · rw [h, ← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (L.prob_nonneg n 1) (hr.bdd n) j
  · have h1 : (q ^ ((j : ℝ)⁻¹)) ^ j = q := Real.rpow_inv_natCast_pow hq hj
    have h2 : 0 ≤ q ^ ((j : ℝ)⁻¹) := Real.rpow_nonneg hq _
    have h3 : r ≤ q ^ ((j : ℝ)⁻¹) := by
      refine hr.le _ h2 fun n => le_of_pow_le_pow_left₀ hj (pow_nonneg h2 n) ?_
      rw [← h, ← pow_mul, mul_comm n j, pow_mul, h1]
      exact hb n
    calc r ^ j ≤ (q ^ ((j : ℝ)⁻¹)) ^ j := pow_le_pow_left₀ hr.nonneg h3 j
      _ = q := h1

/-! ### Other places than `1` -/

theorem prob_add_inv (hL : L.Symm) (m n : ℕ) (h : G) :
    L.prob (m + n) h⁻¹ = ip (L.prob m) (rshift h (L.prob n)) := by
  induction m generalizing n with
  | zero => rw [L.prob_zero, ip_dirac, Nat.zero_add, rshift, one_mul]
  | succ m ih =>
    rw [L.prob_succ, hL.ip_T (Fin0.prob L m) ((Fin0.prob L n).rshift h), Law.T_rshift,
      ← L.prob_succ, ← ih]
    congr 1; omega

/-- At even times the walk is nowhere more likely than at `1`. -/
theorem prob_even_le (hL : L.Symm) (n : ℕ) (x : G) : L.prob (2 * n) x ≤ L.prob (2 * n) 1 := by
  have h1 := two_ip_le (Fin0.prob L n) ((Fin0.prob L n).rshift x⁻¹)
  rw [← prob_add_inv hL, ip_rshift_rshift, hL.ip_prob, inv_inv, ← two_mul] at h1
  linarith

theorem prob_odd_le (hL : L.Symm) (n : ℕ) (x : G) :
    2 * L.prob (2 * n + 1) x ≤ L.prob (2 * n) 1 + L.prob (2 * n + 2) 1 := by
  have h1 := two_ip_le (Fin0.prob L n) ((Fin0.prob L (n + 1)).rshift x⁻¹)
  rw [← prob_add_inv hL, ip_rshift_rshift, hL.ip_prob, hL.ip_prob, inv_inv] at h1
  have h2 : n + (n + 1) = 2 * n + 1 := by omega
  have h3 : n + n = 2 * n := by omega
  have h4 : n + 1 + (n + 1) = 2 * n + 2 := by omega
  rwa [h2, h3, h4] at h1

end EverySpectralRadius
