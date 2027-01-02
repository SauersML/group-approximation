/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Poly
public import FiniteRangeExclusion.Tasep.TasepKernel

/-!
# The biorthogonal polynomials

`Φ m l = R^(-1) (P m l)`, where `R h (v) = ∑_s pois t s · h (v+s)`, is biorthogonal to
`Ψ m l (v) = F (l - m) t (v - y l)`.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix
open scoped Nat

namespace FiniteRangeExclusion.Tasep

/-- The expectation of `p (v + N)` with `N` Poisson of mean `t`; for `t < 0` its inverse. -/
noncomputable def Rop (t : ℝ) (p : ℤ → ℝ) (v : ℤ) : ℝ := ∑' s : ℕ, pois t s * p (v + s)

theorem pois_natCast (t : ℝ) (s : ℕ) : pois t s = Real.exp (-t) * (t ^ s / s !) := by
  rw [pois, if_pos (Int.natCast_nonneg s), Int.toNat_natCast, mul_div_assoc]

/-- A majorant for the terms of `Rop`. -/
theorem summable_growth_majorant (T : ℝ) (r : ℕ) :
    Summable fun s : ℕ => |T| ^ s / (s ! : ℝ) * ((s : ℝ) + 1) ^ r := by
  refine Summable.of_nonneg_of_le (fun s => by positivity) (fun s => ?_)
    (Real.summable_pow_div_factorial (|T| * 2 ^ r))
  have h : ((s : ℝ) + 1) ^ r ≤ (2 ^ r) ^ s := by
    have h1 : (s : ℝ) + 1 ≤ 2 ^ s := by exact_mod_cast Nat.lt_two_pow_self
    calc ((s : ℝ) + 1) ^ r ≤ (2 ^ s) ^ r := pow_le_pow_left₀ (by positivity) h1 r
      _ = (2 ^ r) ^ s := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [mul_pow, div_mul_eq_mul_div]
  gcongr

theorem abs_pois_mul_le {p : ℤ → ℝ} {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ v : ℤ, |p v| ≤ C * (|(v : ℝ)| + 1) ^ m) (t : ℝ) (v : ℤ) (s : ℕ) :
    |pois t s * p (v + s)| ≤ Real.exp (-t) * C * (|(v : ℝ)| + 1) ^ m
      * (|t| ^ s / (s ! : ℝ) * ((s : ℝ) + 1) ^ m) := by
  have h1 : |((v + s : ℤ) : ℝ)| + 1 ≤ (|(v : ℝ)| + 1) * ((s : ℝ) + 1) := by
    have h2 : |((v + s : ℤ) : ℝ)| ≤ |(v : ℝ)| + s := by
      push_cast
      refine (abs_add_le _ _).trans ?_
      rw [Nat.abs_cast]
    nlinarith [abs_nonneg (v : ℝ), (Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have h3 : |p (v + s)| ≤ C * ((|(v : ℝ)| + 1) ^ m * ((s : ℝ) + 1) ^ m) := by
    refine (hp _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 m
  rw [abs_mul, pois_natCast, abs_mul, Real.abs_exp, abs_div, abs_pow, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
  ring

theorem summable_Rop {p : ℤ → ℝ} {m : ℕ} (hp : PolyDeg m p) (t : ℝ) (v : ℤ) :
    Summable fun s : ℕ => pois t s * p (v + s) := by
  obtain ⟨C, hC, h⟩ := hp.abs_le
  refine Summable.of_norm_bounded ((summable_growth_majorant t m).mul_left
    (Real.exp (-t) * C * (|(v : ℝ)| + 1) ^ m)) fun s => ?_
  exact abs_pois_mul_le hC h t v s

theorem PolyDeg.nabla {m : ℕ} {p : ℤ → ℝ} (hp : PolyDeg m p) : PolyDeg m (nabla p) := by
  unfold PolyDeg at *
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hp, nabla_zero]

theorem nabla_Rop {m : ℕ} {p : ℤ → ℝ} (hp : PolyDeg m p) (t : ℝ) :
    nabla (Rop t p) = Rop t (nabla p) := by
  funext v
  rw [nabla_apply]
  unfold Rop
  rw [← (summable_Rop hp t v).tsum_sub (summable_Rop hp t (v - 1))]
  refine tsum_congr fun s => ?_
  rw [nabla_apply, mul_sub, sub_add_eq_add_sub]

theorem nabla_iterate_Rop {m : ℕ} {p : ℤ → ℝ} (hp : PolyDeg m p) (t : ℝ) (k : ℕ) :
    nabla^[k] (Rop t p) = Rop t (nabla^[k] p) ∧ PolyDeg m (nabla^[k] p) := by
  induction k with
  | zero => exact ⟨rfl, hp⟩
  | succ k ih =>
    simp only [Function.iterate_succ', Function.comp_apply]
    exact ⟨by rw [ih.1, nabla_Rop ih.2], ih.2.nabla⟩

theorem Rop_zero (t : ℝ) : Rop t 0 = 0 := by
  funext v
  simp [Rop]

theorem PolyDeg.Rop {m : ℕ} {p : ℤ → ℝ} (hp : PolyDeg m p) (t : ℝ) : PolyDeg m (Rop t p) := by
  unfold PolyDeg
  rw [(nabla_iterate_Rop hp t (m + 1)).1, show Tasep.nabla^[m + 1] p = 0 from hp, Rop_zero]

/-- `Rop t` undoes `Rop (-t)`. -/
theorem Rop_Rop_neg {m : ℕ} {p : ℤ → ℝ} (hp : PolyDeg m p) (t : ℝ) :
    Rop t (Rop (-t) p) = p := by
  funext v
  set G : ℕ × ℕ → ℝ := fun q => pois t q.1 * (pois (-t) q.2 * p (v + q.1 + q.2)) with hG
  obtain ⟨C, hC, h⟩ := hp.abs_le
  have hsum : Summable G := by
    have h1 := summable_growth_majorant t m
    have h2 := summable_growth_majorant (-t) m
    refine Summable.of_norm_bounded
      ((h1.mul_of_nonneg h2 (fun _ => by positivity) fun _ => by positivity).mul_left
        (Real.exp (-t) * Real.exp (- -t) * C * (|(v : ℝ)| + 1) ^ m)) fun q => ?_
    have h3 := abs_pois_mul_le hC h (-t) (v + q.1) q.2
    have h4 : |((v + q.1 : ℤ) : ℝ)| + 1 ≤ (|(v : ℝ)| + 1) * ((q.1 : ℝ) + 1) := by
      have h5 : |((v + q.1 : ℤ) : ℝ)| ≤ |(v : ℝ)| + q.1 := by
        push_cast
        refine (abs_add_le _ _).trans ?_
        rw [Nat.abs_cast]
      nlinarith [abs_nonneg (v : ℝ), (Nat.cast_nonneg q.1 : (0 : ℝ) ≤ q.1)]
    have h6 : |pois (-t) q.2 * p (v + q.1 + q.2)| ≤ Real.exp (- -t) * C
        * ((|(v : ℝ)| + 1) ^ m * ((q.1 : ℝ) + 1) ^ m)
        * (|-t| ^ q.2 / (q.2 ! : ℝ) * ((q.2 : ℝ) + 1) ^ m) := by
      refine h3.trans ?_
      rw [← mul_pow]
      gcongr
    have h7 : |pois t q.1| = Real.exp (-t) * (|t| ^ q.1 / (q.1 ! : ℝ)) := by
      rw [pois_natCast, abs_mul, Real.abs_exp, abs_div, abs_pow, Nat.abs_cast]
    rw [hG, Real.norm_eq_abs, abs_mul, h7]
    refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq ?_
    ring
  have e1 : Rop t (Rop (-t) p) v = ∑' q, G q := by
    rw [hsum.tsum_prod]
    refine tsum_congr fun s => ?_
    simp only [hG, Rop]
    rw [tsum_mul_left]
  have e2 : ∑' q, G q = p v := by
    rw [← (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq G]
    refine (((HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).summable_iff.2
      hsum).tsum_sigma).trans ?_
    rw [tsum_eq_single 0]
    · change ∑' q : antidiagonal 0, G q = p v
      rw [tsum_fintype, sum_coe_sort (antidiagonal 0) fun q => G q]
      simp [hG, pois]
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    · intro n hn
      change ∑' q : antidiagonal n, G q = 0
      rw [tsum_fintype, sum_coe_sort (antidiagonal n) fun q => G q]
      have h1 : ∀ q ∈ antidiagonal n, G q
          = (t ^ q.1 * (-t) ^ q.2 * (n.choose q.1 : ℝ)) * (p (v + n) / (n ! : ℝ)) := by
        intro q hq
        have hq' := mem_antidiagonal.1 hq
        have hc : (n.choose q.1 : ℝ) * (q.1 ! : ℝ) * (q.2 ! : ℝ) = (n ! : ℝ) := by
          have := Nat.add_choose_mul_factorial_mul_factorial q.1 q.2
          rw [← Nat.choose_symm_add, hq'] at this
          exact_mod_cast this
        have e3 : v + q.1 + q.2 = v + n := by
          rw [← hq']
          push_cast
          ring
        have hf1 : (q.1 ! : ℝ) ≠ 0 := by exact_mod_cast q.1.factorial_ne_zero
        have hf2 : (q.2 ! : ℝ) ≠ 0 := by exact_mod_cast q.2.factorial_ne_zero
        have hfn : (n ! : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
        have hexp : Real.exp (-t) * Real.exp (- -t) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        simp only [hG, pois_natCast, e3]
        have e4 : Real.exp (-t) * (t ^ q.1 / (q.1 ! : ℝ))
            * (Real.exp (- -t) * ((-t) ^ q.2 / (q.2 ! : ℝ)) * p (v + n))
            = (Real.exp (-t) * Real.exp (- -t)) * (t ^ q.1 * (-t) ^ q.2)
              * (p (v + n) / ((q.1 ! : ℝ) * (q.2 ! : ℝ))) := by
          ring
        have hch : (n.choose q.1 : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos (by omega : q.1 ≤ n)).ne'
        rw [e4, hexp, one_mul, ← hc]
        field_simp
      rw [sum_congr rfl h1, ← sum_mul]
      have h2 : ∑ q ∈ antidiagonal n, t ^ q.1 * (-t) ^ q.2 * (n.choose q.1 : ℝ) = 0 := by
        rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← add_pow, add_neg_cancel, zero_pow hn]
      rw [h2, zero_mul]
  rw [e1, e2]

/-- Summation by parts: `k` differences move from the Poisson weights to `Φ`. -/
theorem tsum_F_mul_poly (t : ℝ) (M c : ℤ) {m : ℕ} : ∀ (k : ℕ) (p : ℤ → ℝ), PolyDeg m p →
    M + k ≤ c → ∑' z : ℕ, F (-(k : ℤ)) t (M + z - c) * p (M + z)
      = ∑' z : ℕ, F 0 t (M + z - c) * nabla^[k] p (M + z) := by
  intro k
  induction k with
  | zero => intro p _ _; rfl
  | succ k ih =>
    intro p hp hc
    have hpoly : ∀ (q : ℤ → ℝ), PolyDeg m q → PolyBound fun z : ℕ => q (M + z) := by
      intro q hq
      obtain ⟨C, hC, h⟩ := hq.abs_le
      refine ⟨C * (|(M : ℝ)| + 1) ^ m, m, fun z => (h _).trans ?_⟩
      rw [mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hC
      have h2 : |((M + z : ℤ) : ℝ)| ≤ |(M : ℝ)| + z := by
        push_cast
        refine (abs_add_le _ _).trans ?_
        rw [Nat.abs_cast]
      nlinarith [abs_nonneg (M : ℝ), (Nat.cast_nonneg z : (0 : ℝ) ≤ z)]
    have hr : ∀ (j : ℤ) (d : ℤ), Rapid fun z : ℕ => F j t (d + z) := fun j d => rapid_F j t d
    have hS : ∀ (j d : ℤ) (q : ℤ → ℝ), PolyDeg m q →
        Summable fun z : ℕ => F j t (d + z) * q (M + z) := fun j d q hq =>
      (((hpoly q hq).summable_mul (hr j d)).of_abs).congr fun z => mul_comm _ _
    have e0 : ∀ z : ℕ, M + z - c = M - c + z := fun z => by ring
    have hA := hS (-(k : ℤ)) (M - c) p hp
    have hB := hS (-(k : ℤ)) (M - c + 1) p hp
    have hC := hS (-(k : ℤ)) (M - c) (fun v => p (v - 1)) (by
      have : (fun v => p (v - 1)) = p - nabla p := by
        funext v
        simp [nabla_apply]
      rw [this]
      unfold PolyDeg at *
      have hn : nabla^[m + 1] (nabla p) = 0 := by
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hp, nabla_zero]
      rw [nabla_iterate_sub, hp, hn, sub_zero])
    have hpn : PolyDeg m (nabla p) := PolyDeg.nabla hp
    have hstep : ∀ z : ℕ, F (-((k + 1 : ℕ) : ℤ)) t (M + z - c) * p (M + z)
        = F (-(k : ℤ)) t (M - c + z) * p (M + z)
          - F (-(k : ℤ)) t (M - c + 1 + z) * p (M + z) := by
      intro z
      have e1 : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by
        push_cast
        ring
      have e2 : M - c + 1 + (z : ℤ) = M - c + z + 1 := by ring
      rw [e0, e1, ← F_sub_F, e2, sub_mul]
    have hshift : ∑' z : ℕ, F (-(k : ℤ)) t (M - c + 1 + z) * p (M + z)
        = ∑' z : ℕ, F (-(k : ℤ)) t (M - c + z) * p (M + z - 1) := by
      rw [hC.tsum_eq_zero_add]
      have h0 : F (-(k : ℤ)) t (M - c + ((0 : ℕ) : ℤ)) = 0 :=
        F_eq_zero_of_lt (by omega) t (by push_cast at hc ⊢; omega)
      rw [h0, zero_mul, zero_add]
      refine tsum_congr fun z => ?_
      congr 2
      · push_cast
        ring
      · push_cast
        ring
    rw [tsum_congr hstep, hA.tsum_sub hB, hshift, ← hA.tsum_sub hC, Function.iterate_succ_apply,
      ← ih (nabla p) hpn (by push_cast at hc ⊢; omega)]
    refine tsum_congr fun z => ?_
    rw [e0, nabla_apply, mul_sub]

theorem tsum_pois_mul (t : ℝ) (M c : ℤ) (hc : M ≤ c) (h : ℤ → ℝ) :
    ∑' z : ℕ, F 0 t (M + z - c) * h (M + z) = Rop t h c := by
  set d : ℕ := (c - M).toNat with hd
  have hcd : c = M + d := by omega
  have hsupp : Function.support (fun z : ℕ => F 0 t (M + z - c) * h (M + z))
      ⊆ Set.range fun s : ℕ => d + s := by
    intro z hz
    by_cases hzd : d ≤ z
    · exact ⟨z - d, by simp only; omega⟩
    · refine absurd ?_ hz
      have : F 0 t (M + z - c) = 0 := by
        change pois t _ = 0
        rw [pois, if_neg (by omega)]
      change F 0 t (M + z - c) * h (M + z) = 0
      rw [this, zero_mul]
  rw [← (add_right_injective d).tsum_eq hsupp]
  refine tsum_congr fun s => ?_
  have e1 : M + ((d + s : ℕ) : ℤ) - c = s := by
    push_cast
    omega
  have e2 : M + ((d + s : ℕ) : ℤ) = c + s := by
    push_cast
    omega
  rw [e1, e2]
  rfl

/-- The biorthogonal polynomials. -/
noncomputable def Phi (y : ℕ → ℤ) (t : ℝ) (m l : ℕ) : ℤ → ℝ := Rop (-t) (Ppoly y m l)

theorem polyDeg_Phi (y : ℕ → ℤ) (t : ℝ) (m l : ℕ) : PolyDeg m (Phi y t m l) :=
  (polyDeg_Ppoly y m l).Rop _

/-- **Biorthogonality.** -/
theorem biorth (y : ℕ → ℤ) (t : ℝ) (M : ℤ) {m l l' : ℕ} (hl : l ≤ m) (hl' : l' ≤ m)
    (hy : M + (m - l' : ℕ) ≤ y l') :
    ∑' z : ℕ, F ((l' : ℤ) - m) t (M + z - y l') * Phi y t m l (M + z)
      = if l' = l then 1 else 0 := by
  have e : (l' : ℤ) - m = -((m - l' : ℕ) : ℤ) := by omega
  rw [e, tsum_F_mul_poly t M (y l') (m - l') _ (polyDeg_Phi y t m l) hy,
    tsum_pois_mul t M (y l') (by omega),
    ← (nabla_iterate_Rop ((polyDeg_Phi y t m l)) t (m - l')).1, Phi,
    Rop_Rop_neg (polyDeg_Ppoly y m l), nabla_Ppoly y hl hl']

end FiniteRangeExclusion.Tasep
