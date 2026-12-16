/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LocallyIndicableNonsofic.Lamps.Control
public import Mathlib

/-!
# Powers of an average

Let `T` be a symmetric map with `0 ≤ T ≤ 1`, for example an average of maps `(1 + R) / 2` with isometries `R`.

* `sq_le_inner`: `|T ^ q v| ^ 2 ≤ ⟨T ^ q v, v⟩`;
* `pow_gap`: high powers of `T` nearly absorb `T`;
* `halves`: the average of the maps `(1 + R k) / 2`, for finitely many `R k`.
-/

@[expose] public section

namespace LocallyIndicableNonsofic.Hotel

open scoped InnerProductSpace

noncomputable section

variable {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Powers of a symmetric map between `0` and `1` -/

section Power

variable {P : Module.End ℝ H}

theorem pow_symm (hs : ∀ u v, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ) (q : ℕ) (u v : H) :
    ⟪(P ^ q) u, v⟫_ℝ = ⟪u, (P ^ q) v⟫_ℝ := by
  induction q generalizing u with
  | zero => rw [pow_zero]; rfl
  | succ q ih =>
    rw [pow_succ, Module.End.mul_apply, ih, hs, ← Module.End.mul_apply, ← pow_succ', pow_succ]

/-- The numbers `c n = ⟨P ^ n v, v⟩` decrease, and their steps decrease. -/
theorem pow_steps (hs : ∀ u v, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ) (h0 : ∀ v, 0 ≤ ⟪P v, v⟫_ℝ)
    (h1 : ∀ v, 0 ≤ ⟪v, v - P v⟫_ℝ) (v : H) : ∃ c : ℕ → ℝ,
      (∀ a b n, a + b = n → ⟪(P ^ a) v, (P ^ b) v⟫_ℝ = c n) ∧ Antitone c ∧
        Antitone (fun n => c n - c (n + 1)) ∧ ∀ n, 0 ≤ c (2 * n + 1) := by
  have hP : ∀ n, (P ^ (n + 1)) v = P ((P ^ n) v) := fun n => by rw [pow_succ', Module.End.mul_apply]
  have e : ∀ a b n, a + b = n → ⟪(P ^ a) v, (P ^ b) v⟫_ℝ = ⟪(P ^ n) v, v⟫_ℝ := by
    intro a b n h
    rw [← h, add_comm a b, pow_add, Module.End.mul_apply, pow_symm hs b]
  have hstep : ∀ n, ⟪(P ^ (n + 1)) v, v⟫_ℝ - ⟪(P ^ (n + 1 + 1)) v, v⟫_ℝ
      ≤ ⟪(P ^ n) v, v⟫_ℝ - ⟪(P ^ (n + 1)) v, v⟫_ℝ := by
    intro n
    obtain ⟨i, rfl | rfl⟩ := n.even_or_odd'
    · have h := real_inner_self_nonneg (x := (P ^ i) v - (P ^ (i + 1)) v)
      rw [inner_sub_left, inner_sub_right, inner_sub_right, e i i (2 * i) (by omega),
        e i (i + 1) (2 * i + 1) (by omega), e (i + 1) i (2 * i + 1) (by omega),
        e (i + 1) (i + 1) (2 * i + 1 + 1) (by omega)] at h
      linarith
    · have h := h0 ((P ^ i) v - (P ^ (i + 1)) v)
      rw [map_sub, ← hP i, ← hP (i + 1), inner_sub_left, inner_sub_right, inner_sub_right,
        e (i + 1) i (2 * i + 1) (by omega), e (i + 1) (i + 1) (2 * i + 1 + 1) (by omega),
        e (i + 1 + 1) i (2 * i + 1 + 1) (by omega),
        e (i + 1 + 1) (i + 1) (2 * i + 1 + 1 + 1) (by omega)] at h
      linarith
  have hanti : Antitone fun n => ⟪(P ^ n) v, v⟫_ℝ - ⟪(P ^ (n + 1)) v, v⟫_ℝ :=
    antitone_nat_of_succ_le hstep
  have hpos : ∀ n, 0 ≤ ⟪(P ^ n) v, v⟫_ℝ - ⟪(P ^ (n + 1)) v, v⟫_ℝ := by
    intro n
    have h := h1 ((P ^ n) v)
    rw [← hP n, inner_sub_right, e n n (2 * n) (by omega), e n (n + 1) (2 * n + 1) (by omega)] at h
    exact h.trans (hanti (by omega : n ≤ 2 * n))
  refine ⟨fun n => ⟪(P ^ n) v, v⟫_ℝ, e, antitone_nat_of_succ_le fun n => ?_, hanti, fun n => ?_⟩
  · show ⟪(P ^ (n + 1)) v, v⟫_ℝ ≤ ⟪(P ^ n) v, v⟫_ℝ
    linarith [hpos n]
  · have h := h0 ((P ^ n) v)
    rwa [← hP n, e (n + 1) n (2 * n + 1) (by omega)] at h

theorem sq_le_inner (hs : ∀ u v, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ) (h0 : ∀ v, 0 ≤ ⟪P v, v⟫_ℝ)
    (h1 : ∀ v, 0 ≤ ⟪v, v - P v⟫_ℝ) (q : ℕ) (v : H) : ‖(P ^ q) v‖ ^ 2 ≤ ⟪(P ^ q) v, v⟫_ℝ := by
  obtain ⟨c, hc, ha, -, -⟩ := pow_steps hs h0 h1 v
  have h2 := hc q 0 q (by omega)
  rw [pow_zero, Module.End.one_apply] at h2
  rw [← real_inner_self_eq_norm_sq, hc q q (2 * q) (by omega), h2]
  exact ha (by omega)

theorem pow_gap (hs : ∀ u v, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ) (h0 : ∀ v, 0 ≤ ⟪P v, v⟫_ℝ)
    (h1 : ∀ v, 0 ≤ ⟪v, v - P v⟫_ℝ) (q : ℕ) (v : H) :
    (2 * q + 1) * ⟪(P ^ q) v, (P ^ q) v - P ((P ^ q) v)⟫_ℝ ≤ ‖v‖ ^ 2 := by
  obtain ⟨c, hc, -, hd, hp⟩ := pow_steps hs h0 h1 v
  have h2 := hc 0 0 0 rfl
  rw [pow_zero, Module.End.one_apply, real_inner_self_eq_norm_sq] at h2
  have h3 : P ((P ^ q) v) = (P ^ (q + 1)) v := by rw [pow_succ', Module.End.mul_apply]
  rw [h3, inner_sub_right, hc q q (2 * q) (by omega), hc q (q + 1) (2 * q + 1) (by omega), h2]
  have h4 : ((2 * q + 1 : ℕ) : ℝ) * (c (2 * q) - c (2 * q + 1))
      ≤ ∑ n ∈ Finset.range (2 * q + 1), (c n - c (n + 1)) := by
    calc ((2 * q + 1 : ℕ) : ℝ) * (c (2 * q) - c (2 * q + 1))
        = ∑ _n ∈ Finset.range (2 * q + 1), (c (2 * q) - c (2 * q + 1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun n hn => hd (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  rw [Finset.sum_range_sub'] at h4
  push_cast at h4
  linarith [hp q]

end Power

/-! ### The average of the halves -/

variable {κ : Type} [Fintype κ]

/-- The average of the maps `(1 + r) / 2`. -/
def halves (R : κ → Module.End ℝ H) : Module.End ℝ H := uavg fun k => (1 / 2 : ℝ) • (1 + R k)

theorem halves_apply (R : κ → Module.End ℝ H) (v : H) :
    halves R v = uavg fun k => (1 / 2 : ℝ) • (v + R k v) := by
  rw [halves, uavg_apply]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply]

variable {R : κ → Module.End ℝ H}

variable [Nonempty κ]

theorem sub_halves (v : H) : v - halves R v = uavg fun k => (1 / 2 : ℝ) • (v - R k v) := by
  calc v - halves R v = (uavg fun _ : κ => v) - uavg fun k => (1 / 2 : ℝ) • (v + R k v) := by
        rw [uavg_const, halves_apply]
    _ = _ := by
        rw [uavg_sub]
        congr 1
        funext k
        module

end

end LocallyIndicableNonsofic.Hotel
