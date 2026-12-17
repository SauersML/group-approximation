import GroupApproximation.Growth.Loops.WindowForm
import GroupApproximation.Growth.Window.Squeeze
import Mathlib.Tactic.Module

/-!
# Exclusion processes of finite range, mixed with the strong move

Let `p` be a jump law of finite range with positive drift, and let `R` be the exclusion process with
this law, run at drift one, as an operator on the functions of the heights on a ring (`exclusionOp`).
By `Loops.exists_window` it is `grow` plus a balanced perturbation, summed over all windows.

`mixed_squeezed`: for small `k ≥ 0` the quantity `J` for the rule `(1 - k) (grow + B) + k R` lies
between its values for the rules `grow + (1 - k ± C k) B`, where `B` is the sum of the strong moves in
all windows.  The constants do not depend on the size of the ring.

This is a step towards the Kardar-Parisi-Zhang limit for these processes.  That theorem was stated by
J. Quastel and S. Sarkar, *Convergence of exclusion processes and the KPZ equation to the KPZ fixed
point* (this part was withdrawn in May 2025).

According to Lingfu Zhang's account in a public project history (`HISTORY.md` in
`nitromannitol/KPZ-universality-history`, added on 15 December 2026), Zongrui Yang sent a draft on 4
November that aimed to repair the comparison, a 61-page note is dated 16 November, and Zhang had the
fixed-time theorem formalized in Lean by 13 December, assuming the convergence of TASEP.  We found none
of these texts in public, so we could not compare.  The theorem is neither stated nor proved here.
-/

set_option autoImplicit false

open Finset Matrix

namespace GroupApproximation.Growth.Window

open Sign (Op J)

variable {N m : ℕ}

open Classical in
/-- A function of the heights, extended by zero to all integer functions on the ring. -/
noncomputable def extend (G : RingHeight N → ℝ) (h : ZMod N → ℤ) : ℝ :=
  if e : Loops.IsHeight h then G ⟨h, e⟩ else 0

theorem extend_val (G : RingHeight N → ℝ) (h : RingHeight N) : extend G h.1 = G h :=
  dif_pos h.2

theorem extend_add (F G : RingHeight N → ℝ) (h : ZMod N → ℤ) :
    extend (F + G) h = extend F h + extend G h := by
  by_cases e : Loops.IsHeight h
  · exact (extend_val (F + G) ⟨h, e⟩).trans
      (congrArg₂ (· + ·) (extend_val F ⟨h, e⟩) (extend_val G ⟨h, e⟩)).symm
  · have h0 : ∀ G : RingHeight N → ℝ, extend G h = 0 := fun G ↦ dif_neg e
    rw [h0, h0, h0, add_zero]

theorem extend_smul (c : ℝ) (G : RingHeight N → ℝ) (h : ZMod N → ℤ) :
    extend (c • G) h = c * extend G h := by
  by_cases e : Loops.IsHeight h
  · exact (extend_val (c • G) ⟨h, e⟩).trans (congrArg (c * ·) (extend_val G ⟨h, e⟩)).symm
  · have h0 : ∀ G : RingHeight N → ℝ, extend G h = 0 := fun G ↦ dif_neg e
    rw [h0, h0, mul_zero]

theorem jump_extend_add (i : ZMod N) (v : ℤ) (F G : RingHeight N → ℝ) (h : ZMod N → ℤ) :
    Loops.jump i v (extend (F + G)) h =
      Loops.jump i v (extend F) h + Loops.jump i v (extend G) h := by
  unfold Loops.jump
  split_ifs
  · rw [extend_add, extend_add]
    ring
  · exact (add_zero 0).symm

theorem jump_extend_smul (i : ZMod N) (v : ℤ) (c : ℝ) (G : RingHeight N → ℝ) (h : ZMod N → ℤ) :
    Loops.jump i v (extend (c • G)) h = c * Loops.jump i v (extend G) h := by
  unfold Loops.jump
  split_ifs
  · rw [extend_smul, extend_smul]
    ring
  · exact (mul_zero c).symm

/-- The exclusion process with jump law `q`, as an operator on the functions of the heights. -/
noncomputable def exclusionOp (N : ℕ) [NeZero N] (q : ℤ →₀ ℝ) : Op (RingHeight N) where
  toFun G h := Loops.exclusion q (extend G) h.1
  map_add' F G := by
    funext h
    change ∑ i, ∑ v ∈ q.support, q v * Loops.jump i v (extend (F + G)) h.1 =
      ∑ i, ∑ v ∈ q.support, q v * Loops.jump i v (extend F) h.1 +
        ∑ i, ∑ v ∈ q.support, q v * Loops.jump i v (extend G) h.1
    simp only [jump_extend_add, mul_add, Finset.sum_add_distrib]
  map_smul' c G := by
    funext h
    change ∑ i, ∑ v ∈ q.support, q v * Loops.jump i v (extend (c • G)) h.1 =
      c * ∑ i, ∑ v ∈ q.support, q v * Loops.jump i v (extend G) h.1
    simp only [jump_extend_smul, Finset.mul_sum, mul_left_comm (q _) c]

variable [NeZero N]

/-- The action in a window is the one of the exclusion processes. -/
theorem act_eq_window (hN : m + 1 < N) {K : Matrix (Steps m) (Steps m) ℝ}
    (hK : ∀ s t, K s t ≠ 0 → SameEnds s t) (x : ZMod N) (G : RingHeight N → ℝ) (h : RingHeight N) :
    act K x G h = Loops.window K x (extend G) h.1 := by
  change ∑ s, K (stepsAt m x h) s * G (insertPath x s h) =
    ∑ s, K (stepsAt m x h) s * extend G (Loops.put x s h.1)
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h1 : K (stepsAt m x h) s = 0
  · rw [h1, zero_mul, zero_mul]
  · rw [← insertPath_val hN (hK _ _ h1), extend_val]

theorem jumpTo_raise_eq : jumpTo raise = Loops.jumpMatrix (0 : Fin (1 + 1)) 1 := by
  ext s t
  rw [Loops.jumpMatrix_apply]
  change (if raise s = t then (1 : ℝ) else 0) - (if s = t then 1 else 0) = _
  by_cases h : s 0 = false ∧ s 1 = true
  · have e : raise s = s ∘ Equiv.swap (0 : Fin (1 + 1)) 1 := if_pos h
    rw [if_pos h, e, if_congr (eq_comm (a := t)) rfl rfl, if_congr (eq_comm (a := t)) rfl rfl]
  · have e : raise s = s := if_neg h
    rw [if_neg h, e, sub_self]

/-- Growth is the exclusion process in which particles jump by one at rate one. -/
theorem grow_eq (hN : 2 < N) (G : RingHeight N → ℝ) (h : RingHeight N) :
    grow N G h = Loops.exclusion (Finsupp.single 1 1) (extend G) h.1 := by
  rw [grow, total_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [act_eq_window hN (jumpTo_sameEnds sameEnds_raise), jumpTo_raise_eq,
    Loops.window_jumpMatrix h.2 hN x 0 1]
  have e1 : x + (((0 : Fin (1 + 1)) : ℕ) : ZMod N) = x := by
    change x + ((0 : ℕ) : ZMod N) = x
    rw [Nat.cast_zero, add_zero]
  have e2 : (((1 : Fin (1 + 1)) : ℕ) : ℤ) - (((0 : Fin (1 + 1)) : ℕ) : ℤ) = 1 := rfl
  have e3 : (Finsupp.single (1 : ℤ) (1 : ℝ)).sum
      (fun v r ↦ r • Loops.jump x v (extend G) h.1) = Loops.jump x 1 (extend G) h.1 := by
    rw [Finsupp.sum_single_index]
    · exact one_smul ℝ _
    · exact zero_smul ℝ _
  rw [e1, e2, e3]

/-- **The exclusion process is growth plus a balanced local perturbation.** -/
theorem exists_exclusionOp_eq (p : ℤ →₀ ℝ) (hp : ∀ v, 0 ≤ p v) (hd : 0 < Loops.drift p) :
    ∃ (m : ℕ) (V : Matrix (Steps m) (Steps m) ℝ), Balanced V ∧
      ∀ (N : ℕ) [NeZero N], m + 1 < N → 2 < N →
        exclusionOp N ((Loops.drift p)⁻¹ • p) = grow N + total N V := by
  obtain ⟨m, V, ⟨h1, h2, h3⟩, h4⟩ := Loops.exists_window p hp hd
  have hV : Balanced V := by
    refine ⟨fun s t h ↦ ?_, h2, h3⟩
    by_contra h5
    refine h (h1 s t fun h6 ↦ h5 ?_)
    rw [rise_eq_height, rise_eq_height] at h6
    exact h6
  refine ⟨m, V, hV, ?_⟩
  intro N _ hN hN'
  refine LinearMap.ext fun G ↦ funext fun h ↦ ?_
  change Loops.exclusion ((Loops.drift p)⁻¹ • p) (extend G) h.1 = grow N G h + total N V G h
  rw [h4 N hN ℝ (extend G) h.1 h.2, grow_eq hN', total_apply]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ (act_eq_window hN hV.sameEnds x G h).symm

/-- The squeeze for a mixture, if the window and the matrix of the perturbation are given. -/
theorem mixed_squeezed_of {p : ℤ →₀ ℝ} {V : Matrix (Steps m) (Steps m) ℝ} (hV : Balanced V)
    (h1 : ∀ (N : ℕ) [NeZero N], m + 1 < N → 2 < N →
      exclusionOp N ((Loops.drift p)⁻¹ • p) = grow N + total N V) :
    ∃ C k₁ : ℝ, 0 < C ∧ 0 < k₁ ∧ ∀ (N : ℕ) [NeZero N], m + 1 < N → 2 < N → ∀ k : ℝ,
      0 ≤ k → k ≤ k₁ → ∀ (l : List ((RingHeight N → ℝ) × ℝ)) (G : RingHeight N → ℝ), Tests l G →
        J (fun _ ↦ 1) front (grow N + (1 - k + C * k) • total N (strong m - 1)) l G ≤
            J (fun _ ↦ 1) front ((1 - k) • (grow N + total N (strong m - 1)) +
              k • exclusionOp N ((Loops.drift p)⁻¹ • p)) l G ∧
          J (fun _ ↦ 1) front ((1 - k) • (grow N + total N (strong m - 1)) +
              k • exclusionOp N ((Loops.drift p)⁻¹ • p)) l G ≤
            J (fun _ ↦ 1) front (grow N + (1 - k - C * k) • total N (strong m - 1)) l G := by
  obtain ⟨C, k₀, hC, hk₀, h2⟩ := squeezed_holds m V hV
  have h3 : 0 < 1 + k₀ := by linarith
  have h4 : 0 < 1 + C := by linarith
  refine ⟨C, min (k₀ / (1 + k₀)) (1 / (1 + C)), hC,
    lt_min (div_pos hk₀ h3) (div_pos zero_lt_one h4), ?_⟩
  intro N _ hN hN' k hk hk' l G hl
  have h5 : k * (1 + k₀) ≤ k₀ := (le_div_iff₀ h3).1 (hk'.trans (min_le_left _ _))
  have h6 : k * (1 + C) ≤ 1 := (le_div_iff₀ h4).1 (hk'.trans (min_le_right _ _))
  have h7 := h2 N hN hN' (1 - k) k (by rw [abs_of_nonneg hk]; linarith)
    (by rw [abs_of_nonneg hk]; linarith) l G hl
  have e1 : (1 - k) • (grow N + total N (strong m - 1)) +
      k • exclusionOp N ((Loops.drift p)⁻¹ • p) = perturbed N V (1 - k) k := by
    rw [h1 N hN hN', perturbed]
    module
  have e2 : ∀ M : ℝ, perturbed N V M 0 = grow N + M • total N (strong m - 1) := fun M ↦ by
    rw [perturbed, zero_smul, add_zero]
  rw [e2, e2, abs_of_nonneg hk] at h7
  rw [e1]
  exact h7

/-- **The squeeze for a mixture of the exclusion process and the strong move.**  The rule
`(1 - k) (grow + B) + k R` lies, in the sense of `J`, between the rules `grow + (1 - k ± C k) B`. -/
theorem mixed_squeezed (p : ℤ →₀ ℝ) (hp : ∀ v, 0 ≤ p v) (hd : 0 < Loops.drift p) :
    ∃ (m : ℕ) (C k₁ : ℝ), 0 < C ∧ 0 < k₁ ∧ ∀ (N : ℕ) [NeZero N], m + 1 < N → 2 < N → ∀ k : ℝ,
      0 ≤ k → k ≤ k₁ → ∀ (l : List ((RingHeight N → ℝ) × ℝ)) (G : RingHeight N → ℝ), Tests l G →
        J (fun _ ↦ 1) front (grow N + (1 - k + C * k) • total N (strong m - 1)) l G ≤
            J (fun _ ↦ 1) front ((1 - k) • (grow N + total N (strong m - 1)) +
              k • exclusionOp N ((Loops.drift p)⁻¹ • p)) l G ∧
          J (fun _ ↦ 1) front ((1 - k) • (grow N + total N (strong m - 1)) +
              k • exclusionOp N ((Loops.drift p)⁻¹ • p)) l G ≤
            J (fun _ ↦ 1) front (grow N + (1 - k - C * k) • total N (strong m - 1)) l G := by
  obtain ⟨m, V, hV, h1⟩ := exists_exclusionOp_eq p hp hd
  exact ⟨m, mixed_squeezed_of hV h1⟩

end GroupApproximation.Growth.Window
