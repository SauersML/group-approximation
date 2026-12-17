import GroupApproximation.Growth.Sign.Edges
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Everything converges absolutely

For slopes with `|a - b| ≤ 1 / 2` the weights of the box times `exp (-|height at 0|)` are summable
(`summable_exp`): the fronts with a given height at `0` have together a weight that grows at most like
`exp (|height| / 2)`.  So every function that is `Rising` is near `isUp` (`summable_near`), and the
moves of the box send functions near `isUp` to summable ones.

The one fact about the weights that is used here is a hypothesis of the theorems: the fronts with height
`0` at the site `0` have a finite total weight.
-/

set_option autoImplicit false

open Finset

namespace GroupApproximation.Growth

theorem Front.shift_shift (u v : ℤ) (h : Front) : (h.shift u).shift v = h.shift (u + v) := by
  refine Front.ext_iff'.2 fun z ↦ ?_
  rw [Front.shift_apply, Front.shift_apply, Front.shift_apply]
  ring

theorem Front.shift_zero (h : Front) : h.shift 0 = h := by
  refine Front.ext_iff'.2 fun z ↦ ?_
  rw [Front.shift_apply, mul_zero, add_zero]

/-- A shift by `2 * u` multiplies the weight by `exp (2 * u * (b - a))`. -/
theorem boxWeight_shift (N : ℕ) (a b : ℝ) (u : ℤ) (h : Front) :
    boxWeight N a b (h.shift u) = Real.exp (2 * u * (b - a)) * boxWeight N a b h := by
  have e : Tidy N (h.shift u) ↔ Tidy N h := by
    refine forall_congr' fun x ↦ forall_congr' fun _ ↦ ?_
    rw [Front.shift_apply, Front.shift_apply]
    constructor <;> intro h1 <;> linarith
  by_cases ht : Tidy N h
  · rw [boxWeight_of_tidy a b ht, boxWeight_of_tidy a b (e.2 ht), Front.shift_apply,
      Front.shift_apply, ← mul_div_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  · unfold boxWeight
    rw [if_neg ht, if_neg fun h1 ↦ ht (e.1 h1), mul_zero]

theorem summable_exp_int : Summable fun u : ℤ ↦ Real.exp (-|(u : ℝ)|) := by
  refine Summable.of_nat_of_neg ?_ ?_
  · refine Real.summable_exp_neg_nat.congr fun n ↦ ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
  · refine Real.summable_exp_neg_nat.congr fun n ↦ ?_
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]

/-- **The weights times `exp (-|height at 0|)` are summable.** -/
theorem summable_exp {N : ℕ} {a b : ℝ} (hab : |a - b| ≤ 1 / 2)
    (h0 : Summable fun h : Front ↦ if h 0 = 0 then boxWeight N a b h else 0) :
    Summable fun h : Front ↦ boxWeight N a b h * Real.exp (-|(h 0 : ℝ)|) := by
  -- the fronts with height `0` at the site `0`
  have h1 : Summable fun g : {g : Front // g 0 = 0} ↦ boxWeight N a b g.1 := by
    refine (h0.comp_injective Subtype.val_injective).congr fun g ↦ ?_
    exact if_pos g.2
  have h2 : Summable fun p : ℤ × {g : Front // g 0 = 0} ↦
      Real.exp (-|(p.1 : ℝ)|) * boxWeight N a b p.2.1 :=
    summable_exp_int.mul_of_nonneg h1 (fun _ ↦ (Real.exp_pos _).le)
      fun g ↦ boxWeight_nonneg N a b g.1
  -- every front is a shift of one of these
  have h3 : ∀ h : Front, h 0 = 2 * (h 0 / 2) := fun h ↦ by
    have e := Int.even_iff.1 h.2.1
    have e' : h 0 % 2 = 0 := e
    omega
  let ψ : Front → ℤ × {g : Front // g 0 = 0} := fun h ↦
    (h 0 / 2, ⟨h.shift (-(h 0 / 2)), by
      rw [Front.shift_apply]
      have e := h3 h
      omega⟩)
  have hψ : Function.Injective ψ := by
    intro h g hg
    have e1 : h 0 / 2 = g 0 / 2 := congrArg Prod.fst hg
    have e2 : h.shift (-(h 0 / 2)) = g.shift (-(g 0 / 2)) :=
      congrArg Subtype.val (congrArg Prod.snd hg)
    rw [e1] at e2
    have e3 := congrArg (Front.shift (g 0 / 2)) e2
    rwa [Front.shift_shift, Front.shift_shift, neg_add_cancel, Front.shift_zero,
      Front.shift_zero] at e3
  refine Summable.of_nonneg_of_le (fun h ↦ mul_nonneg (boxWeight_nonneg N a b h) (Real.exp_pos _).le)
    (fun h ↦ ?_) (h2.comp_injective hψ)
  obtain ⟨u, hu⟩ : ∃ u, u = h 0 / 2 := ⟨_, rfl⟩
  have e1 : boxWeight N a b h =
      Real.exp (2 * u * (b - a)) * boxWeight N a b (h.shift (-(h 0 / 2))) := by
    rw [← boxWeight_shift, Front.shift_shift, ← hu, neg_add_cancel, Front.shift_zero]
  have e2 : (h 0 : ℝ) = 2 * u := by
    have e := h3 h
    rw [← hu] at e
    rw [e]
    push_cast
    ring
  have e3 : (2 * u * (b - a) : ℝ) + -|(2 * u : ℝ)| ≤ -|(u : ℝ)| := by
    have k1 : (2 * u * (b - a) : ℝ) ≤ |(2 * u : ℝ)| * |b - a| := by
      rw [← abs_mul]
      exact le_abs_self _
    have k2 : |b - a| ≤ 1 / 2 := by
      rw [abs_sub_comm]
      exact hab
    have k3 : |(2 * u : ℝ)| = 2 * |(u : ℝ)| := by
      rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    rw [k3] at k1 ⊢
    nlinarith [abs_nonneg (u : ℝ), mul_le_mul_of_nonneg_left k2 (abs_nonneg (u : ℝ))]
  have e4 : boxWeight N a b h * Real.exp (-|(h 0 : ℝ)|) =
      Real.exp (2 * u * (b - a) + -|(2 * u : ℝ)|) * boxWeight N a b (h.shift (-(h 0 / 2))) := by
    rw [Real.exp_add, e1, e2]
    ring
  rw [e4]
  change _ ≤ Real.exp (-|((h 0 / 2 : ℤ) : ℝ)|) * boxWeight N a b (h.shift (-(h 0 / 2)))
  rw [← hu]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 e3) (boxWeight_nonneg N a b _)

/-- A rising function differs from `isUp` by at most `D * exp (-|height at 0|)`. -/
theorem Rising.abs_sub_le {D : ℝ} {F : Front → ℝ} (hF : Rising D F) (h : Front) :
    |F h - isUp h| ≤ D * Real.exp (-|(h 0 : ℝ)|) := by
  unfold isUp
  by_cases h0 : 0 ≤ h 0
  · have h1 : (0 : ℝ) ≤ h 0 := by exact_mod_cast h0
    rw [if_pos h0, abs_of_nonneg h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hF.le_one h))]
    exact hF.high h
  · have h1 : (h 0 : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h0).le
    rw [if_neg h0, abs_of_nonpos h1, neg_neg, sub_zero, abs_of_nonneg (hF.nonneg h)]
    exact hF.low h

/-- Every rising function is near `isUp`. -/
theorem summable_near {N : ℕ} {a b D : ℝ}
    (hw : Summable fun h : Front ↦ boxWeight N a b h * Real.exp (-|(h 0 : ℝ)|)) {F : Front → ℝ}
    (hF : Rising D F) : Summable fun h ↦ boxWeight N a b h * |F h - isUp h| := by
  refine Summable.of_nonneg_of_le (fun h ↦ mul_nonneg (boxWeight_nonneg N a b h) (abs_nonneg _))
    (fun h ↦ ?_) (hw.mul_left D)
  calc boxWeight N a b h * |F h - isUp h|
      ≤ boxWeight N a b h * (D * Real.exp (-|(h 0 : ℝ)|)) :=
        mul_le_mul_of_nonneg_left (hF.abs_sub_le h) (boxWeight_nonneg N a b h)
    _ = D * (boxWeight N a b h * Real.exp (-|(h 0 : ℝ)|)) := mul_left_comm _ _ _

theorem summable_near' {N : ℕ} {a b D : ℝ}
    (hw : Summable fun h : Front ↦ boxWeight N a b h * Real.exp (-|(h 0 : ℝ)|)) {F : Front → ℝ}
    (hF : Rising D F) : Summable fun h ↦ boxWeight N a b h * (F h - isUp h) := by
  refine Summable.of_norm_bounded (summable_near hw hF) fun h ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (boxWeight_nonneg N a b h)]

/-- In the box of size `0` there is only one front with height `0` at the site `0`. -/
theorem summable_corner_zero (a b : ℝ) :
    Summable fun h : Front ↦ if h 0 = 0 then boxWeight 0 a b h else 0 := by
  by_cases hne : ∃ g : Front, Tidy 0 g ∧ g 0 = 0
  · obtain ⟨g, hg, hg0⟩ := hne
    refine summable_of_ne_finset_zero (s := {g}) fun h hh ↦ ?_
    by_cases h1 : h 0 = 0
    · by_cases h2 : Tidy 0 h
      · refine absurd (mem_singleton.2 (Front.ext_iff'.2 fun x ↦ ?_)) hh
        have k1 := hg.left (x := x)
        have k2 := hg.right (x := x)
        have k3 := h2.left (x := x)
        have k4 := h2.right (x := x)
        simp only [Nat.cast_zero, neg_zero] at k1 k2 k3 k4
        rcases le_total x 0 with hx | hx
        · rw [k3 hx, k1 hx, h1, hg0]
        · rw [k4 hx, k2 hx, h1, hg0]
      · rw [if_pos h1]
        exact if_neg h2
    · exact if_neg h1
  · have e : ∀ h : Front, (if h 0 = 0 then boxWeight 0 a b h else 0) = 0 := by
      intro h
      by_cases h1 : h 0 = 0
      · rw [if_pos h1]
        exact if_neg fun h2 ↦ hne ⟨h, h2, h1⟩
      · exact if_neg h1
    simp only [e]
    exact summable_zero

/-- **`Converges`, from the total weight of the corner.** -/
theorem converges_of_corner
    (hC : ∀ (N : ℕ) (a b : ℝ), 0 < N →
      Summable fun h : Front ↦ if h 0 = 0 then boxWeight N a b h else 0)
    (N : ℕ) (a b D : ℝ) (F : Front → ℝ) (hab : |a - b| ≤ 1 / 2) (hF : Rising D F) :
    Summable fun h ↦ boxWeight N a b h * |F h - isUp h| := by
  rcases N.eq_zero_or_pos with rfl | hN
  · exact summable_near (summable_exp hab (summable_corner_zero a b)) hF
  · exact summable_near (summable_exp hab (hC N a b hN)) hF

/-! ### The moves of the box -/

/-- A move that changes the height at `0` by at most `c` changes `isUp` near height `0` only. -/
theorem abs_isUp_sub_le {c : ℝ} {g h : Front} (hc : |(g 0 : ℝ) - h 0| ≤ c) :
    |isUp g - isUp h| ≤ Real.exp c * Real.exp (-|(h 0 : ℝ)|) := by
  rw [← Real.exp_add]
  unfold isUp
  have hc' := abs_le.1 hc
  by_cases h1 : 0 ≤ g 0
  · by_cases h2 : 0 ≤ h 0
    · rw [if_pos h1, if_pos h2, sub_self, abs_zero]
      exact (Real.exp_pos _).le
    · have k1 : (0 : ℝ) ≤ g 0 := by exact_mod_cast h1
      have k2 : (h 0 : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h2).le
      rw [if_pos h1, if_neg h2, sub_zero, abs_one, abs_of_nonpos k2]
      exact Real.one_le_exp (by linarith [hc'.2])
  · by_cases h2 : 0 ≤ h 0
    · have k1 : (g 0 : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h1).le
      have k2 : (0 : ℝ) ≤ h 0 := by exact_mod_cast h2
      rw [if_neg h1, if_pos h2, zero_sub, abs_neg, abs_one, abs_of_nonneg k2]
      exact Real.one_le_exp (by linarith [hc'.1])
    · rw [if_neg h1, if_neg h2, sub_self, abs_zero]
      exact (Real.exp_pos _).le

/-- In a window the height at `0` changes by at most `2 * (m + 1)`. -/
theorem Front.abs_sub_le_of_mem {m : ℕ} {x : ℤ} {g h : Front} (hg : g ∈ Front.windowClass m x h) :
    |(g 0 : ℝ) - h 0| ≤ 2 * (m + 1) := by
  have h2 := Front.mem_windowClass.1 hg
  by_cases h0 : x < 0 ∧ (0 : ℤ) ≤ x + m
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, (0 : ℤ) = x + r := ⟨(-x).toNat, by omega⟩
    have k1 := Front.eq_add_sum g x r
    have k2 := Front.eq_add_sum h x r
    have k3 := h2 x (by omega)
    have k4 : ∀ f : Front, |∑ i ∈ range r, (f (x + (i : ℕ) + 1) - f (x + (i : ℕ)))| ≤ (r : ℤ) := by
      intro f
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i ∈ range r, |f (x + (i : ℕ) + 1) - f (x + (i : ℕ))|
          ≤ ∑ _i ∈ range r, (1 : ℤ) := by
            refine sum_le_sum fun i _ ↦ ?_
            have s := f.step (x + (i : ℕ))
            exact abs_le.2 ⟨by omega, by omega⟩
        _ = (r : ℤ) := by rw [sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [← hr] at k1 k2
    have k5 := abs_le.1 (k4 g)
    have k6 := abs_le.1 (k4 h)
    have k7 : -(2 * ((m : ℤ) + 1)) ≤ g 0 - h 0 := by omega
    have k8 : g 0 - h 0 ≤ 2 * ((m : ℤ) + 1) := by omega
    refine abs_le.2 ⟨?_, ?_⟩
    · exact_mod_cast k7
    · exact_mod_cast k8
  · rw [h2 0 h0, sub_self, abs_zero]
    positivity

section Moves

variable {N m : ℕ} {a b : ℝ}
  (hw : Summable fun h : Front ↦ boxWeight N a b h * Real.exp (-|(h 0 : ℝ)|))

include hw

/-- What a move does to `isUp` is summable. -/
theorem summable_of_bound {c : ℝ} {f : Front → ℝ}
    (hf : ∀ h, |f h| ≤ Real.exp c * Real.exp (-|(h 0 : ℝ)|)) :
    Summable fun h ↦ boxWeight N a b h * f h := by
  refine Summable.of_norm_bounded (hw.mul_left (Real.exp c)) fun h ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (boxWeight_nonneg N a b h), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf h) (boxWeight_nonneg N a b h)

/-- A flip sends functions near `isUp` to summable ones. -/
theorem summable_flip (y : Inner N) {G : Front → ℝ}
    (hG : Summable fun h ↦ boxWeight N a b h * (G h - isUp h)) :
    Summable fun h ↦ boxWeight N a b h * (G (h.flip y) - G h) := by
  have h1 : Summable fun h ↦ boxWeight N a b h * (isUp (h.flip y) - isUp h) := by
    refine summable_of_bound hw (c := 2) fun h ↦ abs_isUp_sub_le ?_
    by_cases hy : (0 : ℤ) = y
    · rw [← hy, Front.flip_self]
      have s1 := h.step 0
      have s2 := h.step_left 0
      have k1 : -2 ≤ h (0 + 1) + h (0 - 1) - h 0 - h 0 := by omega
      have k2 : h (0 + 1) + h (0 - 1) - h 0 - h 0 ≤ 2 := by omega
      refine abs_le.2 ⟨?_, ?_⟩
      · exact_mod_cast k1
      · exact_mod_cast k2
    · rw [Front.flip_of_ne hy, sub_self, abs_zero]
      exact zero_le_two
  have h2 := Sign.summable_edge (ν := boxWeight N a b) (ρ := fun _ ↦ 1) (φ := Front.flip y)
    (Front.flip_flip y) (fun h ↦ by rw [boxWeight_flip]) ⟨1, fun _ ↦ le_of_eq abs_one⟩
    (a := isUp) (G := G) (by simpa only [one_mul] using h1) hG
  simpa only [one_mul] using h2

/-- Drawing a window anew sends functions near `isUp` to summable ones. -/
theorem summable_window (x : Place N m) {G : Front → ℝ}
    (hG : Summable fun h ↦ boxWeight N a b h * (G h - isUp h)) :
    Summable fun h ↦ boxWeight N a b h * (Front.windowClasses m x).move G h := by
  obtain ⟨W, hW⟩ : ∃ W, W = Front.windowClasses m (x : ℤ) := ⟨_, rfl⟩
  have hf : W.Fits (boxWeight N a b) := by
    rw [hW]
    exact fits_windowClasses a b x
  obtain ⟨C, hC⟩ := (W.dual_move hf).sum
  have h1 : Summable fun h ↦ boxWeight N a b h * W.move isUp h := by
    refine summable_of_bound hw (c := 2 * (m + 1)) fun h ↦ ?_
    have e : W.move isUp h = W.avg (fun g ↦ isUp g - isUp h) h := by
      rw [W.avg_sub, W.move_apply]
      congr 1
      have hc := (W.card_pos h).ne'
      unfold Sign.Classes.avg
      rw [sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hc]
    have hc := W.card_pos h
    rw [e]
    refine (W.abs_avg_le _ h).trans ((div_le_iff₀ hc).2 ?_)
    calc ∑ g ∈ W.cls h, |isUp g - isUp h|
        ≤ ∑ _g ∈ W.cls h, Real.exp (2 * (m + 1)) * Real.exp (-|(h 0 : ℝ)|) := by
          refine sum_le_sum fun g hg ↦ abs_isUp_sub_le ?_
          rw [hW] at hg
          exact Front.abs_sub_le_of_mem hg
      _ = Real.exp (2 * (m + 1)) * Real.exp (-|(h 0 : ℝ)|) * (W.cls h).card := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
  have h2 := (hC (fun h ↦ G h - isUp h) hG).1
  rw [← hW]
  refine (h2.add h1).congr fun h ↦ ?_
  have e : W.move (fun h ↦ G h - isUp h) h = W.move G h - W.move isUp h := by
    rw [W.move_apply, W.move_apply, W.move_apply, W.avg_sub]
    ring
  rw [e]
  ring

end Moves

end GroupApproximation.Growth
