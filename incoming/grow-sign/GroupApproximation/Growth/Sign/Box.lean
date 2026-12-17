import GroupApproximation.Growth.Frame.Statement
import GroupApproximation.Growth.Rings.BoxAdjoint
import GroupApproximation.Growth.Sign.Near
import GroupApproximation.Growth.Sign.Rule

/-!
# The two forms in the box, and the interpolation between two growth rules

* `formsNonneg_of_corner`: the statement `FormsNonneg`.  Both forms are not negative on increasing
  functions, and the form of the windows is symmetric.
* `sum_gen_sub`: the sum of `U * (difference of two generators) V` is a combination of the two forms
  and of a term from the ends of the box that has a sign.
* `interpolation_of_corner`: the statement `Interpolation`.

The only hypothesis is that the fronts with height `0` at the site `0` have a finite total weight.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped Nat

namespace GroupApproximation.Growth

theorem Front.down_le_up (y : ℤ) (h : Front) : h.down y ≤ h.up y := by
  refine Front.le_iff.2 fun z ↦ ?_
  rw [Front.down_apply, Front.up_apply]
  split_ifs <;> omega

theorem flipDiff_nonneg {F : Front → ℝ} (hF : Monotone F) (y : ℤ) (h : Front) :
    0 ≤ flipDiff y F h :=
  sub_nonneg.2 (hF (h.down_le_up y))

theorem flipForm_nonneg {N : ℕ} {a b : ℝ} {F G : Front → ℝ} (hF : Monotone F) (hG : Monotone G) :
    0 ≤ flipForm N a b F G :=
  sum_nonneg fun y _ ↦ tsum_nonneg fun h ↦ mul_nonneg (boxWeight_nonneg N a b h)
    (mul_nonneg (flipDiff_nonneg hF y h) (flipDiff_nonneg hG y h))

theorem Rising.bdd {D : ℝ} {F : Front → ℝ} (hF : Rising D F) : Sign.Bdd F :=
  ⟨1, fun h ↦ abs_le.2 ⟨by linarith [hF.nonneg h], hF.le_one h⟩⟩

theorem place_zero {m : ℕ} (x : Place 0 m) : False := by
  have hx := mem_Icc.1 x.2
  omega

/-- The fronts with height `0` at the site `0` have a finite total weight. -/
def CornerFinite : Prop :=
  ∀ (N : ℕ) (a b : ℝ), 0 < N → Summable fun h : Front ↦ if h 0 = 0 then boxWeight N a b h else 0

/-- **The statement `FormsNonneg`.** -/
theorem formsNonneg_of_corner (hC : CornerFinite) : FormsNonneg := by
  intro N m a b D B G hab hB hB1 hG
  have hBb : Sign.Bdd B := ⟨1, fun h ↦ abs_le.2 ⟨by linarith [(hB1 h).1], (hB1 h).2⟩⟩
  have hs : ∀ {F : Front → ℝ} {D : ℝ}, Rising D F → ∀ x : Place N m, Summable fun h ↦
      boxWeight N a b h * (Front.windowClasses m x).move F h := by
    intro F D hF x
    rcases N.eq_zero_or_pos with rfl | hN
    · exact (place_zero x).elim
    · have hw := summable_exp hab (hC N a b hN)
      exact summable_window hw x (summable_near' hw hF)
  exact ⟨flipForm_nonneg hB hG.mono, windowForm_nonneg hBb (hs hG) hB hG.mono,
    fun hB' ↦ windowForm_comm hBb hG.bdd (hs hB') (hs hG)⟩

section Rule

variable {N m : ℕ} {a b : ℝ}

/-- The generator of the rule in the box, written out. -/
theorem gen_boxRule (p q k : ℝ) (V : Front → ℝ) (h : Front) :
    (boxRule N m a b p q k).gen V h =
      p * ∑ y : Inner N, (V (h.up y) - V h) + q * ∑ y : Inner N, (V (h.down y) - V h) +
        (p * (stepUp (-a) * (V (h.liftLeft (-N) 1) - V h)) +
          q * (stepUp a * (V (h.liftLeft (-N) (-1)) - V h))) +
        (p * (stepUp b * (V (h.liftRight N 1) - V h)) +
          q * (stepUp (-b) * (V (h.liftRight N (-1)) - V h))) +
        k * ∑ x : Place N m, (Front.windowClasses m x).move V h := by
  have hw : ∀ x : Place N m, ∑ σ : Equiv.Perm (Fin (m + 1)),
      k / (((m + 1)! : ℕ) : ℝ) * (V (h.redraw x σ) - V h) =
        k * (Front.windowClasses m x).move V h := by
    intro x
    have hf : (((m + 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have e : windowMean m x V h =
        (∑ σ : Equiv.Perm (Fin (m + 1)), V (h.redraw x σ)) / (((m + 1)! : ℕ) : ℝ) := rfl
    rw [Sign.Classes.move_apply, ← Front.windowMean_eq_avg, e, ← mul_sum, sum_sub_distrib, sum_const,
      card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    have e' : ∀ f S v : ℝ, k / f * (S - f * v) = k * (S / f) - k * v * (f / f) := by
      intro f S v
      ring
    rw [e', div_self hf]
    ring
  rw [Rings.gen_apply, sum_boxClock]
  change ∑ y : Inner N, p * (V (h.up y) - V h) + ∑ y : Inner N, q * (V (h.down y) - V h) +
      (p * stepUp (-a) * (V (h.liftLeft (-N) 1) - V h) +
        q * stepUp a * (V (h.liftLeft (-N) (-1)) - V h)) +
      (p * stepUp b * (V (h.liftRight N 1) - V h) +
        q * stepUp (-b) * (V (h.liftRight N (-1)) - V h)) +
      ∑ w : Place N m × Equiv.Perm (Fin (m + 1)),
        k / (((m + 1)! : ℕ) : ℝ) * (V (h.redraw w.1 w.2) - V h) = _
  have hs : ∑ w : Place N m × Equiv.Perm (Fin (m + 1)),
      k / (((m + 1)! : ℕ) : ℝ) * (V (h.redraw w.1 w.2) - V h) =
        k * ∑ x : Place N m, (Front.windowClasses m x).move V h := by
    rw [Fintype.sum_prod_type, mul_sum]
    exact sum_congr rfl fun x _ ↦ hw x
  rw [hs, ← mul_sum, ← mul_sum]
  ring

/-- The difference of the generators of two growth rules. -/
theorem gen_sub_gen (c₀ k₀ c₁ k₁ : ℝ) (V : Front → ℝ) (h : Front) :
    (grow N m a b c₀ k₀).gen V h - (grow N m a b c₁ k₁).gen V h =
      (c₀ - c₁) * (∑ y : Inner N, (V (h.flip y) - V h) +
        (stepUp (-a) * (V (h.liftLeft (-N) 1) - V h) +
          stepUp a * (V (h.liftLeft (-N) (-1)) - V h)) +
        (stepUp b * (V (h.liftRight N 1) - V h) +
          stepUp (-b) * (V (h.liftRight N (-1)) - V h))) +
      (k₀ - k₁) * ∑ x : Place N m, (Front.windowClasses m x).move V h := by
  have e : ∑ y : Inner N, (V (h.flip y) - V h) =
      ∑ y : Inner N, (V (h.up y) - V h) + ∑ y : Inner N, (V (h.down y) - V h) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y _ ↦ (Front.up_add_down y V h).symm
  rw [gen_boxRule, gen_boxRule, e]
  ring

theorem isUp_liftLeft (hN : 0 < N) (s : ℤ) (h : Front) : isUp (h.liftLeft (-N) s) = isUp h := by
  have e : (h.liftLeft (-N) s) 0 = h 0 := by
    rw [Front.liftLeft_apply, if_neg (by omega)]
  unfold isUp
  rw [e]

theorem isUp_liftRight (hN : 0 < N) (s : ℤ) (h : Front) : isUp (h.liftRight N s) = isUp h := by
  have e : (h.liftRight N s) 0 = h 0 := by
    rw [Front.liftRight_apply, if_neg (by omega)]
  unfold isUp
  rw [e]

/-- The moves at the left end give a sum that is not positive. -/
theorem left_nonpos (hN : 0 < N) {U V : Front → ℝ} (hU : Sign.Bdd U) (mU : Monotone U)
    (mV : Monotone V) (hV : Summable fun h ↦ boxWeight N a b h * (V h - isUp h)) :
    (Summable fun h ↦ boxWeight N a b h * (stepUp (-a) * (V (h.liftLeft (-N) 1) - V h) +
        stepUp a * (V (h.liftLeft (-N) (-1)) - V h))) ∧
      ∑' h, boxWeight N a b h * (U h * (stepUp (-a) * (V (h.liftLeft (-N) 1) - V h) +
        stepUp a * (V (h.liftLeft (-N) (-1)) - V h))) ≤ 0 := by
  refine Sign.two_moves_nonpos (T := Tidy N) (S := fun h ↦ h (-N + 1) = h (-N) + 1)
    (u := Front.liftLeft (-N) 1) (d := Front.liftLeft (-N) (-1)) (stepUp_nonneg _) (stepUp_nonneg _)
    (boxWeight_nonneg N a b) (fun h ht ↦ if_neg ht) (fun h ht hs ↦ ?_) (fun h ht hs ↦ ?_) hU mU mV
    (isUp_liftLeft hN 1) (isUp_liftLeft hN (-1)) hV
  · have hs : h (-N + 1) = h (-N) + 1 := hs
    obtain ⟨k1, k2, k3, k4, k5⟩ := liftLeft_facts hN a b (Or.inl rfl) ht hs
    refine ⟨k1, Front.le_iff.2 fun x ↦ ?_, tidy_liftLeft hN 1 ht, ?_, k4, ?_⟩
    · rw [Front.liftLeft_apply]
      by_cases hx : x ≤ -N
      · rw [if_pos hx, if_pos hs, ht.left hx]
        omega
      · exact le_of_eq (if_neg hx).symm
    · change ¬ (h.liftLeft (-N) 1) (-N + 1) = (h.liftLeft (-N) 1) (-N) + 1
      rw [k2, k3]
      omega
    · rw [Int.cast_one, one_mul] at k5
      exact k5
  · have hs' : h (-N + 1) = h (-N) + -1 := by
      have e := h.step (-N)
      have hs : ¬ h (-N + 1) = h (-N) + 1 := hs
      omega
    obtain ⟨k1, k2, k3, k4, k5⟩ := liftLeft_facts hN a b (Or.inr rfl) ht hs'
    rw [neg_neg] at k1 k4
    refine ⟨k1, Front.le_iff.2 fun x ↦ ?_, tidy_liftLeft hN (-1) ht, ?_, k4, ?_⟩
    · rw [Front.liftLeft_apply]
      by_cases hx : x ≤ -N
      · rw [if_pos hx, if_pos hs', ht.left hx]
        omega
      · exact le_of_eq (if_neg hx)
    · change (h.liftLeft (-N) (-1)) (-N + 1) = (h.liftLeft (-N) (-1)) (-N) + 1
      rw [k2, k3]
      omega
    · rw [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_neg] at k5
      exact k5

/-- The moves at the right end give a sum that is not positive. -/
theorem right_nonpos (hN : 0 < N) {U V : Front → ℝ} (hU : Sign.Bdd U) (mU : Monotone U)
    (mV : Monotone V) (hV : Summable fun h ↦ boxWeight N a b h * (V h - isUp h)) :
    (Summable fun h ↦ boxWeight N a b h * (stepUp b * (V (h.liftRight N 1) - V h) +
        stepUp (-b) * (V (h.liftRight N (-1)) - V h))) ∧
      ∑' h, boxWeight N a b h * (U h * (stepUp b * (V (h.liftRight N 1) - V h) +
        stepUp (-b) * (V (h.liftRight N (-1)) - V h))) ≤ 0 := by
  refine Sign.two_moves_nonpos (T := Tidy N) (S := fun h ↦ h (N - 1) = h N + 1)
    (u := Front.liftRight N 1) (d := Front.liftRight N (-1)) (stepUp_nonneg _) (stepUp_nonneg _)
    (boxWeight_nonneg N a b) (fun h ht ↦ if_neg ht) (fun h ht hs ↦ ?_) (fun h ht hs ↦ ?_) hU mU mV
    (isUp_liftRight hN 1) (isUp_liftRight hN (-1)) hV
  · have hs : h (N - 1) = h N + 1 := hs
    obtain ⟨k1, k2, k3, k4, k5⟩ := liftRight_facts hN a b (Or.inl rfl) ht hs
    refine ⟨k1, Front.le_iff.2 fun x ↦ ?_, tidy_liftRight hN 1 ht, ?_, k4, ?_⟩
    · rw [Front.liftRight_apply]
      by_cases hx : (N : ℤ) ≤ x
      · rw [if_pos hx, if_pos hs, ht.right hx]
        omega
      · exact le_of_eq (if_neg hx).symm
    · change ¬ (h.liftRight N 1) (N - 1) = (h.liftRight N 1) N + 1
      rw [k2, k3]
      omega
    · rw [Int.cast_one, one_mul] at k5
      exact k5
  · have hs' : h (N - 1) = h N + -1 := by
      have e := h.step_left N
      have hs : ¬ h (N - 1) = h N + 1 := hs
      omega
    obtain ⟨k1, k2, k3, k4, k5⟩ := liftRight_facts hN a b (Or.inr rfl) ht hs'
    rw [neg_neg] at k1 k4
    refine ⟨k1, Front.le_iff.2 fun x ↦ ?_, tidy_liftRight hN (-1) ht, ?_, k4, ?_⟩
    · rw [Front.liftRight_apply]
      by_cases hx : (N : ℤ) ≤ x
      · rw [if_pos hx, if_pos hs', ht.right hx]
        omega
      · exact le_of_eq (if_neg hx)
    · change (h.liftRight N (-1)) (N - 1) = (h.liftRight N (-1)) N + 1
      rw [k2, k3]
      omega
    · rw [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_neg] at k5
      exact k5

variable (hw : Summable fun h : Front ↦ boxWeight N a b h * Real.exp (-|(h 0 : ℝ)|))

include hw

/-- **The difference of two generators between two increasing functions.** -/
theorem sum_gen_sub (hN : 0 < N) (c₀ k₀ c₁ k₁ : ℝ) {U V : Front → ℝ} (hU : Sign.Bdd U)
    (mU : Monotone U) (mV : Monotone V)
    (hV : Summable fun h ↦ boxWeight N a b h * (V h - isUp h)) :
    ∃ E : ℝ, E ≤ 0 ∧ ∑' h, boxWeight N a b h *
        (U h * ((grow N m a b c₀ k₀).gen V h - (grow N m a b c₁ k₁).gen V h)) =
      (c₀ - c₁) * (E - flipForm N a b U V / 2) + (k₁ - k₀) * windowForm N m a b U V := by
  obtain ⟨l1, l2⟩ := left_nonpos hN hU mU mV hV
  obtain ⟨r1, r2⟩ := right_nonpos hN hU mU mV hV
  have hl := (Sign.summable_bdd_mul hU l1).hasSum
  have hr := (Sign.summable_bdd_mul hU r1).hasSum
  have hf := hasSum_sum (s := univ) fun (y : Inner N) _ ↦
    (Sign.summable_bdd_mul hU (summable_flip hw y hV)).hasSum
  have hx := hasSum_sum (s := univ) fun (x : Place N m) _ ↦
    (Sign.summable_bdd_mul hU (summable_window hw x hV)).hasSum
  have ef : ∑ y : Inner N, ∑' h, boxWeight N a b h * (U h * (V (h.flip y) - V h)) =
      -(flipForm N a b U V / 2) := by
    unfold flipForm
    rw [sum_div, ← sum_neg_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [(hasSum_flip y hU (summable_flip hw y hV)).tsum_eq]
    ring
  have ex : ∑ x : Place N m, ∑' h, boxWeight N a b h *
      (U h * (Front.windowClasses m x).move V h) = -windowForm N m a b U V := by
    unfold windowForm
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← tsum_neg]
    refine tsum_congr fun h ↦ ?_
    rw [Front.windowMean_eq_avg, Sign.Classes.move_apply]
    ring
  refine ⟨_, add_nonpos l2 r2, ?_⟩
  have h1 := (((hf.add hl).add hr).mul_left (c₀ - c₁)).add (hx.mul_left (k₀ - k₁))
  rw [ef, ex] at h1
  have h2 := h1.tsum_eq
  refine Eq.trans (tsum_congr fun h ↦ ?_) (h2.trans ?_)
  · rw [gen_sub_gen, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum]
    ring
  · ring

/-- What a growth rule does to `isUp` is summable. -/
theorem summable_gen_isUp (hN : 0 < N) (p q k : ℝ) :
    Summable fun h ↦ boxWeight N a b h * (boxRule N m a b p q k).gen isUp h := by
  have h1 : ∀ (i : BoxClock N m) (h : Front),
      |(((boxRule N m a b p q k).move i h) 0 : ℝ) - h 0| ≤ 2 * (m + 1) := by
    intro i h
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have small : ∀ g : Front, -2 ≤ g 0 - h 0 → g 0 - h 0 ≤ 2 →
        |(g 0 : ℝ) - h 0| ≤ 2 * (m + 1) := by
      intro g g1 g2
      have g1' : (-2 : ℝ) ≤ (g 0 : ℝ) - h 0 := by exact_mod_cast g1
      have g2' : (g 0 : ℝ) - h 0 ≤ 2 := by exact_mod_cast g2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rcases i with ((y | y) | (s | s) | w)
    · have e := Front.up_apply y h 0
      refine small (h.up y) ?_ ?_ <;> rw [e] <;> split_ifs <;> omega
    · have e := Front.down_apply y h 0
      refine small (h.down y) ?_ ?_ <;> rw [e] <;> split_ifs <;> omega
    · have e : (h.liftLeft (-N) (if s then 1 else -1)) 0 = h 0 := by
        rw [Front.liftLeft_apply, if_neg (by omega)]
      refine small (h.liftLeft (-N) (if s then 1 else -1)) ?_ ?_ <;> rw [e] <;> omega
    · have e : (h.liftRight N (if s then 1 else -1)) 0 = h 0 := by
        rw [Front.liftRight_apply, if_neg (by omega)]
      refine small (h.liftRight N (if s then 1 else -1)) ?_ ?_ <;> rw [e] <;> omega
    · exact Front.abs_sub_le_of_mem
        (Front.mem_windowClass.2 fun z hz ↦ Front.redraw_outside w.1 w.2 h hz)
  have h2 : Summable fun h ↦ ∑ i, (boxRule N m a b p q k).rate i *
      (boxWeight N a b h * (isUp ((boxRule N m a b p q k).move i h) - isUp h)) :=
    summable_sum fun i _ ↦
      (summable_of_bound hw fun h ↦ abs_isUp_sub_le (h1 i h)).mul_left _
  refine h2.congr fun h ↦ ?_
  rw [Rings.gen_apply, mul_sum]
  exact sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

end Rule

/-- **The statement `Interpolation`.** -/
theorem interpolation_of_corner (hC : CornerFinite) : Interpolation := by
  intro N m a b c₀ k₀ c₁ k₁ t D B G hN hab hc₀ hk₀ hc₁ hk₁ ht hB hB1 hG
  have hw := summable_exp hab (hC N a b hN)
  have hν := boxWeight_nonneg N a b
  have hBb : ∀ h, |B h| ≤ 1 := fun h ↦ abs_le.2 ⟨by linarith [(hB1 h).1], (hB1 h).2⟩
  have hGb : ∀ h, |G h| ≤ 1 := fun h ↦ abs_le.2 ⟨by linarith [hG.nonneg h], hG.le_one h⟩
  have p₀ : (0 : ℝ) ≤ 1 + c₀ := by linarith
  have p₁ : (0 : ℝ) ≤ 1 + c₁ := by linarith
  have hGn := summable_near' hw hG
  -- the two rules and their adjoints
  have d₀ := Sign.dual_gen (isAdjoint_boxRule hN m a b (1 + c₀) c₀ k₀) hν (boxRule_nonneg p₀ hc₀ hk₀)
  have d₁ := Sign.dual_gen (isAdjoint_boxRule hN m a b (1 + c₁) c₁ k₁) hν (boxRule_nonneg p₁ hc₁ hk₁)
  have hlam : (1 + c₁ - c₁) * cornerRate a b = cornerRate a b := by ring
  rw [hlam] at d₁
  have a₀ := summable_gen_isUp (m := m) hw hN (1 + c₀) c₀ k₀
  have a₁ := summable_gen_isUp (m := m) hw hN (1 + c₁) c₁ k₁
  obtain ⟨hcont, hint⟩ := Sign.interpolation d₀ d₁ a₀ a₁ t (B := B) ⟨1, hBb⟩ hGn
  have tG : (grow N m a b c₀ k₀).Tame G := Rings.tame_of_bounded hGb
  have tG' : (grow N m a b c₁ k₁).Tame G := Rings.tame_of_bounded hGb
  have tB : (growBack N m a b c₁ k₁).Tame B := Rings.tame_of_bounded hBb
  refine ⟨_, hcont.intervalIntegrable 0 t, ?_, fun s hs ↦ ?_⟩
  · refine Eq.trans (tsum_congr fun h ↦ ?_) hint
    rw [Sign.flow_gen tG, Sign.flow_gen tG']
  -- the integrand at the time `s`
  have hs1 : 0 ≤ s := hs.1
  have hs2 : 0 ≤ t - s := sub_nonneg.2 hs.2
  have mV : Monotone ((grow N m a b c₀ k₀).semi s G) :=
    semi_boxRule_mono p₀ hc₀ hk₀ hs1 tG hG.mono
  have mU : Monotone ((growBack N m a b c₁ k₁).semi (t - s) B) :=
    semi_boxRule_mono hc₁ p₁ hk₁ hs2 tB hB
  have bU : Sign.Bdd ((growBack N m a b c₁ k₁).semi (t - s) B) :=
    ⟨1, Rings.abs_semi_le (boxRule_nonneg hc₁ p₁ hk₁) hs2 hBb⟩
  have nV : Summable fun h ↦ boxWeight N a b h * ((grow N m a b c₀ k₀).semi s G h - isUp h) := by
    have h1 := Sign.near_flow d₀ a₀ s hGn
    rw [Sign.flow_gen tG] at h1
    exact h1
  obtain ⟨E, hE, hsum⟩ := sum_gen_sub (m := m) hw hN c₀ k₀ c₁ k₁ bU mU mV nV
  have key : ∑' h, boxWeight N a b h *
      (Sign.flow ((growBack N m a b c₁ k₁).gen + cornerRate a b • (1 : Sign.Op Front)) (t - s) B h *
        ((grow N m a b c₀ k₀).gen (Sign.flow (grow N m a b c₀ k₀).gen s G) h -
          (grow N m a b c₁ k₁).gen (Sign.flow (grow N m a b c₀ k₀).gen s G) h)) =
      Real.exp (cornerRate a b * (t - s)) *
        ((c₀ - c₁) * (E - flipForm N a b ((growBack N m a b c₁ k₁).semi (t - s) B)
          ((grow N m a b c₀ k₀).semi s G) / 2) +
          (k₁ - k₀) * windowForm N m a b ((growBack N m a b c₁ k₁).semi (t - s) B)
            ((grow N m a b c₀ k₀).semi s G)) := by
    rw [← hsum, ← tsum_mul_left, Sign.flow_gen tG, Sign.flow_gen_add _ tB]
    refine tsum_congr fun h ↦ ?_
    change boxWeight N a b h * (Real.exp _ * _ * _) = _
    ring
  have hpos := (Real.exp_pos (cornerRate a b * (t - s))).le
  intro U V
  constructor
  · intro hc
    refine le_trans (le_of_eq key) (mul_le_mul_of_nonneg_left ?_ hpos)
    have h1 : (c₀ - c₁) * E ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hc) hE
    linarith
  · intro hc
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hpos) (le_of_eq key.symm)
    have h1 : 0 ≤ (c₀ - c₁) * E := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hc) hE
    linarith

/-- **The statement `Converges`.** -/
theorem converges (hC : CornerFinite) : Converges := converges_of_corner hC

end GroupApproximation.Growth
