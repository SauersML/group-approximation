import Mathlib
import GroupApproximation.Growth.Rings.BoxAdjoint

/-!
# The class `Rising` is kept, with a constant that does not depend on the box

* `Rings.semi_le_exp_mul`: if `gen f ≤ C * f` for a nonnegative `f`, then `semi t f ≤ exp (C * t) *
  f`.
* `gen_expHeight_le`: this holds in the box for `f h = exp (± h 0)`, since only boundedly many
  clocks change the height at the site `0`, and each by a bounded amount.
* `keepsRising`: growth rules, and products with functions of the class, keep the class `Rising`.
* `testRises`: every test function is in the class.
-/

set_option autoImplicit false

open Finset
open scoped Nat

namespace GroupApproximation.Growth

namespace Rings

variable {Ω I : Type*} {R : Rings Ω I}

/-- A function that no move multiplies by more than `B` is tame. -/
theorem tame_of_move {f : Ω → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i x, |f (R.move i x)| ≤ B * |f x|) :
    R.Tame f := by
  intro x
  refine ⟨|f x|, B, abs_nonneg _, hB, fun l ↦ ?_⟩
  induction l generalizing x with
  | nil =>
    rw [List.length_nil, pow_zero, mul_one]
    exact le_rfl
  | cons i l ih =>
    calc |f (R.run x (i :: l))| = |f (R.run (R.move i x) l)| := rfl
      _ ≤ |f (R.move i x)| * B ^ l.length := ih (R.move i x)
      _ ≤ B * |f x| * B ^ l.length := mul_le_mul_of_nonneg_right (h i x) (pow_nonneg hB _)
      _ = |f x| * B ^ (i :: l).length := by
        rw [List.length_cons, pow_succ]
        ring

theorem Tame.affine {f : Ω → ℝ} (hf : R.Tame f) (c d : ℝ) : R.Tame fun x ↦ c + d * f x := by
  intro x
  obtain ⟨C, B, hC, hB, h⟩ := hf x
  refine ⟨|c| + |d| * C, B + 1, by positivity, by positivity, fun l ↦ ?_⟩
  have h1 : 1 ≤ (B + 1) ^ l.length := one_le_pow₀ (by linarith)
  have h2 : B ^ l.length ≤ (B + 1) ^ l.length := pow_le_pow_left₀ hB (by linarith) _
  calc |c + d * f (R.run x l)| ≤ |c| + |d * f (R.run x l)| := abs_add_le _ _
    _ = |c| + |d| * |f (R.run x l)| := by rw [abs_mul]
    _ ≤ |c| * (B + 1) ^ l.length + |d| * (C * (B + 1) ^ l.length) := by
      refine add_le_add (le_mul_of_one_le_right (abs_nonneg c) h1)
        (mul_le_mul_of_nonneg_left ((h l).trans (mul_le_mul_of_nonneg_left h2 hC)) (abs_nonneg d))
    _ = (|c| + |d| * C) * (B + 1) ^ l.length := by ring

variable [Fintype I]

theorem semi_affine {f : Ω → ℝ} (hf : R.Tame f) (c d t : ℝ) (x : Ω) :
    R.semi t (fun y ↦ c + d * f y) x = c + d * R.semi t f x := by
  have h1 := (R.hasSum_weight t).mul_right c
  have h2 := (hf.summable t x).hasSum.mul_left d
  rw [one_mul] at h1
  have e : (fun l : List I ↦ R.weight t l * (c + d * f (R.run x l))) =
      fun l ↦ R.weight t l * c + d * (R.weight t l * f (R.run x l)) := funext fun l ↦ by ring
  unfold semi
  rw [e]
  exact (h1.add h2).tsum_eq

/-- **Growth.**  If `gen f ≤ C * f`, then `f` grows in the mean at most by the factor `exp (C *
t)`. -/
theorem semi_le_exp_mul (hR : R.Nonneg) {f : Ω → ℝ} (hf : R.Tame f) (h0 : ∀ x, 0 ≤ f x) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x, R.gen f x ≤ C * f x) {t : ℝ} (ht : 0 ≤ t) (x : Ω) :
    R.semi t f x ≤ Real.exp (C * t) * f x := by
  have hT : 0 ≤ R.total := sum_nonneg fun i _ ↦ hR i
  have h1 : ∀ y, R.once f y ≤ (R.total + C) * f y := by
    intro y
    have h2 := h y
    have h3 : R.gen f y = -R.total * f y + R.once f y := by
      rw [gen_eq]
      rfl
    linarith
  have h2 : ∀ (n : ℕ) (y : Ω), (R.once ^ n) f y ≤ (R.total + C) ^ n * f y := by
    intro n
    induction n with
    | zero =>
      intro y
      rw [pow_zero, pow_zero, one_mul, Module.End.one_apply]
    | succ n ih =>
      intro y
      rw [pow_succ', Module.End.mul_apply, once_apply]
      calc ∑ i, R.rate i * (R.once ^ n) f (R.move i y)
          ≤ ∑ i, R.rate i * ((R.total + C) ^ n * f (R.move i y)) :=
            sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ih _) (hR i)
        _ = (R.total + C) ^ n * R.once f y := by
            rw [once_apply, mul_sum]
            exact sum_congr rfl fun i _ ↦ by ring
        _ ≤ (R.total + C) ^ n * ((R.total + C) * f y) :=
            mul_le_mul_of_nonneg_left (h1 y) (by positivity)
        _ = (R.total + C) ^ (n + 1) * f y := by ring
  have h3 := ((hasSum_exp (t * (R.total + C))).mul_right (f x)).mul_left (Real.exp (-(t * R.total)))
  have e : Real.exp (-(t * R.total)) * (Real.exp (t * (R.total + C)) * f x) =
      Real.exp (C * t) * f x := by
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [e] at h3
  refine hasSum_le (fun n ↦ ?_) (hasSum_semi_once hf t x) h3
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  calc t ^ n / (n ! : ℝ) * (R.once ^ n) f x
      ≤ t ^ n / (n ! : ℝ) * ((R.total + C) ^ n * f x) :=
        mul_le_mul_of_nonneg_left (h2 n x) (by positivity)
    _ = (t * (R.total + C)) ^ n / (n ! : ℝ) * f x := by
        rw [mul_pow]
        ring

end Rings

/-! ### How far one move carries the height at the site `0` -/

namespace Front

theorem step_bound (h : Front) (x : ℤ) (r : ℕ) :
    h (x + r) - h x ≤ r ∧ h x - h (x + r) ≤ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have e := h.step (x + r)
    have e' : x + ((r + 1 : ℕ) : ℤ) = x + r + 1 := by push_cast; ring
    rw [e']
    push_cast
    omega

theorem height_bound (h : Front) (x : ℤ) : h x - h 0 ≤ |x| ∧ h 0 - h x ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · have h1 := h.step_bound 0 x.toNat
    rw [Int.toNat_of_nonneg hx, zero_add] at h1
    rwa [abs_of_nonneg hx]
  · have h1 := h.step_bound x (-x).toNat
    rw [Int.toNat_of_nonneg (by omega), add_neg_cancel] at h1
    rw [abs_of_nonpos hx]
    exact h1.symm

theorem redraw_zero_bound {m : ℕ} (x : ℤ) (σ : Equiv.Perm (Fin (m + 1))) (h : Front) :
    h.redraw x σ 0 - h 0 ≤ 2 * m + 2 ∧ h 0 - h.redraw x σ 0 ≤ 2 * m + 2 := by
  by_cases hz : x < 0 ∧ 0 ≤ x + m
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, 0 = x + r := ⟨(-x).toNat, by omega⟩
    have h1 := h.step_bound x r
    have h2 := (h.redraw x σ).step_bound x r
    have h3 := redraw_outside x σ h (z := x) (by omega)
    rw [← hr] at h1 h2
    omega
  · rw [redraw_outside x σ h hz]
    omega

theorem up_zero_bound (y : ℤ) (h : Front) : h.up y 0 - h 0 ≤ 2 ∧ h 0 - h.up y 0 ≤ 2 := by
  rw [up_apply]
  split_ifs <;> omega

theorem down_zero_bound (y : ℤ) (h : Front) : h.down y 0 - h 0 ≤ 2 ∧ h 0 - h.down y 0 ≤ 2 := by
  rw [down_apply]
  split_ifs <;> omega

end Front

section Box

variable {N m : ℕ} {a b p q k : ℝ}

/-- At an end of the box the height at `0` moves only if `N = 0`. -/
theorem liftLeft_zero_bound (N : ℕ) {s : ℤ} (hs : s = 1 ∨ s = -1) (h : Front) :
    Front.liftLeft (-N) s h 0 - h 0 ≤ 2 ∧ h 0 - Front.liftLeft (-N) s h 0 ≤ 2 := by
  rw [Front.liftLeft_apply]
  by_cases h0 : (0 : ℤ) ≤ -N
  · obtain rfl : N = 0 := by omega
    rw [Nat.cast_zero, neg_zero]
    rcases hs with rfl | rfl <;> split_ifs <;> omega
  · rw [if_neg h0]
    omega

theorem liftRight_zero_bound (N : ℕ) {s : ℤ} (hs : s = 1 ∨ s = -1) (h : Front) :
    Front.liftRight N s h 0 - h 0 ≤ 2 ∧ h 0 - Front.liftRight N s h 0 ≤ 2 := by
  rw [Front.liftRight_apply]
  by_cases h0 : (N : ℤ) ≤ 0
  · obtain rfl : N = 0 := by omega
    rw [Nat.cast_zero]
    rcases hs with rfl | rfl <;> split_ifs <;> omega
  · rw [if_neg h0]
    omega

/-- One move changes the height at `0` by at most `2 * m + 2`. -/
theorem move_zero_bound (i : BoxClock N m) (h : Front) :
    (boxRule N m a b p q k).move i h 0 - h 0 ≤ 2 * m + 2 ∧
      h 0 - (boxRule N m a b p q k).move i h 0 ≤ 2 * m + 2 := by
  rcases i with ((y | y) | (s | s) | w)
  · have h1 := Front.up_zero_bound y h
    change h.up y 0 - h 0 ≤ _ ∧ h 0 - h.up y 0 ≤ _
    omega
  · have h1 := Front.down_zero_bound y h
    change h.down y 0 - h 0 ≤ _ ∧ h 0 - h.down y 0 ≤ _
    omega
  · have h1 := liftLeft_zero_bound N (sign_eq s) h
    change Front.liftLeft (-N) (if s then 1 else -1) h 0 - h 0 ≤ _ ∧
      h 0 - Front.liftLeft (-N) (if s then 1 else -1) h 0 ≤ _
    omega
  · have h1 := liftRight_zero_bound N (sign_eq s) h
    change Front.liftRight N (if s then 1 else -1) h 0 - h 0 ≤ _ ∧
      h 0 - Front.liftRight N (if s then 1 else -1) h 0 ≤ _
    omega
  · exact Front.redraw_zero_bound w.1 w.2 h

/-- The exponential of the height at `0`, for `s = 1`, and of its negative, for `s = -1`. -/
noncomputable def expHeight (s : ℤ) (h : Front) : ℝ :=
  Real.exp ((s * h 0 : ℤ) : ℝ)

theorem expHeight_pos (s : ℤ) (h : Front) : 0 < expHeight s h :=
  Real.exp_pos _

theorem expHeight_move_le {s : ℤ} (hs : s = 1 ∨ s = -1) (i : BoxClock N m) (h : Front) :
    expHeight s ((boxRule N m a b p q k).move i h) ≤ Real.exp (2 * m + 2) * expHeight s h := by
  have h1 := move_zero_bound (a := a) (b := b) (p := p) (q := q) (k := k) i h
  rw [expHeight, expHeight, ← Real.exp_add, Real.exp_le_exp]
  have h2 : s * (boxRule N m a b p q k).move i h 0 ≤ (2 * m + 2 : ℤ) + s * h 0 := by
    rcases hs with rfl | rfl <;> omega
  exact_mod_cast h2

theorem tame_expHeight {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (boxRule N m a b p q k).Tame (expHeight s) := by
  refine Rings.tame_of_move (B := Real.exp (2 * m + 2)) (Real.exp_pos _).le fun i h ↦ ?_
  rw [abs_of_pos (expHeight_pos _ _), abs_of_pos (expHeight_pos _ _)]
  exact expHeight_move_le hs i h

theorem stepUp_le_one (a : ℝ) : stepUp a ≤ 1 := by
  have h1 := stepUp_nonneg (-a)
  rw [stepUp_neg] at h1
  linarith

/-- A sum in which at most `n` terms are not zero, each at most `c`. -/
theorem sum_le_of_card {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] {f : ι → ℝ} {c : ℝ}
    {n : ℕ} (hc : 0 ≤ c) (hn : #{i | P i} ≤ n) (h1 : ∀ i, P i → f i ≤ c)
    (h2 : ∀ i, ¬ P i → f i = 0) :
    ∑ i, f i ≤ n * c := by
  have h3 : ∑ i, f i = ∑ i with P i, f i :=
    (sum_filter_of_ne fun i _ hi ↦ by_contra fun hP ↦ hi (h2 i hP)).symm
  rw [h3]
  refine (sum_le_card_nsmul _ _ c fun i hi ↦ h1 i (mem_filter.1 hi).2).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) hc

theorem card_inner_zero (N : ℕ) : #{y : Inner N | (y : ℤ) = 0} ≤ 1 := by
  refine card_le_one.2 fun y hy z hz ↦ Subtype.ext ?_
  rw [(mem_filter.1 hy).2, (mem_filter.1 hz).2]

theorem card_place_zero (N m : ℕ) : #{x : Place N m | (x : ℤ) < 0 ∧ 0 ≤ (x : ℤ) + m} ≤ m := by
  have h1 : #(Ico (-(m : ℤ)) 0) = m := by
    rw [Int.card_Ico]
    omega
  refine (card_le_card_of_injOn (t := Ico (-(m : ℤ)) 0) Subtype.val (fun x hx ↦ ?_)
    fun x _ y _ e ↦ Subtype.ext e).trans h1.le
  have h2 := (mem_filter.1 (mem_coe.1 hx)).2
  exact mem_coe.2 (mem_Ico.2 ⟨by omega, h2.1⟩)

/-- **The generator on the exponential of the height**: the constant does not depend on the box. -/
theorem gen_expHeight_le {r : ℝ} (hp : 0 ≤ p) (hpr : p ≤ r) (hq : 0 ≤ q) (hqr : q ≤ r) (hk : 0 ≤ k)
    (hkr : k ≤ r) {s : ℤ} (hs : s = 1 ∨ s = -1) (h : Front) :
    (boxRule N m a b p q k).gen (expHeight s) h ≤
      (6 + m) * r * Real.exp (2 * m + 2) * expHeight s h := by
  have hr : 0 ≤ r := hp.trans hpr
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (2 * m + 2) * expHeight s h := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact mul_nonneg (Real.exp_pos _).le (expHeight_pos s h).le
  have key : ∀ i : BoxClock N m,
      expHeight s ((boxRule N m a b p q k).move i h) - expHeight s h ≤ E := fun i ↦ by
    have h1 := expHeight_move_le (a := a) (b := b) (p := p) (q := q) (k := k) hs i h
    have h2 := (expHeight_pos s h).le
    rw [hE]
    linarith
  have term : ∀ (i : BoxClock N m) (ρ : ℝ), 0 ≤ ρ → ρ ≤ r →
      ρ * (expHeight s ((boxRule N m a b p q k).move i h) - expHeight s h) ≤ r * E :=
    fun i ρ h1 h2 ↦ (mul_le_mul_of_nonneg_left (key i) h1).trans (mul_le_mul_of_nonneg_right h2 hE0)
  have same : ∀ g : Front, g 0 = h 0 → expHeight s g - expHeight s h = 0 := fun g hg ↦ by
    rw [expHeight, expHeight, hg, sub_self]
  have hrE : 0 ≤ r * E := mul_nonneg hr hE0
  have stepRate : ∀ (ρ c : ℝ), 0 ≤ ρ → ρ ≤ r → 0 ≤ ρ * stepUp c ∧ ρ * stepUp c ≤ r :=
    fun ρ c h1 h2 ↦ ⟨mul_nonneg h1 (stepUp_nonneg c),
      (mul_le_of_le_one_right h1 (stepUp_le_one c)).trans h2⟩
  have s1 : ∑ y : Inner N, p * (expHeight s (h.up y) - expHeight s h) ≤ (1 : ℕ) * (r * E) := by
    refine sum_le_of_card (fun y : Inner N ↦ (y : ℤ) = 0) hrE (card_inner_zero N)
      (fun y _ ↦ term (Sum.inl (Sum.inl y)) p hp hpr) fun y hy ↦ ?_
    rw [same _ (by rw [Front.up_apply, if_neg fun e ↦ hy e.2.symm]), mul_zero]
  have s2 : ∑ y : Inner N, q * (expHeight s (h.down y) - expHeight s h) ≤ (1 : ℕ) * (r * E) := by
    refine sum_le_of_card (fun y : Inner N ↦ (y : ℤ) = 0) hrE (card_inner_zero N)
      (fun y _ ↦ term (Sum.inl (Sum.inr y)) q hq hqr) fun y hy ↦ ?_
    rw [same _ (by rw [Front.down_apply, if_neg fun e ↦ hy e.2.symm]), mul_zero]
  have s3 := term (Sum.inr (Sum.inl (Sum.inl true))) _ (stepRate p (-a) hp hpr).1
    (stepRate p (-a) hp hpr).2
  have s4 := term (Sum.inr (Sum.inl (Sum.inl false))) _ (stepRate q a hq hqr).1
    (stepRate q a hq hqr).2
  have s5 := term (Sum.inr (Sum.inl (Sum.inr true))) _ (stepRate p b hp hpr).1
    (stepRate p b hp hpr).2
  have s6 := term (Sum.inr (Sum.inl (Sum.inr false))) _ (stepRate q (-b) hq hqr).1
    (stepRate q (-b) hq hqr).2
  have hf : (0 : ℝ) < ((m + 1)! : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have s7 : ∑ w : Place N m × Equiv.Perm (Fin (m + 1)), k / ((m + 1)! : ℝ) *
      (expHeight s (h.redraw w.1 w.2) - expHeight s h) ≤ m * (r * E) := by
    rw [Fintype.sum_prod_type]
    refine sum_le_of_card (fun x : Place N m ↦ (x : ℤ) < 0 ∧ 0 ≤ (x : ℤ) + m) hrE
      (card_place_zero N m) (fun x _ ↦ ?_) fun x hx ↦ sum_eq_zero fun σ _ ↦ ?_
    · have h1 : ∀ σ ∈ (univ : Finset (Equiv.Perm (Fin (m + 1)))), k / ((m + 1)! : ℝ) *
          (expHeight s (h.redraw x σ) - expHeight s h) ≤ k / ((m + 1)! : ℝ) * E := fun σ _ ↦
        mul_le_mul_of_nonneg_left (key (Sum.inr (Sum.inr (x, σ)))) (by positivity)
      refine (sum_le_card_nsmul _ _ _ h1).trans ?_
      rw [card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        mul_div_cancel₀ k hf.ne']
      exact mul_le_mul_of_nonneg_right hkr hE0
    · rw [same _ (Front.redraw_outside _ σ h hx), mul_zero]
  have total : (boxRule N m a b p q k).gen (expHeight s) h =
      ∑ y : Inner N, p * (expHeight s (h.up y) - expHeight s h) +
        ∑ y : Inner N, q * (expHeight s (h.down y) - expHeight s h) +
        (p * stepUp (-a) * (expHeight s ((boxRule N m a b p q k).move
            (Sum.inr (Sum.inl (Sum.inl true))) h) - expHeight s h) +
          q * stepUp a * (expHeight s ((boxRule N m a b p q k).move
            (Sum.inr (Sum.inl (Sum.inl false))) h) - expHeight s h)) +
        (p * stepUp b * (expHeight s ((boxRule N m a b p q k).move
            (Sum.inr (Sum.inl (Sum.inr true))) h) - expHeight s h) +
          q * stepUp (-b) * (expHeight s ((boxRule N m a b p q k).move
            (Sum.inr (Sum.inl (Sum.inr false))) h) - expHeight s h)) +
        ∑ w : Place N m × Equiv.Perm (Fin (m + 1)), k / ((m + 1)! : ℝ) *
          (expHeight s (h.redraw w.1 w.2) - expHeight s h) := by
    rw [Rings.gen_apply, sum_boxClock]
    rfl
  have e : (6 + m) * r * Real.exp (2 * m + 2) * expHeight s h = (6 + m) * (r * E) := by
    rw [hE]
    ring
  rw [total, e]
  rw [Nat.cast_one, one_mul] at s1 s2
  linarith

end Box

/-! ### The class `Rising` -/

theorem Rising.weaken {D D' : ℝ} {F : Front → ℝ} (h : Rising D F) (hD : D ≤ D') : Rising D' F where
  mono := h.mono
  nonneg := h.nonneg
  le_one := h.le_one
  low g := (h.low g).trans (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le)
  high g := (h.high g).trans (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le)

theorem Rising.mul {D : ℝ} {F G : Front → ℝ} (hF : Rising D F) (hG : Rising D G) :
    Rising (2 * |D|) fun h ↦ F h * G h where
  mono h g hhg := mul_le_mul (hF.mono hhg) (hG.mono hhg) (hG.nonneg h) (hF.nonneg g)
  nonneg h := mul_nonneg (hF.nonneg h) (hG.nonneg h)
  le_one h := mul_le_one₀ (hF.le_one h) (hG.nonneg h) (hG.le_one h)
  low h := by
    change F h * G h ≤ _
    have h1 := (hF.weaken (le_abs_self D)).low h
    have h2 : F h * G h ≤ F h := mul_le_of_le_one_right (hF.nonneg h) (hG.le_one h)
    have h3 := mul_nonneg (abs_nonneg D) (Real.exp_pos (h 0)).le
    linarith
  high h := by
    change 1 - F h * G h ≤ _
    have h1 := (hF.weaken (le_abs_self D)).high h
    have h2 := (hG.weaken (le_abs_self D)).high h
    have h3 : F h * (1 - G h) ≤ 1 - G h :=
      mul_le_of_le_one_left (sub_nonneg.2 (hG.le_one h)) (hF.le_one h)
    linarith

/-- The semigroup of the box keeps the class. -/
theorem Rising.semi {N m : ℕ} {a b p q k r D t : ℝ} {G : Front → ℝ} (hG : Rising D G) (hp : 0 ≤ p)
    (hpr : p ≤ r) (hq : 0 ≤ q) (hqr : q ≤ r) (hk : 0 ≤ k) (hkr : k ≤ r) (ht : 0 ≤ t) :
    Rising (|D| * Real.exp ((6 + m) * r * Real.exp (2 * m + 2) * t))
      ((boxRule N m a b p q k).semi t G) := by
  have hR := boxRule_nonneg (N := N) (m := m) (a := a) (b := b) hp hq hk
  have hT : (boxRule N m a b p q k).Tame G := Rings.tame_of_bounded (M := 1) fun h ↦
    abs_le.2 ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (hG.nonneg h), hG.le_one h⟩
  have hD := hG.weaken (le_abs_self D)
  have hr : 0 ≤ r := hp.trans hpr
  have grow : ∀ {s : ℤ}, s = 1 ∨ s = -1 → ∀ h, (boxRule N m a b p q k).semi t (expHeight s) h ≤
      Real.exp ((6 + m) * r * Real.exp (2 * m + 2) * t) * expHeight s h := fun hs h ↦
    Rings.semi_le_exp_mul hR (tame_expHeight hs) (fun g ↦ (expHeight_pos _ g).le) (by positivity)
      (gen_expHeight_le hp hpr hq hqr hk hkr hs) ht h
  have e1 : ∀ h, expHeight 1 h = Real.exp (h 0) := fun h ↦ by rw [expHeight, one_mul]
  have e2 : ∀ h, expHeight (-1) h = Real.exp (-h 0) := fun h ↦ by
    rw [expHeight, neg_one_mul, Int.cast_neg]
  refine ⟨semi_boxRule_mono hp hq hk ht hT hG.mono,
    fun h ↦ (Rings.semi_mem hR ht (fun g ↦ ⟨hG.nonneg g, hG.le_one g⟩) h).1,
    fun h ↦ (Rings.semi_mem hR ht (fun g ↦ ⟨hG.nonneg g, hG.le_one g⟩) h).2, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := Rings.semi_le_semi hR ht hT ((tame_expHeight (s := 1) (Or.inl rfl)).affine 0 |D|)
      (fun g ↦ by
        change G g ≤ 0 + |D| * expHeight 1 g
        rw [e1, zero_add]
        exact hD.low g) h
    rw [Rings.semi_affine (tame_expHeight (s := 1) (Or.inl rfl)), zero_add] at h1
    have h2 := mul_le_mul_of_nonneg_left (grow (Or.inl rfl) h) (abs_nonneg D)
    rw [e1] at h2
    linarith
  · have h1 := Rings.semi_le_semi hR ht
      ((tame_expHeight (s := -1) (Or.inr rfl)).affine 1 (-|D|)) hT (fun g ↦ by
        change 1 + -|D| * expHeight (-1) g ≤ G g
        have h3 := hD.high g
        rw [e2]
        linarith) h
    rw [Rings.semi_affine (tame_expHeight (s := -1) (Or.inr rfl))] at h1
    have h2 := mul_le_mul_of_nonneg_left (grow (Or.inr rfl) h) (abs_nonneg D)
    rw [e2] at h2
    linarith

/-- **Growth rules and products keep the class `Rising`.**  This is the statement `KeepsRising`; the
bounds on the slopes are not needed. -/
theorem keepsRising (m : ℕ) (r D t₀ : ℝ) : ∃ D' : ℝ, ∀ (N : ℕ) (a b p q k t : ℝ) (F G : Front → ℝ),
    0 ≤ p → p ≤ r → 0 ≤ q → q ≤ r → 0 ≤ k → k ≤ r → 0 ≤ t → t ≤ t₀ → Rising D F → Rising D G →
      Rising D' ((boxRule N m a b p q k).semi t G) ∧ Rising D' fun h ↦ F h * G h := by
  obtain ⟨C, hC⟩ : ∃ C, C = (6 + m) * |r| * Real.exp (2 * m + 2) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    positivity
  refine ⟨2 * |D| * Real.exp (C * |t₀|), fun N a b p q k t F G hp hpr hq hqr hk hkr ht htt hF hG ↦
    ⟨(hG.semi hp hpr hq hqr hk hkr ht).weaken ?_, (hF.mul hG).weaken ?_⟩⟩
  · have h1 : Real.exp ((6 + m) * r * Real.exp (2 * m + 2) * t) ≤ Real.exp (C * |t₀|) := by
      rw [Real.exp_le_exp, hC, abs_of_nonneg (hp.trans hpr)]
      rw [hC, abs_of_nonneg (hp.trans hpr)] at hC0
      exact mul_le_mul_of_nonneg_left (htt.trans (le_abs_self t₀)) hC0
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg D)
    have h3 := mul_nonneg (abs_nonneg D) (Real.exp_pos (C * |t₀|)).le
    linarith
  · exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (mul_nonneg hC0 (abs_nonneg t₀)))

/-- **Test functions are in the class.**  This is the statement `TestRises`; the set of sites may
even be empty. -/
theorem testRises (A : Finset ℤ) (z K : ℝ) : ∃ D : ℝ, ∀ F, IsTest A z K F → Rising D F := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ x ∈ A, |(x : ℝ)| := ⟨_, rfl⟩
  have hx : ∀ x ∈ A, ∀ h : Front, (h x : ℝ) ≤ h 0 + M ∧ (h 0 : ℝ) - M ≤ h x := by
    intro x hxA h
    have h1 : |(x : ℝ)| ≤ M := by
      rw [hM]
      exact single_le_sum (f := fun x : ℤ ↦ |(x : ℝ)|) (fun _ _ ↦ abs_nonneg _) hxA
    have h2 := h.height_bound x
    have h3 : (h x : ℝ) - h 0 ≤ |(x : ℝ)| := by exact_mod_cast h2.1
    have h4 : (h 0 : ℝ) - h x ≤ |(x : ℝ)| := by exact_mod_cast h2.2
    exact ⟨by linarith, by linarith⟩
  have z1 := neg_abs_le z
  have z2 := le_abs_self z
  have K1 := le_abs_self K
  refine ⟨Real.exp (|z| + |K| + M), fun F hF ↦ ⟨hF.mono, hF.nonneg, hF.le_one, fun h ↦ ?_,
    fun h ↦ ?_⟩⟩
  · rw [← Real.exp_add]
    by_cases h1 : (h 0 : ℝ) ≤ z - K - M
    · rw [hF.zero h fun x hxA ↦ by linarith [(hx x hxA h).1]]
      exact (Real.exp_pos _).le
    · exact (hF.le_one h).trans (Real.one_le_exp (by linarith [not_le.1 h1]))
  · rw [← Real.exp_add]
    by_cases h1 : z + K + M ≤ (h 0 : ℝ)
    · rw [hF.one h fun x hxA ↦ by linarith [(hx x hxA h).2], sub_self]
      exact (Real.exp_pos _).le
    · have h2 := hF.nonneg h
      have h3 : 1 ≤ Real.exp (|z| + |K| + M + -(h 0 : ℝ)) :=
        Real.one_le_exp (by linarith [not_le.1 h1])
      linarith

end GroupApproximation.Growth
