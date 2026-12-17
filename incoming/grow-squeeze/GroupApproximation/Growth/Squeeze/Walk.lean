import GroupApproximation.Growth.Corner.BoxMean
import GroupApproximation.Growth.Rings.Rising

/-!
# In equilibrium the height at the site `0` rises at the rate `1/2`

In equilibrium at slope `0` the front is a walk with fair and independent steps.  So the site `0` is
a local minimum with probability `1/4` and a local maximum with probability `1/4`, and the moves
that raise and lower single heights give the mean rate `2 * (1 + c) / 4 - 2 * c / 4 = 1 / 2`.  The
window moves give nothing: if all steps are turned round, before and after the move, then the law
stays and the change of the height changes its sign (`sum_redraw`).

The result is `cornerMean_gen_height`: the mean of the generator, applied to the height at `0`.
-/

set_option autoImplicit false

open Finset
open scoped Nat

namespace GroupApproximation.Growth.Squeeze

open Corner

/-! ### Signs -/

theorem sgn_or (s : Bool) : sgn s = 1 ∨ sgn s = -1 := by
  cases s <;> decide

theorem sgn_not (s : Bool) : sgn (!s) = -sgn s := by
  cases s <;> decide

/-- A function that changes its sign under a permutation of the index set has the sum `0`. -/
theorem sum_odd {ι : Type*} [Fintype ι] (e : Equiv.Perm ι) (S : ι → ℝ) (h : ∀ i, S (e i) = -S i) :
    ∑ i, S i = 0 := by
  have h1 := Equiv.sum_comp e S
  rw [sum_congr rfl fun i _ ↦ h i, sum_neg_distrib] at h1
  linarith

/-- All steps are turned round. -/
def turn {n : ℕ} : Equiv.Perm (Fin n → Bool) :=
  Function.Involutive.toPerm (fun σ j ↦ !σ j) fun σ ↦ funext fun j ↦ Bool.not_not (σ j)

/-- The step `j` is turned round. -/
def toggle {n : ℕ} (j : Fin n) : Equiv.Perm (Fin n → Bool) :=
  Function.Involutive.toPerm (fun σ ↦ Function.update σ j (!σ j)) fun σ ↦ by
    funext i
    change Function.update (Function.update σ j (!σ j)) j (!(Function.update σ j (!σ j)) j) i = σ i
    by_cases h : i = j
    · rw [h, Function.update_self, Function.update_self, Bool.not_not]
    · rw [Function.update_of_ne h, Function.update_of_ne h]

theorem toggle_self {n : ℕ} (j : Fin n) (σ : Fin n → Bool) : toggle j σ j = !σ j :=
  Function.update_self j (!σ j) σ

theorem toggle_of_ne {n : ℕ} {i j : Fin n} (h : i ≠ j) (σ : Fin n → Bool) :
    toggle j σ i = σ i :=
  Function.update_of_ne h (!σ j) σ

/-- Two different fair steps: each of the four outcomes has probability `1/4`. -/
theorem sum_quarter {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r : ℝ) :
    ∑ σ : Fin n → Bool, (1 + r * (sgn (σ i) : ℝ)) * (1 - r * (sgn (σ j) : ℝ)) / 4 =
      2 ^ n / 4 := by
  have h1 : ∀ l : Fin n, ∑ σ : Fin n → Bool, (sgn (σ l) : ℝ) = 0 := fun l ↦
    sum_odd (toggle l) _ fun σ ↦ by rw [toggle_self, sgn_not, Int.cast_neg]
  have h2 : ∑ σ : Fin n → Bool, (sgn (σ i) : ℝ) * (sgn (σ j) : ℝ) = 0 :=
    sum_odd (toggle i) _ fun σ ↦ by
      rw [toggle_self, toggle_of_ne hij.symm, sgn_not, Int.cast_neg, neg_mul]
  have e : ∀ σ : Fin n → Bool,
      (1 + r * (sgn (σ i) : ℝ)) * (1 - r * (sgn (σ j) : ℝ)) / 4 =
        1 / 4 + (r / 4 * (sgn (σ i) : ℝ) + (-(r / 4) * (sgn (σ j) : ℝ) +
          -(r ^ 2 / 4) * ((sgn (σ i) : ℝ) * (sgn (σ j) : ℝ)))) := by
    intro σ
    ring
  rw [sum_congr rfl fun σ _ ↦ e σ, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const,
    ← mul_sum, ← mul_sum, ← mul_sum, h1 i, h1 j, h2, card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem indicator_eq {A B : ℤ} (hA : A = 1 ∨ A = -1) (hB : B = 1 ∨ B = -1) :
    (if A = 1 ∧ B = -1 then (1 : ℝ) else 0) = (1 + (A : ℝ)) * (1 - (B : ℝ)) / 4 := by
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> norm_num

/-! ### The corner in equilibrium -/

/-- In equilibrium the mean over the start is the uniform mean over the steps in the box. -/
theorem cornerMean_fair (L : ℕ) (f : Front → ℝ) : cornerMean (L + 1) 0 0 f =
    (1 / 2) ^ (2 * L + 1 + 1) * ∑ σ : Fin (2 * L + 1 + 1) → Bool, f (cornerFront L σ) := by
  rw [corner_mean_eq, mul_sum]
  refine sum_congr rfl fun σ _ ↦ ?_
  have e : ∀ j : Fin (2 * L + 1 + 1),
      stepUp (Corner.slope 0 0 (site L 0) j * sgn (σ j)) = 1 / 2 := by
    intro j
    rw [Corner.slope, ite_self, zero_mul, stepUp, Real.exp_zero, Real.cosh_zero, mul_one]
  rw [prod_congr rfl fun j _ ↦ e j, prod_const, card_univ, Fintype.card_fin]

theorem fair_mul (n : ℕ) : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by
  rw [← mul_pow]
  norm_num

theorem right_step (L : ℕ) (σ : Fin (2 * L + 1 + 1) → Bool) :
    cornerFront L σ 1 = sgn (σ ⟨L + 1, by omega⟩) := by
  have h1 := site_val L 1
  rw [clamp_inside (M := L) (x := 1) (by omega) (by omega)] at h1
  have h2 : ((site L 1 : Fin (2 * L + 1 + 2)) : ℕ) = L + 1 + 1 := by omega
  have e1 : site L 1 = (⟨L + 1, by omega⟩ : Fin (2 * L + 1 + 1)).succ := Fin.ext h2
  have e0 : site L 0 = (⟨L + 1, by omega⟩ : Fin (2 * L + 1 + 1)).castSucc := Fin.ext (site_zero L)
  rw [cornerFront_apply L σ (by omega) (by omega), e1, e0, walk_succ]
  ring

theorem left_step (L : ℕ) (σ : Fin (2 * L + 1 + 1) → Bool) :
    cornerFront L σ (-1) = -sgn (σ ⟨L, by omega⟩) := by
  have h1 := site_val L (-1)
  rw [clamp_inside (M := L) (x := -1) (by omega) (by omega)] at h1
  have h2 : ((site L (-1) : Fin (2 * L + 1 + 2)) : ℕ) = L := by omega
  have e1 : site L (-1) = (⟨L, by omega⟩ : Fin (2 * L + 1 + 1)).castSucc := Fin.ext h2
  have e0 : site L 0 = (⟨L, by omega⟩ : Fin (2 * L + 1 + 1)).succ := Fin.ext (site_zero L)
  rw [cornerFront_apply L σ (by omega) (by omega), e1, e0, walk_succ]
  ring

/-- The site `0` is a local minimum if the step on its right goes up and the one on its left goes
down. -/
theorem valley_eq (L : ℕ) (σ : Fin (2 * L + 1 + 1) → Bool) :
    (if (cornerFront L σ).Valley 0 then (1 : ℝ) else 0) =
      (1 + 1 * (sgn (σ ⟨L + 1, by omega⟩) : ℝ)) * (1 - 1 * (sgn (σ ⟨L, by omega⟩) : ℝ)) / 4 := by
  have h1 := right_step L σ
  have h2 := left_step L σ
  have h3 := cornerFront_zero L σ
  have e : (cornerFront L σ).Valley 0 ↔
      sgn (σ ⟨L + 1, by omega⟩) = 1 ∧ sgn (σ ⟨L, by omega⟩) = -1 := by
    rw [Front.Valley, zero_add, zero_sub, h1, h2, h3]
    constructor <;> rintro ⟨h4, h5⟩ <;> constructor <;> omega
  rw [if_congr e rfl rfl, indicator_eq (sgn_or _) (sgn_or _), one_mul, one_mul]

theorem peak_eq (L : ℕ) (σ : Fin (2 * L + 1 + 1) → Bool) :
    (if (cornerFront L σ).Peak 0 then (1 : ℝ) else 0) =
      (1 + -1 * (sgn (σ ⟨L + 1, by omega⟩) : ℝ)) * (1 - -1 * (sgn (σ ⟨L, by omega⟩) : ℝ)) / 4 := by
  have h1 := right_step L σ
  have h2 := left_step L σ
  have h3 := cornerFront_zero L σ
  have e : (cornerFront L σ).Peak 0 ↔
      -sgn (σ ⟨L + 1, by omega⟩) = 1 ∧ -sgn (σ ⟨L, by omega⟩) = -1 := by
    rw [Front.Peak, zero_add, zero_sub, h1, h2, h3]
    constructor <;> rintro ⟨h4, h5⟩ <;> constructor <;> omega
  have hs : ∀ s : Bool, -sgn s = 1 ∨ -sgn s = -1 := fun s ↦ by
    rw [← sgn_not]
    exact sgn_or _
  rw [if_congr e rfl rfl, indicator_eq (hs _) (hs _), Int.cast_neg, Int.cast_neg, neg_one_mul,
    neg_one_mul]

/-! ### Turning all steps round -/

theorem walk_turn {n : ℕ} (σ : Fin (n + 1) → Bool) (i : Fin (n + 2)) :
    walk (turn σ) i = -walk σ i := by
  rw [walk, walk, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  have e : sgn (turn σ j) = -sgn (σ j) := sgn_not (σ j)
  by_cases h : (j : ℕ) < (i : ℕ)
  · rw [if_pos h, if_pos h, e]
  · rw [if_neg h, if_neg h, neg_zero]

theorem cornerFront_turn {L : ℕ} (σ : Fin (2 * L + 1 + 1) → Bool) {x : ℤ}
    (h1 : -((L : ℤ) + 1) ≤ x) (h2 : x ≤ (L : ℤ) + 1) :
    cornerFront L (turn σ) x = -cornerFront L σ x := by
  rw [cornerFront_apply L _ h1 h2, cornerFront_apply L _ h1 h2, walk_turn, walk_turn]
  ring

/-- The height at the end of a window, from the number of steps up. -/
theorem ups_eq (m : ℕ) (x : ℤ) (h : Front) :
    h (x + m + 1) = h x + (2 * (h.ups m x : ℤ) - ((m : ℤ) + 1)) := by
  have e := h.eq_add_sum x (m + 1)
  rw [Front.sum_step] at e
  have e1 : x + ((m + 1 : ℕ) : ℤ) = x + m + 1 := by
    push_cast
    ring
  rw [e1] at e
  rw [e, Nat.cast_add, Nat.cast_one]

theorem newStep_rev {m : ℕ} (τ : Equiv.Perm (Fin (m + 1))) {b : ℕ} (hb : b ≤ m + 1) (i : ℕ) :
    Front.newStep (Fin.revPerm * τ) (m + 1 - b) i = -Front.newStep τ b i := by
  have h1 := (τ (Fin.ofNat (m + 1) i)).isLt
  rw [Front.newStep, Front.newStep, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
  split_ifs <;> omega

theorem redraw_turn {L m : ℕ} (σ : Fin (2 * L + 1 + 1) → Bool) {x : ℤ}
    (h1 : -((L : ℤ) + 1) ≤ x) (h2 : x + m + 1 ≤ (L : ℤ) + 1) (τ : Equiv.Perm (Fin (m + 1))) :
    (cornerFront L (turn σ)).redraw x (Fin.revPerm * τ) 0 = -(cornerFront L σ).redraw x τ 0 := by
  have e1 := cornerFront_turn σ h1 (by omega : x ≤ (L : ℤ) + 1)
  have e2 := cornerFront_turn σ (by omega : -((L : ℤ) + 1) ≤ x + m + 1) h2
  have e3 := ups_eq m x (cornerFront L (turn σ))
  have e4 := ups_eq m x (cornerFront L σ)
  have h3 := (cornerFront L σ).ups_le m x
  have e5 : (cornerFront L (turn σ)).ups m x = m + 1 - (cornerFront L σ).ups m x := by omega
  rw [Front.redraw_apply, Front.redraw_apply, Front.redrawn, Front.redrawn]
  by_cases h : x ≤ 0 ∧ 0 ≤ x + m
  · rw [if_pos h, if_pos h, e5, sum_congr rfl fun i _ ↦ newStep_rev τ h3 i, sum_neg_distrib, e1]
    ring
  · rw [if_neg h, if_neg h]
    exact cornerFront_turn σ (by omega) (by omega)

/-- **Drawing windows anew does not move the height at `0` in the mean.** -/
theorem sum_redraw (L m : ℕ) : ∑ σ : Fin (2 * L + 1 + 1) → Bool,
    ∑ w : Place (L + 1) m × Equiv.Perm (Fin (m + 1)),
      (((cornerFront L σ).redraw w.1 w.2 0 : ℤ) : ℝ) = 0 := by
  refine sum_odd turn _ fun σ ↦ ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_neg_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  have hx := mem_Icc.1 x.2
  have h1 := Equiv.sum_comp (Equiv.mulLeft (Fin.revPerm : Equiv.Perm (Fin (m + 1)))) fun τ ↦
    (((cornerFront L (turn σ)).redraw x τ 0 : ℤ) : ℝ)
  refine h1.symm.trans ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun τ _ ↦ ?_
  have h2 : (((cornerFront L (turn σ)).redraw x (Fin.revPerm * τ) 0 : ℤ) : ℝ) =
      -(((cornerFront L σ).redraw x τ 0 : ℤ) : ℝ) := by
    rw [redraw_turn σ (by omega) (by omega) τ, Int.cast_neg]
  exact h2

/-! ### The generator -/

/-- The generator of the rule in the box, applied to the height at the site `0`. -/
theorem gen_height {N m : ℕ} (hN : 0 < N) (a b p q k : ℝ) (h : Front) :
    (boxRule N m a b p q k).gen (fun g ↦ (g 0 : ℝ)) h =
      2 * p * (if h.Valley 0 then (1 : ℝ) else 0) - 2 * q * (if h.Peak 0 then (1 : ℝ) else 0) +
        k / ((m + 1)! : ℝ) * ∑ w : Place N m × Equiv.Perm (Fin (m + 1)),
          (((h.redraw w.1 w.2 0 : ℤ) : ℝ) - (h 0 : ℝ)) := by
  have hN' : (0 : ℤ) < N := by omega
  have e1 : ((h.up 0 0 : ℤ) : ℝ) - (h 0 : ℝ) = 2 * (if h.Valley 0 then (1 : ℝ) else 0) := by
    rw [Front.up_apply]
    by_cases hv : h.Valley 0
    · have hv' : h.Valley 0 ∧ (0 : ℤ) = 0 := ⟨hv, rfl⟩
      rw [if_pos hv', if_pos hv]
      push_cast
      ring
    · have hv' : ¬ (h.Valley 0 ∧ (0 : ℤ) = 0) := fun e ↦ hv e.1
      rw [if_neg hv', if_neg hv]
      ring
  have e2 : ((h.down 0 0 : ℤ) : ℝ) - (h 0 : ℝ) = -(2 * (if h.Peak 0 then (1 : ℝ) else 0)) := by
    rw [Front.down_apply]
    by_cases hv : h.Peak 0
    · have hv' : h.Peak 0 ∧ (0 : ℤ) = 0 := ⟨hv, rfl⟩
      rw [if_pos hv', if_pos hv]
      push_cast
      ring
    · have hv' : ¬ (h.Peak 0 ∧ (0 : ℤ) = 0) := fun e ↦ hv e.1
      rw [if_neg hv', if_neg hv]
      ring
  have mid : (0 : ℤ) ∈ Ioo (-(N : ℤ)) N := mem_Ioo.2 ⟨by omega, hN'⟩
  have s1 : ∑ y : Inner N, p * (((h.up y 0 : ℤ) : ℝ) - (h 0 : ℝ)) =
      2 * p * (if h.Valley 0 then (1 : ℝ) else 0) := by
    rw [sum_eq_single (⟨0, mid⟩ : Inner N)]
    · change p * (((h.up 0 0 : ℤ) : ℝ) - (h 0 : ℝ)) = _
      rw [e1]
      ring
    · intro y _ hy
      have h1 : ¬ (h.Valley y ∧ (0 : ℤ) = y) := fun e ↦ hy (Subtype.ext e.2.symm)
      rw [Front.up_apply, if_neg h1, sub_self, mul_zero]
    · exact fun h1 ↦ absurd (mem_univ _) h1
  have s2 : ∑ y : Inner N, q * (((h.down y 0 : ℤ) : ℝ) - (h 0 : ℝ)) =
      -(2 * q * (if h.Peak 0 then (1 : ℝ) else 0)) := by
    rw [sum_eq_single (⟨0, mid⟩ : Inner N)]
    · change q * (((h.down 0 0 : ℤ) : ℝ) - (h 0 : ℝ)) = _
      rw [e2]
      ring
    · intro y _ hy
      have h1 : ¬ (h.Peak y ∧ (0 : ℤ) = y) := fun e ↦ hy (Subtype.ext e.2.symm)
      rw [Front.down_apply, if_neg h1, sub_self, mul_zero]
    · exact fun h1 ↦ absurd (mem_univ _) h1
  have h1 : ¬ (0 : ℤ) ≤ -(N : ℤ) := by omega
  have h2 : ¬ (N : ℤ) ≤ 0 := by omega
  have s3 : ∀ s : ℤ, Front.liftLeft (-N) s h 0 = h 0 := fun s ↦ by
    rw [Front.liftLeft_apply, if_neg h1]
  have s4 : ∀ s : ℤ, Front.liftRight N s h 0 = h 0 := fun s ↦ by
    rw [Front.liftRight_apply, if_neg h2]
  have total : (boxRule N m a b p q k).gen (fun g ↦ (g 0 : ℝ)) h =
      ∑ y : Inner N, p * (((h.up y 0 : ℤ) : ℝ) - (h 0 : ℝ)) +
        ∑ y : Inner N, q * (((h.down y 0 : ℤ) : ℝ) - (h 0 : ℝ)) +
        (p * stepUp (-a) * (((Front.liftLeft (-N) 1 h 0 : ℤ) : ℝ) - (h 0 : ℝ)) +
          q * stepUp a * (((Front.liftLeft (-N) (-1) h 0 : ℤ) : ℝ) - (h 0 : ℝ))) +
        (p * stepUp b * (((Front.liftRight N 1 h 0 : ℤ) : ℝ) - (h 0 : ℝ)) +
          q * stepUp (-b) * (((Front.liftRight N (-1) h 0 : ℤ) : ℝ) - (h 0 : ℝ))) +
        ∑ w : Place N m × Equiv.Perm (Fin (m + 1)), k / ((m + 1)! : ℝ) *
          (((h.redraw w.1 w.2 0 : ℤ) : ℝ) - (h 0 : ℝ)) := by
    rw [Rings.gen_apply, sum_boxClock]
    rfl
  rw [total, s1, s2, s3, s3, s4, s4, ← mul_sum]
  ring

/-- **In equilibrium the height at the site `0` rises at the mean rate `1/2`**, for every rule of
the family. -/
theorem cornerMean_gen_height {N : ℕ} (hN : 0 < N) (m : ℕ) (c k : ℝ) :
    cornerMean N 0 0 ((grow N m 0 0 c k).gen fun h ↦ (h 0 : ℝ)) = 1 / 2 := by
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  have hij : (⟨L + 1, by omega⟩ : Fin (2 * L + 1 + 1)) ≠ ⟨L, by omega⟩ := fun h ↦
    Nat.succ_ne_self L (congrArg Fin.val h)
  have e : ∀ σ : Fin (2 * L + 1 + 1) → Bool,
      (grow (L + 1) m 0 0 c k).gen (fun h ↦ (h 0 : ℝ)) (cornerFront L σ) =
        2 * (1 + c) * ((1 + 1 * (sgn (σ ⟨L + 1, by omega⟩) : ℝ)) *
            (1 - 1 * (sgn (σ ⟨L, by omega⟩) : ℝ)) / 4) +
          (-(2 * c) * ((1 + -1 * (sgn (σ ⟨L + 1, by omega⟩) : ℝ)) *
              (1 - -1 * (sgn (σ ⟨L, by omega⟩) : ℝ)) / 4) +
            k / ((m + 1)! : ℝ) * ∑ w : Place (L + 1) m × Equiv.Perm (Fin (m + 1)),
              (((cornerFront L σ).redraw w.1 w.2 0 : ℤ) : ℝ)) := by
    intro σ
    refine (gen_height hN 0 0 (1 + c) c k (cornerFront L σ)).trans ?_
    rw [valley_eq, peak_eq]
    simp only [cornerFront_zero, Int.cast_zero, sub_zero]
    ring
  have h1 := fair_mul (2 * L + 1 + 1)
  rw [cornerMean_fair, sum_congr rfl fun σ _ ↦ e σ, sum_add_distrib, sum_add_distrib, ← mul_sum,
    ← mul_sum, ← mul_sum, sum_quarter hij 1, sum_quarter hij (-1), sum_redraw]
  generalize (1 / 2 : ℝ) ^ (2 * L + 1 + 1) = X at h1 ⊢
  generalize (2 : ℝ) ^ (2 * L + 1 + 1) = Y at h1 ⊢
  linear_combination 1 / 2 * h1

end GroupApproximation.Growth.Squeeze
