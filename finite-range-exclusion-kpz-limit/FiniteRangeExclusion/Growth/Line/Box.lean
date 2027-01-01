/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Frame.Statement
public import FiniteRangeExclusion.Growth.Line.Powers
public import FiniteRangeExclusion.Growth.Rings.Moves

/-!
# The box and the line have the same generator on functions of few heights

* `boxRule_short`: the clocks of a box are slow and local, with bounds that depend neither on the size
  of the box nor on the slopes.
* `gen_eq_lineGen`: if `F` depends on heights in the middle of the box only, then the generators of the
  box and of the line agree on `F`.
* `exists_agree`: the same for the powers of the generators, for all large boxes at once.
* `lineGen_pow_le`: so the bound for the powers of the generator holds on the line as well.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped Nat

namespace FiniteRangeExclusion.Growth.Line

/-! ### Where the moves look -/

theorem up_congr {y x : ℤ} {h g : Front} (h0 : h x = g x)
    (e : ∀ z ∈ Icc (y - 1) (y + 1), h z = g z) : h.up y x = g.up y x := by
  have e1 := e (y - 1) (mem_Icc.2 (by omega))
  have e2 := e y (mem_Icc.2 (by omega))
  have e3 := e (y + 1) (mem_Icc.2 (by omega))
  rw [Front.up_apply, Front.up_apply]
  unfold Front.Valley
  split_ifs <;> omega

theorem down_congr {y x : ℤ} {h g : Front} (h0 : h x = g x)
    (e : ∀ z ∈ Icc (y - 1) (y + 1), h z = g z) : h.down y x = g.down y x := by
  have e1 := e (y - 1) (mem_Icc.2 (by omega))
  have e2 := e y (mem_Icc.2 (by omega))
  have e3 := e (y + 1) (mem_Icc.2 (by omega))
  rw [Front.down_apply, Front.down_apply]
  unfold Front.Peak
  split_ifs <;> omega

theorem liftLeft_congr {n s x : ℤ} {h g : Front} (h0 : h x = g x)
    (e : ∀ z ∈ Icc n (n + 1), h z = g z) : h.liftLeft n s x = g.liftLeft n s x := by
  have e1 := e n (mem_Icc.2 (by omega))
  have e2 := e (n + 1) (mem_Icc.2 (by omega))
  rw [Front.liftLeft_apply, Front.liftLeft_apply, h0, e1, e2]

theorem liftRight_congr {n s x : ℤ} {h g : Front} (h0 : h x = g x)
    (e : ∀ z ∈ Icc (n - 1) n, h z = g z) : h.liftRight n s x = g.liftRight n s x := by
  have e1 := e n (mem_Icc.2 (by omega))
  have e2 := e (n - 1) (mem_Icc.2 (by omega))
  rw [Front.liftRight_apply, Front.liftRight_apply, h0, e1, e2]

theorem ups_congr {m : ℕ} {y : ℤ} {h g : Front} (e : ∀ z ∈ Icc y (y + m + 1), h z = g z) :
    h.ups m y = g.ups m y := by
  unfold Front.ups
  refine congrArg Finset.card (filter_congr fun i hi ↦ ?_)
  rw [mem_range] at hi
  have e1 := e (y + (i : ℕ)) (mem_Icc.2 (by omega))
  have e2 := e (y + (i : ℕ) + 1) (mem_Icc.2 (by omega))
  rw [e1, e2]

theorem redraw_congr {m : ℕ} {y x : ℤ} {σ : Equiv.Perm (Fin (m + 1))} {h g : Front} (h0 : h x = g x)
    (e : ∀ z ∈ Icc y (y + m + 1), h z = g z) : h.redraw y σ x = g.redraw y σ x := by
  have e1 := e y (mem_Icc.2 (by omega))
  rw [Front.redraw_apply, Front.redraw_apply, Front.redrawn, Front.redrawn, ups_congr e, e1, h0]

theorem stepUp_le_one (a : ℝ) : stepUp a ≤ 1 := by
  have h1 := Real.cosh_pos a
  have h2 := Real.exp_pos (-a)
  rw [stepUp, div_le_one (by positivity), Real.cosh_eq]
  linarith

/-- How many clocks can change the height at a given site. -/
def clocksAt (m : ℕ) : ℕ :=
  6 + (m + 1) * (m + 1)!

/-- The clocks of a box that can change the height at `x`.  The clocks at the ends are always among
them. -/
noncomputable def clocksNear (N m : ℕ) (x : ℤ) : Finset (BoxClock N m) :=
  (({y : Inner N | (y : ℤ) = x} : Finset (Inner N)).disjSum
    ({y : Inner N | (y : ℤ) = x} : Finset (Inner N))).disjSum
  ((univ : Finset (Bool ⊕ Bool)).disjSum
    (({y : Place N m | x - m ≤ (y : ℤ) ∧ (y : ℤ) ≤ x} : Finset (Place N m)) ×ˢ
      (univ : Finset (Equiv.Perm (Fin (m + 1))))))

theorem card_clocksNear (N m : ℕ) (x : ℤ) : #(clocksNear N m x) ≤ clocksAt m := by
  have h1 : #({y : Inner N | (y : ℤ) = x} : Finset (Inner N)) ≤ 1 := by
    refine card_le_one.2 fun y hy z hz ↦ Subtype.ext ?_
    rw [(mem_filter.1 hy).2, (mem_filter.1 hz).2]
  have h2 : #({y : Place N m | x - m ≤ (y : ℤ) ∧ (y : ℤ) ≤ x} : Finset (Place N m)) ≤ m + 1 := by
    have h3 : #({y : Place N m | x - m ≤ (y : ℤ) ∧ (y : ℤ) ≤ x} : Finset (Place N m)) ≤
        #(Icc (x - m) x) :=
      card_le_card_of_injOn (fun y ↦ (y : ℤ)) (fun y hy ↦ by simpa using hy)
        fun _ _ _ _ e ↦ Subtype.ext e
    rw [Int.card_Icc] at h3
    omega
  have h4 := Nat.mul_le_mul_right (m + 1)! h2
  rw [clocksNear, card_disjSum, card_disjSum, card_disjSum, card_product, card_univ, card_univ,
    Fintype.card_sum, Fintype.card_bool, Fintype.card_perm, Fintype.card_fin, clocksAt]
  omega

/-- **The clocks of a box are slow and local**, with bounds that do not depend on the box. -/
theorem boxRule_short (N m : ℕ) (a b : ℝ) {p q k : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k) :
    IsShort (boxRule N m a b p q k) (clocksAt m) (m + 3) (p + q + k) where
  nonneg := by positivity
  rate_nonneg := boxRule_nonneg hp hq hk
  rate_le := by
    have h1 : ∀ r s : ℝ, 0 ≤ r → r * stepUp s ≤ r := fun r s hr ↦
      mul_le_of_le_one_right hr (stepUp_le_one s)
    rintro ((y | y) | (s | s) | w)
    · change p ≤ p + q + k
      linarith
    · change q ≤ p + q + k
      linarith
    · change (if s then p * stepUp (-a) else q * stepUp a) ≤ p + q + k
      split_ifs
      · linarith [h1 p (-a) hp]
      · linarith [h1 q a hq]
    · change (if s then p * stepUp b else q * stepUp (-b)) ≤ p + q + k
      split_ifs
      · linarith [h1 p b hp]
      · linarith [h1 q (-b) hq]
    · change k / ((m + 1)! : ℝ) ≤ p + q + k
      have h2 : k / ((m + 1)! : ℝ) ≤ k :=
        div_le_self hk (Nat.one_le_cast.2 (Nat.factorial_pos _))
      linarith
  near := by
    refine ⟨clocksNear N m, card_clocksNear N m, ?_⟩
    rintro ((y | y) | s | w) h x hi
    · have h1 : ¬ (h.Valley y ∧ x = y) := fun h2 ↦ hi
        (inl_mem_disjSum.2 (inl_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, h2.2.symm⟩)))
      change h.up y x = h x
      rw [Front.up_apply, if_neg h1]
    · have h1 : ¬ (h.Peak y ∧ x = y) := fun h2 ↦ hi
        (inl_mem_disjSum.2 (inr_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, h2.2.symm⟩)))
      change h.down y x = h x
      rw [Front.down_apply, if_neg h1]
    · exact (hi (inr_mem_disjSum.2 (inl_mem_disjSum.2 (mem_univ s)))).elim
    · have h1 : ¬ (x - m ≤ (w.1 : ℤ) ∧ (w.1 : ℤ) ≤ x) := fun h2 ↦
        hi (inr_mem_disjSum.2 (inr_mem_disjSum.2
          (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h2⟩, mem_univ _⟩)))
      have h2 : ¬ ((w.1 : ℤ) < x ∧ x ≤ w.1 + m) := by omega
      exact Front.redraw_outside _ _ _ h2
  look := by
    refine ⟨Sum.elim (Sum.elim (fun y ↦ Icc ((y : ℤ) - 1) (y + 1)) fun y ↦ Icc ((y : ℤ) - 1) (y + 1))
      (Sum.elim (Sum.elim (fun _ ↦ Icc (-(N : ℤ)) (-N + 1)) fun _ ↦ Icc ((N : ℤ) - 1) N)
        fun w ↦ Icc (w.1 : ℤ) (w.1 + m + 1)), ?_, ?_⟩
    · rintro ((y | y) | (s | s) | w)
      · change #(Icc ((y : ℤ) - 1) (y + 1)) ≤ m + 3
        rw [Int.card_Icc]
        omega
      · change #(Icc ((y : ℤ) - 1) (y + 1)) ≤ m + 3
        rw [Int.card_Icc]
        omega
      · change #(Icc (-(N : ℤ)) (-N + 1)) ≤ m + 3
        rw [Int.card_Icc]
        omega
      · change #(Icc ((N : ℤ) - 1) N) ≤ m + 3
        rw [Int.card_Icc]
        omega
      · change #(Icc (w.1 : ℤ) (w.1 + m + 1)) ≤ m + 3
        rw [Int.card_Icc]
        omega
    · rintro ((y | y) | (s | s) | w) h g x h0 e
      · exact up_congr h0 e
      · exact down_congr h0 e
      · exact liftLeft_congr h0 e
      · exact liftRight_congr h0 e
      · exact redraw_congr h0 e

/-! ### The middle of the box -/

section Middle

variable {S : Finset ℤ} {F : Front → ℝ}

theorem up_unseen (hF : Sees S F) {y : ℤ} (hy : y ∉ S) (h : Front) : F (h.up y) = F h := by
  refine hF _ _ fun x hx ↦ ?_
  rw [Front.up_apply, if_neg]
  rintro ⟨_, rfl⟩
  exact hy hx

theorem down_unseen (hF : Sees S F) {y : ℤ} (hy : y ∉ S) (h : Front) : F (h.down y) = F h := by
  refine hF _ _ fun x hx ↦ ?_
  rw [Front.down_apply, if_neg]
  rintro ⟨_, rfl⟩
  exact hy hx

theorem windowMean_unseen (hF : Sees S F) {m : ℕ} {y : ℤ} (hy : ∀ x ∈ S, ¬ (y < x ∧ x ≤ y + m))
    (h : Front) : windowMean m y F h = F h := by
  have h1 : ∀ σ ∈ (univ : Finset (Equiv.Perm (Fin (m + 1)))), F (h.redraw y σ) = F h := fun σ _ ↦
    hF _ _ fun x hx ↦ Front.redraw_outside y σ h (hy x hx)
  have h2 : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [windowMean, sum_congr rfl h1, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel_left₀ _ h2]

/-- All clocks of one window together. -/
theorem sum_redraw (m : ℕ) (k : ℝ) (y : ℤ) (F : Front → ℝ) (h : Front) :
    ∑ σ : Equiv.Perm (Fin (m + 1)), k / ((m + 1)! : ℝ) * (F (h.redraw y σ) - F h) =
      k * (windowMean m y F h - F h) := by
  have h2 : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, windowMean]
  generalize ∑ σ : Equiv.Perm (Fin (m + 1)), F (h.redraw y σ) = s
  calc k / ((m + 1)! : ℝ) * (s - ((m + 1)! : ℝ) * F h)
      = k * (s / ((m + 1)! : ℝ)) - k * F h * (((m + 1)! : ℝ) / ((m + 1)! : ℝ)) := by ring
    _ = k * (s / ((m + 1)! : ℝ) - F h) := by
      rw [div_self h2]
      ring

/-- **The generators agree in the middle of a large box.** -/
theorem gen_eq_lineGen (hF : Sees S F) {L : ℕ} (hS : ∀ x ∈ S, -(L : ℤ) ≤ x ∧ x ≤ L) {N m : ℕ}
    (hN : 2 * (L + m + 2) ≤ N) (a b p q k : ℝ) :
    (boxRule N m a b p q k).gen F = lineGen m p q k F := by
  funext h
  -- the clocks of the box, one kind after the other
  have e1 : (boxRule N m a b p q k).gen F h =
      (∑ y : Inner N, p * (F (h.up y) - F h) + ∑ y : Inner N, q * (F (h.down y) - F h)) +
        ((∑ s : Bool, (if s then p * stepUp (-a) else q * stepUp a) *
              (F (h.liftLeft (-N) (if s then 1 else -1)) - F h) +
            ∑ s : Bool, (if s then p * stepUp b else q * stepUp (-b)) *
              (F (h.liftRight N (if s then 1 else -1)) - F h)) +
          ∑ y : Place N m, ∑ σ : Equiv.Perm (Fin (m + 1)),
            k / ((m + 1)! : ℝ) * (F (h.redraw y σ) - F h)) := by
    rw [Rings.gen_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_prod_type]
    rfl
  -- the ends are not seen
  have e2 : ∀ s : ℤ, F (h.liftLeft (-N) s) = F h := fun s ↦ hF _ _ fun x hx ↦ by
    have h1 := hS x hx
    rw [Front.liftLeft_apply, if_neg (by omega)]
  have e3 : ∀ s : ℤ, F (h.liftRight N s) = F h := fun s ↦ hF _ _ fun x hx ↦ by
    have h1 := hS x hx
    rw [Front.liftRight_apply, if_neg (by omega)]
  -- sums over the inner sites
  have e4 : ∑ y : Inner N, p * (F (h.up y) - F h) =
      ∑ y ∈ Ioo (-(N : ℤ)) N, p * (F (h.up y) - F h) :=
    sum_coe_sort (Ioo (-(N : ℤ)) N) fun y ↦ p * (F (h.up y) - F h)
  have e5 : ∑ y : Inner N, q * (F (h.down y) - F h) =
      ∑ y ∈ Ioo (-(N : ℤ)) N, q * (F (h.down y) - F h) :=
    sum_coe_sort (Ioo (-(N : ℤ)) N) fun y ↦ q * (F (h.down y) - F h)
  have e6 : ∑ y : Place N m, ∑ σ : Equiv.Perm (Fin (m + 1)),
        k / ((m + 1)! : ℝ) * (F (h.redraw y σ) - F h) =
      ∑ y ∈ Ioo (-(N : ℤ)) N, k * (windowMean m y F h - F h) := by
    rw [sum_congr rfl fun (y : Place N m) _ ↦ sum_redraw m k y F h]
    refine (sum_coe_sort (Icc (-((N : ℤ) / 2)) ((N : ℤ) / 2 - m - 1))
      fun y ↦ k * (windowMean m y F h - F h)).trans (sum_subset (fun y hy ↦ ?_) fun y _ hy ↦ ?_)
    · rw [mem_Icc] at hy
      rw [mem_Ioo]
      omega
    · rw [mem_Icc] at hy
      have h1 : windowMean m y F h = F h := windowMean_unseen hF (fun x hx ↦ by
        have h2 := hS x hx
        omega) h
      rw [h1, sub_self, mul_zero]
  -- the line, where only the inner sites count
  have e7 : lineGen m p q k F h = ∑ y ∈ Ioo (-(N : ℤ)) N, (p * (F (h.up y) - F h) +
      q * (F (h.down y) - F h) + k * (windowMean m y F h - F h)) := by
    unfold lineGen
    refine tsum_eq_sum fun y hy ↦ ?_
    rw [mem_Ioo] at hy
    have h1 : y ∉ S := fun h2 ↦ by
      have h3 := hS y h2
      omega
    have h4 : windowMean m y F h = F h := windowMean_unseen hF (fun x hx ↦ by
      have h3 := hS x hx
      omega) h
    rw [up_unseen hF h1, down_unseen hF h1, h4]
    ring
  rw [e1, e4, e5, e6, e7, sum_add_distrib, sum_add_distrib]
  simp only [e2, e3, sub_self, mul_zero, sum_const_zero, zero_add]

end Middle

theorem exists_bound (S : Finset ℤ) : ∃ L : ℕ, ∀ x ∈ S, -(L : ℤ) ≤ x ∧ x ≤ L :=
  ⟨S.sup Int.natAbs, fun x hx ↦ by
    have h : x.natAbs ≤ S.sup Int.natAbs := le_sup hx
    omega⟩

/-- **The powers of the generators agree in large boxes.**  How large depends on the sites that `F`
sees and on the power, and on nothing else. -/
theorem exists_agree (m : ℕ) {p q k : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k) (S : Finset ℤ)
    (n : ℕ) : ∃ (S' : Finset ℤ) (N₀ : ℕ), ∀ F : Front → ℝ, Sees S F →
      Sees S' ((lineGen m p q k)^[n] F) ∧ ∀ N ≥ N₀, ∀ a b : ℝ,
        ((boxRule N m a b p q k).gen ^ n) F = (lineGen m p q k)^[n] F := by
  induction n with
  | zero => exact ⟨S, 0, fun F hF ↦ ⟨hF, fun _ _ _ _ ↦ by simp⟩⟩
  | succ n ih =>
    obtain ⟨S', N₀, ih⟩ := ih
    obtain ⟨L, hL⟩ := exists_bound S'
    have hs := boxRule_short (2 * (L + m + 2)) m 0 0 hp hq hk
    refine ⟨hs.reach S', max N₀ (2 * (L + m + 2)), fun F hF ↦ ?_⟩
    obtain ⟨h1, h2⟩ := ih F hF
    rw [Function.iterate_succ_apply']
    constructor
    · rw [← gen_eq_lineGen h1 hL le_rfl 0 0 p q k]
      exact hs.gen_sees h1
    · intro N hN a b
      rw [pow_succ', Module.End.mul_apply, h2 N ((le_max_left _ _).trans hN) a b]
      exact gen_eq_lineGen h1 hL ((le_max_right _ _).trans hN) a b p q k

/-- The bound for the powers of the generator on the line. -/
theorem lineGen_pow_le (m : ℕ) {p q k : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k) {S : Finset ℤ}
    {F : Front → ℝ} {B : ℝ} (hF : Sees S F) (hB : ∀ h, |F h| ≤ B) (n : ℕ) (h : Front) :
    |(lineGen m p q k)^[n] F h| ≤
      B * ((clocksAt m * (2 * (p + q + k)) * (#S + (m + 3 : ℕ))) ^ n * (n ! : ℝ)) := by
  obtain ⟨_, N₀, h1⟩ := exists_agree m hp hq hk S n
  rw [← (h1 F hF).2 N₀ le_rfl 0 0]
  exact (boxRule_short N₀ m 0 0 hp hq hk).gen_pow_le hF hB n h

end FiniteRangeExclusion.Growth.Line
