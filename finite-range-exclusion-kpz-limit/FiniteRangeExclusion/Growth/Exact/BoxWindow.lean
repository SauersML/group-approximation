/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Exact.FrontLift
public import FiniteRangeExclusion.Growth.Exact.RingBoxStatement
public import FiniteRangeExclusion.Growth.Exact.WindowStart
public import FiniteRangeExclusion.Growth.Variance.Box

/-!
# From a large box to a window

`box_near`: the box of size `N` starts in equilibrium at slope `0`, with the height `0` at the site
`0`.  If the window of size `M ≤ N` decides the mean of `f (h_t z - h_0 x)` up to `ε`
(`SettlesGap`), then this mean is, up to `ε`, the one in the window with a start of `2 * M`
independent fair steps.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Exact

open Corner Rings Variance

variable {L M N : ℕ} {c : ℝ}

/-! ### The clocks -/

/-- An inner site of a small box is one of a large box. -/
def widen (h : M ≤ N) (j : Inner M) : Inner N :=
  ⟨j, by
    have h1 := mem_Ioo.1 j.2
    exact mem_Ioo.2 ⟨by omega, by omega⟩⟩

/-- The clocks of the box near the site `0`. -/
def boxClock (h : M ≤ N) (m : ℕ) : Inner M ⊕ Inner M → BoxClock N m :=
  Sum.elim (fun j ↦ Sum.inl (Sum.inl (widen h j))) fun j ↦ Sum.inl (Sum.inr (widen h j))

theorem abs_front_le (h : Front) (x : ℤ) : |h x| ≤ |h 0| + |x| := by
  have h1 : Steps x.natAbs fun y ↦ h y - h 0 := fun y _ _ ↦ by
    have h2 := h.step y
    change h (y + 1) - h 0 = h y - h 0 + 1 ∨ h (y + 1) - h 0 = h y - h 0 - 1
    omega
  have h2 : |h x - h 0| ≤ |x| := h1.abs_le (sub_self _) (by omega) (by omega)
  have h3 := abs_sub_abs_le_abs_sub (h x) (h 0)
  linarith

/-- Functions of one height that grow at most exponentially are tame. -/
theorem tame_at {m : ℕ} {a b p q k : ℝ} {f : ℤ → ℝ} (hf : Mild f) (x : ℤ) :
    (boxRule N m a b p q k).Tame fun h : Front ↦ f (h x) := by
  obtain ⟨A, B, hA, hf⟩ := hf
  have h1 : (boxRule N m a b p q k).Tame fun h : Front ↦ Real.exp (|B| * |(h 0 : ℝ)|) := by
    refine tame_mild (F := fun u ↦ Real.exp (|B| * |(u : ℝ)|))
      ⟨1, |B|, zero_le_one, fun u K _ h1 h2 ↦ ?_⟩
    have h3 : |(u : ℝ)| ≤ K := by exact_mod_cast abs_le.2 ⟨h1, h2⟩
    change |Real.exp (|B| * |(u : ℝ)|)| ≤ _
    rw [Real.abs_exp, one_mul]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h3 (abs_nonneg B))
  refine tame_of_abs_le h1 (mul_nonneg hA (Real.exp_pos (|B| * |(x : ℝ)|)).le) fun h ↦ ?_
  change |f (h x)| ≤ A * Real.exp (|B| * |(x : ℝ)|) * |Real.exp (|B| * |(h 0 : ℝ)|)|
  have h3 := hf (h x) |h x| (abs_nonneg _) (neg_abs_le _) (le_abs_self _)
  rw [Real.abs_exp, mul_assoc, ← Real.exp_add]
  refine h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA)
  have h4 : ((|h x| : ℤ) : ℝ) ≤ |(h 0 : ℝ)| + |(x : ℝ)| := by exact_mod_cast abs_front_le h x
  have h5 : (0 : ℝ) ≤ ((|h x| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg (h x)
  have h6 := mul_le_mul (le_abs_self B) h4 h5 (abs_nonneg B)
  linarith

/-- **A large box shows the window**, with any slopes at its ends. -/
theorem shows_box (hc : 0 ≤ c) (h : M ≤ N) (m : ℕ) (a b : ℝ) :
    Shows (boxRule N m a b (1 + c) c 0) (fun g : Front ↦ g.1) (fun _ ↦ True) c M
      (boxClock h m) where
  nonneg := boxRule_nonneg (by linarith) hc le_rfl
  inj := by
    have key : ∀ i j : Inner M, widen h i = widen h j → i = j := by
      intro i j e
      have e1 : ((widen h i : Inner N) : ℤ) = (widen h j : Inner N) := congrArg Subtype.val e
      exact Subtype.ext e1
    rintro (i | i) (j | j) e
    · exact congrArg Sum.inl (key i j (Sum.inl.inj (Sum.inl.inj e)))
    · exact absurd (Sum.inl.inj e) Sum.inl_ne_inr
    · exact absurd (Sum.inl.inj e) Sum.inr_ne_inl
    · exact congrArg Sum.inr (key i j (Sum.inr.inj (Sum.inl.inj e)))
  rate := by
    rintro (j | j)
    · rfl
    · rfl
  near := by
    rintro (j | j) g y _ _
    · change (g.up (j : ℤ)).1 y = lift (j : ℤ) g.1 y
      rw [lift_front]
    · change (g.down (j : ℤ)).1 y = drop (j : ℤ) g.1 y
      rw [drop_front]
  far := by
    rintro ((z | z) | (s | s) | w) hi
    · refine Or.inr fun g y h1 h2 ↦ ?_
      have e : y ≠ (z : ℤ) := fun e ↦ hi ⟨Sum.inl ⟨y, mem_Ioo.2 ⟨h1, h2⟩⟩, by
        have e1 : widen h ⟨y, mem_Ioo.2 ⟨h1, h2⟩⟩ = z := Subtype.ext e
        change (Sum.inl (Sum.inl (widen h ⟨y, mem_Ioo.2 ⟨h1, h2⟩⟩)) : BoxClock N m) = _
        rw [e1]⟩
      change (g.up (z : ℤ)).1 y = g.1 y
      rw [← lift_front, lift_ne e]
    · refine Or.inr fun g y h1 h2 ↦ ?_
      have e : y ≠ (z : ℤ) := fun e ↦ hi ⟨Sum.inr ⟨y, mem_Ioo.2 ⟨h1, h2⟩⟩, by
        have e1 : widen h ⟨y, mem_Ioo.2 ⟨h1, h2⟩⟩ = z := Subtype.ext e
        change (Sum.inl (Sum.inr (widen h ⟨y, mem_Ioo.2 ⟨h1, h2⟩⟩)) : BoxClock N m) = _
        rw [e1]⟩
      change (g.down (z : ℤ)).1 y = g.1 y
      rw [← drop_front, drop_ne e]
    · refine Or.inr fun g y h1 _ ↦ ?_
      change Front.liftLeft (-(N : ℤ)) (if s then 1 else -1) g y = g y
      rw [Front.liftLeft_apply, if_neg (by omega : ¬ y ≤ -(N : ℤ))]
    · refine Or.inr fun g y _ h2 ↦ ?_
      change Front.liftRight (N : ℤ) (if s then 1 else -1) g y = g y
      rw [Front.liftRight_apply, if_neg (by omega : ¬ (N : ℤ) ≤ y)]
    · refine Or.inl ?_
      change (0 : ℝ) / _ = 0
      exact zero_div _
  keeps := fun _ _ _ ↦ trivial
  steps := fun g _ y _ _ ↦ g.step y
  tame := fun x _ _ _ hf ↦ tame_at hf x

/-! ### The start -/

/-- The front of the box of size `L + 1` with the height `0` at the site `0` whose step after the
left end plus `k` goes up if `k ∈ A`. -/
def frontOf (L : ℕ) (A : Finset ℕ) : Front :=
  cornerFront L fun j ↦ decide ((j : ℕ) ∈ A)

theorem cornerFront_eq (σ : Fin (2 * L + 1 + 1) → Bool) :
    cornerFront L σ = frontOf L (upSet σ) := by
  refine congrArg (cornerFront L) (funext fun j ↦ ?_)
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact (mem_upSet σ j).symm

theorem frontOf_step (A : Finset ℕ) {k : ℕ} (hk : k < 2 * (L + 1)) :
    frontOf L A ((k : ℤ) - ((L + 1 : ℕ) : ℤ) + 1) =
      frontOf L A ((k : ℤ) - ((L + 1 : ℕ) : ℤ)) + if k ∈ A then 1 else -1 := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin (2 * L + 1 + 1) → Bool, σ =
      fun j : Fin (2 * L + 1 + 1) ↦ decide ((j : ℕ) ∈ A) := ⟨_, rfl⟩
  have v0 : cornerFront L σ ((k : ℤ) - ((L + 1 : ℕ) : ℤ)) =
      path (upSet σ) k - path (upSet σ) (L + 1) := view_cornerFront σ hk.le
  have v1 : cornerFront L σ (((k + 1 : ℕ) : ℤ) - ((L + 1 : ℕ) : ℤ)) =
      path (upSet σ) (k + 1) - path (upSet σ) (L + 1) := view_cornerFront σ (by omega)
  have e : (k : ℤ) - ((L + 1 : ℕ) : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) - ((L + 1 : ℕ) : ℤ) := by omega
  have m : k ∈ upSet σ ↔ k ∈ A := by
    have m1 := mem_upSet σ ⟨k, by omega⟩
    rw [hσ] at m1 ⊢
    exact m1.trans decide_eq_true_iff
  have e1 : frontOf L A = cornerFront L σ := by rw [hσ, frontOf]
  rw [path_succ (upSet σ) k] at v1
  rw [e1, e, v1, v0]
  by_cases hA : k ∈ A
  · rw [if_pos hA, if_pos (m.2 hA)]
    ring
  · rw [if_neg hA, if_neg fun i ↦ hA (m.1 i)]
    ring

/-- Near the site `0` the start of the box is a start of the window. -/
theorem frontOf_eq_startOf (h : M ≤ L + 1) (A : Finset ℕ) {y : ℤ} (h1 : -(M : ℤ) ≤ y)
    (h2 : y ≤ M) :
    frontOf L A y = startOf M {i ∈ range (2 * M) | L + 1 - M + i ∈ A} y := by
  refine eq_startOf (h := (frontOf L A).1) (cornerFront_zero L _) (fun n hn ↦ ?_) h1 h2
  have k := frontOf_step (L := L) A (k := L + 1 - M + n) (by omega)
  have e : ((L + 1 - M + n : ℕ) : ℤ) - ((L + 1 : ℕ) : ℤ) = -(M : ℤ) + n := by omega
  have m : n ∈ ({i ∈ range (2 * M) | L + 1 - M + i ∈ A} : Finset ℕ) ↔ L + 1 - M + n ∈ A := by
    rw [mem_filter, mem_range]
    exact and_iff_right hn
  rw [e] at k
  by_cases hA : L + 1 - M + n ∈ A
  · rw [if_pos hA] at k
    rw [if_pos (m.2 hA)]
    exact k
  · rw [if_neg hA] at k
    rw [if_neg fun i ↦ hA (m.1 i)]
    exact k

theorem stepUp_zero : stepUp 0 = 1 / 2 := by
  rw [stepUp, Real.exp_zero, Real.cosh_zero, mul_one]

/-- **From large boxes to the window.** -/
theorem box_near (hc : 0 ≤ c) {f : ℤ → ℝ} {t ε : ℝ} {x z : ℤ}
    (h : SettlesGap M f c t x z ε) (hN : 0 < N) (hMN : M ≤ N) (m : ℕ) :
    |gapMean N m c t x z f - coin (fun _ ↦ 1 / 2) (2 * M) (fromStart M f c t x z)| ≤ ε := by
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  have e1 := cornerMean_eq_coin (L := L) 0 0
    (f := fun h : Front ↦ (boxRule (L + 1) m 0 0 (1 + c) c 0).semi t
      (fun g : Front ↦ f (g z - h x)) h)
    (G := fun A ↦ (boxRule (L + 1) m 0 0 (1 + c) c 0).semi t
      (fun g : Front ↦ f (g z - frontOf L A x)) (frontOf L A)) fun σ ↦
        congrArg (fun h : Front ↦ (boxRule (L + 1) m 0 0 (1 + c) c 0).semi t
          (fun g : Front ↦ f (g z - h x)) h) (cornerFront_eq σ)
  have e2 : split (L + 1) (stepUp 0) (stepUp 0) = fun _ ↦ 1 / 2 := by
    funext k
    rw [stepUp_zero, split, ite_self]
  rw [gapMean, e1, e2, ← coin_window (a := L + 1 - M) (n := 2 * M) (m := 2 * (L + 1)) (by omega)
    (1 / 2) (fromStart M f c t x z)]
  refine abs_coin_sub_le ⟨by norm_num, by norm_num⟩ fun A _ ↦ ?_
  have hs := shows_box (N := L + 1) hc hMN m 0 0
  obtain ⟨g, hg⟩ : ∃ g, g = frontOf L A := ⟨_, rfl⟩
  have g0 : g 0 = 0 := by
    rw [hg]
    exact cornerFront_zero L _
  have h1 : |g x| ≤ |x| := (hs.steps g trivial).abs_le g0 h.1.1 h.1.2
  have h2 := h.2 _ h1
  have h3 : |g z| ≤ |z| := (hs.steps g trivial).abs_le g0 h2.1.1.le h2.1.2.le
  have h4 : |((g z : ℤ) : ℝ)| ≤ |(z : ℝ)| := by exact_mod_cast h3
  have h5 : ∀ y : ℤ, -(M : ℤ) ≤ y → y ≤ M →
      g y = startOf M {i ∈ range (2 * M) | L + 1 - M + i ∈ A} y := fun y a1 a2 ↦ by
    rw [hg]
    exact frontOf_eq_startOf hMN A a1 a2
  have h6 := h2.2 hs (ω := g) trivial
    (steps_startOf M {i ∈ range (2 * M) | L + 1 - M + i ∈ A})
    (fun y a1 a2 ↦ h5 y a1.le a2.le) h4
  change |(boxRule (L + 1) m 0 0 (1 + c) c 0).semi t (fun g : Front ↦ f (g z - frontOf L A x))
    (frontOf L A) - fromStart M f c t x z {i ∈ range (2 * M) | L + 1 - M + i ∈ A}| ≤ ε
  rw [fromStart, ← h5 x h.1.1 h.1.2, ← hg]
  exact h6

end FiniteRangeExclusion.Growth.Exact
