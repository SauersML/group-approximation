/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Loops.Put
public import FiniteRangeExclusion.Growth.Window.Order
public import FiniteRangeExclusion.Growth.Window.RingStatement
public import FiniteRangeExclusion.Growth.Window.Small
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# A matrix on the paths in a window acts on functions of the heights on a ring

`insertPath x s h` replaces the path of `h` in the window at `x` by the path with the steps `s`.  This
is compatible with the order (`insertPath_le`), so a matrix that keeps order in the window keeps the
order of functions on the ring (`orderOp_act`).  Exchanging the old and the new path in the window is
an involution, so the adjoint of `K` in the window is the transposed matrix (`dual_act`), and a sum
over all heights is the sum of the means over the classes (`tsum_classMean`).
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix

namespace FiniteRangeExclusion.Growth.Window

open Sign (Op Bdd Dual)

variable {N m : ℕ}

/-! ### Paths in the window -/

theorem rise_eq_height (s : Steps m) : Loops.rise s = height s (m + 1) :=
  (Loops.sum_lt_all s).symm

theorem height_site (h : RingHeight N) (x : ZMod N) {k : ℕ} (hk : k ≤ m + 1) :
    h.1 (x + (k : ZMod N)) = h.1 x + height (stepsAt m x h) k :=
  Loops.height_eq_sum h.2 x k hk

/-- Two height functions differ by an even number everywhere. -/
theorem even_sub [NeZero N] (h g : RingHeight N) (x : ZMod N) : Even (g.1 x - h.1 x) := by
  have h1 := height_site (m := (x - 0).val) h 0 (Nat.le_succ _)
  have h2 := height_site (m := (x - 0).val) g 0 (Nat.le_succ _)
  rw [Loops.add_val_sub] at h1 h2
  have h3 := (g.2.1.sub h.2.1).add
    (even_height_sub (stepsAt (x - 0).val 0 h) (stepsAt (x - 0).val 0 g) (x - 0).val)
  have e : g.1 x - h.1 x = g.1 0 - h.1 0 + (height (stepsAt (x - 0).val 0 g) (x - 0).val -
      height (stepsAt (x - 0).val 0 h) (x - 0).val) := by
    rw [h1, h2]
    ring
  rw [e]
  exact h3

theorem below_stepsAt {h g : RingHeight N} (hg : ∀ j, h.1 j ≤ g.1 j) (x : ZMod N) :
    Below (h.1 x) (stepsAt m x h) (g.1 x) (stepsAt m x g) := by
  intro k
  rcases le_total k (m + 1) with hk | hk
  · rw [← height_site h x hk, ← height_site g x hk]
    exact hg _
  · rw [height_of_ge _ hk, height_of_ge _ hk, ← height_site h x le_rfl, ← height_site g x le_rfl]
    exact hg _

theorem rise_eq {x : ZMod N} {s : Steps m} {h : RingHeight N} (e : SameEnds (stepsAt m x h) s) :
    Loops.rise s = Loops.rise (Loops.steps (m + 1) x h.1) := by
  rw [rise_eq_height, rise_eq_height]
  exact e.symm

variable [NeZero N]

theorem insertPath_val (hN : m + 1 < N) {x : ZMod N} {s : Steps m} {h : RingHeight N}
    (e : SameEnds (stepsAt m x h) s) : (insertPath x s h).1 = Loops.put x s h.1 := by
  have h1 : SameEnds (stepsAt m x h) s ∧ Loops.IsHeight (Loops.put x s h.1) :=
    ⟨e, Loops.isHeight_put h.2 hN (rise_eq e)⟩
  unfold insertPath
  rw [dif_pos h1]

theorem stepsAt_insertPath (hN : m + 1 < N) {x : ZMod N} {s : Steps m} {h : RingHeight N}
    (e : SameEnds (stepsAt m x h) s) : stepsAt m x (insertPath x s h) = s := by
  unfold stepsAt
  rw [insertPath_val hN e]
  exact Loops.steps_put h.2 hN (rise_eq e)

theorem insertPath_insertPath (hN : m + 1 < N) {x : ZMod N} {s s' : Steps m} {h : RingHeight N}
    (e : SameEnds (stepsAt m x h) s) (e' : SameEnds s s') :
    insertPath x s' (insertPath x s h) = insertPath x s' h := by
  have h1 : SameEnds (stepsAt m x (insertPath x s h)) s' := by
    rw [stepsAt_insertPath hN e]
    exact e'
  refine Subtype.ext ?_
  rw [insertPath_val hN h1, insertPath_val hN e, insertPath_val hN (e.trans e'), Loops.put_put]

theorem insertPath_self (hN : m + 1 < N) (x : ZMod N) (h : RingHeight N) :
    insertPath x (stepsAt m x h) h = h := by
  refine Subtype.ext ?_
  rw [insertPath_val hN (SameEnds.refl _)]
  exact Loops.put_steps h.2 x

/-- **Inserting ordered paths keeps the order.** -/
theorem insertPath_le (hN : m + 1 < N) {x : ZMod N} {s t : Steps m} {h g : RingHeight N}
    (hs : SameEnds (stepsAt m x h) s) (ht : SameEnds (stepsAt m x g) t)
    (hb : Below (h.1 x) s (g.1 x) t) (hg : ∀ j, h.1 j ≤ g.1 j) :
    insertPath x s h ≤ insertPath x t g := by
  have key : ∀ j, (insertPath x s h).1 j ≤ (insertPath x t g).1 j := by
    intro j
    rw [insertPath_val hN hs, insertPath_val hN ht]
    by_cases hj : (j - x).val < m + 1
    · rw [Loops.put_of_lt s h.1 hj, Loops.put_of_lt t g.1 hj]
      exact hb (j - x).val
    · rw [Loops.put_of_ge s h.1 (not_lt.1 hj), Loops.put_of_ge t g.1 (not_lt.1 hj)]
      exact hg j
  exact key

/-! ### Order -/

theorem increasingOn_insertPath (hN : m + 1 < N) {G : RingHeight N → ℝ} (hG : Monotone G)
    (x : ZMod N) (h : RingHeight N) :
    IncreasingOn (stepsAt m x h) fun s ↦ G (insertPath x s h) := by
  intro s t hs ht hb
  refine hG (insertPath_le hN hs ht (fun k ↦ ?_) fun j ↦ le_rfl)
  have h1 := hb k
  rw [zero_add, zero_add] at h1
  exact add_le_add le_rfl h1

/-- A matrix that keeps order in the window keeps the order of functions on the ring. -/
theorem orderOp_act (hN : m + 1 < N) {K : Matrix (Steps m) (Steps m) ℝ} (hK : KeepsOrder K)
    (h0 : ∀ s t, 0 ≤ K s t) (h1 : ∀ s, ∑ t, K s t = 1) (x : ZMod N) : OrderOp 1 (act K x) := by
  refine ⟨fun G M hG h ↦ ?_, fun G _ hG h g hhg ↦ ?_, fun G _ hG h ↦ ?_⟩
  · change |∑ s, K (stepsAt m x h) s * G (insertPath x s h)| ≤ 1 * M
    rw [← h1 (stepsAt m x h), Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (h0 _ _)]
    exact mul_le_mul_of_nonneg_left (hG _) (h0 _ _)
  · have hhg' : ∀ j, h.1 j ≤ g.1 j := hhg
    exact hK (h.1 x) (g.1 x) (stepsAt m x h) (stepsAt m x g) (fun s ↦ G (insertPath x s h))
      (fun s ↦ G (insertPath x s g)) (even_sub h g x) (below_stepsAt hhg' x)
      (increasingOn_insertPath hN hG x h) (increasingOn_insertPath hN hG x g)
      fun s t hs ht hb ↦ hG (insertPath_le hN hs ht hb hhg')
  · exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (h0 _ _) (hG _)

/-- The action at a height function that arises by inserting a path. -/
theorem act_insertPath (hN : m + 1 < N) {K : Matrix (Steps m) (Steps m) ℝ}
    (hK : ∀ s t, K s t ≠ 0 → SameEnds s t) (F : RingHeight N → ℝ) {x : ZMod N} {s : Steps m}
    {h : RingHeight N} (e : SameEnds (stepsAt m x h) s) :
    act K x F (insertPath x s h) = (K *ᵥ fun t ↦ F (insertPath x t h)) s := by
  change ∑ t, K (stepsAt m x (insertPath x s h)) t * F (insertPath x t (insertPath x s h)) =
    ∑ t, K s t * F (insertPath x t h)
  rw [stepsAt_insertPath hN e]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h1 : K s t = 0
  · rw [h1, zero_mul, zero_mul]
  · rw [insertPath_insertPath hN e (hK s t h1)]

omit [NeZero N] in
theorem act_sub (K K' : Matrix (Steps m) (Steps m) ℝ) (x : ZMod N) :
    act (K - K') x = act K x - act K' x := by
  refine LinearMap.ext fun F ↦ funext fun h ↦ ?_
  change ∑ s, (K (stepsAt m x h) s - K' (stepsAt m x h) s) * F (insertPath x s h) =
    ∑ s, K (stepsAt m x h) s * F (insertPath x s h) -
      ∑ s, K' (stepsAt m x h) s * F (insertPath x s h)
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ sub_mul _ _ _

omit [NeZero N] in
theorem act_add (K K' : Matrix (Steps m) (Steps m) ℝ) (x : ZMod N) :
    act (K + K') x = act K x + act K' x := by
  refine LinearMap.ext fun F ↦ funext fun h ↦ ?_
  change ∑ s, (K (stepsAt m x h) s + K' (stepsAt m x h) s) * F (insertPath x s h) =
    ∑ s, K (stepsAt m x h) s * F (insertPath x s h) +
      ∑ s, K' (stepsAt m x h) s * F (insertPath x s h)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ add_mul _ _ _

omit [NeZero N] in
theorem act_smul (c : ℝ) (K : Matrix (Steps m) (Steps m) ℝ) (x : ZMod N) :
    act (c • K) x = c • act K x := by
  refine LinearMap.ext fun F ↦ funext fun h ↦ ?_
  change ∑ s, c * K (stepsAt m x h) s * F (insertPath x s h) =
    c * ∑ s, K (stepsAt m x h) s * F (insertPath x s h)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ mul_assoc _ _ _

theorem act_one (hN : m + 1 < N) (x : ZMod N) :
    act (1 : Matrix (Steps m) (Steps m) ℝ) x = 1 := by
  refine LinearMap.ext fun F ↦ funext fun h ↦ ?_
  change ∑ s, (1 : Matrix (Steps m) (Steps m) ℝ) (stepsAt m x h) s * F (insertPath x s h) = F h
  rw [Finset.sum_eq_single (stepsAt m x h)]
  · rw [Matrix.one_apply_eq, one_mul, insertPath_self hN]
  · intro s _ hs
    rw [Matrix.one_apply_ne hs.symm, zero_mul]
  · intro h1
    exact absurd (mem_univ _) h1

/-! ### The involution that exchanges the old and the new path -/

/-- The new path is inserted and the old path is remembered. -/
noncomputable def swapPath (x : ZMod N) (p : RingHeight N × Steps m) : RingHeight N × Steps m :=
  if SameEnds (stepsAt m x p.1) p.2 then (insertPath x p.2 p.1, stepsAt m x p.1) else p

omit [NeZero N] in
theorem swapPath_pos {x : ZMod N} {h : RingHeight N} {s : Steps m}
    (e : SameEnds (stepsAt m x h) s) : swapPath x (h, s) = (insertPath x s h, stepsAt m x h) :=
  if_pos e

omit [NeZero N] in
theorem swapPath_neg {x : ZMod N} {h : RingHeight N} {s : Steps m}
    (e : ¬ SameEnds (stepsAt m x h) s) : swapPath x (h, s) = (h, s) :=
  if_neg e

theorem swapPath_involutive (hN : m + 1 < N) (x : ZMod N) :
    Function.Involutive (swapPath (m := m) x) := by
  rintro ⟨h, s⟩
  by_cases e : SameEnds (stepsAt m x h) s
  · have h1 := stepsAt_insertPath hN e
    have e' : SameEnds (stepsAt m x (insertPath x s h)) (stepsAt m x h) := by
      rw [h1]
      exact e.symm
    rw [swapPath_pos e, swapPath_pos e', h1, insertPath_insertPath hN e e.symm, insertPath_self hN]
  · rw [swapPath_neg e, swapPath_neg e]

omit [NeZero N] in
/-- A function on pairs with a summable bound for each height function is summable. -/
theorem summable_pairs {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {Φ : RingHeight N × Steps m → E} {u : RingHeight N → ℝ} (hu : Summable u)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ g s, ‖Φ (g, s)‖ ≤ |u g| * C) : Summable Φ := by
  have h1 : Summable fun _ : Steps m ↦ C := (hasSum_fintype _).summable
  have h2 : Summable fun p : RingHeight N × Steps m ↦ |u p.1| * C :=
    hu.abs.mul_of_nonneg h1 (fun g ↦ abs_nonneg _) fun _ ↦ hC
  exact Summable.of_norm_bounded h2 fun p ↦ h p.1 p.2

omit [NeZero N] in
theorem tsum_pairs {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {Φ : RingHeight N × Steps m → E} (h : Summable Φ) :
    (Summable fun g ↦ ∑ s, Φ (g, s)) ∧ ∑' g, ∑ s, Φ (g, s) = ∑' p, Φ p := by
  have h1 := h.prod
  have h2 := h.tsum_prod
  simp only [tsum_fintype] at h1 h2
  exact ⟨h1, h2.symm⟩

/-- **A sum over all pairs may be taken after the exchange.** -/
theorem tsum_swapPath {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] (hN : m + 1 < N)
    (x : ZMod N) {Φ Ψ : RingHeight N × Steps m → E} (h : ∀ p, Φ (swapPath x p) = Ψ p)
    (hΨ : Summable Ψ) : (Summable fun g ↦ ∑ s, Φ (g, s)) ∧
      ∑' g, ∑ s, Φ (g, s) = ∑' g, ∑ s, Ψ (g, s) := by
  let e : Equiv.Perm (RingHeight N × Steps m) := (swapPath_involutive hN x).toPerm
  have he : ∀ p, Φ (e p) = Ψ p := h
  have hΦ : Summable Φ := by
    rw [← e.summable_iff, show Φ ∘ e = Ψ from funext he]
    exact hΨ
  have h2 := tsum_pairs hΦ
  have h3 := tsum_pairs hΨ
  have h4 : ∑' p, Ψ p = ∑' p, Φ p := by
    rw [← e.tsum_eq Φ]
    exact tsum_congr fun p ↦ (he p).symm
  exact ⟨h2.1, by rw [h2.2, h3.2, h4]⟩

/-- **The transposed matrix is the adjoint.** -/
theorem tsum_act (hN : m + 1 < N) {K : Matrix (Steps m) (Steps m) ℝ}
    (hK : ∀ s t, K s t ≠ 0 → SameEnds s t) (x : ZMod N) {g f : RingHeight N → ℝ} (hg : Bdd g)
    (hf : Summable f) : (Summable fun h ↦ g h * act K x f h) ∧
      ∑' h, g h * act K x f h = ∑' h, act Kᵀ x g h * f h := by
  obtain ⟨M, hM⟩ := hg
  let Φ : RingHeight N × Steps m → ℝ := fun p ↦
    g p.1 * (K (stepsAt m x p.1) p.2 * f (insertPath x p.2 p.1))
  let Ψ : RingHeight N × Steps m → ℝ := fun p ↦
    K p.2 (stepsAt m x p.1) * g (insertPath x p.2 p.1) * f p.1
  have he : ∀ p, Φ (swapPath x p) = Ψ p := by
    rintro ⟨h, s⟩
    by_cases h1 : SameEnds (stepsAt m x h) s
    · rw [swapPath_pos h1]
      change g (insertPath x s h) * (K (stepsAt m x (insertPath x s h)) (stepsAt m x h) *
        f (insertPath x (stepsAt m x h) (insertPath x s h))) =
          K s (stepsAt m x h) * g (insertPath x s h) * f h
      rw [stepsAt_insertPath hN h1, insertPath_insertPath hN h1 h1.symm, insertPath_self hN]
      ring
    · have h2 : K (stepsAt m x h) s = 0 := by
        by_contra h3
        exact h1 (hK _ _ h3)
      have h3 : K s (stepsAt m x h) = 0 := by
        by_contra h4
        exact h1 (hK _ _ h4).symm
      rw [swapPath_neg h1]
      change g h * (K (stepsAt m x h) s * f (insertPath x s h)) =
        K s (stepsAt m x h) * g (insertPath x s h) * f h
      rw [h2, h3, zero_mul, mul_zero, zero_mul, zero_mul]
  have hΨ : Summable Ψ := by
    refine summable_pairs hf (C := mass K * |M|) (mul_nonneg (mass_nonneg K) (abs_nonneg M))
      fun h s ↦ ?_
    change |K s (stepsAt m x h) * g (insertPath x s h) * f h| ≤ |f h| * (mass K * |M|)
    rw [abs_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (entry_le_mass K _ _)
      ((hM _).trans (le_abs_self M)) (abs_nonneg _) (mass_nonneg K)) (abs_nonneg _)
  have h1 := tsum_swapPath hN x he hΨ
  have e1 : ∀ h, ∑ s, Φ (h, s) = g h * act K x f h := by
    intro h
    change ∑ s, g h * (K (stepsAt m x h) s * f (insertPath x s h)) =
      g h * ∑ s, K (stepsAt m x h) s * f (insertPath x s h)
    rw [Finset.mul_sum]
  have e2 : ∀ h, ∑ s, Ψ (h, s) = act Kᵀ x g h * f h := by
    intro h
    change ∑ s, K s (stepsAt m x h) * g (insertPath x s h) * f h =
      (∑ s, K s (stepsAt m x h) * g (insertPath x s h)) * f h
    rw [Finset.sum_mul]
  simp only [e1, e2] at h1
  exact h1

omit [NeZero N] in
/-- The action has a bound. -/
theorem abs_act_le (K : Matrix (Steps m) (Steps m) ℝ) (x : ZMod N) {g : RingHeight N → ℝ} {M : ℝ}
    (hg : ∀ h, |g h| ≤ M) (h : RingHeight N) : |act K x g h| ≤ mass K * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg h)
  change |∑ s, K (stepsAt m x h) s * g (insertPath x s h)| ≤ mass K * M
  calc |∑ s, K (stepsAt m x h) s * g (insertPath x s h)|
      ≤ ∑ s, |K (stepsAt m x h) s| * M := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hg _) (abs_nonneg _)
    _ = (∑ s, |K (stepsAt m x h) s|) * M := (Finset.sum_mul _ _ _).symm
    _ ≤ mass K * M := mul_le_mul_of_nonneg_right (row_le_mass K _) hM

/-- **The adjoint of a matrix in a window**, in the sense of the operators on functions. -/
theorem dual_act (hN : m + 1 < N) {K : Matrix (Steps m) (Steps m) ℝ}
    (hK : ∀ s t, K s t ≠ 0 → SameEnds s t) (x : ZMod N) :
    Dual (fun _ : RingHeight N ↦ 1) (act K x) (act Kᵀ x) := by
  refine ⟨⟨mass (K.map fun r ↦ |r|)ᵀ, fun f hf ↦ ?_⟩, ⟨mass Kᵀ, fun g M hg ↦ abs_act_le Kᵀ x hg⟩,
    fun f g hf hg ↦ ?_⟩
  · simp only [one_mul] at hf ⊢
    have h1 := tsum_act hN hK x (g := fun _ ↦ 1) ⟨1, fun _ ↦ le_of_eq abs_one⟩ hf
    simp only [one_mul] at h1
    refine ⟨h1.1, ?_⟩
    have hK' : ∀ s t, (K.map fun r ↦ |r|) s t ≠ 0 → SameEnds s t := fun s t h ↦
      hK s t fun h2 ↦ h (by rw [Matrix.map_apply, h2, abs_zero])
    have h2 := tsum_act hN hK' x (g := fun _ ↦ 1) ⟨1, fun _ ↦ le_of_eq abs_one⟩ hf.abs
    simp only [one_mul] at h2
    have h3 : ∀ h, |act K x f h| ≤ act (K.map fun r ↦ |r|) x (fun h ↦ |f h|) h := by
      intro h
      change |∑ s, K (stepsAt m x h) s * f (insertPath x s h)| ≤
        ∑ s, |K (stepsAt m x h) s| * |f (insertPath x s h)|
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
      exact le_of_eq (abs_mul _ _)
    have h4 : ∀ h, act (K.map fun r ↦ |r|)ᵀ x (fun _ ↦ 1) h * |f h| ≤
        mass (K.map fun r ↦ |r|)ᵀ * |f h| := by
      intro h
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have h5 := abs_act_le (K.map fun r ↦ |r|)ᵀ x (g := fun _ : RingHeight N ↦ 1)
        (fun _ ↦ le_of_eq abs_one) h
      rw [mul_one] at h5
      exact (le_abs_self _).trans h5
    have h5 : Summable fun h ↦ act (K.map fun r ↦ |r|)ᵀ x (fun _ : RingHeight N ↦ 1) h * |f h| := by
      refine Summable.of_norm_bounded (hf.abs.mul_left (mass (K.map fun r ↦ |r|)ᵀ)) fun h ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_abs]
      have h6 := abs_act_le (K.map fun r ↦ |r|)ᵀ x (g := fun _ : RingHeight N ↦ 1)
        (fun _ ↦ le_of_eq abs_one) h
      rw [mul_one] at h6
      exact mul_le_mul_of_nonneg_right h6 (abs_nonneg _)
    calc ∑' h, |act K x f h| ≤ ∑' h, act (K.map fun r ↦ |r|) x (fun h ↦ |f h|) h :=
          h1.1.abs.tsum_le_tsum h3 h2.1
      _ = ∑' h, act (K.map fun r ↦ |r|)ᵀ x (fun _ ↦ 1) h * |f h| := h2.2
      _ ≤ ∑' h, mass (K.map fun r ↦ |r|)ᵀ * |f h| :=
          h5.tsum_le_tsum h4 (hf.abs.mul_left _)
      _ = mass (K.map fun r ↦ |r|)ᵀ * ∑' h, |f h| := tsum_mul_left
  · simp only [one_mul] at hf ⊢
    exact (tsum_act hN hK x hg hf).2

/-! ### Means over classes -/

/-- The matrix of the uniform mean over a class. -/
noncomputable def meanMat (m : ℕ) : Matrix (Steps m) (Steps m) ℝ :=
  Matrix.of fun s t ↦ if SameEnds s t then (#{u : Steps m | SameEnds s u} : ℝ)⁻¹ else 0

theorem meanMat_mulVec (φ : Steps m → ℝ) (s : Steps m) : (meanMat m *ᵥ φ) s = classMean s φ := by
  change ∑ t, (if SameEnds s t then (#{u : Steps m | SameEnds s u} : ℝ)⁻¹ else 0) * φ t = _
  rw [classMean, div_eq_inv_mul, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [ite_mul, zero_mul]

theorem meanMat_transpose (m : ℕ) : (meanMat m)ᵀ = meanMat m := by
  ext s t
  change (if SameEnds t s then (#{u : Steps m | SameEnds t u} : ℝ)⁻¹ else 0) =
    if SameEnds s t then (#{u : Steps m | SameEnds s u} : ℝ)⁻¹ else 0
  by_cases h : SameEnds s t
  · rw [if_pos h, if_pos h.symm]
    have e : (univ.filter fun u : Steps m ↦ SameEnds t u) =
        univ.filter fun u : Steps m ↦ SameEnds s u :=
      Finset.filter_congr fun u _ ↦ ⟨fun h1 ↦ h.trans h1, fun h1 ↦ h.symm.trans h1⟩
    rw [e]
  · rw [if_neg h, if_neg fun h1 ↦ h h1.symm]

theorem classMean_one (o : Steps m) : classMean o (fun _ ↦ (1 : ℝ)) = 1 := by
  have h1 : (0 : ℝ) < (#{s : Steps m | SameEnds o s} : ℝ) :=
    Nat.cast_pos.2 (Finset.card_pos.2 ⟨o, mem_filter.2 ⟨mem_univ o, SameEnds.refl o⟩⟩)
  rw [classMean, Finset.sum_const, nsmul_eq_mul, mul_one, div_self h1.ne']

theorem classMean_congr {o : Steps m} {φ ψ : Steps m → ℝ} (h : ∀ s, SameEnds o s → φ s = ψ s) :
    classMean o φ = classMean o ψ := by
  rw [classMean, classMean]
  congr 1
  exact Finset.sum_congr rfl fun s hs ↦ h s (mem_filter.1 hs).2

/-- **A sum over all heights is the sum of the means over the classes in a window.** -/
theorem tsum_classMean (hN : m + 1 < N) (x : ZMod N) {f : RingHeight N → ℝ} (hf : Summable f) :
    (Summable fun h ↦ classMean (stepsAt m x h) fun s ↦ f (insertPath x s h)) ∧
      ∑' h, classMean (stepsAt m x h) (fun s ↦ f (insertPath x s h)) = ∑' h, f h := by
  have hK : ∀ s t, meanMat m s t ≠ 0 → SameEnds s t := by
    intro s t h
    by_contra h1
    exact h (if_neg h1)
  have h1 := tsum_act hN hK x (g := fun _ ↦ 1) ⟨1, fun _ ↦ le_of_eq abs_one⟩ hf
  have e1 : ∀ h, act (meanMat m) x f h =
      classMean (stepsAt m x h) fun s ↦ f (insertPath x s h) := fun h ↦
    meanMat_mulVec (fun s ↦ f (insertPath x s h)) (stepsAt m x h)
  have e2 : ∀ h, act (meanMat m)ᵀ x (fun _ : RingHeight N ↦ 1) h = 1 := by
    intro h
    rw [meanMat_transpose]
    exact (meanMat_mulVec (fun _ ↦ (1 : ℝ)) (stepsAt m x h)).trans (classMean_one _)
  simp only [e1, e2, one_mul] at h1
  exact h1

end FiniteRangeExclusion.Growth.Window
