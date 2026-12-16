import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Brouwer's fixed point theorem

A continuous map of a nonempty compact convex set in a finite-dimensional real vector space to
itself has a fixed point (`exists_fixedPoint`).

The combinatorial part is Kuhn's version of Sperner's lemma for a grid in a cube (`exists_cell`).
Label the points `x` of the grid with bits `a i x`, one for every direction `i`, such that `a i` is
`0` on the face `x i = 0` and `1` on the face `x i = N`. Then in some cell of the grid every `a i`
takes both values. The proof is a computation with cochains modulo 2. A cochain is a function of a
corner `x` and a set `S` of directions. `cup a g` is the product of the coboundary of `a` with `g`,
and `delta` is the coboundary. The sum over all cells of the product of the coboundaries of the
`a i` does not change if the `a i` are replaced by other labels with the same boundary values
(`total_cup_eq`). For the labels `x i ≠ 0` it is `1` (`total_corner`), so it is never `0`.

The rest is a limit by compactness in the cube (`exists_fixedPoint_cube`), and the nearest point
projection of a Euclidean space onto a compact convex set (`exists_retraction`).
-/

namespace GroupApproximation.TwoTapes.Hotel

open Set

namespace Brouwer

/-! ### Cochains modulo 2 on a grid -/

section Grid

variable {ι : Type*} [DecidableEq ι]

/-- The unit step in the direction `i`. -/
def unitStep (i : ι) : ι → ℕ := Pi.single i 1

theorem add_step_same (x : ι → ℕ) (i : ι) : (x + unitStep i) i = x i + 1 := by
  rw [Pi.add_apply, unitStep, Pi.single_eq_same]

theorem add_step_ne (x : ι → ℕ) {i j : ι} (h : j ≠ i) : (x + unitStep i) j = x j := by
  rw [Pi.add_apply, unitStep, Pi.single_eq_of_ne h, add_zero]

/-- The product of the coboundary of `a` with the cochain `g`. -/
def cup (a : (ι → ℕ) → ZMod 2) (g : (ι → ℕ) → Finset ι → ZMod 2) (x : ι → ℕ) (S : Finset ι) :
    ZMod 2 :=
  ∑ i ∈ S, (a (x + unitStep i) + a x) * g (x + unitStep i) (S.erase i)

/-- The product of the function `b` with the cochain `g`. -/
def scale (b : (ι → ℕ) → ZMod 2) (g : (ι → ℕ) → Finset ι → ZMod 2) (x : ι → ℕ) (S : Finset ι) :
    ZMod 2 :=
  b x * g x S

/-- The coboundary. -/
def delta (g : (ι → ℕ) → Finset ι → ZMod 2) (x : ι → ℕ) (S : Finset ι) : ZMod 2 :=
  ∑ i ∈ S, (g (x + unitStep i) (S.erase i) + g x (S.erase i))

theorem delta_scale (b : (ι → ℕ) → ZMod 2) (g : (ι → ℕ) → Finset ι → ZMod 2) (x : ι → ℕ)
    (S : Finset ι) : delta (scale b g) x S = cup b g x S + b x * delta g x S := by
  rw [delta, cup, delta, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := CharTwo.add_self_eq_zero (b x * g (x + unitStep i) (S.erase i))
  rw [scale, scale]
  linear_combination (-1 : ZMod 2) * h

/-- Exchange the two directions in a double sum. -/
theorem sum_swap (S : Finset ι) (F : ι → ι → ZMod 2) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, F i j = ∑ i ∈ S, ∑ j ∈ S.erase i, F j i := by
  refine Finset.sum_comm' fun i j => ?_
  rw [Finset.mem_erase, Finset.mem_erase]
  exact ⟨fun h => ⟨⟨h.2.1.symm, h.1⟩, h.2.2⟩, fun h => ⟨h.1.2, h.1.1.symm, h.2⟩⟩

/-- A symmetric double sum vanishes modulo 2. -/
theorem sum_symm_eq_zero (S : Finset ι) (F : ι → ι → ZMod 2) (hF : ∀ i j, F i j = F j i) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, F i j = 0 := by
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ?_) (fun p hp _ h => ?_)
    (fun p hp => ?_) fun p _ => rfl
  · change F p.1 p.2 + F p.2 p.1 = 0
    rw [hF p.2 p.1]
    exact CharTwo.add_self_eq_zero _
  · have h1 := (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1
    have h2 := congrArg Sigma.fst h
    exact h1 h2
  · obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hp
    obtain ⟨h3, h4⟩ := Finset.mem_erase.mp h2
    exact Finset.mem_sigma.mpr ⟨h4, Finset.mem_erase.mpr ⟨h3.symm, h1⟩⟩

theorem delta_cup (a : (ι → ℕ) → ZMod 2) (g : (ι → ℕ) → Finset ι → ZMod 2) (x : ι → ℕ)
    (S : Finset ι) : delta (cup a g) x S = cup a (delta g) x S := by
  have h1 : delta (cup a g) x S =
      (∑ i ∈ S, ∑ j ∈ S.erase i, (a (x + unitStep i + unitStep j) + a (x + unitStep i)) *
        g (x + unitStep i + unitStep j) ((S.erase i).erase j)) +
      ∑ i ∈ S, ∑ j ∈ S.erase i, (a (x + unitStep j) + a x) *
        g (x + unitStep j) ((S.erase i).erase j) := by
    rw [← Finset.sum_add_distrib]
    rfl
  have h2 : cup a (delta g) x S =
      (∑ i ∈ S, ∑ j ∈ S.erase i, (a (x + unitStep i) + a x) *
        g (x + unitStep i + unitStep j) ((S.erase i).erase j)) +
      ∑ i ∈ S, ∑ j ∈ S.erase i, (a (x + unitStep i) + a x) *
        g (x + unitStep i) ((S.erase i).erase j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [delta, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => mul_add _ _ _
  have h3 : ∑ i ∈ S, ∑ j ∈ S.erase i, (a (x + unitStep j) + a x) *
        g (x + unitStep j) ((S.erase i).erase j) =
      ∑ i ∈ S, ∑ j ∈ S.erase i, (a (x + unitStep i) + a x) *
        g (x + unitStep i) ((S.erase i).erase j) := by
    rw [sum_swap]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.erase_right_comm]
  have h4 : ∑ i ∈ S, ∑ j ∈ S.erase i, (a (x + unitStep i + unitStep j) - a x) *
      g (x + unitStep i + unitStep j) ((S.erase i).erase j) = 0 := by
    refine sum_symm_eq_zero S (fun i j => (a (x + unitStep i + unitStep j) - a x) *
      g (x + unitStep i + unitStep j) ((S.erase i).erase j)) fun i j => ?_
    rw [add_right_comm x (unitStep i) (unitStep j), Finset.erase_right_comm]
  rw [h1, h2, h3]
  refine congrArg₂ (· + ·) (sub_eq_zero.mp ?_) rfl
  rw [← Finset.sum_sub_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h4
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The cochain `1` in degree `0`. -/
def unitCochain (_ : ι → ℕ) (S : Finset ι) : ZMod 2 := if S = ∅ then 1 else 0

/-- Multiply `g` by the coboundaries of the functions `a k`, for `k` in the list. -/
def cups (a : ι → (ι → ℕ) → ZMod 2) (l : List ι) (g : (ι → ℕ) → Finset ι → ZMod 2) :
    (ι → ℕ) → Finset ι → ZMod 2 :=
  l.foldr (fun k g => cup (a k) g) g

theorem cups_nil (a : ι → (ι → ℕ) → ZMod 2) (g : (ι → ℕ) → Finset ι → ZMod 2) :
    cups a [] g = g := rfl

theorem cups_cons (a : ι → (ι → ℕ) → ZMod 2) (k : ι) (l : List ι)
    (g : (ι → ℕ) → Finset ι → ZMod 2) : cups a (k :: l) g = cup (a k) (cups a l g) := rfl

theorem cups_append (a : ι → (ι → ℕ) → ZMod 2) (l l' : List ι)
    (g : (ι → ℕ) → Finset ι → ZMod 2) : cups a (l ++ l') g = cups a l (cups a l' g) :=
  List.foldr_append

theorem delta_cups (a : ι → (ι → ℕ) → ZMod 2) (l : List ι) (g : (ι → ℕ) → Finset ι → ZMod 2) :
    delta (cups a l g) = cups a l (delta g) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [cups_cons, cups_cons, ← ih]
    exact funext fun x => funext fun S => delta_cup _ _ x S

theorem cups_add (a : ι → (ι → ℕ) → ZMod 2) (l : List ι) (g g' : (ι → ℕ) → Finset ι → ZMod 2) :
    cups a l (g + g') = cups a l g + cups a l g' := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [cups_cons, cups_cons, cups_cons, ih]
    funext x S
    rw [Pi.add_apply, Pi.add_apply, cup, cup, cup, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply, Pi.add_apply, mul_add]

theorem delta_unitCochain : delta (unitCochain : (ι → ℕ) → Finset ι → ZMod 2) = 0 := by
  funext x S
  rw [Pi.zero_apply, Pi.zero_apply]
  exact Finset.sum_eq_zero fun i _ =>
    CharTwo.add_self_eq_zero (if S.erase i = ∅ then (1 : ZMod 2) else 0)

theorem cups_zero (a : ι → (ι → ℕ) → ZMod 2) (l : List ι) : cups a l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [cups_cons, ih]
    funext x S
    rw [Pi.zero_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Pi.zero_apply, Pi.zero_apply, mul_zero]

/-! ### Boundary values -/

/-- The cochain vanishes on the two faces of the cube of size `N` orthogonal to `i`. -/
def Flat (N : ℕ) (i : ι) (g : (ι → ℕ) → Finset ι → ZMod 2) : Prop :=
  ∀ x S, i ∉ S → (x i = 0 ∨ x i = N) → g x S = 0

/-- The label `a` for the direction `i` is `0` on the first and `1` on the last face. -/
def IsLabel (N : ℕ) (i : ι) (a : (ι → ℕ) → ZMod 2) : Prop :=
  (∀ x, x i = 0 → a x = 0) ∧ ∀ x, x i = N → a x = 1

theorem flat_cup {N : ℕ} {i : ι} {g : (ι → ℕ) → Finset ι → ZMod 2} (hg : Flat N i g)
    (a : (ι → ℕ) → ZMod 2) : Flat N i (cup a g) := by
  intro x S hi hx
  refine Finset.sum_eq_zero fun j hj => ?_
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  rw [hg (x + unitStep j) (S.erase j) (fun h => hi (Finset.mem_of_mem_erase h))
    (by rwa [add_step_ne x hij]), mul_zero]

theorem flat_cups {N : ℕ} {i : ι} {g : (ι → ℕ) → Finset ι → ZMod 2} (hg : Flat N i g)
    (a : ι → (ι → ℕ) → ZMod 2) (l : List ι) : Flat N i (cups a l g) := by
  induction l with
  | nil => exact hg
  | cons k l ih => exact flat_cup ih (a k)

theorem flat_of_isLabel {N : ℕ} {i : ι} {a : (ι → ℕ) → ZMod 2} (ha : IsLabel N i a)
    (g : (ι → ℕ) → Finset ι → ZMod 2) : Flat N i (cup a g) := by
  intro x S hi hx
  refine Finset.sum_eq_zero fun j hj => ?_
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  have h1 : a (x + unitStep j) = a x := by
    rcases hx with h | h
    · rw [ha.1 x h, ha.1 (x + unitStep j) (by rwa [add_step_ne x hij])]
    · rw [ha.2 x h, ha.2 (x + unitStep j) (by rwa [add_step_ne x hij])]
  rw [h1, CharTwo.add_self_eq_zero, zero_mul]

theorem flat_cups_of_mem {N : ℕ} {a : ι → (ι → ℕ) → ZMod 2} (ha : ∀ i, IsLabel N i (a i)) {i : ι}
    {l : List ι} (hi : i ∈ l) (g : (ι → ℕ) → Finset ι → ZMod 2) : Flat N i (cups a l g) := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hi
  rw [cups_append, cups_cons]
  exact flat_cups (flat_of_isLabel (ha i) _) a l₁

omit [DecidableEq ι] in
theorem flat_scale {N : ℕ} {i : ι} {g : (ι → ℕ) → Finset ι → ZMod 2} (hg : Flat N i g)
    (b : (ι → ℕ) → ZMod 2) : Flat N i (scale b g) := by
  intro x S hi hx
  rw [scale, hg x S hi hx, mul_zero]

/-! ### The labels `x i ≠ 0` -/

/-- The label that is `0` on the first face only. -/
def corner (i : ι) (x : ι → ℕ) : ZMod 2 := if x i = 0 then 0 else 1

omit [DecidableEq ι] in
theorem corner_isLabel {N : ℕ} (hN : 0 < N) (i : ι) : IsLabel N i (corner i) :=
  ⟨fun _ h => if_pos h, fun _ h => if_neg (h.trans_ne hN.ne')⟩

theorem corner_step_ne (x : ι → ℕ) {i k : ι} (h : i ≠ k) :
    corner k (x + unitStep i) + corner k x = 0 := by
  rw [corner, corner, add_step_ne x h.symm]
  exact CharTwo.add_self_eq_zero _

theorem corner_step_same (x : ι → ℕ) (k : ι) : corner k (x + unitStep k) = 1 :=
  if_neg (by rw [add_step_same]; exact Nat.succ_ne_zero _)

theorem corner_cups_one (l : List ι) (hl : l.Nodup) : ∀ x : ι → ℕ, (∀ k ∈ l, x k = 0) →
    cups corner l unitCochain x l.toFinset = 1 := by
  induction l with
  | nil =>
    intro x _
    rw [cups_nil, unitCochain, if_pos List.toFinset_nil]
  | cons k l ih =>
    intro x hx
    obtain ⟨hk, hl'⟩ := List.nodup_cons.mp hl
    have h1 : k ∉ l.toFinset := fun h => hk (List.mem_toFinset.mp h)
    have h2 : cup (corner k) (cups corner l unitCochain) x (insert k l.toFinset) =
        (corner k (x + unitStep k) + corner k x) *
          cups corner l unitCochain (x + unitStep k) ((insert k l.toFinset).erase k) := by
      refine Finset.sum_eq_single_of_mem k (Finset.mem_insert_self _ _) fun i _ hik => ?_
      rw [corner_step_ne x hik, zero_mul]
    have h3 : ∀ j ∈ l, (x + unitStep k) j = 0 := by
      intro j hj
      have hjk : j ≠ k := fun e => hk (e ▸ hj)
      rw [add_step_ne x hjk]
      exact hx j (List.mem_cons_of_mem k hj)
    rw [cups_cons, List.toFinset_cons, h2, Finset.erase_insert h1, corner_step_same, corner,
      if_pos (hx k List.mem_cons_self), add_zero, one_mul]
    exact ih hl' _ h3

theorem corner_cups_zero (l : List ι) : ∀ (x : ι → ℕ) (S : Finset ι),
    cups corner l unitCochain x S ≠ 0 → ∀ k ∈ l, x k = 0 := by
  induction l with
  | nil => exact fun _ _ _ k hk => absurd hk List.not_mem_nil
  | cons k l ih =>
    intro x S hne
    rw [cups_cons, cup] at hne
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 := left_ne_zero_of_mul hi
    have h2 := ih _ _ (right_ne_zero_of_mul hi)
    have h3 : i = k := by
      by_contra h
      exact h1 (corner_step_ne x h)
    rw [h3] at h1 h2
    have h4 : x k = 0 := by
      by_contra h
      refine h1 ?_
      rw [corner_step_same, corner, if_neg h, CharTwo.add_self_eq_zero]
    intro j hj
    by_cases hjk : j = k
    · rw [hjk]
      exact h4
    · have h5 := h2 j ((List.mem_cons.mp hj).resolve_left hjk)
      rwa [add_step_ne x hjk] at h5

/-- If the product of the coboundaries is not zero in a cell, then every label takes two values
there. -/
theorem exists_ne_of_cups_ne_zero (a : ι → (ι → ℕ) → ZMod 2) (l : List ι) :
    ∀ (x : ι → ℕ) (S : Finset ι), cups a l unitCochain x S ≠ 0 → ∀ k ∈ l, ∃ y z : ι → ℕ,
      (∀ j, x j ≤ y j ∧ y j ≤ x j + if j ∈ S then 1 else 0) ∧
      (∀ j, x j ≤ z j ∧ z j ≤ x j + if j ∈ S then 1 else 0) ∧ a k y ≠ a k z := by
  induction l with
  | nil => exact fun _ _ _ k hk => absurd hk List.not_mem_nil
  | cons k l ih =>
    intro x S hne
    rw [cups_cons, cup] at hne
    obtain ⟨i, hiS, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 := left_ne_zero_of_mul hi
    have h2 := ih _ _ (right_ne_zero_of_mul hi)
    have h3 : ∀ y : ι → ℕ, (∀ j, (x + unitStep i) j ≤ y j ∧
        y j ≤ (x + unitStep i) j + if j ∈ S.erase i then 1 else 0) →
        ∀ j, x j ≤ y j ∧ y j ≤ x j + if j ∈ S then 1 else 0 := by
      intro y hy j
      have h4 := hy j
      by_cases hj : j = i
      · rw [hj] at h4 ⊢
        rw [add_step_same, if_neg (Finset.notMem_erase i S)] at h4
        rw [if_pos hiS]
        omega
      · rw [add_step_ne x hj] at h4
        by_cases hjS : j ∈ S
        · rw [if_pos (Finset.mem_erase.mpr ⟨hj, hjS⟩)] at h4
          rw [if_pos hjS]
          exact h4
        · have h5 : j ∉ S.erase i := fun h => hjS (Finset.mem_of_mem_erase h)
          rw [if_neg h5] at h4
          rw [if_neg hjS]
          exact h4
    intro m hm
    rcases List.mem_cons.mp hm with hmk | hm
    · rw [hmk]
      refine ⟨x + unitStep i, x, h3 _ fun j => ⟨le_rfl, Nat.le_add_right _ _⟩,
        fun j => ⟨le_rfl, Nat.le_add_right _ _⟩, fun h => h1 ?_⟩
      rw [h, CharTwo.add_self_eq_zero]
    · obtain ⟨y, z, hy, hz, hyz⟩ := h2 m hm
      exact ⟨y, z, h3 y hy, h3 z hz, hyz⟩

/-! ### Sums over the cube -/

variable [Fintype ι]

/-- The sum of a cochain over all cells of the cube of size `N`. -/
def total (N : ℕ) (g : (ι → ℕ) → Finset ι → ZMod 2) : ZMod 2 :=
  ∑ x ∈ Fintype.piFinset fun _ : ι => Finset.range N, g x Finset.univ

theorem total_add (N : ℕ) (g g' : (ι → ℕ) → Finset ι → ZMod 2) :
    total N (g + g') = total N g + total N g' := by
  rw [total, total, total, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by rw [Pi.add_apply, Pi.add_apply]

/-- A function that vanishes on two opposite faces has the same sum after a shift by one step. -/
theorem sum_shift {N : ℕ} (i : ι) (h : (ι → ℕ) → ZMod 2)
    (h0 : ∀ x, x i = 0 ∨ x i = N → h x = 0) :
    ∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.range N), h (x + unitStep i) =
      ∑ x ∈ Fintype.piFinset fun _ : ι => Finset.range N, h x := by
  refine Finset.sum_bij_ne_zero (fun x _ _ => x + unitStep i) (fun x hx hne => ?_)
    (fun x _ _ y _ _ hxy => add_right_cancel hxy) (fun y hy hne => ?_) fun x _ _ => rfl
  · rw [Fintype.mem_piFinset] at hx ⊢
    intro j
    by_cases hj : j = i
    · have h1 := Finset.mem_range.mp (hx i)
      have h2 : (x + unitStep i) i ≠ N := fun e => hne (h0 _ (Or.inr e))
      rw [add_step_same] at h2
      rw [hj, add_step_same, Finset.mem_range]
      omega
    · rw [add_step_ne x hj]
      exact hx j
  · have h1 : y i ≠ 0 := fun e => hne (h0 _ (Or.inl e))
    have h2 : Function.update y i (y i - 1) + unitStep i = y := by
      funext j
      by_cases hj : j = i
      · rw [hj, add_step_same, Function.update_self]
        omega
      · rw [add_step_ne _ hj, Function.update_of_ne hj]
    refine ⟨Function.update y i (y i - 1), ?_, ?_, h2⟩
    · rw [Fintype.mem_piFinset] at hy ⊢
      intro j
      by_cases hj : j = i
      · have h3 := Finset.mem_range.mp (hy i)
        rw [hj, Function.update_self, Finset.mem_range]
        omega
      · rw [Function.update_of_ne hj]
        exact hy j
    · change h (Function.update y i (y i - 1) + unitStep i) ≠ 0
      rw [h2]
      exact hne

/-- A coboundary of a cochain that vanishes on the boundary has sum zero. -/
theorem total_delta {N : ℕ} (g : (ι → ℕ) → Finset ι → ZMod 2) (hg : ∀ i, Flat N i g) :
    total N (delta g) = 0 := by
  have h1 : total N (delta g) = ∑ i : ι, ∑ x ∈ Fintype.piFinset fun _ : ι => Finset.range N,
      (g (x + unitStep i) (Finset.univ.erase i) + g x (Finset.univ.erase i)) :=
    Finset.sum_comm
  rw [h1]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_add_distrib, sum_shift (N := N) i (fun x => g x (Finset.univ.erase i))
    fun x hx => hg i x _ (Finset.notMem_erase i _) hx]
  exact CharTwo.add_self_eq_zero _

/-- One label can be replaced by another one with the same boundary values. -/
theorem total_cup_eq {N : ℕ} {a c : ι → (ι → ℕ) → ZMod 2} (ha : ∀ i, IsLabel N i (a i))
    (hc : ∀ i, IsLabel N i (c i)) (l₁ l₂ : List ι) (k : ι) (hl : ∀ i, i ∈ l₁ ++ k :: l₂) :
    total N (cups c l₁ (cup (a k) (cups a l₂ unitCochain))) =
      total N (cups c l₁ (cup (c k) (cups a l₂ unitCochain))) := by
  obtain ⟨g, hg⟩ : ∃ g, g = cups a l₂ unitCochain := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : (ι → ℕ) → ZMod 2, b = a k + c k := ⟨_, rfl⟩
  have h1 : delta g = 0 := by rw [hg, delta_cups, delta_unitCochain, cups_zero]
  have h2 : cup (a k) g + cup (c k) g = delta (scale b g) := by
    funext x S
    rw [delta_scale, h1, Pi.zero_apply, Pi.zero_apply, mul_zero, add_zero, Pi.add_apply,
      Pi.add_apply, cup, cup, cup, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb, Pi.add_apply, Pi.add_apply]
    ring
  have h3 : ∀ i, Flat N i (cups c l₁ (scale b g)) := by
    intro i
    rcases List.mem_append.mp (hl i) with h | h
    · exact flat_cups_of_mem hc h _
    · refine flat_cups ?_ c l₁
      rcases List.mem_cons.mp h with hik | h
      · rw [hik]
        intro x S _ hx
        have h4 : b x = 0 := by
          rw [hb, Pi.add_apply]
          rcases hx with h | h
          · rw [(ha k).1 x h, (hc k).1 x h, add_zero]
          · rw [(ha k).2 x h, (hc k).2 x h, CharTwo.add_self_eq_zero]
        rw [scale, h4, zero_mul]
      · rw [hg]
        exact flat_scale (flat_cups_of_mem ha h _) b
  have h5 : total N (cups c l₁ (cup (a k) g)) + total N (cups c l₁ (cup (c k) g)) = 0 := by
    rw [← total_add, ← cups_add, h2, ← delta_cups]
    exact total_delta _ h3
  rw [← hg]
  exact CharTwo.add_eq_zero.mp h5

/-- The total product depends on the boundary values of the labels only. -/
theorem total_cups_eq {N : ℕ} {a c : ι → (ι → ℕ) → ZMod 2} (ha : ∀ i, IsLabel N i (a i))
    (hc : ∀ i, IsLabel N i (c i)) (l₂ : List ι) : ∀ l₁ : List ι, (∀ i, i ∈ l₁ ++ l₂) →
      total N (cups c l₁ (cups a l₂ unitCochain)) = total N (cups c (l₁ ++ l₂) unitCochain) := by
  induction l₂ with
  | nil =>
    intro l₁ _
    rw [List.append_nil, cups_nil]
  | cons k l₂ ih =>
    intro l₁ hl
    have h1 : l₁ ++ k :: l₂ = (l₁ ++ [k]) ++ l₂ := by simp
    have h2 : cups c l₁ (cup (c k) (cups a l₂ unitCochain)) =
        cups c (l₁ ++ [k]) (cups a l₂ unitCochain) := (cups_append c l₁ [k] _).symm
    rw [cups_cons, total_cup_eq ha hc l₁ l₂ k hl, h2, h1]
    exact ih (l₁ ++ [k]) (by rwa [← h1])

theorem total_corner {N : ℕ} (hN : 0 < N) :
    total N (cups corner (Finset.univ : Finset ι).toList unitCochain) = 1 := by
  have h0 : (0 : ι → ℕ) ∈ Fintype.piFinset fun _ : ι => Finset.range N :=
    Fintype.mem_piFinset.mpr fun _ => Finset.mem_range.mpr hN
  have h1 := corner_cups_one (Finset.univ : Finset ι).toList (Finset.nodup_toList _) 0
    fun _ _ => rfl
  rw [Finset.toList_toFinset] at h1
  have h2 : total N (cups corner (Finset.univ : Finset ι).toList unitCochain) =
      cups corner (Finset.univ : Finset ι).toList unitCochain 0 Finset.univ := by
    refine Finset.sum_eq_single_of_mem (0 : ι → ℕ) h0 fun x _ hx => ?_
    by_contra hne
    exact hx (funext fun k => corner_cups_zero _ x _ hne k
      (Finset.mem_toList.mpr (Finset.mem_univ k)))
  rw [h2, h1]

/-! ### Kuhn's lemma -/

/-- **Kuhn's lemma.** Let the label `a i` be `0` where `x i = 0` and `1` where `x i = N`. Then in
some cell of the cube of size `N` every label takes both values. -/
theorem exists_cell {N : ℕ} (hN : 0 < N) {a : ι → (ι → ℕ) → ZMod 2}
    (ha : ∀ i, IsLabel N i (a i)) : ∃ x : ι → ℕ, (∀ i, x i < N) ∧ ∀ i, ∃ y z : ι → ℕ,
      (∀ j, x j ≤ y j ∧ y j ≤ x j + 1) ∧ (∀ j, x j ≤ z j ∧ z j ≤ x j + 1) ∧
        a i y = 0 ∧ a i z = 1 := by
  have hl : ∀ i : ι, i ∈ (Finset.univ : Finset ι).toList := fun i =>
    Finset.mem_toList.mpr (Finset.mem_univ i)
  have h1 : total N (cups a (Finset.univ : Finset ι).toList unitCochain) ≠ 0 := by
    have h2 := total_cups_eq ha (corner_isLabel hN) (Finset.univ : Finset ι).toList [] hl
    rw [cups_nil, List.nil_append, total_corner hN] at h2
    rw [h2]
    decide
  rw [total] at h1
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  refine ⟨x, fun i => Finset.mem_range.mp (Fintype.mem_piFinset.mp hx i), fun i => ?_⟩
  obtain ⟨y, z, hy, hz, hyz⟩ := exists_ne_of_cups_ne_zero a _ x _ hne i (hl i)
  have hy' : ∀ j, x j ≤ y j ∧ y j ≤ x j + 1 := fun j => by
    have h4 := hy j
    rwa [if_pos (Finset.mem_univ j)] at h4
  have hz' : ∀ j, x j ≤ z j ∧ z j ≤ x j + 1 := fun j => by
    have h4 := hz j
    rwa [if_pos (Finset.mem_univ j)] at h4
  have h5 : ∀ u v : ZMod 2, u ≠ v → (u = 0 ∧ v = 1) ∨ (v = 0 ∧ u = 1) := by decide
  rcases h5 _ _ hyz with h | h
  · exact ⟨y, z, hy', hz', h⟩
  · exact ⟨z, y, hz', hy', h⟩

end Grid

/-! ### The cube -/

/-- Brouwer's theorem for the unit cube. -/
theorem exists_fixedPoint_cube {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ι → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hm : MapsTo f (Icc 0 1) (Icc 0 1)) :
    ∃ x ∈ Icc (0 : ι → ℝ) 1, f x = x := by
  classical
  by_contra hno
  have h01 : (1 : ZMod 2) ≠ 0 := by decide
  have hK : IsCompact (Icc (0 : ι → ℝ) 1) := isCompact_Icc
  have hne : (Icc (0 : ι → ℝ) 1).Nonempty := ⟨0, le_refl _, fun _ => zero_le_one⟩
  obtain ⟨g, hg⟩ : ∃ g : (ι → ℝ) → ι → ℝ, ∀ x, g x = f x - x :=
    ⟨fun x => f x - x, fun _ => rfl⟩
  have hgc : ContinuousOn g (Icc 0 1) :=
    (hf.sub continuousOn_id).congr fun x _ => hg x
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hgc.norm
  have hε : 0 < ‖g x₀‖ := by
    rw [norm_pos_iff, hg, sub_ne_zero]
    exact fun h => hno ⟨x₀, hx₀, h⟩
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hgc) ‖g x₀‖ hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hN : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  -- the points of the grid
  obtain ⟨pt, hpt⟩ : ∃ pt : (ι → ℕ) → ι → ℝ,
      ∀ y i, pt y i = ((min (y i) (n + 1) : ℕ) : ℝ) / ((n : ℝ) + 1) := ⟨_, fun _ _ => rfl⟩
  have hptK : ∀ y, pt y ∈ Icc (0 : ι → ℝ) 1 := by
    intro y
    refine ⟨fun i => ?_, fun i => ?_⟩
    · change (0 : ℝ) ≤ pt y i
      rw [hpt]
      exact div_nonneg (Nat.cast_nonneg _) hN.le
    · change pt y i ≤ (1 : ℝ)
      rw [hpt]
      refine (div_le_one hN).mpr ?_
      have h1 : min (y i) (n + 1) ≤ n + 1 := min_le_right _ _
      exact_mod_cast h1
  -- the labels
  obtain ⟨a, ha⟩ : ∃ a : ι → (ι → ℕ) → ZMod 2, ∀ i y, a i y =
      if y i = 0 then 0 else if n + 1 ≤ y i then 1 else if 0 ≤ g (pt y) i then 0 else 1 :=
    ⟨_, fun _ _ => rfl⟩
  have hlabel : ∀ i, IsLabel (n + 1) i (a i) := by
    refine fun i => ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rw [ha, if_pos hy]
    · have h1 : y i ≠ 0 := by omega
      have h2 : n + 1 ≤ y i := hy.ge
      rw [ha, if_neg h1, if_pos h2]
  have hzero : ∀ i y, a i y = 0 → 0 ≤ g (pt y) i := by
    intro i y h
    rw [ha] at h
    by_cases h1 : y i = 0
    · have h2 : pt y i = 0 := by
        rw [hpt, h1, Nat.zero_min, Nat.cast_zero, zero_div]
      rw [hg, Pi.sub_apply, h2, sub_zero]
      exact (hm (hptK y)).1 i
    · rw [if_neg h1] at h
      by_cases h2 : n + 1 ≤ y i
      · rw [if_pos h2] at h
        exact absurd h h01
      · rw [if_neg h2] at h
        by_contra h3
        rw [if_neg h3] at h
        exact absurd h h01
  have hone : ∀ i y, a i y = 1 → g (pt y) i ≤ 0 := by
    intro i y h
    rw [ha] at h
    by_cases h1 : y i = 0
    · rw [if_pos h1] at h
      exact absurd h h01.symm
    · rw [if_neg h1] at h
      by_cases h2 : n + 1 ≤ y i
      · have h3 : pt y i = 1 := by
          rw [hpt, min_eq_right h2, Nat.cast_add_one, div_self hN.ne']
        rw [hg, Pi.sub_apply, h3, sub_nonpos]
        exact (hm (hptK y)).2 i
      · rw [if_neg h2] at h
        by_contra h3
        rw [if_pos (not_le.mp h3).le] at h
        exact absurd h h01.symm
  obtain ⟨x, _, hcell⟩ := exists_cell (N := n + 1) (Nat.succ_pos n) hlabel
  -- all points of the cell are close to `x`
  have hclose : ∀ y : ι → ℕ, (∀ j, x j ≤ y j ∧ y j ≤ x j + 1) →
      ∀ i, |g (pt x) i - g (pt y) i| < ‖g x₀‖ := by
    intro y hy i
    have h1 : dist (pt x) (pt y) ≤ 1 / ((n : ℝ) + 1) := by
      refine (dist_pi_le_iff (one_div_pos.mpr hN).le).mpr fun j => ?_
      obtain ⟨u, hu⟩ : ∃ u, u = min (x j) (n + 1) := ⟨_, rfl⟩
      obtain ⟨v, hv⟩ : ∃ v, v = min (y j) (n + 1) := ⟨_, rfl⟩
      have h2 : u ≤ v ∧ v ≤ u + 1 := by
        have h3 := hy j
        omega
      have h4 : (u : ℝ) ≤ v := Nat.cast_le.mpr h2.1
      have h5 : (v : ℝ) ≤ u + 1 := by exact_mod_cast h2.2
      rw [hpt, hpt, ← hu, ← hv, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hN]
      refine div_le_div_of_nonneg_right ?_ hN.le
      rw [abs_le]
      constructor <;> linarith
    have h6 := hδ' (pt x) (hptK x) (pt y) (hptK y) (h1.trans_lt hn)
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist (g (pt x)) (g (pt y)) i).trans_lt h6
  have hsmall : ‖g (pt x)‖ < ‖g x₀‖ := by
    refine (pi_norm_lt_iff hε).mpr fun i => ?_
    obtain ⟨y, z, hy, hz, hay, haz⟩ := hcell i
    have h1 := abs_lt.mp (hclose y hy i)
    have h2 := abs_lt.mp (hclose z hz i)
    have h3 := hzero i y hay
    have h4 := hone i z haz
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  exact absurd (isMinOn_iff.mp hmin (pt x) (hptK x)) (not_le.mpr hsmall)

/-! ### The nearest point projection -/

/-- A nonempty compact convex set in a real inner product space is a retract of the space. -/
theorem exists_retraction {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {K : Set V}
    (hc : Convex ℝ K) (hk : IsCompact K) (hn : K.Nonempty) :
    ∃ P : V → V, Continuous P ∧ (∀ u, P u ∈ K) ∧ ∀ u ∈ K, P u = u := by
  choose P hP hmin using exists_norm_eq_iInf_of_complete_convex hn hk.isComplete hc
  have hvar : ∀ u, ∀ w ∈ K, inner ℝ (u - P u) (w - P u) ≤ 0 := fun u =>
    (norm_eq_iInf_iff_real_inner_le_zero hc (hP u)).mp (hmin u)
  have hlip : ∀ u v, ‖P u - P v‖ ≤ ‖u - v‖ := by
    intro u v
    have h1 := hvar u (P v) (hP v)
    have h2 := hvar v (P u) (hP u)
    rw [← neg_sub (P u) (P v), inner_neg_right] at h1
    have h3 : inner ℝ (u - v) (P u - P v) = inner ℝ (u - P u) (P u - P v) -
        inner ℝ (v - P v) (P u - P v) + ‖P u - P v‖ ^ 2 := by
      have e : u - v = (u - P u) - (v - P v) + (P u - P v) := by abel
      calc inner ℝ (u - v) (P u - P v)
          = inner ℝ ((u - P u) - (v - P v) + (P u - P v)) (P u - P v) := by rw [← e]
        _ = _ := by
          rw [inner_add_left, inner_sub_left (u - P u) (v - P v), real_inner_self_eq_norm_sq]
    have h4 := real_inner_le_norm (u - v) (P u - P v)
    by_contra h5
    have h6 : 0 < ‖P u - P v‖ := (norm_nonneg _).trans_lt (not_le.mp h5)
    have h7 := mul_lt_mul_of_pos_right (not_le.mp h5) h6
    rw [sq] at h3
    linarith
  refine ⟨P, ?_, hP, fun u hu => ?_⟩
  · have h1 : LipschitzWith 1 P := LipschitzWith.of_dist_le_mul fun u v => by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      exact hlip u v
    exact h1.continuous
  · have h1 := hvar u u hu
    rw [real_inner_self_eq_norm_sq] at h1
    have h2 : ‖u - P u‖ = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h1 (sq_nonneg _))
    exact (sub_eq_zero.mp (norm_eq_zero.mp h2)).symm

end Brouwer

/-! ### The theorem -/

open Brouwer in
/-- **Brouwer's fixed point theorem.** A continuous map of a nonempty compact convex set in a
finite-dimensional real vector space to itself has a fixed point. -/
theorem exists_fixedPoint {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
    {K : Set E} (hc : Convex ℝ K) (hk : IsCompact K) (hn : K.Nonempty) {f : E → E}
    (hf : ContinuousOn f K) (hm : MapsTo f K K) : ∃ x ∈ K, f x = x := by
  obtain ⟨d, ⟨e⟩⟩ : ∃ d : ℕ, Nonempty (E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) := ⟨_, ⟨toEuclidean⟩⟩
  -- a retraction of the space onto `K`
  obtain ⟨ρ, hρc, hρK, hρ⟩ : ∃ ρ : E → E, Continuous ρ ∧ (∀ x, ρ x ∈ K) ∧ ∀ x ∈ K, ρ x = x := by
    have hc' : Convex ℝ (e '' K) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s t hs ht hst
      exact ⟨s • x + t • y, hc hx hy hs ht hst, by rw [map_add, map_smul, map_smul]⟩
    obtain ⟨P, hPc, hPK, hP⟩ := exists_retraction hc' (hk.image e.continuous) (hn.image _)
    refine ⟨fun x => e.symm (P (e x)), e.symm.continuous.comp (hPc.comp e.continuous),
      fun x => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, hye⟩ := hPK (e x)
      change e.symm (P (e x)) ∈ K
      rw [← hye, e.symm_apply_apply]
      exact hy
    · change e.symm (P (e x)) = x
      rw [hP (e x) ⟨x, hx, rfl⟩, e.symm_apply_apply]
  -- coordinates, in which `K` lies in a cube of side `2 * R`
  obtain ⟨c⟩ : Nonempty (E ≃L[ℝ] (Fin d → ℝ)) := ⟨e.trans (EuclideanSpace.equiv (Fin d) ℝ)⟩
  obtain ⟨R, hR, hRK⟩ : ∃ R : ℝ, 0 < R ∧ ∀ x ∈ K, ∀ i, |c x i| ≤ R := by
    obtain ⟨r, hr⟩ := (hk.image c.continuous).isBounded.exists_norm_le
    refine ⟨max r 1, lt_max_of_lt_right one_pos, fun x hx i => ?_⟩
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (c x) i).trans ((hr (c x) ⟨x, hx, rfl⟩).trans (le_max_left _ _))
  obtain ⟨q, hq⟩ : ∃ q : (Fin d → ℝ) → E, ∀ p, q p = c.symm fun i => R * (2 * p i - 1) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : E → Fin d → ℝ, ∀ x i, b x i = (c x i / R + 1) / 2 := ⟨_, fun _ _ => rfl⟩
  have hqb : ∀ x, q (b x) = x := by
    intro x
    have h1 : (fun i => R * (2 * b x i - 1)) = c x := by
      funext i
      rw [hb]
      have h2 : R * (c x i / R) = c x i := mul_div_cancel₀ _ hR.ne'
      linear_combination h2
    rw [hq, h1, c.symm_apply_apply]
  have hqc : Continuous q := by
    have h1 : q = fun p => c.symm fun i => R * (2 * p i - 1) := funext hq
    rw [h1]
    refine c.symm.continuous.comp (continuous_pi fun i => ?_)
    exact continuous_const.mul ((continuous_const.mul (continuous_apply i)).sub continuous_const)
  have hbc : Continuous b := by
    refine continuous_pi fun i => ?_
    have h1 : (fun x => b x i) = fun x => (c x i / R + 1) / 2 := funext fun x => hb x i
    rw [h1]
    exact ((((continuous_apply i).comp c.continuous).div_const R).add continuous_const).div_const 2
  have hbK : ∀ x ∈ K, b x ∈ Icc (0 : Fin d → ℝ) 1 := by
    intro x hx
    have h1 : ∀ i, -1 ≤ c x i / R ∧ c x i / R ≤ 1 := by
      intro i
      obtain ⟨h2, h3⟩ := abs_le.mp (hRK x hx i)
      constructor
      · rw [le_div_iff₀ hR]
        linarith
      · rw [div_le_one hR]
        exact h3
    refine ⟨fun i => ?_, fun i => ?_⟩
    · change 0 ≤ b x i
      rw [hb]
      linarith [(h1 i).1]
    · change b x i ≤ 1
      rw [hb]
      linarith [(h1 i).2]
  have hF : Continuous fun p => b (f (ρ (q p))) :=
    hbc.comp (hf.comp_continuous (hρc.comp hqc) fun p => hρK _)
  obtain ⟨p, _, hp⟩ := exists_fixedPoint_cube hF.continuousOn fun p _ => hbK _ (hm (hρK (q p)))
  have h1 : b (f (ρ (q p))) = p := hp
  have h2 := congrArg q h1
  rw [hqb] at h2
  have h3 : f (ρ (q p)) ∈ K := hm (hρK (q p))
  rw [h2] at h3
  rw [hρ _ h3] at h2
  exact ⟨q p, h3, h2⟩

end GroupApproximation.TwoTapes.Hotel
