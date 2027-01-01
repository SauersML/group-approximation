/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.GrowthBound.Mean
public import FiniteRangeExclusion.Growth.Rings.BoxAdjoint
public import FiniteRangeExclusion.Growth.Variance.MeanHeight

/-!
# The box is a window

The box of size `N` has the sites `-N, ..., N`, the window of `Window.lean` the sites `0, ..., 2 * N`.
`view N h` is the front `h`, seen from the left end of the box.  If only minima rise, at rate one, then
the growth rule in the box becomes the rule `opened (2 * N) l r` (`gen_view`), with the rates `l`, `r`
of the two ends.  The start of the box becomes a start with independent steps (`cornerMean_eq_coin`).

`box_mean`: so the mean of a function of the height at the origin is the same in the box and in the
window.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Variance

open Corner Rings

/-- The front, seen from the left end of the box: the site `x` of the window is the site `x - N` of
the box. -/
def view (N : ℕ) (h : Front) (x : ℕ) : ℤ :=
  h ((x : ℤ) - N)

/-- The function depends only on the sites up to `n`. -/
def SeesUpTo (n : ℕ) (f : (ℕ → ℤ) → ℝ) : Prop :=
  ∀ h g : ℕ → ℤ, (∀ x ≤ n, h x = g x) → f h = f g

section Moves

variable {N : ℕ}

theorem view_origin (N : ℕ) (h : Front) : view N h N = h 0 := by
  unfold view
  rw [sub_self]

/-! ### The moves -/

theorem view_up {y : ℤ} {j : ℕ} (hy : y = (j : ℤ) + 1 - N) (h : Front) :
    view N (h.up y) = raise j (view N h) := by
  have e0 : ((j + 1 : ℕ) : ℤ) - (N : ℤ) = y := by omega
  have e1 : (j : ℤ) - (N : ℤ) = y - 1 := by omega
  have e2 : ((j + 2 : ℕ) : ℤ) - (N : ℤ) = y + 1 := by omega
  have s1 := h.step y
  have s2 := h.step_left y
  funext x
  rw [raise_apply]
  unfold view
  rw [e0, e1, e2, Front.up_apply]
  by_cases hx : x = j + 1
  · have hx' : (x : ℤ) - (N : ℤ) = y := by omega
    rw [if_pos hx, hx']
    by_cases hv : h.Valley y
    · have h1 : h (y + 1) = h y + 1 := hv.1
      have h2 : h (y - 1) = h y + 1 := hv.2
      rw [if_pos ⟨hv, rfl⟩]
      omega
    · have h1 : ¬ (h (y + 1) = h y + 1 ∧ h (y - 1) = h y + 1) := hv
      rw [if_neg fun h2 ↦ hv h2.1]
      omega
  · have hx' : ¬ (h.Valley y ∧ (x : ℤ) - (N : ℤ) = y) := fun h2 ↦ by
      have h3 := h2.2
      omega
    rw [if_neg hx, if_neg hx']

theorem view_liftLeft (N : ℕ) (h : Front) :
    view N (Front.liftLeft (-(N : ℤ)) 1 h) = raiseLeft (view N h) := by
  have e0 : ((0 : ℕ) : ℤ) - (N : ℤ) = -(N : ℤ) := by omega
  have e1 : ((1 : ℕ) : ℤ) - (N : ℤ) = -(N : ℤ) + 1 := by omega
  have s := h.step (-(N : ℤ))
  funext x
  rw [raiseLeft_apply]
  unfold view
  rw [e0, e1, Front.liftLeft_apply]
  by_cases hx : x = 0
  · have hx' : (x : ℤ) - (N : ℤ) = -(N : ℤ) := by omega
    rw [if_pos hx, hx', if_pos (le_refl (-(N : ℤ))), sub_self]
    split_ifs <;> omega
  · have hx' : ¬ (x : ℤ) - (N : ℤ) ≤ -(N : ℤ) := by omega
    rw [if_neg hx, if_neg hx']

theorem view_liftRight (hN : 0 < N) (h : Front) {x : ℕ} (hx : x ≤ 2 * N) :
    view N (Front.liftRight (N : ℤ) 1 h) x = raiseRight (2 * N) (view N h) x := by
  have e0 : ((2 * N : ℕ) : ℤ) - (N : ℤ) = (N : ℤ) := by omega
  have e1 : ((2 * N - 1 : ℕ) : ℤ) - (N : ℤ) = (N : ℤ) - 1 := by omega
  have s := h.step_left (N : ℤ)
  rw [raiseRight_apply]
  unfold view
  rw [e0, e1, Front.liftRight_apply]
  by_cases hx1 : x = 2 * N
  · have hx' : (x : ℤ) - (N : ℤ) = (N : ℤ) := by omega
    rw [if_pos hx1, hx', if_pos (le_refl (N : ℤ)), sub_self]
    split_ifs <;> omega
  · have hx' : ¬ (N : ℤ) ≤ (x : ℤ) - (N : ℤ) := by omega
    rw [if_neg hx1, if_neg hx']

end Moves

/-! ### The generator -/

section Rule

variable {N m : ℕ} {a b p q k : ℝ}

theorem gen_view (hN : 0 < N) {g : (ℕ → ℤ) → ℝ} (hg : SeesUpTo (2 * N) g) (h : Front) :
    (boxRule N m a b (1 + 0) 0 0).gen (fun y ↦ g (view N y)) h =
      (opened (2 * N) (stepUp (-a)) (stepUp b)).gen g (view N h) := by
  obtain ⟨F, hF⟩ : ∃ F : BoxClock N m → ℝ, F = fun i ↦ (boxRule N m a b (1 + 0) 0 0).rate i *
      (g (view N ((boxRule N m a b (1 + 0) 0 0).move i h)) - g (view N h)) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℤ → ℝ, G = fun z : ℤ ↦ g (view N (h.up z)) - g (view N h) := ⟨_, rfl⟩
  have e : ∑ i, F i = (∑ y, F (Sum.inl (Sum.inl y)) + ∑ y, F (Sum.inl (Sum.inr y))) +
      (∑ s, F (Sum.inr (Sum.inl s)) + ∑ w, F (Sum.inr (Sum.inr w))) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have e1 : ∑ y, F (Sum.inl (Sum.inl y)) =
      ∑ j ∈ range (2 * N - 1), (g (raise j (view N h)) - g (view N h)) := by
    have h1 : ∀ y : Inner N, F (Sum.inl (Sum.inl y)) = G (y : ℤ) := by
      intro y
      rw [hF, hG]
      change (1 + 0) * (g (view N (h.up (y : ℤ))) - g (view N h)) =
        g (view N (h.up (y : ℤ))) - g (view N h)
      rw [add_zero, one_mul]
    rw [sum_congr rfl fun y _ ↦ h1 y]
    refine (sum_coe_sort (Ioo (-(N : ℤ)) (N : ℤ)) G).trans ?_
    refine sum_nbij' (fun z ↦ (z + N - 1).toNat) (fun j ↦ (j : ℤ) + 1 - N) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      have h2 := mem_Ioo.1 hz
      change (z + N - 1).toNat ∈ range (2 * N - 1)
      rw [mem_range]
      omega
    · intro j hj
      have h2 := mem_range.1 hj
      change (j : ℤ) + 1 - N ∈ Ioo (-(N : ℤ)) (N : ℤ)
      rw [mem_Ioo]
      omega
    · intro z hz
      have h2 := mem_Ioo.1 hz
      change (((z + N - 1).toNat : ℕ) : ℤ) + 1 - N = z
      omega
    · intro j _
      omega
    · intro z hz
      have h2 := mem_Ioo.1 hz
      have h3 : z = (((z + N - 1).toNat : ℕ) : ℤ) + 1 - N := by omega
      rw [hG]
      change g (view N (h.up z)) - g (view N h) =
        g (raise (z + N - 1).toNat (view N h)) - g (view N h)
      rw [view_up h3]
  have e2 : ∑ y, F (Sum.inl (Sum.inr y)) = 0 := by
    refine sum_eq_zero fun y _ ↦ ?_
    rw [hF]
    change (0 : ℝ) * _ = 0
    exact zero_mul _
  have e3 : ∑ s, F (Sum.inr (Sum.inl s)) =
      stepUp (-a) * (g (raiseLeft (view N h)) - g (view N h)) +
        stepUp b * (g (raiseRight (2 * N) (view N h)) - g (view N h)) := by
    have t1 : F (Sum.inr (Sum.inl (Sum.inl true))) =
        stepUp (-a) * (g (raiseLeft (view N h)) - g (view N h)) := by
      rw [hF]
      change (1 + 0) * stepUp (-a) *
        (g (view N (Front.liftLeft (-(N : ℤ)) 1 h)) - g (view N h)) = _
      rw [view_liftLeft, add_zero, one_mul]
    have t2 : F (Sum.inr (Sum.inl (Sum.inl false))) = 0 := by
      rw [hF]
      change 0 * stepUp a * _ = 0
      rw [zero_mul, zero_mul]
    have t3 : F (Sum.inr (Sum.inl (Sum.inr true))) =
        stepUp b * (g (raiseRight (2 * N) (view N h)) - g (view N h)) := by
      have h1 : g (view N (Front.liftRight (N : ℤ) 1 h)) = g (raiseRight (2 * N) (view N h)) :=
        hg _ _ fun x hx ↦ view_liftRight hN h hx
      rw [hF]
      change (1 + 0) * stepUp b *
        (g (view N (Front.liftRight (N : ℤ) 1 h)) - g (view N h)) = _
      rw [h1, add_zero, one_mul]
    have t4 : F (Sum.inr (Sum.inl (Sum.inr false))) = 0 := by
      rw [hF]
      change 0 * stepUp (-b) * _ = 0
      rw [zero_mul, zero_mul]
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_bool, t1, t2, t3, t4, add_zero,
      add_zero]
  have e4 : ∑ w, F (Sum.inr (Sum.inr w)) = 0 := by
    refine sum_eq_zero fun w _ ↦ ?_
    rw [hF]
    change (0 : ℝ) / _ * _ = 0
    rw [zero_div, zero_mul]
  have e5 : (boxRule N m a b (1 + 0) 0 0).gen (fun y ↦ g (view N y)) h = ∑ i, F i := by
    rw [hF]
    rfl
  rw [e5, e, e1, e2, e3, e4, gen_opened]
  ring

/-! ### The mean over the clocks -/

/-- Functions of the height at the origin that grow at most exponentially are tame. -/
theorem tame_mild {F : ℤ → ℝ} (hF : Mild F) :
    (boxRule N m a b p q k).Tame fun h : Front ↦ F (h 0) := by
  obtain ⟨c, d, hc, h1⟩ := hF
  have h2 : (boxRule N m a b p q k).Tame fun h : Front ↦ Real.exp (|d| * |(h 0 : ℝ)|) := by
    refine tame_of_move (B := Real.exp (|d| * (2 * m + 2))) (Real.exp_pos _).le fun i h ↦ ?_
    rw [Real.abs_exp, Real.abs_exp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 := abs_move_sub_le (a := a) (b := b) (p := p) (q := q) (k := k) i h
    have h4 := (abs_sub_abs_le_abs_sub _ _).trans h3
    have h5 := mul_le_mul_of_nonneg_left h4 (abs_nonneg d)
    linarith
  refine tame_of_abs_le h2 hc fun h ↦ ?_
  rw [Real.abs_exp]
  have h3 := h1 (h 0) |h 0| (abs_nonneg _) (neg_abs_le _) (le_abs_self _)
  refine h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc)
  rw [Int.cast_abs]
  exact mul_le_mul_of_nonneg_right (le_abs_self d) (abs_nonneg _)

theorem semi_view (hN : 0 < N) {F : ℤ → ℝ} (hF : Mild F) (t : ℝ) (h : Front) :
    (boxRule N m a b (1 + 0) 0 0).semi t (fun y ↦ F (y 0)) h =
      (opened (2 * N) (stepUp (-a)) (stepUp b)).semi t (fun v ↦ F (v N)) (view N h) := by
  have e : (fun y : Front ↦ F (view N y N)) = fun y : Front ↦ F (y 0) :=
    funext fun y ↦ by rw [view_origin]
  have h1 : (boxRule N m a b (1 + 0) 0 0).Tame fun y ↦ F (view N y N) := by
    rw [e]
    exact tame_mild hF
  have h2 : (boxRule N m a b (1 + 0) 0 0).semi t (fun y ↦ F (view N y N)) h =
      (opened (2 * N) (stepUp (-a)) (stepUp b)).semi t (fun v ↦ F (v N)) (view N h) :=
    semi_comp (R := boxRule N m a b (1 + 0) 0 0)
    (R' := opened (2 * N) (stepUp (-a)) (stepUp b)) (e := view N) (P := SeesUpTo (2 * N))
    (fun g hg ↦ gen_opened_local (by omega) _ _ hg) (fun g hg x ↦ gen_view hN hg x)
    (g := fun v ↦ F (v N)) (fun v w hv ↦ congrArg F (hv N (by omega))) h1
    (tame_opened (by omega) hF (by omega)) t h
  rw [e] at h2
  exact h2

end Rule

/-! ### Two starts that agree on the window, and two that differ by a constant -/

section Starts

variable {n : ℕ} {l r : ℝ}

theorem move_opened_local (hn : 0 < n) (i : Fin (n - 1) ⊕ Bool) {h g : ℕ → ℤ}
    (hg : ∀ x ≤ n, h x = g x) :
    ∀ x ≤ n, (opened n l r).move i h x = (opened n l r).move i g x := by
  intro x hx
  rcases i with j | s
  · have hj := j.isLt
    change raise (j : ℕ) h x = raise (j : ℕ) g x
    rw [raise_apply, raise_apply, hg ((j : ℕ) + 1) (by omega), hg (j : ℕ) (by omega),
      hg ((j : ℕ) + 2) (by omega), hg x hx]
  · cases s
    · change raiseLeft h x = raiseLeft g x
      rw [raiseLeft_apply, raiseLeft_apply, hg 0 (Nat.zero_le n), hg 1 hn, hg x hx]
    · change raiseRight n h x = raiseRight n g x
      rw [raiseRight_apply, raiseRight_apply, hg n le_rfl, hg (n - 1) (Nat.sub_le n 1), hg x hx]

theorem run_opened_local (hn : 0 < n) (k : List (Fin (n - 1) ⊕ Bool)) : ∀ h g : ℕ → ℤ,
    (∀ x ≤ n, h x = g x) → ∀ x ≤ n, (opened n l r).run h k x = (opened n l r).run g k x := by
  induction k with
  | nil => exact fun _ _ hg ↦ hg
  | cons i k ih =>
    exact fun h g hg ↦ ih ((opened n l r).move i h) ((opened n l r).move i g)
      (move_opened_local hn i hg)

theorem semi_opened_local (hn : 0 < n) {f : (ℕ → ℤ) → ℝ} (hf : SeesUpTo n f) (t : ℝ)
    {h g : ℕ → ℤ} (hg : ∀ x ≤ n, h x = g x) :
    (opened n l r).semi t f h = (opened n l r).semi t f g := by
  unfold semi
  exact tsum_congr fun k ↦ by rw [hf _ _ (run_opened_local hn k h g hg)]

theorem semi_opened_add (t : ℝ) (f : (ℕ → ℤ) → ℝ) (h : ℕ → ℤ) (c : ℤ) :
    (opened n l r).semi t f (fun x ↦ h x + c) =
      (opened n l r).semi t (fun y ↦ f fun x ↦ y x + c) h := by
  refine semi_comm (R := opened n l r) (σ := fun (y : ℕ → ℤ) (x : ℕ) ↦ y x + c) (fun i y ↦ ?_) t f h
  rcases i with j | s
  · exact funext ((minPlus_raise (j : ℕ)).add y c)
  · cases s
    · exact funext (minPlus_raiseLeft.add y c)
    · exact funext ((minPlus_raiseRight n).add y c)

end Starts

/-! ### The start -/

section Start

/-- The set of the steps that go up. -/
def upSet {n : ℕ} (σ : Fin n → Bool) : Finset ℕ :=
  (univ.filter fun j : Fin n ↦ σ j = true).map Fin.valEmbedding

theorem exists_of_mem_upSet {n k : ℕ} {σ : Fin n → Bool} (h : k ∈ upSet σ) :
    ∃ j : Fin n, σ j = true ∧ (j : ℕ) = k := by
  obtain ⟨j, hj, e⟩ := mem_map.1 h
  exact ⟨j, (mem_filter.1 hj).2, e⟩

theorem mem_upSet {n : ℕ} (σ : Fin n → Bool) (j : Fin n) : (j : ℕ) ∈ upSet σ ↔ σ j = true := by
  constructor
  · intro h
    obtain ⟨i, hi, e⟩ := exists_of_mem_upSet h
    rwa [Fin.ext e] at hi
  · exact fun h ↦ mem_map.2 ⟨j, mem_filter.2 ⟨mem_univ j, h⟩, rfl⟩

theorem walk_eq_path {n : ℕ} (σ : Fin (n + 1) → Bool) (i : Fin (n + 2)) :
    walk σ i = path (upSet σ) (i : ℕ) := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℤ, f = fun k : ℕ ↦
      if k < (i : ℕ) then (if k ∈ upSet σ then (1 : ℤ) else -1) else 0 := ⟨_, rfl⟩
  have e1 : ∀ j : Fin (n + 1), (if (j : ℕ) < (i : ℕ) then sgn (σ j) else 0) = f (j : ℕ) := by
    intro j
    rw [hf]
    exact if_congr Iff.rfl (if_congr (mem_upSet σ j).symm rfl rfl) rfl
  have e2 : {k ∈ range (n + 1) | k < (i : ℕ)} = range (i : ℕ) := by
    have h1 := i.isLt
    ext k
    rw [mem_filter, mem_range, mem_range]
    omega
  calc walk σ i = ∑ j : Fin (n + 1), f (j : ℕ) := by
        unfold walk
        exact sum_congr rfl fun j _ ↦ e1 j
    _ = ∑ k ∈ range (n + 1), f k := Fin.sum_univ_eq_sum_range f (n + 1)
    _ = ∑ k ∈ range (n + 1), if k < (i : ℕ) then (if k ∈ upSet σ then (1 : ℤ) else -1) else 0 := by
        rw [hf]
    _ = path (upSet σ) (i : ℕ) := by
        rw [← sum_filter, e2, path]

variable {L : ℕ}

theorem view_cornerFront (σ : Fin (2 * L + 1 + 1) → Bool) {x : ℕ} (hx : x ≤ 2 * (L + 1)) :
    view (L + 1) (cornerFront L σ) x = path (upSet σ) x - path (upSet σ) (L + 1) := by
  have h1 : -((L : ℤ) + 1) ≤ (x : ℤ) - ((L + 1 : ℕ) : ℤ) := by omega
  have h2 : (x : ℤ) - ((L + 1 : ℕ) : ℤ) ≤ (L : ℤ) + 1 := by omega
  have e : ((site L ((x : ℤ) - ((L + 1 : ℕ) : ℤ)) : Fin (2 * L + 1 + 2)) : ℕ) = x := by
    have h3 := site_val L ((x : ℤ) - ((L + 1 : ℕ) : ℤ))
    rw [clamp_inside h1 h2] at h3
    omega
  unfold view
  rw [cornerFront_apply L σ h1 h2, walk_eq_path, walk_eq_path, e, site_zero]

theorem stepUp_sgn (c : ℝ) (s : Bool) :
    stepUp (c * ((sgn s : ℤ) : ℝ)) = if s = true then stepUp c else 1 - stepUp c := by
  cases s
  · have e : ((sgn false : ℤ) : ℝ) = -1 := by
      have e0 : sgn false = -1 := rfl
      rw [e0, Int.cast_neg, Int.cast_one]
    rw [e, mul_neg, mul_one, stepUp_neg, if_neg (by decide : ¬ false = true)]
  · have e : ((sgn true : ℤ) : ℝ) = 1 := by
      have e0 : sgn true = 1 := rfl
      rw [e0, Int.cast_one]
    rw [e, mul_one, if_pos rfl]

theorem prod_stepUp (a b : ℝ) (σ : Fin (2 * L + 1 + 1) → Bool) :
    ∏ j : Fin (2 * L + 1 + 1), stepUp (Corner.slope a b (site L 0) j * ((sgn (σ j) : ℤ) : ℝ)) =
      ∏ k ∈ range (2 * L + 1 + 1), if k ∈ upSet σ then split (L + 1) (stepUp a) (stepUp b) k
        else 1 - split (L + 1) (stepUp a) (stepUp b) k := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, w = fun k : ℕ ↦ if k ∈ upSet σ then
      split (L + 1) (stepUp a) (stepUp b) k else 1 - split (L + 1) (stepUp a) (stepUp b) k :=
    ⟨_, rfl⟩
  have h1 : ∀ j : Fin (2 * L + 1 + 1),
      stepUp (Corner.slope a b (site L 0) j * ((sgn (σ j) : ℤ) : ℝ)) = w (j : ℕ) := by
    intro j
    have h2 : stepUp (Corner.slope a b (site L 0) j) =
        split (L + 1) (stepUp a) (stepUp b) (j : ℕ) := by
      unfold Corner.slope split
      rw [site_zero]
      split_ifs <;> rfl
    rw [stepUp_sgn, h2, hw]
    exact if_congr (mem_upSet σ j).symm rfl rfl
  calc ∏ j : Fin (2 * L + 1 + 1), stepUp (Corner.slope a b (site L 0) j * ((sgn (σ j) : ℤ) : ℝ))
      = ∏ j : Fin (2 * L + 1 + 1), w (j : ℕ) := prod_congr rfl fun j _ ↦ h1 j
    _ = ∏ k ∈ range (2 * L + 1 + 1), w k := Fin.prod_univ_eq_prod_range w (2 * L + 1 + 1)
    _ = _ := by rw [hw]

/-- **The start of the box has independent steps.** -/
theorem cornerMean_eq_coin (a b : ℝ) {f : Front → ℝ} {G : Finset ℕ → ℝ}
    (h : ∀ σ, f (cornerFront L σ) = G (upSet σ)) :
    cornerMean (L + 1) a b f =
      coin (split (L + 1) (stepUp a) (stepUp b)) (2 * (L + 1)) G := by
  have e : 2 * (L + 1) = 2 * L + 1 + 1 := by omega
  rw [e, corner_mean_eq, coin_eq_sum]
  refine sum_nbij' (fun σ ↦ upSet σ) (fun A j ↦ decide ((j : ℕ) ∈ A)) ?_ ?_ ?_ ?_ ?_
  · intro σ _
    refine mem_powerset.2 fun k hk ↦ ?_
    obtain ⟨j, _, rfl⟩ := exists_of_mem_upSet hk
    exact mem_range.2 j.isLt
  · intro A _
    exact mem_univ _
  · intro σ _
    funext j
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact mem_upSet σ j
  · intro A hA
    ext k
    constructor
    · intro hk
      obtain ⟨j, hj, rfl⟩ := exists_of_mem_upSet hk
      exact of_decide_eq_true hj
    · intro hk
      have h1 := mem_range.1 (mem_powerset.1 hA hk)
      exact (mem_upSet (fun j : Fin (2 * L + 1 + 1) ↦ decide ((j : ℕ) ∈ A)) ⟨k, h1⟩).2
        (decide_eq_true hk)
  · intro σ _
    exact congrArg₂ (· * ·) (prod_stepUp a b σ) (h σ)

end Start

/-! ### The mean -/

/-- **The box is a window.**  Only minima rise.  The start has the slopes `tanh a` and `tanh b`, the
ends of the box rise at the rates that belong to the slopes `tanh a'` and `tanh b'`. -/
theorem box_mean {N : ℕ} (hN : 0 < N) (m : ℕ) (a b a' b' T : ℝ) {F : ℤ → ℝ} (hF : Mild F) :
    cornerMean N a b ((grow N m a' b' 0 0).semi T fun h ↦ F (h 0)) =
      riseMean N (stepUp a) (stepUp b) (opened (2 * N) (stepUp (-a')) (stepUp b')) T F := by
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  refine cornerMean_eq_coin a b fun σ ↦ ?_
  have h1 : ∀ x ≤ 2 * (L + 1), view (L + 1) (cornerFront L σ) x =
      path (upSet σ) x + -path (upSet σ) (L + 1) := fun x hx ↦ by
    rw [view_cornerFront σ hx, sub_eq_add_neg]
  have h2 : SeesUpTo (2 * (L + 1)) fun v : ℕ → ℤ ↦ F (v (L + 1)) := fun v w hv ↦
    congrArg F (hv (L + 1) (by omega))
  calc (grow (L + 1) m a' b' 0 0).semi T (fun h ↦ F (h 0)) (cornerFront L σ)
      = (opened (2 * (L + 1)) (stepUp (-a')) (stepUp b')).semi T (fun v ↦ F (v (L + 1)))
          (view (L + 1) (cornerFront L σ)) := semi_view hN hF T _
    _ = (opened (2 * (L + 1)) (stepUp (-a')) (stepUp b')).semi T (fun v ↦ F (v (L + 1)))
          (fun x ↦ path (upSet σ) x + -path (upSet σ) (L + 1)) :=
        semi_opened_local (by omega) h2 T h1
    _ = (opened (2 * (L + 1)) (stepUp (-a')) (stepUp b')).semi T
          (fun v ↦ F (v (L + 1) + -path (upSet σ) (L + 1))) (path (upSet σ)) :=
        semi_opened_add T (fun v ↦ F (v (L + 1))) (path (upSet σ)) (-path (upSet σ) (L + 1))
    _ = (opened (2 * (L + 1)) (stepUp (-a')) (stepUp b')).semi T
          (fun v ↦ F (v (L + 1) - path (upSet σ) (L + 1))) (path (upSet σ)) := by
        simp only [sub_eq_add_neg]

end FiniteRangeExclusion.Growth.Variance
