/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Frame.Defs
public import FiniteRangeExclusion.Growth.Starts.Cells

/-!
# A corner is a height and two walks

A front whose steps outside the box alternate is given by its height `2 * u` at the site `0` and by
the steps on the right and on the left of `0`, both read going outward.  Under the measure
`boxWeight N a b` the steps on the right are a walk of slope `tanh b`, those on the left a walk of
slope `tanh (-a)`, and the height has the weight `exp (-(2 * (a - b) * u))`.  So a sum with these
weights is a sum over `u` of means over two walks (`tsum_corner`).
-/

@[expose] public section


set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Starts

open Walk

/-! ### Paths that go on for ever -/

/-- Step `i`: what the list says, and alternating steps after its end. -/
def sign (l : List Bool) (i : ℕ) : ℤ :=
  if (l[i]?).getD (decide (Even i)) = true then 1 else -1

/-- The height after `n` steps. -/
def path (l : List Bool) : ℕ → ℤ
  | 0 => 0
  | n + 1 => path l n + sign l n

theorem path_succ (l : List Bool) (n : ℕ) : path l (n + 1) = path l n + sign l n :=
  rfl

theorem sign_eq (l : List Bool) (i : ℕ) : sign l i = 1 ∨ sign l i = -1 := by
  unfold sign
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem sign_of_le {l : List Bool} {i : ℕ} (h : l.length ≤ i) :
    sign l i = if Even i then 1 else -1 := by
  unfold sign
  rw [List.getElem?_eq_none h, Option.getD_none]
  by_cases h1 : Even i
  · rw [if_pos h1, if_pos (decide_eq_true h1)]
  · rw [if_neg h1, if_neg fun h2 ↦ h1 (of_decide_eq_true h2)]

theorem sign_of_lt {l : List Bool} {i : ℕ} (h : i < l.length) :
    sign l i = rise ((l.drop i).take 1) := by
  have e : (l.drop i).take 1 = [l[i]] := by
    rw [List.drop_eq_getElem_cons h]
    rfl
  unfold sign
  rw [e, List.getElem?_eq_getElem h, Option.getD_some]
  exact (add_zero _).symm

/-- As long as the list lasts, the path is the walk. -/
theorem path_eq_rise {l : List Bool} {n : ℕ} (h : n ≤ l.length) : path l n = rise (l.take n) := by
  induction n with
  | zero =>
    rw [List.take_zero]
    rfl
  | succ n ih => rw [path_succ, ih (by omega), sign_of_lt (show n < l.length by omega),
      rise_take_add]

theorem path_length {l : List Bool} {N : ℕ} (h : l.length = N) : path l N = rise l := by
  rw [path_eq_rise h.ge, List.take_of_length_le h.le]

/-- After its end the path alternates. -/
theorem abs_path_sub_le {l : List Bool} {N n : ℕ} (h : l.length = N) (hn : N ≤ n) :
    |path l n - path l N| ≤ 1 := by
  have h1 : ∀ r : ℕ, path l (N + r) - path l N = if Even N then (if Even r then 0 else 1)
      else if Even r then 0 else -1 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have e : path l (N + (r + 1)) = path l (N + r) + sign l (N + r) := rfl
      rw [e, sign_of_le (show l.length ≤ N + r by omega), add_sub_right_comm, ih]
      simp only [Nat.even_iff]
      split_ifs <;> omega
  have h2 := h1 (n - N)
  rw [Nat.add_sub_cancel' hn] at h2
  rw [h2]
  split_ifs <;> norm_num

/-! ### The front with a given height and given steps -/

/-- The front of height `2 * u` at the site `0` with the steps `r` on the right and `l` on the left,
both read going outward; outside it alternates. -/
def corner (u : ℤ) (l r : List Bool) : Front :=
  ⟨fun x ↦ 2 * u + path r x.toNat + path l (-x).toNat, by
    constructor
    · refine ⟨u, ?_⟩
      have e1 : path r (0 : ℤ).toNat = 0 := rfl
      have e2 : path l (-0 : ℤ).toNat = 0 := rfl
      change 2 * u + path r (0 : ℤ).toNat + path l (-0 : ℤ).toNat = u + u
      rw [e1, e2]
      ring
    · intro x
      dsimp only
      rcases le_or_gt 0 x with hx | hx
      · have e1 : (x + 1).toNat = x.toNat + 1 := by omega
        have e2 : (-(x + 1)).toNat = 0 := by omega
        have e3 : (-x).toNat = 0 := by omega
        have h := sign_eq r x.toNat
        rw [e1, e2, e3, path_succ]
        omega
      · have e1 : (x + 1).toNat = 0 := by omega
        have e2 : (-x).toNat = (-(x + 1)).toNat + 1 := by omega
        have e3 : x.toNat = 0 := by omega
        have h := sign_eq l (-(x + 1)).toNat
        rw [e1, e2, e3, path_succ]
        omega⟩

theorem corner_right (u : ℤ) (l r : List Bool) (x : ℕ) :
    corner u l r (x : ℤ) = 2 * u + path r x := by
  have e1 : ((x : ℕ) : ℤ).toNat = x := by omega
  have e2 : (-((x : ℕ) : ℤ)).toNat = 0 := by omega
  change 2 * u + path r ((x : ℕ) : ℤ).toNat + path l (-((x : ℕ) : ℤ)).toNat = _
  rw [e1, e2]
  exact add_zero _

theorem corner_left (u : ℤ) (l r : List Bool) (x : ℕ) :
    corner u l r (-(x : ℤ)) = 2 * u + path l x := by
  have e1 : (-((x : ℕ) : ℤ)).toNat = 0 := by omega
  have e2 : (- -((x : ℕ) : ℤ)).toNat = x := by omega
  change 2 * u + path r (-((x : ℕ) : ℤ)).toNat + path l (- -((x : ℕ) : ℤ)).toNat = _
  rw [e2, e1]
  exact congrArg (· + path l x) (add_zero _)

theorem corner_zero (u : ℤ) (l r : List Bool) : corner u l r 0 = 2 * u :=
  (corner_right u l r 0).trans (add_zero _)

variable {N : ℕ}

/-- Outside the box the steps alternate. -/
theorem tidy_corner (u : ℤ) {l r : List Bool} (hl : l.length = N) (hr : r.length = N) :
    Tidy N (corner u l r) := by
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, x = -((n + 1 : ℕ) : ℤ) := ⟨(-x).toNat - 1, by omega⟩
    have e : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
    have h2 : Even (-((n + 1 : ℕ) : ℤ)) ↔ ¬ Even n := by
      rw [Int.even_iff, Nat.even_iff]
      omega
    rw [e, corner_left, corner_left, path_succ, sign_of_le (show l.length ≤ n by omega)]
    by_cases h3 : Even n
    · rw [if_pos h3, if_neg fun h ↦ h2.1 h h3]
      ring
    · rw [if_neg h3, if_pos (h2.2 h3)]
      ring
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, x = (n : ℤ) := ⟨x.toNat, by omega⟩
    have e : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by omega
    have h2 : Even (n : ℤ) ↔ Even n := by
      rw [Int.even_iff, Nat.even_iff]
      omega
    rw [e, corner_right, corner_right, path_succ, sign_of_le (show r.length ≤ n by omega)]
    by_cases h3 : Even n
    · rw [if_pos h3, if_pos (h2.2 h3)]
      ring
    · rw [if_neg h3, if_neg fun h ↦ h3 (h2.1 h)]
      ring

/-! ### Every front of the box is of this form, in one way -/

/-- The front with the height `2 * p.1` and the steps `p.2`. -/
def point (N : ℕ) (p : ℤ × (Fin N → Bool) × (Fin N → Bool)) : Front :=
  corner p.1 (List.ofFn p.2.1) (List.ofFn p.2.2)

theorem sign_ofFn (v : Fin N → Bool) (i : Fin N) :
    sign (List.ofFn v) i = if v i = true then 1 else -1 := by
  have e : (List.ofFn v)[(i : ℕ)]? = some (v i) := by simp
  unfold sign
  rw [e, Option.getD_some]

theorem eq_of_path {v v' : Fin N → Bool}
    (h : ∀ n : ℕ, path (List.ofFn v) n = path (List.ofFn v') n) : v = v' := by
  funext i
  have h1 := h i
  have h2 := h (i + 1)
  rw [path_succ, path_succ, h1, add_right_inj, sign_ofFn, sign_ofFn] at h2
  by_cases h5 : v i = true
  · by_cases h6 : v' i = true
    · rw [h5, h6]
    · rw [if_pos h5, if_neg h6] at h2
      exact absurd h2 (by norm_num)
  · by_cases h6 : v' i = true
    · rw [if_neg h5, if_pos h6] at h2
      exact absurd h2 (by norm_num)
    · rw [Bool.eq_false_of_not_eq_true h5, Bool.eq_false_of_not_eq_true h6]

theorem point_injective (N : ℕ) : Function.Injective (point N) := by
  rintro ⟨u, v, w⟩ ⟨u', v', w'⟩ h
  have h0 : ∀ x : ℤ, corner u (List.ofFn v) (List.ofFn w) x =
      corner u' (List.ofFn v') (List.ofFn w') x := fun x ↦ congrArg (fun g : Front ↦ g x) h
  have hu : u = u' := by
    have h1 := h0 0
    rw [corner_zero, corner_zero] at h1
    omega
  subst hu
  have hr : w = w' := eq_of_path fun n ↦ by
    have h1 := h0 n
    rw [corner_right, corner_right] at h1
    omega
  have hl : v = v' := eq_of_path fun n ↦ by
    have h1 := h0 (-(n : ℤ))
    rw [corner_left, corner_left] at h1
    omega
  rw [hr, hl]

theorem exists_point {h : Front} (ht : Tidy N h) : ∃ p, point N p = h := by
  obtain ⟨w, hw⟩ : ∃ w : Fin N → Bool, w = fun i : Fin N ↦
      decide (h (((i : ℕ) : ℤ) + 1) = h ((i : ℕ) : ℤ) + 1) :=
    ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin N → Bool,
      v = fun i : Fin N ↦ decide (h (-((i : ℕ) : ℤ) - 1) = h (-((i : ℕ) : ℤ)) + 1) := ⟨_, rfl⟩
  have h1 : ∀ n : ℕ, h (n : ℤ) = h 0 + path (List.ofFn w) n := by
    intro n
    induction n with
    | zero => exact (add_zero _).symm
    | succ n ih =>
      have e : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
      rw [path_succ, ← add_assoc, ← ih, e]
      by_cases hn : n < N
      · have h2 : sign (List.ofFn w) n = if w ⟨n, hn⟩ = true then 1 else -1 := sign_ofFn w ⟨n, hn⟩
        have h3 := h.step n
        have h4 : w ⟨n, hn⟩ = decide (h ((n : ℤ) + 1) = h (n : ℤ) + 1) := congrFun hw ⟨n, hn⟩
        rw [h2, h4]
        by_cases h5 : h ((n : ℤ) + 1) = h (n : ℤ) + 1
        · rw [if_pos (decide_eq_true h5)]
          exact h5
        · rw [if_neg fun h6 ↦ h5 (of_decide_eq_true h6)]
          omega
      · have h2 := ht n (Or.inr (by omega))
        have h3 : Even (n : ℤ) ↔ Even n := by
          rw [Int.even_iff, Nat.even_iff]
          omega
        have h4 : (List.ofFn w).length ≤ n := by
          rw [List.length_ofFn]
          omega
        rw [h2, sign_of_le h4]
        by_cases h5 : Even n
        · rw [if_pos h5, if_pos (h3.2 h5)]
        · rw [if_neg h5, if_neg fun h6 ↦ h5 (h3.1 h6)]
  have h1' : ∀ n : ℕ, h (-(n : ℤ)) = h 0 + path (List.ofFn v) n := by
    intro n
    induction n with
    | zero => exact (add_zero _).symm
    | succ n ih =>
      have e : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 := by omega
      rw [path_succ, ← add_assoc, ← ih, e]
      by_cases hn : n < N
      · have h2 : sign (List.ofFn v) n = if v ⟨n, hn⟩ = true then 1 else -1 := sign_ofFn v ⟨n, hn⟩
        have h3 := h.step_left (-(n : ℤ))
        have h4 : v ⟨n, hn⟩ = decide (h (-(n : ℤ) - 1) = h (-(n : ℤ)) + 1) :=
          congrFun hv ⟨n, hn⟩
        rw [h2, h4]
        by_cases h5 : h (-(n : ℤ) - 1) = h (-(n : ℤ)) + 1
        · rw [if_pos (decide_eq_true h5)]
          exact h5
        · rw [if_neg fun h6 ↦ h5 (of_decide_eq_true h6)]
          omega
      · have h2 := ht (-(n : ℤ) - 1) (Or.inl (by omega))
        have h3 : Even (-(n : ℤ) - 1) ↔ ¬ Even n := by
          rw [Int.even_iff, Nat.even_iff]
          omega
        rw [sub_add_cancel] at h2
        have h4 : (List.ofFn v).length ≤ n := by
          rw [List.length_ofFn]
          omega
        rw [sign_of_le h4]
        by_cases h5 : Even n
        · rw [if_neg fun h6 ↦ h3.1 h6 h5] at h2
          rw [if_pos h5]
          omega
        · rw [if_pos (h3.2 h5)] at h2
          rw [if_neg h5]
          omega
  have h0 : 2 * (h 0 / 2) = h 0 := by
    have h2 := Int.even_iff.1 h.2.1
    omega
  refine ⟨(h 0 / 2, v, w), Subtype.ext (funext fun x ↦ ?_)⟩
  change corner (h 0 / 2) (List.ofFn v) (List.ofFn w) x = h x
  rcases le_total 0 x with hx | hx
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, x = (n : ℤ) := ⟨x.toNat, by omega⟩
    rw [corner_right, h0, h1 n]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, x = -(n : ℤ) := ⟨(-x).toNat, by omega⟩
    rw [corner_left, h0, h1' n]

/-! ### The weight -/

/-- The probability of the steps `l`. -/
noncomputable def weigh (q : ℝ) : List Bool → ℝ
  | [] => 1
  | s :: l => (if s = true then prob q else prob (-q)) * weigh q l

theorem weigh_true (q : ℝ) (l : List Bool) : weigh q (true :: l) = prob q * weigh q l := by
  simp [weigh]

theorem weigh_false (q : ℝ) (l : List Bool) : weigh q (false :: l) = prob (-q) * weigh q l := by
  simp [weigh]

theorem weigh_eq (q : ℝ) (l : List Bool) :
    weigh q l = Real.exp (q * rise l) / (2 * Real.cosh q) ^ l.length := by
  induction l with
  | nil => simp [weigh, rise_nil]
  | cons s l ih =>
    cases s
    · have e : q * ((-1 + rise l : ℤ) : ℝ) = -q + q * rise l := by
        push_cast
        ring
      rw [weigh_false, ih, rise_false, e, List.length_cons, pow_succ', prob, Real.cosh_neg,
        div_mul_div_comm, ← Real.exp_add]
    · have e : q * ((1 + rise l : ℤ) : ℝ) = q + q * rise l := by
        push_cast
        ring
      rw [weigh_true, ih, rise_true, e, List.length_cons, pow_succ', prob, div_mul_div_comm,
        ← Real.exp_add]

theorem sum_steps {n : ℕ} (G : (Fin (n + 1) → Bool) → ℝ) :
    ∑ v, G v = ∑ v : Fin n → Bool, G (Fin.cons (α := fun _ ↦ Bool) true v) +
      ∑ v : Fin n → Bool, G (Fin.cons (α := fun _ ↦ Bool) false v) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) ↦ Bool).sum_comp G]
  exact (Fintype.sum_prod_type _).trans (Fintype.sum_bool _)

/-- The mean over a walk as a sum over all its steps. -/
theorem mean_eq_sum (q : ℝ) (n : ℕ) (F : List Bool → ℝ) :
    mean q n F = ∑ v : Fin n → Bool, weigh q (List.ofFn v) * F (List.ofFn v) := by
  induction n generalizing F with
  | zero => simp [mean, weigh]
  | succ n ih =>
    have e : ∀ (s : Bool) (v : Fin n → Bool),
        List.ofFn (Fin.cons (α := fun _ ↦ Bool) s v) = s :: List.ofFn v := by
      intro s v
      simp [List.ofFn_succ]
    change prob q * mean q n (fun l ↦ F (true :: l)) +
      prob (-q) * mean q n (fun l ↦ F (false :: l)) = _
    rw [ih, ih, sum_steps, mul_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun v _ ↦ ?_
      rw [e, weigh_true, mul_assoc]
    · refine sum_congr rfl fun v _ ↦ ?_
      rw [e, weigh_false, mul_assoc]

theorem boxWeight_corner (a b : ℝ) (u : ℤ) {l r : List Bool} (hl : l.length = N)
    (hr : r.length = N) : boxWeight N a b (corner u l r) =
      Real.exp (-(2 * (a - b) * u)) * (weigh (-a) l * weigh b r) := by
  have e : b * ((2 * u + rise r : ℤ) : ℝ) - a * ((2 * u + rise l : ℤ) : ℝ) =
      -(2 * (a - b) * u) + (-a * rise l + b * rise r) := by
    push_cast
    ring
  unfold boxWeight
  rw [if_pos (tidy_corner u hl hr), corner_right, corner_left, path_length hl, path_length hr,
    weigh_eq, weigh_eq, hl, hr, Real.cosh_neg, div_mul_div_comm, ← mul_div_assoc, ← Real.exp_add,
    ← Real.exp_add, e]

/-! ### Sums over the fronts of the box -/

theorem tsum_point {G : Front → ℝ} (h : ∀ g, ¬ Tidy N g → G g = 0) :
    ∑' p, G (point N p) = ∑' g, G g :=
  (point_injective N).tsum_eq fun g hg ↦ by
    by_contra h1
    exact hg (h g fun ht ↦ h1 (exists_point ht))

theorem summable_point {G : Front → ℝ} (h : ∀ g, ¬ Tidy N g → G g = 0) :
    (Summable fun p ↦ G (point N p)) ↔ Summable G :=
  (point_injective N).summable_iff fun g hg ↦ h g fun ht ↦ hg (exists_point ht)

theorem weight_off (a b : ℝ) (F : Front → ℝ) (g : Front) (h : ¬ Tidy N g) :
    boxWeight N a b g * F g = 0 := by
  have h1 : boxWeight N a b g = 0 := if_neg h
  rw [h1, zero_mul]

/-- The sum over the fronts with the height `2 * u` at the site `0`. -/
theorem sum_height (a b : ℝ) (F : Front → ℝ) (u : ℤ) :
    ∑ p : (Fin N → Bool) × (Fin N → Bool), boxWeight N a b (point N (u, p)) * F (point N (u, p)) =
      Real.exp (-(2 * (a - b) * u)) *
        mean (-a) N fun l ↦ mean b N fun r ↦ F (corner u l r) := by
  rw [Fintype.sum_prod_type, mean_eq_sum, mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [mean_eq_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun w _ ↦ ?_
  have e : boxWeight N a b (point N (u, v, w)) = Real.exp (-(2 * (a - b) * u)) *
      (weigh (-a) (List.ofFn v) * weigh b (List.ofFn w)) :=
    boxWeight_corner a b u List.length_ofFn List.length_ofFn
  have e' : point N (u, v, w) = corner u (List.ofFn v) (List.ofFn w) := rfl
  rw [e, e']
  ring

/-- **A sum over all corners** is a sum over the height at the site `0` of means over two walks. -/
theorem tsum_corner {a b : ℝ} {F : Front → ℝ} (h : Summable fun g ↦ boxWeight N a b g * F g) :
    ∑' g, boxWeight N a b g * F g = ∑' u : ℤ, Real.exp (-(2 * (a - b) * u)) *
      mean (-a) N fun l ↦ mean b N fun r ↦ F (corner u l r) := by
  rw [← tsum_point (weight_off (N := N) a b F),
    ((summable_point (weight_off (N := N) a b F)).2 h).tsum_prod]
  refine tsum_congr fun u ↦ ?_
  rw [tsum_fintype]
  exact sum_height a b F u

theorem weight_nonneg (N : ℕ) (a b : ℝ) (h : Front) : 0 ≤ boxWeight N a b h := by
  unfold boxWeight
  split_ifs
  · have h1 := Real.cosh_pos a
    have h2 := Real.cosh_pos b
    positivity
  · exact le_rfl

/-- The sum over all corners converges if the sum over the height does. -/
theorem summable_corner {a b : ℝ} {F : Front → ℝ}
    (h : Summable fun u : ℤ ↦ Real.exp (-(2 * (a - b) * u)) *
      mean (-a) N fun l ↦ mean b N fun r ↦ |F (corner u l r)|) :
    Summable fun g ↦ boxWeight N a b g * F g := by
  refine (summable_point (weight_off (N := N) a b F)).1 (Summable.of_norm ?_)
  have e : (fun p ↦ ‖boxWeight N a b (point N p) * F (point N p)‖) =
      fun p ↦ boxWeight N a b (point N p) * |F (point N p)| := by
    funext p
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg N a b _)]
  have h0 : 0 ≤ fun p ↦ boxWeight N a b (point N p) * |F (point N p)| :=
    fun p ↦ mul_nonneg (weight_nonneg N a b _) (abs_nonneg _)
  have e' : (fun u : ℤ ↦ ∑' p : (Fin N → Bool) × (Fin N → Bool),
      boxWeight N a b (point N (u, p)) * |F (point N (u, p))|) =
        fun u : ℤ ↦ Real.exp (-(2 * (a - b) * u)) *
          mean (-a) N fun l ↦ mean b N fun r ↦ |F (corner u l r)| := by
    funext u
    rw [tsum_fintype]
    exact sum_height a b (fun g ↦ |F g|) u
  have h1 : Summable fun u : ℤ ↦ ∑' p : (Fin N → Bool) × (Fin N → Bool),
      boxWeight N a b (point N (u, p)) * |F (point N (u, p))| := by
    rw [e']
    exact h
  rw [e]
  exact (summable_prod_of_nonneg h0).2 ⟨fun u ↦ (hasSum_fintype _).summable, h1⟩

/-! ### Turning a walk over -/

/-- The mean over the walk that has been turned over. -/
theorem mean_flip (q : ℝ) (n : ℕ) (F : List Bool → ℝ) :
    mean (-q) n F = mean q n fun l ↦ F (l.map not) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    change prob (-q) * mean (-q) n (fun l ↦ F (true :: l)) +
      prob (- -q) * mean (-q) n (fun l ↦ F (false :: l)) = _
    rw [ih, ih, neg_neg, add_comm]
    rfl

theorem rise_flip (l : List Bool) : rise (l.map not) = -rise l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    cases s
    · have e : (false :: l).map not = true :: l.map not := rfl
      rw [e, rise_true, rise_false, ih]
      ring
    · have e : (true :: l).map not = false :: l.map not := rfl
      rw [e, rise_true, rise_false, ih]
      ring

theorem path_flip {l : List Bool} {n : ℕ} (h : n ≤ l.length) : path (l.map not) n = -path l n := by
  have h' : n ≤ (l.map not).length := by rwa [List.length_map]
  rw [path_eq_rise h', path_eq_rise h, ← List.map_take, rise_flip]

end FiniteRangeExclusion.Growth.Starts
