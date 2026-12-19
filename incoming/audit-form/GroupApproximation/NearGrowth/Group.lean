import GroupApproximation.NearGrowth.Defs

/-!
# The growth of Grigorchuk's group is at most `exp (n ^ (4 / 5))`

This is Grigorchuk's theorem that his group has subexponential growth, with a bound of the form
`exp (C n ^ β)`, `β < 1`. The proof follows the well known contraction argument with weights
(Bartholdi; Muchnik and Pak): give `a`, `b`, `c`, `d` the weights `7`, `8`, `5`, `3`. An element
of the group acts on the sequences that begin with `0` and on those that begin with `1` by two other
elements, and together these have at most `5 / 6` of the weight, up to a constant. So the number
`N n` of elements of weight at most `n` satisfies

`N n ≤ 2 ∑ N i * N j`, summed over `i + j = (5 n + 35) / 6`,

and this gives the bound, since `2 * (5 / 12) ^ (4 / 5) < 1`. The best exponent is about `0.7674`
(Bartholdi for the upper bound, Erschler and Zheng for the lower one); it is not needed here.

Main result: `growth_le_exp`.
-/

open Filter
open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal)

namespace NearGrowth

namespace Letter

/-! ## Words in the generators -/

@[simp] theorem perm_apply (s : Letter) (x : ℕ → Bool) : perm s x = act s x := rfl

theorem act_act_apply (s : Letter) (x : ℕ → Bool) : act s (act s x) = x := act_act s x

theorem perm_mul_self (s : Letter) : perm s * perm s = 1 := Equiv.ext fun x ↦ act_act s x

/-- The relations `b c = d`, `c d = b`, `d b = c`. -/
theorem act_products (n : ℕ) : ∀ x : ℕ → Bool, act b (act c x) n = act d x n ∧
    act c (act d x) n = act b x n ∧ act d (act b x) n = act c x n := by
  induction n with
  | zero => intro x; simp [act]
  | succ n ih =>
    intro x
    have h := ih fun i ↦ x (i + 1)
    cases hx : x 0
    · simp [act, hx, act_act_apply]
    · simp [act, hx, h]

/-- The permutation given by a word. The last letter acts first. -/
def eval (w : List Letter) : Equiv.Perm (ℕ → Bool) := (w.map perm).prod

@[simp] theorem eval_nil : eval [] = 1 := rfl

theorem eval_cons (s : Letter) (w : List Letter) : eval (s :: w) = perm s * eval w := by
  simp [eval]

theorem eval_append (v w : List Letter) : eval (v ++ w) = eval v * eval w := by
  simp [eval]

theorem eval_reverse (w : List Letter) : eval w.reverse = (eval w)⁻¹ := by
  induction w with
  | nil => simp [eval]
  | cons s w ih =>
    have h : (perm s)⁻¹ = perm s := inv_eq_of_mul_eq_one_right (perm_mul_self s)
    rw [List.reverse_cons, eval_append, ih, eval_cons s w, mul_inv_rev, h, eval_cons s [],
      eval_nil, mul_one]

/-- The weights of the four generators. -/
def weight : Letter → ℕ
  | a => 7
  | b => 8
  | c => 5
  | d => 3

/-- The weight of a word. -/
def wt (w : List Letter) : ℕ := (w.map weight).sum

@[simp] theorem wt_nil : wt [] = 0 := rfl

theorem wt_cons (s : Letter) (w : List Letter) : wt (s :: w) = weight s + wt w := by
  simp [wt]

theorem wt_append (v w : List Letter) : wt (v ++ w) = wt v + wt w := by
  simp [wt]

theorem wt_reverse (w : List Letter) : wt w.reverse = wt w := by
  induction w with
  | nil => rfl
  | cons s w ih => rw [List.reverse_cons, wt_append, ih, wt_cons, wt_cons, wt_nil]; omega

theorem length_le_wt (w : List Letter) : w.length ≤ wt w := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons s w ih =>
    have h : 1 ≤ weight s := by cases s <;> decide
    rw [List.length_cons, wt_cons]
    omega

/-! ## Words that alternate between `a` and the other letters -/

/-- The word alternates between `a` and the letters `b`, `c`, `d`. If it is not empty, it begins
with `a` in the case `true` and with another letter in the case `false`. -/
def Alt : Bool → List Letter → Prop
  | _, [] => True
  | true, s :: w => s = a ∧ Alt false w
  | false, s :: w => s ≠ a ∧ Alt true w

/-- The product of two of the letters `b`, `c`, `d` is trivial or a letter that is not heavier. -/
theorem perm_mul_perm {s t : Letter} (hs : s ≠ a) (ht : t ≠ a) :
    perm s * perm t = 1 ∨
      ∃ u, u ≠ a ∧ perm s * perm t = perm u ∧ weight u ≤ weight s + weight t := by
  have bc : perm b * perm c = perm d :=
    Equiv.ext fun x ↦ funext fun n ↦ (act_products n x).1
  have cd : perm c * perm d = perm b :=
    Equiv.ext fun x ↦ funext fun n ↦ (act_products n x).2.1
  have db : perm d * perm b = perm c :=
    Equiv.ext fun x ↦ funext fun n ↦ (act_products n x).2.2
  have cb : perm c * perm b = perm d := by
    rw [← cd, ← mul_assoc, perm_mul_self, one_mul]
  have dc : perm d * perm c = perm b := by
    rw [← db, ← mul_assoc, perm_mul_self, one_mul]
  have bd : perm b * perm d = perm c := by
    rw [← bc, ← mul_assoc, perm_mul_self, one_mul]
  cases s with
  | a => exact absurd rfl hs
  | b =>
    cases t with
    | a => exact absurd rfl ht
    | b => exact Or.inl (perm_mul_self b)
    | c => exact Or.inr ⟨d, by decide, bc, by decide⟩
    | d => exact Or.inr ⟨c, by decide, bd, by decide⟩
  | c =>
    cases t with
    | a => exact absurd rfl ht
    | b => exact Or.inr ⟨d, by decide, cb, by decide⟩
    | c => exact Or.inl (perm_mul_self c)
    | d => exact Or.inr ⟨b, by decide, cd, by decide⟩
  | d =>
    cases t with
    | a => exact absurd rfl ht
    | b => exact Or.inr ⟨c, by decide, db, by decide⟩
    | c => exact Or.inr ⟨b, by decide, dc, by decide⟩
    | d => exact Or.inl (perm_mul_self d)

/-- Each word can be replaced by an alternating word that is not heavier. -/
theorem exists_alt (w : List Letter) :
    ∃ v, eval v = eval w ∧ wt v ≤ wt w ∧ ∃ i, Alt i v := by
  induction w with
  | nil => exact ⟨[], rfl, le_rfl, true, trivial⟩
  | cons s w ih =>
    obtain ⟨v, hv, hwt, i, hi⟩ := ih
    have h1 : eval (s :: v) = eval (s :: w) := by rw [eval_cons, eval_cons, hv]
    have h2 : wt (s :: v) ≤ wt (s :: w) := by rw [wt_cons, wt_cons]; omega
    by_cases hs : s = a
    · cases i with
      | false => exact ⟨s :: v, h1, h2, true, hs, hi⟩
      | true =>
        cases v with
        | nil => exact ⟨[s], h1, h2, true, hs, trivial⟩
        | cons t v =>
          obtain ⟨ht, hv'⟩ := hi
          refine ⟨v, ?_, ?_, false, hv'⟩
          · rw [← h1, eval_cons, eval_cons, ← mul_assoc, hs, ht, perm_mul_self, one_mul]
          · rw [wt_cons s (t :: v), wt_cons t v] at h2
            omega
    · cases i with
      | true => exact ⟨s :: v, h1, h2, false, hs, hi⟩
      | false =>
        cases v with
        | nil => exact ⟨[s], h1, h2, false, hs, trivial⟩
        | cons t v =>
          obtain ⟨ht, hv'⟩ := hi
          rw [wt_cons s (t :: v), wt_cons t v] at h2
          rcases perm_mul_perm hs ht with h | ⟨u, hu, h, hle⟩
          · refine ⟨v, ?_, ?_, true, hv'⟩
            · rw [← h1, eval_cons, eval_cons, ← mul_assoc, h, one_mul]
            · omega
          · refine ⟨u :: v, ?_, ?_, false, hu, hv'⟩
            · rw [← h1, eval_cons u, eval_cons s, eval_cons t, ← mul_assoc, h]
            · rw [wt_cons u]
              omega

/-! ## The two sections of a word -/

/-- The sequence `i x`. -/
def consBit (i : Bool) (x : ℕ → Bool) : ℕ → Bool
  | 0 => i
  | n + 1 => x n

/-- The action of a letter on the first term of a sequence. -/
def bit : Letter → Bool → Bool
  | a, i => !i
  | b, i => i
  | c, i => i
  | d, i => i

/-- The action of a letter on the rest of a sequence that begins with `i`. -/
def sec : Letter → Bool → List Letter
  | a, _ => []
  | b, false => [a]
  | b, true => [c]
  | c, false => [a]
  | c, true => [d]
  | d, false => []
  | d, true => [b]

theorem perm_consBit (s : Letter) (i : Bool) (x : ℕ → Bool) :
    perm s (consBit i x) = consBit (bit s i) (eval (sec s i) x) := by
  funext n
  cases n <;> cases s <;> cases i <;> simp [perm_apply, act, bit, sec, consBit, eval]

/-- The action of a word on the first term of a sequence. -/
def wbit : List Letter → Bool → Bool
  | [], i => i
  | s :: w, i => bit s (wbit w i)

/-- The action of a word on the rest of a sequence that begins with `i`. -/
def wsec : List Letter → Bool → List Letter
  | [], _ => []
  | s :: w, i => sec s (wbit w i) ++ wsec w i

theorem eval_consBit (w : List Letter) (i : Bool) (x : ℕ → Bool) :
    eval w (consBit i x) = consBit (wbit w i) (eval (wsec w i) x) := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    have h : eval (wsec (s :: w) i) x = eval (sec s (wbit w i)) (eval (wsec w i) x) := by
      rw [wsec, eval_append, Equiv.Perm.mul_apply]
    rw [eval_cons, Equiv.Perm.mul_apply, ih, perm_consBit, h, wbit]

theorem wbit_true (w : List Letter) : wbit w true = !wbit w false := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    rw [wbit, wbit, ih]
    cases s <;> rfl

/-- The weight of the two sections together. -/
def total (w : List Letter) : ℕ := wt (wsec w false) + wt (wsec w true)

theorem total_cons (s : Letter) (w : List Letter) :
    total (s :: w) = wt (sec s false) + wt (sec s true) + total w := by
  have h (i : Bool) : wt (wsec (s :: w) i) = wt (sec s (wbit w i)) + wt (wsec w i) := by
    rw [wsec, wt_append]
  unfold total
  rw [h, h, wbit_true]
  cases wbit w false
  · rw [Bool.not_false]
    omega
  · rw [Bool.not_true]
    omega

/-- The two sections of an alternating word have at most `5 / 6` of its weight, up to a constant. -/
theorem total_le (w : List Letter) : (Alt true w → 6 * total w ≤ 5 * wt w) ∧
    (Alt false w → 6 * total w ≤ 5 * wt w + 35) := by
  induction w with
  | nil =>
    have h : total [] = 0 := rfl
    rw [h]
    exact ⟨fun _ ↦ Nat.zero_le _, fun _ ↦ Nat.zero_le _⟩
  | cons s w ih =>
    rw [total_cons, wt_cons]
    constructor
    · rintro ⟨hs, h⟩
      have h1 := ih.2 h
      have h2 : wt (sec s false) + wt (sec s true) = 0 ∧ weight s = 7 := by
        rw [hs]
        exact ⟨rfl, rfl⟩
      omega
    · rintro ⟨hs, h⟩
      have h1 := ih.1 h
      have h2 : 6 * (wt (sec s false) + wt (sec s true)) ≤ 5 * weight s + 35 := by
        cases s with
        | a => exact absurd rfl hs
        | b => decide
        | c => decide
        | d => decide
      omega

/-! ## Counting -/

/-- The permutations given by words of weight at most `n`. -/
def ball (n : ℕ) : Set (Equiv.Perm (ℕ → Bool)) := {g | ∃ w, wt w ≤ n ∧ eval w = g}

theorem finite_ball (n : ℕ) : (ball n).Finite := by
  refine ((List.finite_length_le Letter n).image eval).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, (length_le_wt w).trans hw, rfl⟩

theorem ball_mono {m n : ℕ} (h : m ≤ n) : ball m ⊆ ball n := by
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, hw.trans h, rfl⟩

theorem mul_mem_ball {m n : ℕ} {g h : Equiv.Perm (ℕ → Bool)} (hg : g ∈ ball m) (hh : h ∈ ball n) :
    g * h ∈ ball (m + n) := by
  obtain ⟨v, hv, rfl⟩ := hg
  obtain ⟨w, hw, rfl⟩ := hh
  exact ⟨v ++ w, by rw [wt_append]; omega, eval_append v w⟩

theorem inv_mem_ball {n : ℕ} {g : Equiv.Perm (ℕ → Bool)} (hg : g ∈ ball n) : g⁻¹ ∈ ball n := by
  obtain ⟨w, hw, rfl⟩ := hg
  exact ⟨w.reverse, by rwa [wt_reverse], eval_reverse w⟩

/-- `g` is determined by its action on the first term and by its two sections. -/
def IsDecomp (g : Equiv.Perm (ℕ → Bool))
    (t : Bool × Equiv.Perm (ℕ → Bool) × Equiv.Perm (ℕ → Bool)) : Prop :=
  ∀ x, g (consBit false x) = consBit t.1 (t.2.1 x) ∧ g (consBit true x) = consBit (!t.1) (t.2.2 x)

theorem IsDecomp.eq {g g' : Equiv.Perm (ℕ → Bool)}
    {t : Bool × Equiv.Perm (ℕ → Bool) × Equiv.Perm (ℕ → Bool)}
    (h : IsDecomp g t) (h' : IsDecomp g' t) : g = g' := by
  have key : ∀ (i : Bool) (x : ℕ → Bool), g (consBit i x) = g' (consBit i x) := by
    intro i x
    cases i
    · exact (h x).1.trans (h' x).1.symm
    · exact (h x).2.trans (h' x).2.symm
  refine Equiv.ext fun x ↦ ?_
  have hx : consBit (x 0) (fun n ↦ x (n + 1)) = x := by
    funext n
    cases n <;> rfl
  have h1 := key (x 0) fun n ↦ x (n + 1)
  rwa [hx] at h1

theorem exists_decomp {n : ℕ} {g : Equiv.Perm (ℕ → Bool)} (hg : g ∈ ball n) :
    ∃ t, IsDecomp g t ∧ ∃ p ∈ antidiagonal ((5 * n + 35) / 6),
      t.2.1 ∈ ball p.1 ∧ t.2.2 ∈ ball p.2 := by
  obtain ⟨w, hw, rfl⟩ := hg
  obtain ⟨v, hv, hvw, i, hi⟩ := exists_alt w
  have h1 : 6 * total v ≤ 5 * wt v + 35 := by
    cases i with
    | true => exact ((total_le v).1 hi).trans (Nat.le_add_right _ _)
    | false => exact (total_le v).2 hi
  have h2 : total v = wt (wsec v false) + wt (wsec v true) := rfl
  have h3 : wt (wsec v false) + ((5 * n + 35) / 6 - wt (wsec v false)) = (5 * n + 35) / 6 := by
    omega
  have h4 : wt (wsec v true) ≤ (5 * n + 35) / 6 - wt (wsec v false) := by omega
  refine ⟨(wbit v false, eval (wsec v false), eval (wsec v true)), fun x ↦ ⟨?_, ?_⟩,
    (wt (wsec v false), (5 * n + 35) / 6 - wt (wsec v false)),
    mem_antidiagonal.2 h3, ⟨_, le_rfl, rfl⟩, ⟨_, h4, rfl⟩⟩
  · rw [← hv]
    exact eval_consBit v false x
  · have h5 := eval_consBit v true x
    rw [wbit_true] at h5
    rw [← hv]
    exact h5

theorem ncard_biUnion_finset_le {ι α : Type*} (s : Finset ι) (t : ι → Set α) :
    (⋃ i ∈ s, t i).ncard ≤ ∑ i ∈ s, (t i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- The recursion for the number of elements of weight at most `n`. -/
theorem ncard_ball_le (n : ℕ) : (ball n).ncard ≤
    2 * ∑ p ∈ antidiagonal ((5 * n + 35) / 6), (ball p.1).ncard * (ball p.2).ncard := by
  obtain ⟨U, hU⟩ : ∃ U : Set (Equiv.Perm (ℕ → Bool) × Equiv.Perm (ℕ → Bool)),
    U = ⋃ p ∈ antidiagonal ((5 * n + 35) / 6), ball p.1 ×ˢ ball p.2 := ⟨_, rfl⟩
  have hUfin : U.Finite := by
    rw [hU]
    exact Set.Finite.biUnion (Finset.finite_toSet (antidiagonal ((5 * n + 35) / 6)))
      fun p _ ↦ (finite_ball _).prod (finite_ball _)
  have hUcard : U.ncard ≤
      ∑ p ∈ antidiagonal ((5 * n + 35) / 6), (ball p.1).ncard * (ball p.2).ncard := by
    rw [hU]
    refine (ncard_biUnion_finset_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ ↦ ?_))
    exact Set.ncard_prod
  have h : ∀ g, ∃ t : Bool × Equiv.Perm (ℕ → Bool) × Equiv.Perm (ℕ → Bool),
      g ∈ ball n → IsDecomp g t ∧ t ∈ (Set.univ : Set Bool) ×ˢ U := by
    intro g
    by_cases hg : g ∈ ball n
    · obtain ⟨t, ht, p, hp, h1, h2⟩ := exists_decomp hg
      refine ⟨t, fun _ ↦ ⟨ht, Set.mem_univ _, ?_⟩⟩
      rw [hU]
      exact Set.mem_iUnion₂.2 ⟨p, hp, h1, h2⟩
    · exact ⟨(false, 1, 1), fun h ↦ absurd h hg⟩
  choose f hf using h
  have h1 : (ball n).ncard ≤ ((Set.univ : Set Bool) ×ˢ U).ncard := by
    refine Set.ncard_le_ncard_of_injOn f (fun g hg ↦ (hf g hg).2) (fun g hg g' hg' e ↦ ?_)
      (Set.finite_univ.prod hUfin)
    have h' := (hf g' hg').1
    rw [← e] at h'
    exact (hf g hg).1.eq h'
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool] at h1
  exact h1.trans (Nat.mul_le_mul_left 2 hUcard)

end Letter

/-! ## From the recursion to the bound -/

/-- `x ^ (4/5) + y ^ (4/5) ≤ θ z ^ (4/5)` if `x + y ≤ 5/6 z`, with a constant `θ < 1`. -/
theorem exists_theta : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
    x + y ≤ 5 / 6 * z → x ^ (4 / 5 : ℝ) + y ^ (4 / 5 : ℝ) ≤ θ * z ^ (4 / 5 : ℝ) := by
  have h0 : (0 : ℝ) ≤ (5 / 12 : ℝ) ^ (4 / 5 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have h1 : ((5 / 12 : ℝ) ^ (4 / 5 : ℝ)) ^ (5 : ℕ) = (5 / 12 : ℝ) ^ (4 : ℕ) := by
    have e : (4 / 5 : ℝ) * ((5 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    calc ((5 / 12 : ℝ) ^ (4 / 5 : ℝ)) ^ (5 : ℕ)
        = ((5 / 12 : ℝ) ^ (4 / 5 : ℝ)) ^ ((5 : ℕ) : ℝ) := (Real.rpow_natCast _ 5).symm
      _ = (5 / 12 : ℝ) ^ ((4 / 5 : ℝ) * ((5 : ℕ) : ℝ)) :=
          (Real.rpow_mul (by norm_num) _ _).symm
      _ = (5 / 12 : ℝ) ^ ((4 : ℕ) : ℝ) := by rw [e]
      _ = (5 / 12 : ℝ) ^ (4 : ℕ) := Real.rpow_natCast _ 4
  have h2 : (5 / 12 : ℝ) ^ (4 / 5 : ℝ) < 1 / 2 := by
    refine lt_of_pow_lt_pow_left₀ 5 (by norm_num) ?_
    rw [h1]
    norm_num
  refine ⟨2 * (5 / 12 : ℝ) ^ (4 / 5 : ℝ), by linarith, by linarith, fun x y z hx hy hz h ↦ ?_⟩
  have h3 := (Real.concaveOn_rpow (p := 4 / 5) (by norm_num) (by norm_num)).2
    (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hy) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h3
  have h4 : (1 / 2 * x + 1 / 2 * y) ^ (4 / 5 : ℝ) ≤ (5 / 12 * z) ^ (4 / 5 : ℝ) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  rw [Real.mul_rpow (by norm_num) hz] at h4
  linarith

/-- A sequence with the recursion of `Letter.ncard_ball_le` is at most `exp (A n ^ (4/5))`. -/
theorem exists_bound_of_recursion {N : ℕ → ℕ} (hmono : Monotone N) (h0 : N 0 ≤ 1)
    (hrec : ∀ n, N n ≤ 2 * ∑ p ∈ antidiagonal ((5 * n + 35) / 6), N p.1 * N p.2) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ n : ℕ, (N n : ℝ) ≤ Real.exp (A * (n : ℝ) ^ (4 / 5 : ℝ)) := by
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_theta
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (1 - θ) / 2 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hx : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (4 / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have e1 : ∀ᶠ n : ℕ in atTop, 7 ≤ ε * (n : ℝ) ^ (4 / 5 : ℝ) :=
    (hx.const_mul_atTop hε0).eventually_ge_atTop 7
  have e2 : ∀ᶠ n : ℕ in atTop, Real.log 2 ≤ ε / 2 * (n : ℝ) ^ (4 / 5 : ℝ) :=
    (hx.const_mul_atTop (half_pos hε0)).eventually_ge_atTop _
  have e3 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 4 / 5 by norm_num)).def (half_pos hε0))
  have e4 : ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) ≤ Real.exp (ε * (n : ℝ) ^ (4 / 5 : ℝ)) := by
    filter_upwards [e2, e3, eventually_gt_atTop 0] with n h2 h3 hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h3' : ‖Real.log (n : ℝ)‖ ≤ ε / 2 * ‖(n : ℝ) ^ (4 / 5 : ℝ)‖ := h3
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hn'.le _)] at h3'
    have h4 := (Real.le_norm_self (Real.log n)).trans h3'
    have h5 : Real.log (2 * n) = Real.log 2 + Real.log n := Real.log_mul two_ne_zero hn'.ne'
    calc 2 * (n : ℝ) = Real.exp (Real.log (2 * n)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (ε * (n : ℝ) ^ (4 / 5 : ℝ)) := Real.exp_le_exp.2 (by rw [h5]; linarith)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((e1.and e4).and (eventually_ge_atTop 41))
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 1 + N n₀ := ⟨_, rfl⟩
  have hN₀ : (0 : ℝ) ≤ N n₀ := Nat.cast_nonneg _
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 ≤ A := by linarith
  have step : ∀ n : ℕ, (∀ m < n, (N m : ℝ) ≤ Real.exp (A * (m : ℝ) ^ (4 / 5 : ℝ))) →
      (N n : ℝ) ≤ Real.exp (A * (n : ℝ) ^ (4 / 5 : ℝ)) := by
    intro n ih
    have hx0 : 0 ≤ (n : ℝ) ^ (4 / 5 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1 : (N 0 : ℝ) ≤ 1 := by exact_mod_cast h0
      exact h1.trans (Real.one_le_exp (mul_nonneg hA0 hx0))
    by_cases hlt : n < n₀
    · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : (N n : ℝ) ≤ N n₀ := by exact_mod_cast hmono hlt.le
      have h2 := Real.add_one_le_exp (A * (n : ℝ) ^ (4 / 5 : ℝ))
      have h3 : A ≤ A * (n : ℝ) ^ (4 / 5 : ℝ) :=
        le_mul_of_one_le_right hA0 (Real.one_le_rpow hn' (by norm_num))
      linarith
    obtain ⟨⟨h7, h2n⟩, h41⟩ := hn₀ n (not_lt.1 hlt)
    obtain ⟨m, hm⟩ : ∃ m, m = (5 * n + 35) / 6 := ⟨_, rfl⟩
    have hmn : m + 1 ≤ n := by omega
    have hm6 : 6 * m ≤ 5 * n + 35 := by omega
    have hrec' := hrec n
    rw [← hm] at hrec'
    generalize hX : (n : ℝ) ^ (4 / 5 : ℝ) = x at hx0 h7 h2n ⊢
    have hterm : ∀ p ∈ antidiagonal m,
        (N p.1 : ℝ) * (N p.2 : ℝ) ≤ Real.exp (A * (θ * (x + 7))) := by
      intro p hp
      have hp' : p.1 + p.2 = m := mem_antidiagonal.1 hp
      have i1 := ih p.1 (by omega)
      have i2 := ih p.2 (by omega)
      have hcast : (p.1 : ℝ) + (p.2 : ℝ) ≤ 5 / 6 * ((n : ℝ) + 7) := by
        have h : 6 * (p.1 + p.2) ≤ 5 * n + 35 := by omega
        have h' : 6 * ((p.1 : ℝ) + p.2) ≤ 5 * n + 35 := by exact_mod_cast h
        linarith
      have hs := hθ p.1 p.2 (n + 7) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) hcast
      have h77 : (7 : ℝ) ^ (4 / 5 : ℝ) ≤ 7 := by
        have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 7 by norm_num)
          (show (4 / 5 : ℝ) ≤ 1 by norm_num)
        rwa [Real.rpow_one] at h
      have hs2 : ((n : ℝ) + 7) ^ (4 / 5 : ℝ) ≤ x + 7 := by
        have h := Real.rpow_add_le_add_rpow (Nat.cast_nonneg n) (show (0 : ℝ) ≤ 7 by norm_num)
          (show (0 : ℝ) ≤ 4 / 5 by norm_num) (by norm_num)
        rw [hX] at h
        linarith
      have hs3 : (p.1 : ℝ) ^ (4 / 5 : ℝ) + (p.2 : ℝ) ^ (4 / 5 : ℝ) ≤ θ * (x + 7) :=
        hs.trans (mul_le_mul_of_nonneg_left hs2 hθ0)
      calc (N p.1 : ℝ) * (N p.2 : ℝ)
          ≤ Real.exp (A * (p.1 : ℝ) ^ (4 / 5 : ℝ)) * Real.exp (A * (p.2 : ℝ) ^ (4 / 5 : ℝ)) :=
            mul_le_mul i1 i2 (Nat.cast_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp (A * ((p.1 : ℝ) ^ (4 / 5 : ℝ) + (p.2 : ℝ) ^ (4 / 5 : ℝ))) := by
            rw [← Real.exp_add, mul_add]
        _ ≤ Real.exp (A * (θ * (x + 7))) :=
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs3 hA0)
    generalize hE : Real.exp (A * (θ * (x + 7))) = E at hterm
    have hE0 : 0 ≤ E := by rw [← hE]; exact Real.exp_nonneg _
    have h1 : (N n : ℝ) ≤ 2 * ∑ p ∈ antidiagonal m, (N p.1 : ℝ) * (N p.2 : ℝ) := by
      exact_mod_cast hrec'
    have h2 : ∑ p ∈ antidiagonal m, (N p.1 : ℝ) * (N p.2 : ℝ) ≤ ((m : ℝ) + 1) * E := by
      refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans (le_of_eq ?_)
      rw [Finset.Nat.card_antidiagonal, nsmul_eq_mul, Nat.cast_add_one]
    have h3 : ((m : ℝ) + 1) * E ≤ n * E := by
      refine mul_le_mul_of_nonneg_right ?_ hE0
      exact_mod_cast hmn
    have h4 : 2 * (n : ℝ) * E ≤ Real.exp (ε * x) * E := mul_le_mul_of_nonneg_right h2n hE0
    have h5 : Real.exp (ε * x) * E = Real.exp (ε * x + A * (θ * (x + 7))) := by
      rw [← hE, Real.exp_add]
    have h6 : ε * x + A * (θ * (x + 7)) ≤ A * x := by
      have k0 : 0 ≤ ε * x := mul_nonneg hε0.le hx0
      have k1 : ε * x ≤ A * (ε * x) := le_mul_of_one_le_left k0 hA1
      have k2 : A * (θ * 7) ≤ A * (ε * x) := mul_le_mul_of_nonneg_left (by linarith) hA0
      have k3 : A * (θ * x) = A * x - 2 * (A * (ε * x)) := by rw [hε]; ring
      have k4 : A * (θ * (x + 7)) = A * (θ * x) + A * (θ * 7) := by ring
      linarith
    have h7' : Real.exp (ε * x + A * (θ * (x + 7))) ≤ Real.exp (A * x) := Real.exp_le_exp.2 h6
    linarith
  refine ⟨A, hA1, fun n ↦ ?_⟩
  induction n using Nat.strongRecOn with
  | ind n ih => exact step n ih

/-- The number of elements of weight at most `n` in Grigorchuk's group. -/
theorem exists_ncard_ball_le_exp : ∃ A : ℝ, 1 ≤ A ∧
    ∀ n : ℕ, ((Letter.ball n).ncard : ℝ) ≤ Real.exp (A * (n : ℝ) ^ (4 / 5 : ℝ)) := by
  refine exists_bound_of_recursion (N := fun n ↦ (Letter.ball n).ncard)
    (fun m n h ↦ Set.ncard_le_ncard (Letter.ball_mono h) (Letter.finite_ball n)) ?_
    Letter.ncard_ball_le
  have h : Letter.ball 0 ⊆ {1} := by
    rintro _ ⟨w, hw, rfl⟩
    have h1 : w.length = 0 := by
      have := Letter.length_le_wt w
      omega
    rw [List.length_eq_zero_iff.1 h1]
    exact Set.mem_singleton _
  have h1 := Set.ncard_le_ncard h (Set.finite_singleton _)
  rwa [Set.ncard_singleton] at h1

/-! ## The growth of the group -/

/-- Each element of Grigorchuk's group is given by a word. -/
theorem exists_mem_ball {g : Equiv.Perm (ℕ → Bool)} (hg : g ∈ grigorchukGroup) :
    ∃ k, g ∈ Letter.ball k := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨s, rfl⟩ := hg
    exact ⟨_, [s], le_rfl, by rw [Letter.eval_cons, Letter.eval_nil, mul_one]⟩
  | one => exact ⟨0, [], le_rfl, rfl⟩
  | mul g h _ _ ihg ihh =>
    obtain ⟨k, hk⟩ := ihg
    obtain ⟨l, hl⟩ := ihh
    exact ⟨_, Letter.mul_mem_ball hk hl⟩
  | inv g _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k, Letter.inv_mem_ball hk⟩

/-- Grigorchuk's group is finitely generated. -/
instance : Group.FG grigorchukGroup :=
  (Group.fg_iff_subgroup_fg _).2 ((Subgroup.fg_iff _).2 ⟨_, rfl, Set.finite_range _⟩)

/-- The growth of Grigorchuk's group is asymptotically bounded above by `exp (n ^ (4/5))`. -/
theorem growth_le_exp {g : ℕ → ℝ} (hg : IsGroupGrowthFunction grigorchukGroup g) :
    AsympLE g fun n ↦ Real.exp ((n : ℝ) ^ (4 / 5 : ℝ)) := by
  obtain ⟨S, hS, -, rfl⟩ := hg
  choose k hk using fun s : grigorchukGroup ↦ exists_mem_ball s.2
  obtain ⟨K, hK⟩ : ∃ K, ∀ s : grigorchukGroup, s ∈ S ∨ s⁻¹ ∈ S →
      (s : Equiv.Perm (ℕ → Bool)) ∈ Letter.ball K := by
    refine ⟨hS.toFinset.sup k, fun s h ↦ ?_⟩
    rcases h with h | h
    · exact Letter.ball_mono (Finset.le_sup (f := k) (hS.mem_toFinset.2 h)) (hk s)
    · have h1 := Letter.inv_mem_ball
        (Letter.ball_mono (Finset.le_sup (f := k) (hS.mem_toFinset.2 h)) (hk s⁻¹))
      rwa [Subgroup.coe_inv, inv_inv] at h1
  have hword : ∀ w : List grigorchukGroup, (∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) →
      (w.prod : Equiv.Perm (ℕ → Bool)) ∈ Letter.ball (K * w.length) := by
    intro w
    induction w with
    | nil => exact fun _ ↦ ⟨[], Nat.zero_le _, rfl⟩
    | cons s w ih =>
      intro h
      have h1 := Letter.mul_mem_ball (hK s (h s List.mem_cons_self))
        (ih fun t ht ↦ h t (List.mem_cons_of_mem _ ht))
      rw [List.prod_cons, List.length_cons, Nat.mul_add_one, Nat.add_comm]
      exact h1
  obtain ⟨A, hA1, hA⟩ := exists_ncard_ball_le_exp
  have hx : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (4 / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ : ∃ M : ℕ, A ≤ (M : ℝ) ^ (4 / 5 : ℝ) := (hx.eventually_ge_atTop A).exists
  refine ⟨M * K + 1, Nat.succ_le_succ (Nat.zero_le _), fun n ↦ ?_⟩
  have h1 : (wordBall S n).ncard ≤ (Letter.ball (K * n)).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun g ↦ (g : Equiv.Perm (ℕ → Bool))) ?_
      Subtype.val_injective.injOn (Letter.finite_ball _)
    rintro _ ⟨w, h1, h2, rfl⟩
    exact Letter.ball_mono (Nat.mul_le_mul_left K h1) (hword w h2)
  have h2 : A * ((K * n : ℕ) : ℝ) ^ (4 / 5 : ℝ) ≤ (((M * K + 1) * n : ℕ) : ℝ) ^ (4 / 5 : ℝ) := by
    have h3 : M * (K * n) ≤ (M * K + 1) * n := by
      rw [← Nat.mul_assoc, Nat.add_mul]
      exact Nat.le_add_right _ _
    calc A * ((K * n : ℕ) : ℝ) ^ (4 / 5 : ℝ)
        ≤ (M : ℝ) ^ (4 / 5 : ℝ) * ((K * n : ℕ) : ℝ) ^ (4 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = ((M : ℝ) * ((K * n : ℕ) : ℝ)) ^ (4 / 5 : ℝ) :=
          (Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)).symm
      _ ≤ (((M * K + 1) * n : ℕ) : ℝ) ^ (4 / 5 : ℝ) := by
          refine Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
            (by norm_num)
          exact_mod_cast h3
  have h3 : ((wordBall S n).ncard : ℝ) ≤ Real.exp ((((M * K + 1) * n : ℕ) : ℝ) ^ (4 / 5 : ℝ)) :=
    (Nat.cast_le.2 h1).trans ((hA _).trans (Real.exp_le_exp.2 h2))
  have h4 : (1 : ℝ) ≤ ((M * K + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le (M * K))
  have h5 := le_mul_of_one_le_left
    (Real.exp_nonneg ((((M * K + 1) * n : ℕ) : ℝ) ^ (4 / 5 : ℝ))) h4
  change ((wordBall S n).ncard : ℝ) ≤ ((M * K + 1 : ℕ) : ℝ) *
    Real.exp ((((M * K + 1) * n : ℕ) : ℝ) ^ (4 / 5 : ℝ)) + ((M * K + 1 : ℕ) : ℝ)
  linarith

end NearGrowth
