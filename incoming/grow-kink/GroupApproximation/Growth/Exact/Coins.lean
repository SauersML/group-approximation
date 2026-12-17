import GroupApproximation.Growth.Variance.Coin

/-!
# Independent steps with a kink

`coin p n f` is the mean of `f A` over the random set `A` of the steps up, if the step `k < n` goes
up with the probability `p k`, all steps independent.

* `coin_harris`: Harris' inequality (T. E. Harris 1960).  If every single step moves `f` and `g` in
  opposite directions, then the mean of the product is at most the product of the means.  The
  direction may depend on the step.
* `coin_indep`: if every step is seen by at most one of the two functions, there is equality.
* `sum_influence_le`: let `w` grow with every step up, by at most `2`, and let a second step up add
  less than the first one.
  Look at the pair of the steps `j` and `j + 1`, with steps of probability `p` before it and of
  probability `q ≤ p` after it.  The mean difference between "up, down" and "down, up" at this pair,
  summed over all `j`, is at most `2`.  Here the law of the other steps depends on `j`.
-/

set_option autoImplicit false

open Finset

namespace GroupApproximation.Growth.Exact

open Variance

variable {p p' : ℕ → ℝ} {n : ℕ} {f g : Finset ℕ → ℝ}

/-! ### Products -/

theorem coin_harris (hp : ∀ k < n, 0 ≤ p k ∧ p k ≤ 1)
    (h : ∀ k < n, (∀ A, f (insert k A) ≤ f A ∧ g A ≤ g (insert k A)) ∨
      ∀ A, f A ≤ f (insert k A) ∧ g (insert k A) ≤ g A) :
    coin p n (fun A ↦ f A * g A) ≤ coin p n f * coin p n g := by
  induction n generalizing f g with
  | zero => exact le_rfl
  | succ n ih =>
    have hp' : ∀ k < n, 0 ≤ p k ∧ p k ≤ 1 := fun k hk ↦ hp k (hk.trans (Nat.lt_succ_self n))
    have h1 := ih (f := f) (g := g) hp' fun k hk ↦ h k (hk.trans (Nat.lt_succ_self n))
    have h2 := ih (f := fun A ↦ f (insert n A)) (g := fun A ↦ g (insert n A)) hp' fun k hk ↦ by
      rcases h k (hk.trans (Nat.lt_succ_self n)) with h3 | h3
      · refine Or.inl fun A ↦ ?_
        change f (insert n (insert k A)) ≤ f (insert n A) ∧
          g (insert n A) ≤ g (insert n (insert k A))
        rw [insert_comm]
        exact h3 (insert n A)
      · refine Or.inr fun A ↦ ?_
        change f (insert n A) ≤ f (insert n (insert k A)) ∧
          g (insert n (insert k A)) ≤ g (insert n A)
        rw [insert_comm]
        exact h3 (insert n A)
    obtain ⟨p0, p1⟩ := hp n (Nat.lt_succ_self n)
    -- the last step moves the two means in opposite directions
    have h4 : (coin p n (fun A ↦ f (insert n A)) - coin p n f) *
        (coin p n (fun A ↦ g (insert n A)) - coin p n g) ≤ 0 := by
      rcases h n (Nat.lt_succ_self n) with h3 | h3
      · exact mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.2 (coin_mono hp' fun A _ ↦ (h3 A).1))
          (sub_nonneg.2 (coin_mono hp' fun A _ ↦ (h3 A).2))
      · exact mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.2 (coin_mono hp' fun A _ ↦ (h3 A).1))
          (sub_nonpos.2 (coin_mono hp' fun A _ ↦ (h3 A).2))
    rw [coin_succ, coin_succ, coin_succ]
    obtain ⟨a, ha⟩ : ∃ a, a = coin p n f := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = coin p n g := ⟨_, rfl⟩
    obtain ⟨a', ha'⟩ : ∃ a', a' = coin p n fun A ↦ f (insert n A) := ⟨_, rfl⟩
    obtain ⟨b', hb'⟩ : ∃ b', b' = coin p n fun A ↦ g (insert n A) := ⟨_, rfl⟩
    rw [← ha, ← hb] at h1
    rw [← ha', ← hb'] at h2
    rw [← ha, ← hb, ← ha', ← hb'] at h4
    rw [← ha, ← hb, ← ha', ← hb']
    have h5 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 p1)
    have h6 := mul_le_mul_of_nonneg_left h2 p0
    have h7 := mul_nonneg (mul_nonneg p0 (sub_nonneg.2 p1)) (neg_nonneg.2 h4)
    have e : ((1 - p n) * a + p n * a') * ((1 - p n) * b + p n * b') =
        (1 - p n) * (a * b) + p n * (a' * b') + p n * (1 - p n) * -((a' - a) * (b' - b)) := by ring
    rw [e]
    linarith

theorem coin_indep (h : ∀ k < n, (∀ A, f (insert k A) = f A) ∨ ∀ A, g (insert k A) = g A) :
    coin p n (fun A ↦ f A * g A) = coin p n f * coin p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (f := f) (g := g) fun k hk ↦ h k (hk.trans (Nat.lt_succ_self n))
    have h2 := ih (f := fun A ↦ f (insert n A)) (g := fun A ↦ g (insert n A)) fun k hk ↦ by
      rcases h k (hk.trans (Nat.lt_succ_self n)) with h3 | h3
      · refine Or.inl fun A ↦ ?_
        change f (insert n (insert k A)) = f (insert n A)
        rw [insert_comm]
        exact h3 (insert n A)
      · refine Or.inr fun A ↦ ?_
        change g (insert n (insert k A)) = g (insert n A)
        rw [insert_comm]
        exact h3 (insert n A)
    rw [coin_succ, coin_succ, coin_succ, h1, h2]
    rcases h n (Nat.lt_succ_self n) with h3 | h3
    · have e : (fun A ↦ f (insert n A)) = f := funext h3
      rw [e]
      ring
    · have e : (fun A ↦ g (insert n A)) = g := funext h3
      rw [e]
      ring

/-- The probability of a step that is not seen does not matter. -/
theorem coin_change (h : ∀ k < n, p k = p' k ∨ ∀ A, f (insert k A) = f A) :
    coin p n f = coin p' n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (f := f) fun k hk ↦ h k (hk.trans (Nat.lt_succ_self n))
    have h2 := ih (f := fun A ↦ f (insert n A)) fun k hk ↦ by
      refine (h k (hk.trans (Nat.lt_succ_self n))).imp_right fun h3 A ↦ ?_
      change f (insert n (insert k A)) = f (insert n A)
      rw [insert_comm]
      exact h3 (insert n A)
    rw [coin_succ, coin_succ, h1, h2]
    rcases h n (Nat.lt_succ_self n) with h3 | h3
    · rw [h3]
    · have e : (fun A ↦ f (insert n A)) = f := funext h3
      rw [e]
      ring

/-- One step first. -/
theorem coin_step {k : ℕ} (hk : k < n) : coin p n f =
    (1 - p k) * coin p n (fun A ↦ f (A.erase k)) + p k * coin p n fun A ↦ f (insert k A) := by
  induction n generalizing f with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
    · have h1 := ih (f := f) h
      have h2 := ih (f := fun A ↦ f (insert n A)) h
      have e1 : (fun A : Finset ℕ ↦ f (insert n (A.erase k))) = fun A ↦ f ((insert n A).erase k) :=
        funext fun A ↦ by rw [erase_insert_of_ne h.ne']
      have e2 : (fun A : Finset ℕ ↦ f (insert n (insert k A))) =
          fun A ↦ f (insert k (insert n A)) :=
        funext fun A ↦ by rw [insert_comm]
      rw [e1, e2] at h2
      rw [coin_succ, coin_succ, coin_succ, h1, h2]
      ring
    · have e1 : coin p k (fun A ↦ f (A.erase k)) = coin p k f := coin_congr fun A hA ↦ by
        rw [erase_eq_of_notMem fun h ↦ notMem_range_self (hA h)]
      have e2 : (fun A : Finset ℕ ↦ f ((insert k A).erase k)) = fun A ↦ f (A.erase k) :=
        funext fun A ↦ by rw [erase_insert_eq_erase]
      have e3 : (fun A : Finset ℕ ↦ f (insert k (insert k A))) = fun A ↦ f (insert k A) :=
        funext fun A ↦ by rw [insert_idem]
      rw [coin_succ, coin_succ, coin_succ, e2, e3, e1]
      ring

/-! ### Consecutive steps -/

theorem coin_shift' (a n : ℕ) (p : ℕ → ℝ) : ∀ G : Finset ℕ → ℝ,
    coin p (a + n) (fun A ↦ G {i ∈ range n | a + i ∈ A}) = coin (fun i ↦ p (a + i)) n G := by
  induction n with
  | zero =>
    intro G
    have e : (fun A : Finset ℕ ↦ G {i ∈ range 0 | a + i ∈ A}) = fun _ ↦ G ∅ :=
      funext fun A ↦ by rw [range_zero, filter_empty]
    rw [e, coin_const, coin_zero]
  | succ n ih =>
    intro G
    have e1 : coin p (a + n) (fun A ↦ G {i ∈ range (n + 1) | a + i ∈ A}) =
        coin (fun i ↦ p (a + i)) n G := by
      rw [← ih G]
      refine coin_congr fun A hA ↦ congrArg G ?_
      have hn : a + n ∉ A := fun h ↦ by
        have h1 := mem_range.1 (hA h)
        omega
      rw [range_add_one, filter_insert, if_neg hn]
    have e2 : coin p (a + n) (fun A ↦ G {i ∈ range (n + 1) | a + i ∈ insert (a + n) A}) =
        coin (fun i ↦ p (a + i)) n fun A ↦ G (insert n A) := by
      rw [← ih fun A ↦ G (insert n A)]
      refine coin_congr fun A _ ↦ congrArg G ?_
      rw [range_add_one, filter_insert, if_pos (mem_insert_self _ _)]
      refine congrArg (insert n) (filter_congr fun i hi ↦ ?_)
      have h1 := mem_range.1 hi
      rw [mem_insert]
      exact or_iff_right (by omega)
    rw [← add_assoc, coin_succ, e1, e2, coin_succ]

/-- Consecutive ones of independent steps are independent steps. -/
theorem coin_window' {a n m : ℕ} (h : a + n ≤ m) (p : ℕ → ℝ) (G : Finset ℕ → ℝ) :
    coin p m (fun A ↦ G {i ∈ range n | a + i ∈ A}) = coin (fun i ↦ p (a + i)) n G := by
  refine (coin_of_left (M := a + n) (p' := p)
    (fun k hk A ↦ congrArg G (filter_congr fun i hi ↦ ?_)) (fun _ _ ↦ rfl) h).trans
      (coin_shift' a n p G)
  have h1 := mem_range.1 hi
  rw [mem_insert]
  exact or_iff_right (by omega)

/-! ### The influences of neighbouring steps -/

/-- `w` grows with every step up, by at most `2`, and a second step up adds less. -/
structure Tapered (w : Finset ℕ → ℝ) : Prop where
  up : ∀ (k : ℕ) (A : Finset ℕ), w A ≤ w (insert k A)
  slow : ∀ (k : ℕ) (A : Finset ℕ), w (insert k A) ≤ w A + 2
  sub : ∀ (i j : ℕ) (A : Finset ℕ), i < j →
    w (insert i (insert j A)) + w A ≤ w (insert i A) + w (insert j A)

/-- The difference between "up, down" and "down, up" at the steps `j` and `j + 1`. -/
def turnover (w : Finset ℕ → ℝ) (j : ℕ) (A : Finset ℕ) : ℝ :=
  w (insert j (A.erase (j + 1))) - w (insert (j + 1) (A.erase j))

/-- The mean effect of the step `k`, with the kink at `k`. -/
noncomputable def effect (w : Finset ℕ → ℝ) (n : ℕ) (q r : ℝ) (k : ℕ) : ℝ :=
  coin (split k q r) n fun A ↦ w (insert k A) - w (A.erase k)

section Influence

variable {w : Finset ℕ → ℝ} {q r : ℝ}

theorem Tapered.effect_mem (hw : Tapered w) (hq : 0 ≤ q ∧ q ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1) (n k : ℕ) :
    0 ≤ effect w n q r k ∧ effect w n q r k ≤ 2 := by
  have h : ∀ A : Finset ℕ, 0 ≤ w (insert k A) - w (A.erase k) ∧
      w (insert k A) - w (A.erase k) ≤ 2 := fun A ↦ by
    have h1 := hw.up k (A.erase k)
    have h2 := hw.slow k (A.erase k)
    have e : insert k (A.erase k) = insert k A := by
      ext i
      rw [mem_insert, mem_insert, mem_erase]
      by_cases hi : i = k
      · simp only [hi, true_or]
      · simp only [hi, false_or, ne_eq, not_false_eq_true, true_and]
    rw [e] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have h3 := coin_mono (p := split k q r) (n := n) (f := fun A ↦ w (insert k A) - w (A.erase k))
    (g := fun _ ↦ 2) (fun i _ ↦ split_mem hq hr i) fun A _ ↦ (h A).2
  rw [coin_const] at h3
  exact ⟨coin_nonneg (fun i _ ↦ split_mem hq hr i) fun A _ ↦ (h A).1, h3⟩

/-- **One pair of steps.** -/
theorem Tapered.turnover_le (hw : Tapered w) (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q ≤ 1) {j : ℕ}
    (hj : j + 1 < n) : coin (split j q r) n (turnover w j) ≤
      effect w n q r j - effect w n q r (j + 1) := by
  have hp : ∀ k < n, 0 ≤ split j q r k ∧ split j q r k ≤ 1 :=
    fun k _ ↦ split_mem ⟨hr.trans hrq, hq⟩ ⟨hr, hrq.trans hq⟩ k
  obtain ⟨E, hE⟩ : ∃ E : (Finset ℕ → ℝ) → ℝ, E = coin (split j q r) n := ⟨_, rfl⟩
  -- the four means
  obtain ⟨x, hx⟩ : ∃ x, x = E fun A ↦ w (insert j (insert (j + 1) A)) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = E fun A ↦ w (insert j (A.erase (j + 1))) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = E fun A ↦ w (insert (j + 1) (A.erase j)) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = E fun A ↦ w ((A.erase j).erase (j + 1)) := ⟨_, rfl⟩
  have hs : ∀ F G : Finset ℕ → ℝ, E (fun A ↦ F A - G A) = E F - E G := fun F G ↦ by
    rw [hE]
    exact coin_sub _ _ F G
  have ha : ∀ F G : Finset ℕ → ℝ, E (fun A ↦ F A + G A) = E F + E G := fun F G ↦ by
    rw [hE]
    exact coin_add _ _ F G
  have e0 : coin (split j q r) n (turnover w j) = y - z := by
    rw [hy, hz, ← hs, hE]
    rfl
  have e1 : effect w n q r j = (1 - r) * (y - u) + r * (x - z) := by
    unfold effect
    rw [coin_step hj, split_right (Nat.le_succ j), ← hE, hs, hs]
    have i1 : (fun A : Finset ℕ ↦ w ((A.erase (j + 1)).erase j)) =
        fun A ↦ w ((A.erase j).erase (j + 1)) := funext fun A ↦ by rw [erase_right_comm]
    have i2 : (fun A : Finset ℕ ↦ w ((insert (j + 1) A).erase j)) =
        fun A ↦ w (insert (j + 1) (A.erase j)) :=
      funext fun A ↦ by rw [erase_insert_of_ne (by omega : j + 1 ≠ j)]
    rw [i1, i2, ← hx, ← hy, ← hz, ← hu]
  have e2 : effect w n q r (j + 1) = (1 - q) * (z - u) + q * (x - y) := by
    unfold effect
    have hj' : j < n := (Nat.lt_succ_self j).trans hj
    rw [coin_step hj', split_left (Nat.lt_succ_self j)]
    have c1 : coin (split (j + 1) q r) n
        (fun A ↦ w (insert (j + 1) (A.erase j)) - w ((A.erase j).erase (j + 1))) = z - u := by
      rw [hz, hu, ← hs, hE]
      refine coin_change fun k _ ↦ ?_
      by_cases hk : k = j
      · right
        intro A
        rw [hk, erase_insert_eq_erase]
      · left
        unfold split
        exact if_congr (by omega) rfl rfl
    have c2 : coin (split (j + 1) q r) n
        (fun A ↦ w (insert (j + 1) (insert j A)) - w ((insert j A).erase (j + 1))) = x - y := by
      have i1 : (fun A : Finset ℕ ↦
          w (insert (j + 1) (insert j A)) - w ((insert j A).erase (j + 1))) =
          fun A ↦ w (insert j (insert (j + 1) A)) - w (insert j (A.erase (j + 1))) :=
        funext fun A ↦ by
          rw [insert_comm, erase_insert_of_ne (by omega : j ≠ j + 1)]
      rw [i1, hx, hy, ← hs, hE]
      refine coin_change fun k _ ↦ ?_
      by_cases hk : k = j
      · right
        intro A
        have i2 : (insert j A).erase (j + 1) = insert j (A.erase (j + 1)) :=
          erase_insert_of_ne (by omega : j ≠ j + 1)
        rw [hk, insert_comm (j + 1) j, insert_idem, i2, insert_idem]
      · left
        unfold split
        exact if_congr (by omega) rfl rfl
    rw [c1, c2]
  have e3 : x + u ≤ y + z := by
    rw [hx, hu, hy, hz, ← ha, ← ha, hE]
    refine coin_mono hp fun A _ ↦ ?_
    have h1 := hw.sub j (j + 1) ((A.erase j).erase (j + 1)) (Nat.lt_succ_self j)
    have i1 : insert j (insert (j + 1) ((A.erase j).erase (j + 1))) =
        insert j (insert (j + 1) A) := by
      ext i
      simp only [mem_insert, mem_erase]
      by_cases h2 : i = j <;> by_cases h3 : i = j + 1 <;> tauto
    have i2 : insert j ((A.erase j).erase (j + 1)) = insert j (A.erase (j + 1)) := by
      ext i
      simp only [mem_insert, mem_erase]
      by_cases h2 : i = j <;> tauto
    have i3 : insert (j + 1) ((A.erase j).erase (j + 1)) = insert (j + 1) (A.erase j) := by
      ext i
      simp only [mem_insert, mem_erase]
      by_cases h2 : i = j + 1 <;> tauto
    rwa [i1, i2, i3] at h1
  rw [e0, e1, e2]
  have h4 := mul_nonneg (sub_nonneg.2 hrq) (sub_nonneg.2 e3)
  linarith

/-- **All pairs of neighbouring steps together have an influence of at most `2`.** -/
theorem sum_influence_le (hw : Tapered w) (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q ≤ 1) (n : ℕ) :
    ∑ j ∈ range (n - 1), coin (split j q r) n (turnover w j) ≤ 2 := by
  have h1 : ∑ j ∈ range (n - 1), coin (split j q r) n (turnover w j) ≤
      ∑ j ∈ range (n - 1), (effect w n q r j - effect w n q r (j + 1)) :=
    sum_le_sum fun j hj ↦ hw.turnover_le hr hrq hq (by
      have h2 := mem_range.1 hj
      omega)
  rw [sum_range_sub' (effect w n q r) (n - 1)] at h1
  have h2 := (hw.effect_mem ⟨hr.trans hrq, hq⟩ ⟨hr, hrq.trans hq⟩ n 0).2
  have h3 := (hw.effect_mem ⟨hr.trans hrq, hq⟩ ⟨hr, hrq.trans hq⟩ n (n - 1)).1
  linarith

end Influence

end GroupApproximation.Growth.Exact
