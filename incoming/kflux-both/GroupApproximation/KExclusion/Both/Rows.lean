import GroupApproximation.KExclusion.Both.Loops

/-!
# The integral along the shift of a row, with rings of both kinds

`alongBy Q ψ i j m n h` is the sum of the weights along the shift of the profile `h`, while the
places `m ≤ r < n` move one after the other.  `Q` stands for what the later rings do; it only has to
keep what every ring keeps (`Keeps`).

* `alongBy_le`, `alongBy_le_translate`, `alongBy_le_const`: bounds by the largest value of `ψ` times
  the raise at `j`, as in `KExclusion/Numbers/Rows`.
* `shift_sub_le`: if all steps of `h` are `d` or `d + 1`, then on the shift of `h` the distance
  between two places, after any rings, is at most one more than for `h` itself.
* `sum_up_le` and `sum_down_le`: what the integral gains when one ring passes from the later rings
  to the earlier ones, summed over the places of the ring, for rings up and for rings down.  In both
  cases it is at most `B * (K + 1) * reach`.  Here `reach` measures how far a change at the left end
  and a change at the right end have come after the later rings, compared with the distances of the
  two ends.  Rings up need only the left end, rings down need both.
-/

set_option autoImplicit false

open Finset (Ico)

namespace GroupApproximation.KExclusion.Both

open Numbers

/-! ### The weights -/

/-- The weight of a step after `Q`. -/
def weightBy (Q : (ℤ → ℤ) → ℤ → ℤ) (ψ : ℤ → ℝ) (i j : ℤ) (p p' : ℤ → ℤ) : ℝ :=
  weight ψ i j (Q p) (Q p')

/-- The sum of the weights along the shift of `h`, after `Q`, while the places `m ≤ r < n` move. -/
def alongBy (Q : (ℤ → ℤ) → ℤ → ℤ) (ψ : ℤ → ℝ) (i j m n : ℤ) (h : ℤ → ℤ) : ℝ :=
  ∑ r ∈ Ico m n, stage (weightBy Q ψ i j) h r

section Along

variable {Q : (ℤ → ℤ) → ℤ → ℤ} {ψ : ℤ → ℝ} {i j m n : ℤ} {h : ℤ → ℤ}

theorem flow_weightBy (hQ : Keeps Q) (hψ : Monotone ψ) (hij : i < j) :
    Flow (weightBy Q ψ i j) where
  plane p r :=
    { same := fun _ _ ↦ weight_of_eq rfl
      curl := fun u v ↦ (hQ.square (square_two p r u v)).curl hψ hij
      diag := fun u v ↦ (hQ.square (square_two p r u v)).diag hψ }

/-- Every step raises the height at every place by a number that is not negative. -/
theorem raise_nonneg (hQ : Keeps Q) (h : ℤ → ℤ) (r x j : ℤ) :
    (0 : ℝ) ≤ ((Q (shift h r (x + 1)) j - Q (shift h r x) j : ℤ) : ℝ) := by
  have h₁ := hQ.mono (shift_mono h r (show x ≤ x + 1 by omega)) j
  exact_mod_cast sub_nonneg.2 h₁

theorem stageBy_nonneg (hQ : Keeps Q) (h₀ : ∀ x, 0 ≤ ψ x) (i j : ℤ) (h : ℤ → ℤ) (r : ℤ) :
    0 ≤ stage (weightBy Q ψ i j) h r :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (raise_nonneg hQ h r x j) (h₀ _)

theorem alongBy_nonneg (hQ : Keeps Q) (h₀ : ∀ x, 0 ≤ ψ x) : 0 ≤ alongBy Q ψ i j m n h :=
  Finset.sum_nonneg fun r _ ↦ stageBy_nonneg hQ h₀ i j h r

theorem stageBy_le_mul (hQ : Keeps Q) {r : ℤ} (hr : h r ≤ h (r + 1)) {c : ℝ}
    (hc : ∀ x, h r ≤ x → x ≤ h (r + 1) → ψ (Q (shift h r x) j - Q (shift h r x) i) ≤ c) :
    stage (weightBy Q ψ i j) h r ≤
      c * ((Q (shift h (r + 1) (h (r + 1))) j - Q (shift h r (h r)) j : ℤ) : ℝ) := by
  have e : ∑ x ∈ Ico (h r) (h (r + 1) + 1),
      ((Q (shift h r (x + 1)) j - Q (shift h r x) j : ℤ) : ℝ) =
        ((Q (shift h (r + 1) (h (r + 1))) j - Q (shift h r (h r)) j : ℤ) : ℝ) := by
    rw [← shift_next h r]
    exact sum_Ico_telescope (fun x ↦ Q (shift h r x) j) (by omega)
  rw [← e, Finset.mul_sum, stage]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  have hx' := Finset.mem_Ico.1 hx
  exact (mul_le_mul_of_nonneg_left (hc x hx'.1 (by omega))
    (raise_nonneg hQ h r x j)).trans_eq (mul_comm _ _)

/-- **The integral is at most the largest value of `ψ` times the whole raise.** -/
theorem alongBy_le (hQ : Keeps Q) (hmn : m ≤ n) (hh : Monotone h) {c : ℝ}
    (hc : ∀ r x, h r ≤ x → x ≤ h (r + 1) → ψ (Q (shift h r x) j - Q (shift h r x) i) ≤ c) :
    alongBy Q ψ i j m n h ≤
      c * ((Q (shift h n (h n)) j - Q (shift h m (h m)) j : ℤ) : ℝ) := by
  induction n, hmn using Int.leInduction with
  | base =>
    refine le_of_eq ?_
    rw [alongBy, sum_Ico_self, sub_self, Int.cast_zero, mul_zero]
  | succ n hn ih =>
    rw [alongBy, sum_Ico_succ _ hn]
    refine (add_le_add ih (stageBy_le_mul hQ (hh (show n ≤ n + 1 by omega)) (hc n))).trans_eq ?_
    push_cast
    ring

/-- The same, with the translate of `h` in place of the end of the path. -/
theorem alongBy_le_translate (hQ : Keeps Q) (hmn : m ≤ n) (hh : Monotone h) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc : ∀ r x, h r ≤ x → x ≤ h (r + 1) → ψ (Q (shift h r x) j - Q (shift h r x) i) ≤ c) :
    alongBy Q ψ i j m n h ≤ c * ((Q (fun q ↦ h (q + 1) + 1) j - Q h j : ℤ) : ℝ) := by
  refine (alongBy_le hQ hmn hh hc).trans (mul_le_mul_of_nonneg_left ?_ hc₀)
  have h₁ := hQ.mono (shift_le hh (show h n ≤ h (n + 1) + 1 by
    have := hh (show n ≤ n + 1 by omega)
    omega)) j
  have h₂ := hQ.mono (le_shift hh (le_refl (h m))) j
  exact_mod_cast sub_le_sub h₁ h₂

/-- For a row and `ψ ≤ B` the integral is at most `B * (K + 1)`. -/
theorem alongBy_le_const (hQ : Keeps Q) {K : ℕ} (hmn : m ≤ n) (hh : IsRow K h) {B : ℝ}
    (hB₀ : 0 ≤ B) (hB : ∀ x, ψ x ≤ B) : alongBy Q ψ i j m n h ≤ B * (K + 1) := by
  refine (alongBy_le_translate hQ hmn hh.up hB₀ fun _ _ _ _ ↦ hB _).trans
    (mul_le_mul_of_nonneg_left ?_ hB₀)
  have h₁ : Q (fun q ↦ h (q + 1) + 1) j ≤ Q (fun q ↦ h q + (K + 1)) j :=
    hQ.mono (fun q ↦ by
      have := hh.room q
      omega) j
  have h₃ : Q (fun q ↦ h q + (K + 1)) j = Q h j + (K + 1) := hQ.add h (K + 1) j
  have h₂ : Q (fun q ↦ h (q + 1) + 1) j - Q h j ≤ K + 1 := by omega
  exact_mod_cast h₂

/-- **Distances on the shift.**  Let all steps of `h` be `d` or `d + 1`.  Then, after any rings, the
distance between two places on the shift of `h` is at most one more than for `h`. -/
theorem shift_sub_le (hQ : Keeps Q) {d : ℤ} (h₁ : ∀ q, h q + d ≤ h (q + 1))
    (h₂ : ∀ q, h (q + 1) ≤ h q + d + 1) {r x : ℤ} (hx : h r ≤ x) (hx' : x ≤ h (r + 1))
    (hij : i ≤ j) :
    Q (shift h r x) j - Q (shift h r x) i ≤ Q h j - Q h i + 1 := by
  -- the shifted profile is, up to one, `h` plus something nonincreasing in the place
  obtain ⟨e, he⟩ : ∃ e : ℤ → ℤ,
      e = fun q ↦ if q < r then h q + (d + 1) else if q = r then x else h q := ⟨_, rfl⟩
  have e₁ : ∀ q, q < r → e q = h q + (d + 1) := fun q hq ↦ by
    rw [he]
    exact if_pos hq
  have e₂ : e r = x := by
    rw [he]
    exact (if_neg (lt_irrefl r)).trans (if_pos rfl)
  have e₃ : ∀ q, r < q → e q = h q := fun q hq ↦ by
    rw [he]
    exact (if_neg (show ¬ q < r by omega)).trans (if_neg (show ¬ q = r by omega))
  have m : Monotone fun q ↦ h q - e q := by
    refine monotone_int_of_le_succ fun q ↦ (?_ : h q - e q ≤ h (q + 1) - e (q + 1))
    have a := h₂ r
    rcases lt_trichotomy q r with hq | hq | hq
    · rw [e₁ q hq]
      by_cases hq' : q + 1 = r
      · rw [hq', e₂]
        omega
      · rw [e₁ (q + 1) (by omega)]
        omega
    · rw [hq, e₂, e₃ (r + 1) (by omega)]
      omega
    · rw [e₃ q hq, e₃ (q + 1) (by omega)]
      omega
  have low : ∀ q, e q ≤ shift h r x q := fun q ↦ by
    have b := h₁ q
    rcases lt_trichotomy q r with hq | hq | hq
    · rw [e₁ q hq, shift_lt hq]
      omega
    · exact le_of_eq (by rw [hq, e₂, shift_self])
    · exact le_of_eq (by rw [e₃ q hq, shift_gt hq])
  have high : ∀ q, shift h r x q ≤ e q + 1 := fun q ↦ by
    have a := h₂ q
    rcases lt_trichotomy q r with hq | hq | hq
    · rw [e₁ q hq, shift_lt hq]
      omega
    · rw [hq, e₂, shift_self]
      omega
    · rw [e₃ q hq, shift_gt hq]
      omega
  have k₁ : Q h i - Q e i ≤ Q h j - Q e j := hQ.step m hij
  have k₂ : Q e i ≤ Q (shift h r x) i := hQ.mono low i
  have k₃ : Q (shift h r x) j ≤ Q (fun q ↦ e q + 1) j := hQ.mono high j
  have k₄ : Q (fun q ↦ e q + 1) j = Q e j + 1 := hQ.add e 1 j
  omega

end Along

/-! ### The two ends -/

/-- How far a change at the left end `m` has come to the right, and a change at the right end
`n - 1` to the left, after the rings `L`, with the factors `X` and `Y`. -/
def reach (X Y : ℝ) (m n : ℤ) (L : List (ℤ × Bool)) : ℝ :=
  X * ((fronts (L.map Prod.fst) m - m : ℤ) : ℝ) +
    Y * ((n - 1 - backs (L.map Prod.fst) (n - 1) : ℤ) : ℝ)

theorem backs_le (L : List ℤ) : ∀ f, backs L f ≤ f := by
  induction L with
  | nil => exact fun _ ↦ le_rfl
  | cons k L ih => exact fun f ↦ (ih (back k f)).trans (back_le k f)

section Ends

variable (G : Rule) (L : List (ℤ × Bool)) {ψ : ℤ → ℝ} {i j m n R : ℤ} {h : ℤ → ℤ} {K : ℕ} {B : ℝ}

theorem down_le (k : ℤ) (h : ℤ → ℤ) (q : ℤ) : down G k h q ≤ h q := by
  by_cases hq : q = k
  · rw [hq, down_self]
    exact low_le G _ _ _
  · exact (down_ne G hq h).le

theorem le_down (k : ℤ) (h : ℤ → ℤ) (q : ℤ) : h q ≤ down G k h q + 1 := by
  by_cases hq : q = k
  · rw [hq, down_self]
    exact le_low G _ _ _
  · rw [down_ne G hq]
    omega

variable {G} in
theorem held_nonneg {Q : (ℤ → ℤ) → ℤ → ℤ} (hQ : Keeps Q) (h₀ : ∀ x, 0 ≤ ψ x) (r : ℤ) :
    0 ≤ held G (weightBy Q ψ i j) h r := by
  have h₁ := hQ.mono (down_le G r (shift h (r + 1) (h (r + 1)))) j
  have h₂ : (0 : ℝ) ≤ ((Q (shift h (r + 1) (h (r + 1))) j -
      Q (down G r (shift h (r + 1) (h (r + 1)))) j : ℤ) : ℝ) := by
    exact_mod_cast sub_nonneg.2 h₁
  exact mul_nonneg h₂ (h₀ _)

/-- **The left end.**  A ring at `m` before all others counts only if it is felt at `i`. -/
theorem left_le (h₀ : ∀ x, 0 ≤ ψ x) (hB : ∀ x, ψ x ≤ B) (hmi : m < i) (hij : i < j) (hmn : m < n)
    (hh : IsRow K h) (b : Bool) :
    ∑ r ∈ Ico (m + 1) n, (stage (weightBy (hits G ((m, b) :: L)) ψ i j) h r -
        stage (weightBy (hits G L) ψ i j) h r) ≤
      B * (K + 1) * (((i - m : ℤ) : ℝ)⁻¹ * ((fronts (L.map Prod.fst) m - m : ℤ) : ℝ)) := by
  have hD : (0 : ℝ) < ((i - m : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) < i - m by omega)
  have hF : (0 : ℝ) ≤ ((fronts (L.map Prod.fst) m - m : ℤ) : ℝ) := by
    exact_mod_cast sub_nonneg.2 (le_fronts (L.map Prod.fst) m)
  have hB₀ : 0 ≤ B := (h₀ 0).trans (hB 0)
  have hC : 0 ≤ B * ((K : ℝ) + 1) := mul_nonneg hB₀ (by positivity)
  by_cases hi : fronts (L.map Prod.fst) m < i
  · have key : ∀ (p : ℤ → ℤ) (q : ℤ), i ≤ q → hits G ((m, b) :: L) p q = hits G L p q :=
      fun p q hq ↦ (hits_congr G L (f := m)
        (fun q' hq' ↦ hit_ne G (c := (m, b)) (show q' ≠ m by omega) p) q (by omega) :
          hits G L (hit G (m, b) p) q = hits G L p q)
    have e : ∀ r ∈ Ico (m + 1) n, stage (weightBy (hits G ((m, b) :: L)) ψ i j) h r -
        stage (weightBy (hits G L) ψ i j) h r = 0 := by
      intro r _
      rw [sub_eq_zero, stage, stage]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [weightBy, weightBy, weight, weight, key _ j hij.le, key _ j hij.le, key _ i le_rfl]
    rw [Finset.sum_eq_zero e]
    exact mul_nonneg hC (mul_nonneg (inv_nonneg.2 hD.le) hF)
  · have hQ := keeps_hits G ((m, b) :: L)
    have h₁ : ∑ r ∈ Ico (m + 1) n, (stage (weightBy (hits G ((m, b) :: L)) ψ i j) h r -
        stage (weightBy (hits G L) ψ i j) h r) ≤ alongBy (hits G ((m, b) :: L)) ψ i j m n h := by
      have h₂ : ∑ r ∈ Ico (m + 1) n, (stage (weightBy (hits G ((m, b) :: L)) ψ i j) h r -
          stage (weightBy (hits G L) ψ i j) h r) ≤
            ∑ r ∈ Ico (m + 1) n, stage (weightBy (hits G ((m, b) :: L)) ψ i j) h r :=
        Finset.sum_le_sum fun r _ ↦ sub_le_self _ (stageBy_nonneg (keeps_hits G L) h₀ i j h r)
      have h₃ := stageBy_nonneg hQ h₀ i j h m
      rw [alongBy, sum_Ico_bot _ hmn]
      linarith
    have h₂ : (1 : ℝ) ≤ ((i - m : ℤ) : ℝ)⁻¹ * ((fronts (L.map Prod.fst) m - m : ℤ) : ℝ) := by
      have h₃ : ((i - m : ℤ) : ℝ) ≤ ((fronts (L.map Prod.fst) m - m : ℤ) : ℝ) := by
        exact_mod_cast (show i - m ≤ fronts (L.map Prod.fst) m - m by omega)
      have h₄ := mul_le_mul_of_nonneg_left h₃ (inv_nonneg.2 hD.le)
      rwa [inv_mul_cancel₀ hD.ne'] at h₄
    exact (h₁.trans (alongBy_le_const hQ hmn.le hh hB₀ hB)).trans (le_mul_of_one_le_right hC h₂)

/-- **The right end.**  A ring down at `n - 1` before all others counts only if it is felt at
`j`. -/
theorem right_le (h₀ : ∀ x, 0 ≤ ψ x) (hB : ∀ x, ψ x ≤ B) (hR : 0 < R) (hjn : j + R + 1 ≤ n) :
    held G (weightBy (hits G L) ψ i j) h (n - 1) ≤
      B * (K + 1) * ((R : ℝ)⁻¹ * ((n - 1 - backs (L.map Prod.fst) (n - 1) : ℤ) : ℝ)) := by
  have hR' : (0 : ℝ) < R := Int.cast_pos.2 hR
  have hF : (0 : ℝ) ≤ ((n - 1 - backs (L.map Prod.fst) (n - 1) : ℤ) : ℝ) := by
    exact_mod_cast sub_nonneg.2 (backs_le (L.map Prod.fst) (n - 1))
  have hB₀ : 0 ≤ B := (h₀ 0).trans (hB 0)
  have hC : B ≤ B * ((K : ℝ) + 1) := le_mul_of_one_le_right hB₀ (by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    linarith)
  obtain ⟨p, hp⟩ : ∃ p : ℤ → ℤ, p = shift h (n - 1 + 1) (h (n - 1 + 1)) := ⟨_, rfl⟩
  rw [held, ← hp]
  by_cases hj : j < backs (L.map Prod.fst) (n - 1)
  · have e : hits G L (down G (n - 1) p) j = hits G L p j :=
      hits_congr_left G L (f := n - 1) (fun q hq ↦ down_ne G (show q ≠ n - 1 by omega) p) j hj
    rw [weightBy, weight_of_eq e.symm]
    exact mul_nonneg (hB₀.trans hC) (mul_nonneg (inv_nonneg.2 hR'.le) hF)
  · have h₁ : hits G L p j ≤ hits G L (down G (n - 1) p) j + 1 := by
      rw [← (keeps_hits G L).add]
      exact (keeps_hits G L).mono (le_down G (n - 1) p) j
    have h₂ : ((hits G L p j - hits G L (down G (n - 1) p) j : ℤ) : ℝ) ≤ 1 := by
      exact_mod_cast (show hits G L p j - hits G L (down G (n - 1) p) j ≤ 1 by omega)
    have h₃ : weightBy (hits G L) ψ i j (down G (n - 1) p) p ≤ B := by
      rw [weightBy, weight]
      exact (mul_le_mul h₂ (hB _) (h₀ _) zero_le_one).trans_eq (one_mul B)
    have h₄ : (1 : ℝ) ≤ (R : ℝ)⁻¹ * ((n - 1 - backs (L.map Prod.fst) (n - 1) : ℤ) : ℝ) := by
      have h₅ : (R : ℝ) ≤ ((n - 1 - backs (L.map Prod.fst) (n - 1) : ℤ) : ℝ) := by
        exact_mod_cast (show R ≤ n - 1 - backs (L.map Prod.fst) (n - 1) by omega)
      have h₆ := mul_le_mul_of_nonneg_left h₅ (inv_nonneg.2 hR'.le)
      rwa [inv_mul_cancel₀ hR'.ne'] at h₆
    exact (h₃.trans hC).trans (le_mul_of_one_le_right (hB₀.trans hC) h₄)

/-! ### One ring passes from the later rings to the earlier ones -/

/-- **Rings up**, summed over the place `k` with `m < k < n`. -/
theorem sum_up_le (hψ : Monotone ψ) (h₀ : ∀ x, 0 ≤ ψ x) (hB : ∀ x, ψ x ≤ B) (hmi : m < i)
    (hij : i < j) (hR : 0 < R) (hjn : j + R + 1 ≤ n) (hh : IsRow K h) :
    ∑ k ∈ Ico (m + 1) n, (alongBy (hits G L) ψ i j m n (hit G (k, false) h) -
        alongBy (hits G ((k, false) :: L)) ψ i j m n h) ≤
      B * (K + 1) * reach ((i - m : ℤ) : ℝ)⁻¹ (R : ℝ)⁻¹ m n L := by
  have hmn : m < n := by omega
  have e : ∑ k ∈ Ico (m + 1) n, (alongBy (hits G L) ψ i j m n (hit G (k, false) h) -
      alongBy (hits G ((k, false) :: L)) ψ i j m n h) =
        -∑ k ∈ Ico (m + 1) n, ∑ r ∈ Ico m n, gain G (weightBy (hits G L) ψ i j) h k r := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [alongBy, alongBy, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ (neg_sub _ _).symm
  have h₁ := loops G (flow_weightBy (keeps_hits G L) hψ hij) hh.up hmn
  have h₂ := left_le G L h₀ hB hmi hij hmn hh false
  have h₃ : ∑ r ∈ Ico (m + 1) n, (stage (weightBy (hits G L) ψ i j) h r -
      stage (rung G m (weightBy (hits G L) ψ i j)) h r) =
        -∑ r ∈ Ico (m + 1) n, (stage (weightBy (hits G ((m, false) :: L)) ψ i j) h r -
          stage (weightBy (hits G L) ψ i j) h r) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ (neg_sub _ _).symm
  have h₄ : 0 ≤ B * ((K : ℝ) + 1) *
      ((R : ℝ)⁻¹ * ((n - 1 - backs (L.map Prod.fst) (n - 1) : ℤ) : ℝ)) := by
    refine mul_nonneg (mul_nonneg ((h₀ 0).trans (hB 0)) (by positivity))
      (mul_nonneg (inv_nonneg.2 (by exact_mod_cast hR.le)) ?_)
    exact_mod_cast sub_nonneg.2 (backs_le (L.map Prod.fst) (n - 1))
  rw [e, reach, mul_add]
  linarith

/-- **Rings down**, summed over the place `k` with `m < k < n`. -/
theorem sum_down_le (hψ : Monotone ψ) (h₀ : ∀ x, 0 ≤ ψ x) (hB : ∀ x, ψ x ≤ B) (hmi : m < i)
    (hij : i < j) (hR : 0 < R) (hjn : j + R + 1 ≤ n) (hh : IsRow K h) :
    ∑ k ∈ Ico (m + 1) n, (alongBy (hits G L) ψ i j m n (hit G (k, true) h) -
        alongBy (hits G ((k, true) :: L)) ψ i j m n h) ≤
      B * (K + 1) * reach ((i - m : ℤ) : ℝ)⁻¹ (R : ℝ)⁻¹ m n L := by
  have hmn : m < n := by omega
  have e : ∑ k ∈ Ico (m + 1) n, (alongBy (hits G L) ψ i j m n (hit G (k, true) h) -
      alongBy (hits G ((k, true) :: L)) ψ i j m n h) =
        -∑ k ∈ Ico (m + 1) n, ∑ r ∈ Ico m n, gainDown G (weightBy (hits G L) ψ i j) h k r := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [alongBy, alongBy, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ (neg_sub _ _).symm
  have h₁ := loops_down G (flow_weightBy (keeps_hits G L) hψ hij) hh.up hmn
  have h₂ := left_le G L h₀ hB hmi hij hmn hh true
  have h₃ : ∑ r ∈ Ico (m + 1) n, (stage (weightBy (hits G L) ψ i j) h r -
      stage (rungDown G m (weightBy (hits G L) ψ i j)) h r) =
        -∑ r ∈ Ico (m + 1) n, (stage (weightBy (hits G ((m, true) :: L)) ψ i j) h r -
          stage (weightBy (hits G L) ψ i j) h r) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ (neg_sub _ _).symm
  have h₄ : held G (weightBy (hits G L) ψ i j) h (n - 1) ≤ B * (K + 1) *
      ((R : ℝ)⁻¹ * ((n - 1 - backs (L.map Prod.fst) (n - 1) : ℤ) : ℝ)) :=
    right_le G L h₀ hB hR hjn
  have h₅ : 0 ≤ held G (weightBy (hits G L) ψ i j) h m := held_nonneg (keeps_hits G L) h₀ m
  rw [e, reach, mul_add]
  linarith

end Ends

end GroupApproximation.KExclusion.Both
