import Mathlib
import GroupApproximation.Growth.Corner.BoxMean
import GroupApproximation.Growth.Frame.Tidy
import GroupApproximation.Growth.Rings.BoxAdjoint
import GroupApproximation.Growth.Rings.Moves
import GroupApproximation.Growth.Rings.Order
import GroupApproximation.Growth.Variance.Mix

/-!
# Order between two slopes

Let only minima rise, and lower the slope on the left of the origin from `tanh a` to `tanh a'`.
Then fewer steps go up there, so the start is higher (`cornerMean_le`), and the left end rises
faster (`semi_left_le`).  Both raise the height at every later time.  So the mean of a decreasing
function is not larger for the slope `tanh a'` (`slope_le`).

* `stepMean_le`: the mean of a function of independent steps, if some steps go up more often.
* `semi_faster_le`: two rules with the same moves, of which one has larger rates for some moves that
  only raise the state.
-/

set_option autoImplicit false

open Finset

namespace GroupApproximation.Growth.Squeeze

open Corner Rings

/-! ### Independent steps -/

section Steps

variable {n : ℕ}

/-- The mean of `f` over independent steps; `w j s` is the probability of the step `s` at `j`. -/
def stepMean (w : Fin n → Bool → ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ σ : Fin n → Bool, (∏ j, w j (σ j)) * f σ

/-- The first step and the others. -/
def consStep (n : ℕ) : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
  Fin.consEquiv fun _ ↦ Bool

theorem stepMean_succ (w : Fin (n + 1) → Bool → ℝ) (f : (Fin (n + 1) → Bool) → ℝ) :
    stepMean w f =
      ∑ s, w 0 s * stepMean (fun j ↦ w j.succ) fun τ ↦ f (consStep n (s, τ)) := by
  have h1 : ∑ x : Bool × (Fin n → Bool), (∏ j, w j (consStep n x j)) * f (consStep n x) =
      ∑ σ : Fin (n + 1) → Bool, (∏ j, w j (σ j)) * f σ :=
    (consStep n).sum_comp fun σ ↦ (∏ j, w j (σ j)) * f σ
  rw [stepMean, ← h1, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [stepMean, mul_sum]
  refine sum_congr rfl fun τ _ ↦ ?_
  have h2 : ∏ j, w j (consStep n (s, τ) j) = w 0 s * ∏ j : Fin n, w j.succ (τ j) :=
    Fin.prod_univ_succ _
  rw [h2, mul_assoc]

theorem stepMean_mono {w : Fin n → Bool → ℝ} (hw : ∀ j s, 0 ≤ w j s) {f g : (Fin n → Bool) → ℝ}
    (h : ∀ σ, f σ ≤ g σ) : stepMean w f ≤ stepMean w g :=
  sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (h σ) (prod_nonneg fun j _ ↦ hw j _)

/-- **More steps up.**  Let `f` increase if steps at places in `S` are turned up.  If these steps go
up more often under `w` than under `w'`, and the others with the same probability, then the mean of
`f` under `w` is at least that under `w'`. -/
theorem stepMean_le {w w' : Fin n → Bool → ℝ} {S : Fin n → Prop} {f : (Fin n → Bool) → ℝ}
    (h0 : ∀ j s, 0 ≤ w j s) (h0' : ∀ j s, 0 ≤ w' j s) (h1 : ∀ j, w j true + w j false = 1)
    (h1' : ∀ j, w' j true + w' j false = 1) (hw : ∀ j, w' j = w j ∨ S j ∧ w' j true ≤ w j true)
    (hf : ∀ σ τ : Fin n → Bool, (∀ j, σ j = τ j ∨ S j ∧ σ j = false ∧ τ j = true) → f σ ≤ f τ) :
    stepMean w' f ≤ stepMean w f := by
  induction n with
  | zero =>
    refine le_of_eq (sum_congr rfl fun σ _ ↦ ?_)
    rw [Fin.prod_univ_zero, Fin.prod_univ_zero]
  | succ n ih =>
    have h2 : ∀ s, stepMean (fun j ↦ w' j.succ) (fun τ ↦ f (consStep n (s, τ))) ≤
        stepMean (fun j ↦ w j.succ) fun τ ↦ f (consStep n (s, τ)) := by
      intro s
      refine ih (w := fun j ↦ w j.succ) (w' := fun j ↦ w' j.succ) (S := fun j ↦ S j.succ)
        (f := fun τ ↦ f (consStep n (s, τ))) (fun j ↦ h0 j.succ) (fun j ↦ h0' j.succ)
        (fun j ↦ h1 j.succ) (fun j ↦ h1' j.succ) (fun j ↦ hw j.succ) fun σ τ h ↦ ?_
      refine hf _ _ fun j ↦ ?_
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · exact Or.inl rfl
      · exact h j
    have h3 := mul_le_mul_of_nonneg_left (h2 true) (h0' 0 true)
    have h4 := mul_le_mul_of_nonneg_left (h2 false) (h0' 0 false)
    rw [stepMean_succ, stepMean_succ, Fintype.sum_bool, Fintype.sum_bool]
    refine (add_le_add h3 h4).trans ?_
    rcases hw 0 with e | ⟨hS, hle⟩
    · rw [e]
    · have h5 : stepMean (fun j ↦ w j.succ) (fun τ ↦ f (consStep n (false, τ))) ≤
          stepMean (fun j ↦ w j.succ) fun τ ↦ f (consStep n (true, τ)) := by
        refine stepMean_mono (fun j ↦ h0 j.succ) fun τ ↦ hf _ _ fun j ↦ ?_
        refine Fin.cases ?_ (fun j ↦ ?_) j
        · exact Or.inr ⟨hS, rfl, rfl⟩
        · exact Or.inl rfl
      have h6 := mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 h5)
      have h7 : w 0 false = 1 - w 0 true := by linarith [h1 0]
      have h8 : w' 0 false = 1 - w' 0 true := by linarith [h1' 0]
      rw [h7, h8]
      linarith

end Steps

/-! ### The mean over the corner -/

section Corner

variable {L : ℕ} {a a' b : ℝ} {f g : Front → ℝ}

theorem corner_mono (h : ∀ x : Front, Tidy (L + 1) x → f x ≤ g x) :
    cornerMean (L + 1) a b f ≤ cornerMean (L + 1) a b g := by
  rw [corner_mean_eq, corner_mean_eq]
  exact sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (h _ (tidy_cornerFront L σ))
    (prod_nonneg fun j _ ↦ stepUp_nonneg _)

theorem corner_add (L : ℕ) (a b : ℝ) (f g : Front → ℝ) :
    cornerMean (L + 1) a b (fun x ↦ f x + g x) =
      cornerMean (L + 1) a b f + cornerMean (L + 1) a b g := by
  rw [corner_mean_eq, corner_mean_eq, corner_mean_eq, ← sum_add_distrib]
  exact sum_congr rfl fun σ _ ↦ mul_add _ _ _

theorem corner_mul_left (L : ℕ) (a b c : ℝ) (f : Front → ℝ) :
    cornerMean (L + 1) a b (fun x ↦ c * f x) = c * cornerMean (L + 1) a b f := by
  rw [corner_mean_eq, corner_mean_eq, mul_sum]
  exact sum_congr rfl fun σ _ ↦ mul_left_comm _ _ _

theorem corner_const (L : ℕ) (a b c : ℝ) : cornerMean (L + 1) a b (fun _ ↦ c) = c := by
  have h := (corner_mean_one (L + 1) a b (Nat.succ_pos L)).mul_right c
  rw [one_mul] at h
  rw [cornerMean]
  refine Eq.trans (tsum_congr fun x ↦ ?_) h.tsum_eq
  rw [ite_mul, zero_mul]

theorem step_true (c : ℝ) : stepUp (c * ((sgn true : ℤ) : ℝ)) = stepUp c := by
  have e : sgn true = 1 := rfl
  rw [e, Int.cast_one, mul_one]

theorem step_false (c : ℝ) : stepUp (c * ((sgn false : ℤ) : ℝ)) = 1 - stepUp c := by
  have e : sgn false = -1 := rfl
  rw [e, Int.cast_neg, Int.cast_one, mul_neg, mul_one, stepUp_neg]

/-- If steps on the left of the origin are turned up, the front goes down. -/
theorem cornerFront_le (L : ℕ) {σ τ : Fin (2 * L + 1 + 1) → Bool}
    (h : ∀ j, σ j = τ j ∨ (j : ℕ) < (site L 0 : ℕ) ∧ σ j = false ∧ τ j = true) :
    cornerFront L τ ≤ cornerFront L σ := by
  refine Front.le_iff.2 fun x ↦ ?_
  have e : ∀ ρ : Fin (2 * L + 1 + 1) → Bool, cornerFront L ρ x =
      ∑ j, ((if (j : ℕ) < (site L x : ℕ) then sgn (ρ j) else 0) -
        if (j : ℕ) < (site L 0 : ℕ) then sgn (ρ j) else 0) + (x % 2 - clamp L x % 2) := by
    intro ρ
    rw [cornerFront, toFront_apply, ofSteps_val, sum_sub_distrib]
    change 0 + walk ρ (site L x) - walk ρ (site L 0) + x % 2 - clamp L x % 2 =
      walk ρ (site L x) - walk ρ (site L 0) + (x % 2 - clamp L x % 2)
    ring
  rw [e, e]
  refine add_le_add (sum_le_sum fun j _ ↦ ?_) le_rfl
  rcases h j with h1 | ⟨h1, h2, h3⟩
  · rw [h1]
  · rw [h2, h3, if_pos h1, if_pos h1]
    have e1 : sgn true = 1 := rfl
    have e2 : sgn false = -1 := rfl
    rw [e1, e2]
    split_ifs <;> omega

/-- **The start.**  With a smaller slope on the left of the origin the start is higher. -/
theorem cornerMean_le (ha : stepUp a' ≤ stepUp a) {F : Front → ℝ} (hF : Antitone F) :
    cornerMean (L + 1) a' b F ≤ cornerMean (L + 1) a b F := by
  rw [corner_mean_eq, corner_mean_eq]
  have h1 : ∀ (c : ℝ) (j : Fin (2 * L + 1 + 1)),
      stepUp (Corner.slope c b (site L 0) j * ((sgn true : ℤ) : ℝ)) +
        stepUp (Corner.slope c b (site L 0) j * ((sgn false : ℤ) : ℝ)) = 1 := by
    intro c j
    rw [step_true, step_false]
    ring
  refine stepMean_le (w := fun j s ↦ stepUp (Corner.slope a b (site L 0) j * ((sgn s : ℤ) : ℝ)))
    (w' := fun j s ↦ stepUp (Corner.slope a' b (site L 0) j * ((sgn s : ℤ) : ℝ)))
    (S := fun j ↦ (j : ℕ) < (site L 0 : ℕ)) (f := fun σ ↦ F (cornerFront L σ))
    (fun _ _ ↦ stepUp_nonneg _) (fun _ _ ↦ stepUp_nonneg _) (h1 a) (h1 a') (fun j ↦ ?_)
    fun σ τ h ↦ hF (cornerFront_le L h)
  by_cases hj : (j : ℕ) < (site L 0 : ℕ)
  · refine Or.inr ⟨hj, ?_⟩
    change stepUp (Corner.slope a' b (site L 0) j * ((sgn true : ℤ) : ℝ)) ≤
      stepUp (Corner.slope a b (site L 0) j * ((sgn true : ℤ) : ℝ))
    rw [step_true, step_true, Corner.slope, Corner.slope, if_pos hj, if_pos hj]
    exact ha
  · refine Or.inl (funext fun s ↦ ?_)
    change stepUp (Corner.slope a' b (site L 0) j * ((sgn s : ℤ) : ℝ)) =
      stepUp (Corner.slope a b (site L 0) j * ((sgn s : ℤ) : ℝ))
    rw [Corner.slope, Corner.slope, if_neg hj, if_neg hj]

end Corner

/-! ### Larger rates for moves that raise -/

section Faster

variable {Ω I : Type*} [Fintype I]

/-- The clocks of `R`, and for each of them a second one with the rate that is missing to `R'`.
Here the second one does nothing. -/
def slower (R R' : Rings Ω I) : Rings Ω (I ⊕ I) where
  rate := Sum.elim R.rate fun i ↦ R'.rate i - R.rate i
  move := Sum.elim R.move fun _ x ↦ x

open Classical in
/-- The same clocks; here the second one makes the move of the first, if its rate is not `0`. -/
noncomputable def faster (R R' : Rings Ω I) : Rings Ω (I ⊕ I) where
  rate := Sum.elim R.rate fun i ↦ R'.rate i - R.rate i
  move := Sum.elim R.move fun i x ↦ if R.rate i < R'.rate i then R.move i x else x

variable {R R' : Rings Ω I} {F : Ω → ℝ}

omit [Fintype I] in
/-- If every move of `S` is a move of `R` or does nothing, then a tame function for `R` is one for
`S`. -/
theorem tame_of_moves {J : Type*} {S : Rings Ω J}
    (h : ∀ j x, S.move j x = x ∨ ∃ i, S.move j x = R.move i x) (hF : R.Tame F) : S.Tame F := by
  have key : ∀ (l : List J) (x : Ω), ∃ l' : List I, l'.length ≤ l.length ∧
      S.run x l = R.run x l' := by
    intro l
    induction l with
    | nil => exact fun x ↦ ⟨[], le_rfl, rfl⟩
    | cons j l ih =>
      intro x
      obtain ⟨l', h1, h2⟩ := ih (S.move j x)
      have e : S.run x (j :: l) = S.run (S.move j x) l := rfl
      rcases h j x with h3 | ⟨i, h3⟩
      · refine ⟨l', h1.trans (Nat.le_succ _), ?_⟩
        rw [e, h2, h3]
      · refine ⟨i :: l', Nat.succ_le_succ h1, ?_⟩
        rw [e, h2, h3]
        rfl
  intro x
  obtain ⟨C, B, hC, hB, h1⟩ := hF x
  refine ⟨C, max B 1, hC, le_max_of_le_left hB, fun l ↦ ?_⟩
  obtain ⟨l', h2, h3⟩ := key l x
  rw [h3]
  refine (h1 l').trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact (pow_le_pow_left₀ hB (le_max_left B 1) _).trans
    (pow_le_pow_right₀ (le_max_right B 1) h2)

omit [Fintype I] in
theorem tame_slower (hF : R.Tame F) : (slower R R').Tame F := by
  refine tame_of_moves (R := R) (fun j x ↦ ?_) hF
  rcases j with i | i
  · exact Or.inr ⟨i, rfl⟩
  · exact Or.inl rfl

omit [Fintype I] in
theorem tame_faster (hF : R.Tame F) : (faster R R').Tame F := by
  refine tame_of_moves (R := R) (fun j x ↦ ?_) hF
  rcases j with i | i
  · exact Or.inr ⟨i, rfl⟩
  · by_cases hi : R.rate i < R'.rate i
    · exact Or.inr ⟨i, if_pos hi⟩
    · exact Or.inl (if_neg hi)

omit [Fintype I] in
theorem tame_of_same (hm : ∀ i x, R'.move i x = R.move i x) (hF : R.Tame F) : R'.Tame F :=
  tame_of_moves (R := R) (fun i x ↦ Or.inr ⟨i, hm i x⟩) hF

theorem semi_slower (hF : R.Tame F) (t : ℝ) (x : Ω) :
    (slower R R').semi t F x = R.semi t F x := by
  refine Variance.semi_comp (R := slower R R') (R' := R) (e := fun x ↦ x) (P := fun _ ↦ True)
    (fun _ _ ↦ trivial) (fun g _ x ↦ ?_) (g := F) trivial (tame_slower hF) hF t x
  rw [gen_apply, gen_apply, Fintype.sum_sum_type]
  have h : ∑ i, (R'.rate i - R.rate i) * (g x - g x) = 0 :=
    sum_eq_zero fun i _ ↦ by rw [sub_self (g x), mul_zero]
  change ∑ i, R.rate i * (g (R.move i x) - g x) + ∑ i, (R'.rate i - R.rate i) * (g x - g x) =
    ∑ i, R.rate i * (g (R.move i x) - g x)
  rw [h, add_zero]

theorem semi_faster (hr : ∀ i, R.rate i ≤ R'.rate i) (hm : ∀ i x, R'.move i x = R.move i x)
    (hF : R.Tame F) (t : ℝ) (x : Ω) : (faster R R').semi t F x = R'.semi t F x := by
  refine Variance.semi_comp (R := faster R R') (R' := R') (e := fun x ↦ x) (P := fun _ ↦ True)
    (fun _ _ ↦ trivial) (fun g _ x ↦ ?_) (g := F) trivial (tame_faster hF)
    (tame_of_same hm hF) t x
  rw [gen_apply, gen_apply, Fintype.sum_sum_type, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  change R.rate i * (g (R.move i x) - g x) + (R'.rate i - R.rate i) *
    (g (if R.rate i < R'.rate i then R.move i x else x) - g x) =
      R'.rate i * (g (R'.move i x) - g x)
  rw [hm]
  by_cases h : R.rate i < R'.rate i
  · rw [if_pos h]
    ring
  · have e : R'.rate i = R.rate i := le_antisymm (not_lt.1 h) (hr i)
    rw [if_neg h, e]
    ring

variable [Preorder Ω] {P : Ω → Prop}

omit [Fintype I] in
theorem run_slower_le (hP : ∀ i x, P x → P (R.move i x))
    (hup : ∀ i, R.rate i < R'.rate i → ∀ x, P x → x ≤ R.move i x)
    (hmono : ∀ i, Monotone (R.move i)) (l : List (I ⊕ I)) : ∀ x y : Ω, P x → y ≤ x →
      (slower R R').run y l ≤ (faster R R').run x l := by
  induction l with
  | nil => exact fun _ _ _ h ↦ h
  | cons i l ih =>
    intro x y hx h
    rcases i with i | i
    · exact ih (R.move i x) (R.move i y) (hP i x hx) (hmono i h)
    · by_cases hi : R.rate i < R'.rate i
      · have e : (faster R R').move (Sum.inr i) x = R.move i x := if_pos hi
        change (slower R R').run y l ≤ (faster R R').run ((faster R R').move (Sum.inr i) x) l
        rw [e]
        exact ih _ _ (hP i x hx) (h.trans (hup i hi x hx))
      · have e : (faster R R').move (Sum.inr i) x = x := if_neg hi
        change (slower R R').run y l ≤ (faster R R').run ((faster R R').move (Sum.inr i) x) l
        rw [e]
        exact ih _ _ hx h

/-- **Larger rates for moves that raise the state** lower the mean of a decreasing function. -/
theorem semi_faster_le (hR : R.Nonneg) (hr : ∀ i, R.rate i ≤ R'.rate i)
    (hm : ∀ i x, R'.move i x = R.move i x) (hP : ∀ i x, P x → P (R.move i x))
    (hup : ∀ i, R.rate i < R'.rate i → ∀ x, P x → x ≤ R.move i x)
    (hmono : ∀ i, Monotone (R.move i)) (hF : R.Tame F) (ha : Antitone F) {t : ℝ}
    (ht : 0 ≤ t) {x : Ω} (hx : P x) : R'.semi t F x ≤ R.semi t F x := by
  have h0 : (faster R R').Nonneg := by
    rintro (i | i)
    · exact hR i
    · exact sub_nonneg.2 (hr i)
  have h1 : (faster R R').Tame F := tame_faster hF
  have h2 : (slower R R').Tame F := tame_slower hF
  rw [← semi_faster hr hm hF, ← semi_slower (R' := R') hF]
  refine hasSum_le (fun l ↦ ?_) (h1.summable t x).hasSum (h2.summable t x).hasSum
  exact mul_le_mul_of_nonneg_left (ha (run_slower_le hP hup hmono l x x hx le_rfl))
    (Rings.weight_nonneg h0 ht l)

end Faster

/-! ### The box -/

section Box

variable {N m L : ℕ} {a a' b p t : ℝ} {F : Front → ℝ}

theorem le_liftLeft {h : Front} (ht : Tidy N h) : h ≤ Front.liftLeft (-N) 1 h := by
  refine Front.le_iff.2 fun x ↦ ?_
  rw [Front.liftLeft_apply]
  by_cases hx : x ≤ -(N : ℤ)
  · have h1 := (Front.tidy_iff.1 ht).1 x hx
    rw [if_pos hx]
    split_ifs <;> omega
  · rw [if_neg hx]

/-- **The rule.**  With a smaller slope on the left of the origin the left end rises faster. -/
theorem semi_left_le (hN : 0 < N) (hp : 0 ≤ p) (ha : stepUp a' ≤ stepUp a)
    (hF : (boxRule N m a b p 0 0).Tame F) (hd : Antitone F) (ht : 0 ≤ t) {h : Front}
    (hh : Tidy N h) :
    (boxRule N m a' b p 0 0).semi t F h ≤ (boxRule N m a b p 0 0).semi t F h := by
  have ha' : stepUp (-a) ≤ stepUp (-a') := by
    rw [stepUp_neg, stepUp_neg]
    linarith
  refine semi_faster_le (R := boxRule N m a b p 0 0) (R' := boxRule N m a' b p 0 0) (P := Tidy N)
    (boxRule_nonneg hp le_rfl le_rfl) ?_ (fun _ _ ↦ rfl) (fun i x hx ↦ hx.move hN a b p 0 0 i) ?_
    boxRule_mono hF hd ht hh
  · rintro ((y | y) | (s | s) | w)
    · exact le_rfl
    · exact le_rfl
    · cases s
      · change 0 * stepUp a ≤ 0 * stepUp a'
        rw [zero_mul, zero_mul]
      · change p * stepUp (-a) ≤ p * stepUp (-a')
        exact mul_le_mul_of_nonneg_left ha' hp
    · exact le_rfl
    · exact le_rfl
  · rintro ((y | y) | (s | s) | w) hi x hx
    · exact absurd hi (lt_irrefl _)
    · exact absurd hi (lt_irrefl _)
    · cases s
      · have hi' : 0 * stepUp a < 0 * stepUp a' := hi
        rw [zero_mul, zero_mul] at hi'
        exact absurd hi' (lt_irrefl _)
      · exact le_liftLeft hx
    · exact absurd hi (lt_irrefl _)
    · exact absurd hi (lt_irrefl _)

theorem semi_antitone (hp : 0 ≤ p) (hF : (boxRule N m a b p 0 0).Tame F) (hd : Antitone F)
    (ht : 0 ≤ t) :
    Antitone ((boxRule N m a b p 0 0).semi t F) := by
  have h2 : Monotone fun h ↦ -1 * F h := fun x y hxy ↦ by
    have h3 := hd hxy
    change -1 * F x ≤ -1 * F y
    linarith
  intro x y hxy
  have h3 := semi_boxRule_mono (a := a) (b := b) hp le_rfl le_rfl ht
    (Variance.tame_mul_left hF (-1)) h2 hxy
  rw [Variance.semi_mul_left, Variance.semi_mul_left] at h3
  linarith

/-- **Order between two slopes on the left.** -/
theorem slope_le (hp : 0 ≤ p) (ha : stepUp a' ≤ stepUp a)
    (hF : (boxRule (L + 1) m a b p 0 0).Tame F) (hd : Antitone F) (ht : 0 ≤ t) :
    cornerMean (L + 1) a' b ((boxRule (L + 1) m a' b p 0 0).semi t F) ≤
      cornerMean (L + 1) a b ((boxRule (L + 1) m a b p 0 0).semi t F) := by
  refine (corner_mono fun h hh ↦ ?_).trans (cornerMean_le ha (semi_antitone hp hF hd ht))
  exact semi_left_le (by omega) hp ha hF hd ht hh

end Box

end GroupApproximation.Growth.Squeeze
