import GroupApproximation.FullDeck.OneCard

/-!
# The lower bound

Let `h` be an eigenfunction of one card with the eigenvalue `g > 0` and `|h| ≤ 1`. Colour the cards red that start at
places with `h > 0`, and let `φ` be the sum of `h` over the places of the red cards. Its mean decays like `exp (-g t)`.
The function `D = φ ^ 2 - ∑ h ^ 2` (the sums run over the red cards) satisfies `L D ≥ 2 g D` everywhere, so the variance
of `φ` is at most the number of cards, at every time and for a uniformly random deck. While the mean is much larger than
the square root of the number of cards, `φ` tells the two apart.
-/

set_option autoImplicit false

open Matrix hiding swap
open Equiv (Perm swap)

namespace GroupApproximation.FullDeck

noncomputable section

/-! ### A maximum principle -/

open scoped Matrix.Norms.Operator in
/-- If the entries of `A` off the diagonal are nonnegative and `A D ≤ 0`, then `exp A D ≤ D`. -/
lemma exp_mulVec_le {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ}
    (hA : ∀ x y, x ≠ y → 0 ≤ A x y) {D : X → ℝ} (hD : ∀ x, (A *ᵥ D) x ≤ 0) (x : X) :
    (NormedSpace.exp A *ᵥ D) x ≤ D x := by
  set c : ℝ := ∑ z, |A z z| with hc
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun z _ => abs_nonneg _
  set B : Matrix X X ℝ := A + c • (1 : Matrix X X ℝ) with hB
  have hB0 : ∀ x y, 0 ≤ B x y := by
    intro x y
    rcases eq_or_ne x y with rfl | hxy
    · have h1 : |A x x| ≤ c :=
        Finset.single_le_sum (f := fun z => |A z z|) (fun z _ => abs_nonneg _) (Finset.mem_univ x)
      have h2 := neg_abs_le (A x x)
      simp only [hB, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      linarith
    · simpa [hB, hxy] using hA x y hxy
  have hBD : ∀ x, (B *ᵥ D) x ≤ c * D x := by
    intro x
    rw [hB, Matrix.add_mulVec, Matrix.smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    linarith [hD x]
  have hpow : ∀ n : ℕ, ∀ x, ((B ^ n) *ᵥ D) x ≤ c ^ n * D x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ', ← mulVec_mulVec]
      calc (B *ᵥ (B ^ n *ᵥ D)) x ≤ ∑ y, B x y * (c ^ n * D y) :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (hB0 x y)
        _ = c ^ n * (B *ᵥ D) x := by
            simp only [mulVec, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ => by ring
        _ ≤ c ^ n * (c * D x) := mul_le_mul_of_nonneg_left (hBD x) (pow_nonneg hc0 n)
        _ = c ^ (n + 1) * D x := by ring
  have hexpB : (NormedSpace.exp B *ᵥ D) x ≤ Real.exp c * D x := by
    let L : Matrix X X ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun M => (M *ᵥ D) x
        map_add' := fun M N => by rw [Matrix.add_mulVec]; rfl
        map_smul' := fun r M => by rw [Matrix.smul_mulVec]; rfl }
    have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B).map L.toAddMonoidHom
      L.continuous_of_finiteDimensional
    have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) c).mul_right (D x)
    rw [← Real.exp_eq_exp_ℝ] at h2
    refine hasSum_le (fun n => ?_) h1 h2
    change (((n.factorial : ℝ)⁻¹ • B ^ n) *ᵥ D) x ≤ (n.factorial : ℝ)⁻¹ • c ^ n * D x
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hpow n x) (by positivity)
  rw [exp_eq_smul_exp_add A c, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  calc Real.exp (-c) * (NormedSpace.exp B *ᵥ D) x ≤ Real.exp (-c) * (Real.exp c * D x) :=
        mul_le_mul_of_nonneg_left hexpB (Real.exp_pos _).le
    _ = D x := by rw [← mul_assoc, ← Real.exp_add]; simp

variable {V : Type*} [Fintype V] [DecidableEq V] {w : V → V → ℝ}

/-! ### The law of the deck -/

lemma deckLap_offDiag (hw : ∀ x y, 0 ≤ w x y) {σ τ : Perm V} (h : σ ≠ τ) : deckLap w σ τ ≤ 0 := by
  simp only [deckLap, deckGenerator, Matrix.neg_apply, Matrix.of_apply, if_neg h.symm, sub_zero]
  refine neg_nonpos.2 (mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hw x y) ?_))
  split_ifs <;> norm_num

lemma deckLaw_nonneg (hw : ∀ x y, 0 ≤ w x y) {t : ℝ} (ht : 0 ≤ t) (σ τ : Perm V) :
    0 ≤ deckLaw w t σ τ := by
  rw [deckLaw_eq]
  refine exp_nonneg_of_offDiag (fun σ τ h => ?_) σ τ
  rw [Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 ht) (deckLap_offDiag hw h)

lemma sum_deckLaw (w : V → V → ℝ) (t : ℝ) (σ : Perm V) : ∑ τ, deckLaw w t σ τ = 1 := by
  simp only [deckLaw_eq]; exact sum_deckHeat w _ σ

lemma sum_uniform : ∑ _τ : Perm V, (1 : ℝ) / (Fintype.card V).factorial = 1 := by
  have h : ((Fintype.card V).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul, mul_one_div_cancel h]

lemma deckDistance_le_one (hw : ∀ x y, 0 ≤ w x y) {t : ℝ} (ht : 0 ≤ t) (σ : Perm V) :
    deckDistance w t σ ≤ 1 := by
  have h1 : ∑ τ, |deckLaw w t σ τ - 1 / (Fintype.card V).factorial| ≤
      ∑ τ, (deckLaw w t σ τ + 1 / (Fintype.card V).factorial) := by
    refine Finset.sum_le_sum fun τ _ => ?_
    have h2 := deckLaw_nonneg hw ht σ τ
    have h3 : (0 : ℝ) ≤ 1 / (Fintype.card V).factorial := by positivity
    rw [abs_le]; constructor <;> linarith
  rw [Finset.sum_add_distrib, sum_deckLaw, sum_uniform] at h1
  rw [deckDistance]
  linarith

/-- Every event gives a lower bound for the total variation distance. -/
lemma le_deckDistance (w : V → V → ℝ) (t : ℝ) (σ : Perm V) (E : Finset (Perm V)) :
    ∑ τ ∈ E, deckLaw w t σ τ - ∑ _τ ∈ E, (1 : ℝ) / (Fintype.card V).factorial ≤
      deckDistance w t σ := by
  set q : Perm V → ℝ := fun τ => deckLaw w t σ τ - 1 / (Fintype.card V).factorial with hq
  have h0 : ∑ τ ∈ E, q τ + ∑ τ ∈ Eᶜ, q τ = 0 := by
    rw [Finset.sum_add_sum_compl]
    simp only [hq]
    rw [Finset.sum_sub_distrib, sum_deckLaw, sum_uniform, sub_self]
  have h1 : ∑ τ ∈ E, q τ ≤ ∑ τ ∈ E, |q τ| := Finset.sum_le_sum fun τ _ => le_abs_self _
  have h2 : -∑ τ ∈ Eᶜ, q τ ≤ ∑ τ ∈ Eᶜ, |q τ| := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun τ _ => neg_le_abs _
  have h3 : ∑ τ ∈ E, |q τ| + ∑ τ ∈ Eᶜ, |q τ| = ∑ τ, |q τ| := Finset.sum_add_sum_compl _ _
  rw [← Finset.sum_sub_distrib, deckDistance]
  change ∑ τ ∈ E, q τ ≤ (1 / 2) * ∑ τ, |q τ|
  linarith

/-! ### One and two cards -/

/-- The generator on a function of the place of one card. -/
lemma half_sum_swap_one (hw : ∀ x y, w x y = w y x) (h : V → ℝ) (a : V) :
    (1 / 2) * ∑ x, ∑ y, w x y * (h a - h (swap x y a)) = ∑ y, w a y * (h a - h y) := by
  have h1 : ∀ x y, w x y * (h a - h (swap x y a)) =
      (if x = a then w a y * (h a - h y) else 0) + (if y = a then w a x * (h a - h x) else 0) := by
    intro x y
    rcases eq_or_ne x a with rfl | hx
    · rcases eq_or_ne y x with rfl | hy
      · simp
      · rw [Equiv.swap_apply_left, if_pos rfl, if_neg hy, add_zero]
    · rcases eq_or_ne y a with rfl | hy
      · rw [Equiv.swap_apply_right, if_neg hx, if_pos rfl, zero_add, hw x y]
      · rw [Equiv.swap_apply_of_ne_of_ne hx.symm hy.symm, if_neg hx, if_neg hy]; ring
  have h2 : ∑ x, ∑ y, (if x = a then w a y * (h a - h y) else 0) = ∑ y, w a y * (h a - h y) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => by simp
  have h3 : ∑ x, ∑ y, (if y = a then w a x * (h a - h x) else 0) = ∑ y, w a y * (h a - h y) :=
    Finset.sum_congr rfl fun x _ => by simp
  simp only [h1, Finset.sum_add_distrib, h2, h3]
  ring

/-- The generator on a product of a function at the places of two cards. -/
lemma half_sum_swap_two (hw : ∀ x y, w x y = w y x) (h : V → ℝ) {a b : V} (hab : a ≠ b) :
    (1 / 2) * ∑ x, ∑ y, w x y * (h a * h b - h (swap x y a) * h (swap x y b)) =
      (∑ y, w a y * (h a - h y)) * h b + h a * (∑ y, w b y * (h b - h y)) +
        w a b * (h a - h b) ^ 2 := by
  -- change one card after the other; both change only if the two cards are exchanged
  have h1 : ∀ x y, w x y * (h a * h b - h (swap x y a) * h (swap x y b)) =
      w x y * (h a - h (swap x y a)) * h b + h a * (w x y * (h b - h (swap x y b))) +
        ((if x = a then (if y = b then w a b * (h a - h b) ^ 2 else 0) else 0) +
          (if x = b then (if y = a then w a b * (h a - h b) ^ 2 else 0) else 0)) := by
    intro x y
    by_cases hxa : x = a
    · subst hxa
      by_cases hyb : y = b
      · subst hyb
        rw [Equiv.swap_apply_left, Equiv.swap_apply_right, if_pos rfl, if_pos rfl, if_neg hab]
        ring
      · rw [if_pos rfl, if_neg hyb, if_neg hab, Equiv.swap_apply_of_ne_of_ne hab.symm (Ne.symm hyb)]
        ring
    · by_cases hxb : x = b
      · subst hxb
        by_cases hya : y = a
        · subst hya
          rw [Equiv.swap_apply_left, Equiv.swap_apply_right, if_neg hxa, if_pos rfl, if_pos rfl, hw x y]
          ring
        · rw [if_neg hxa, if_pos rfl, if_neg hya, Equiv.swap_apply_of_ne_of_ne hab (Ne.symm hya)]
          ring
      · rw [if_neg hxa, if_neg hxb]
        by_cases hya : y = a
        · subst hya
          rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hxb) hab.symm]
          ring
        · rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hxa) (Ne.symm hya)]
          ring
  have h2 : ∀ (a b : V) (r : ℝ), ∑ x, ∑ y, (if x = a then (if y = b then r else 0) else 0) = r := by
    intro a b r
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hx; simp [hx]
    · intro hx; exact absurd (Finset.mem_univ a) hx
  have h3 : (1 / 2) * ∑ x, ∑ y, w x y * (h a - h (swap x y a)) * h b =
      (∑ y, w a y * (h a - h y)) * h b := by
    rw [← half_sum_swap_one hw h a, mul_assoc]
    simp only [Finset.sum_mul]
  have h4 : (1 / 2) * ∑ x, ∑ y, h a * (w x y * (h b - h (swap x y b))) =
      h a * ∑ y, w b y * (h b - h y) := by
    rw [← half_sum_swap_one hw h b]
    simp only [← Finset.mul_sum]
    ring
  simp only [h1, Finset.sum_add_distrib, h2]
  rw [mul_add, mul_add, h3, h4]
  ring

/-! ### The second moment -/

/-- The sum of `h` over the places of the cards in `R`. -/
def redSum (h : V → ℝ) (R : Finset V) (σ : Perm V) : ℝ := ∑ c ∈ R, h (σ⁻¹ c)

/-- `φ ^ 2` without the squares of the single terms. -/
def redPairs (h : V → ℝ) (R : Finset V) (σ : Perm V) : ℝ :=
  ∑ c ∈ R, ∑ d ∈ R.erase c, h (σ⁻¹ c) * h (σ⁻¹ d)

lemma redPairs_eq (h : V → ℝ) (R : Finset V) (σ : Perm V) :
    redPairs h R σ = redSum h R σ ^ 2 - ∑ c ∈ R, h (σ⁻¹ c) ^ 2 := by
  rw [redPairs, redSum, sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [← Finset.add_sum_erase R _ hc]
  ring

lemma mul_swap_inv_apply (σ : Perm V) (x y c : V) : (σ * swap x y)⁻¹ c = swap x y (σ⁻¹ c) := by
  rw [mul_inv_rev, Perm.mul_apply, Equiv.swap_inv]

variable {h : V → ℝ} {g : ℝ}

lemma deckLap_redSum (hw : ∀ x y, w x y = w y x) (hh : lapMatrix w *ᵥ h = g • h) (R : Finset V) :
    deckLap w *ᵥ redSum h R = g • redSum h R := by
  have hpt : ∀ a, ∑ y, w a y * (h a - h y) = g * h a := fun a => by
    rw [← lapMatrix_mulVec, hh]; rfl
  ext σ
  rw [deckLap_mulVec, Pi.smul_apply, smul_eq_mul, redSum, Finset.mul_sum]
  have h1 : ∀ x y, w x y * (∑ c ∈ R, h (σ⁻¹ c) - redSum h R (σ * swap x y)) =
      ∑ c ∈ R, w x y * (h (σ⁻¹ c) - h (swap x y (σ⁻¹ c))) := by
    intro x y
    rw [redSum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [mul_swap_inv_apply]
  simp only [h1]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [half_sum_swap_one hw h, hpt]

lemma le_deckLap_redPairs (hw : ∀ x y, w x y = w y x) (hw0 : ∀ x y, 0 ≤ w x y)
    (hh : lapMatrix w *ᵥ h = g • h) (R : Finset V) (σ : Perm V) :
    2 * g * redPairs h R σ ≤ (deckLap w *ᵥ redPairs h R) σ := by
  have hpt : ∀ a, ∑ y, w a y * (h a - h y) = g * h a := fun a => by
    rw [← lapMatrix_mulVec, hh]; rfl
  rw [deckLap_mulVec]
  have h1 : ∀ x y, w x y * (redPairs h R σ - redPairs h R (σ * swap x y)) =
      ∑ c ∈ R, ∑ d ∈ R.erase c, w x y *
        (h (σ⁻¹ c) * h (σ⁻¹ d) - h (swap x y (σ⁻¹ c)) * h (swap x y (σ⁻¹ d))) := by
    intro x y
    simp only [redPairs, ← Finset.sum_sub_distrib, Finset.mul_sum, mul_swap_inv_apply]
  have h2 : (1 / 2) * ∑ x, ∑ y, w x y * (redPairs h R σ - redPairs h R (σ * swap x y)) =
      ∑ c ∈ R, ∑ d ∈ R.erase c, (1 / 2) * ∑ x, ∑ y, w x y *
        (h (σ⁻¹ c) * h (σ⁻¹ d) - h (swap x y (σ⁻¹ c)) * h (swap x y (σ⁻¹ d))) := by
    simp only [h1]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm, Finset.mul_sum]
  rw [h2, redPairs, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  have hcd : σ⁻¹ c ≠ σ⁻¹ d := fun h3 => (Finset.ne_of_mem_erase hd) ((σ⁻¹).injective h3).symm
  rw [half_sum_swap_two hw h hcd, hpt, hpt]
  have h4 := mul_nonneg (hw0 (σ⁻¹ c) (σ⁻¹ d)) (sq_nonneg (h (σ⁻¹ c) - h (σ⁻¹ d)))
  linarith

lemma sum_sq_red_le (habs : ∀ x, |h x| ≤ 1) (R : Finset V) (σ : Perm V) :
    ∑ c ∈ R, h (σ⁻¹ c) ^ 2 ≤ Fintype.card V := by
  calc ∑ c ∈ R, h (σ⁻¹ c) ^ 2 ≤ ∑ _c ∈ R, (1 : ℝ) := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (habs _)
    _ = R.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ R

/-- The mean of `φ` at time `t`. -/
lemma mean_redSum (hw : ∀ x y, w x y = w y x) (hh : lapMatrix w *ᵥ h = g • h) (R : Finset V) (t : ℝ)
    (σ : Perm V) : ∑ τ, deckLaw w t σ τ * redSum h R τ = Real.exp (-t * g) * redSum h R σ := by
  have h1 : (-t • deckLap w) *ᵥ redSum h R = (-t * g) • redSum h R := by
    rw [Matrix.smul_mulVec, deckLap_redSum hw hh, smul_smul]
  have h2 := congrFun (exp_mulVec_of_eig h1) σ
  simp only [deckLaw_eq]
  exact h2

/-- The second moment of `φ` at time `t`. -/
lemma second_moment_redSum (hw : ∀ x y, w x y = w y x) (hw0 : ∀ x y, 0 ≤ w x y)
    (hh : lapMatrix w *ᵥ h = g • h) (habs : ∀ x, |h x| ≤ 1) (R : Finset V) {t : ℝ} (ht : 0 ≤ t)
    (σ : Perm V) :
    ∑ τ, deckLaw w t σ τ * redSum h R τ ^ 2 ≤
      (Real.exp (-t * g) * redSum h R σ) ^ 2 + Fintype.card V := by
  -- the pairs
  have h1 : ∑ τ, deckLaw w t σ τ * redPairs h R τ ≤ Real.exp (-t * g) ^ 2 * redPairs h R σ := by
    have h2 := exp_mulVec_le (A := -t • deckLap w + (2 * g * t) • (1 : Matrix (Perm V) (Perm V) ℝ))
      (D := redPairs h R) (fun σ τ hστ => ?_) (fun τ => ?_) σ
    · have h3 : ∑ τ, deckLaw w t σ τ * redPairs h R τ =
          Real.exp (-(2 * g * t)) * (NormedSpace.exp (-t • deckLap w +
            (2 * g * t) • (1 : Matrix (Perm V) (Perm V) ℝ)) *ᵥ redPairs h R) σ := by
        have h4 : ∑ τ, deckLaw w t σ τ * redPairs h R τ =
            (NormedSpace.exp (-t • deckLap w) *ᵥ redPairs h R) σ := by
          simp only [deckLaw_eq]; rfl
        rw [h4, exp_eq_smul_exp_add (-t • deckLap w) (2 * g * t), Matrix.smul_mulVec, Pi.smul_apply,
          smul_eq_mul]
      have h5 : Real.exp (-(2 * g * t)) = Real.exp (-t * g) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [h3, h5]
      exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    · rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_ne hστ, smul_zero,
        add_zero, smul_eq_mul]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 ht) (deckLap_offDiag hw0 hστ)
    · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, one_mulVec, Pi.add_apply,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      have h3 := mul_le_mul_of_nonneg_left (le_deckLap_redPairs hw hw0 hh R τ) ht
      linarith
  -- the squares of single terms
  have h2 : ∑ τ, deckLaw w t σ τ * ∑ c ∈ R, h (τ⁻¹ c) ^ 2 ≤ Fintype.card V := by
    calc ∑ τ, deckLaw w t σ τ * ∑ c ∈ R, h (τ⁻¹ c) ^ 2
        ≤ ∑ τ, deckLaw w t σ τ * Fintype.card V :=
          Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (sum_sq_red_le habs R τ)
            (deckLaw_nonneg hw0 ht σ τ)
      _ = Fintype.card V := by rw [← Finset.sum_mul, sum_deckLaw, one_mul]
  have h3 : redPairs h R σ ≤ redSum h R σ ^ 2 := by
    rw [redPairs_eq]
    have h4 : 0 ≤ ∑ c ∈ R, h (σ⁻¹ c) ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
    linarith
  have h4 : ∑ τ, deckLaw w t σ τ * redSum h R τ ^ 2 =
      ∑ τ, deckLaw w t σ τ * redPairs h R τ + ∑ τ, deckLaw w t σ τ * ∑ c ∈ R, h (τ⁻¹ c) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun τ _ => by rw [redPairs_eq]; ring
  rw [h4, mul_pow]
  have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (Real.exp (-t * g)))
  linarith

/-- The second moment of `φ` for a uniformly random deck. -/
lemma second_moment_uniform (hw : ∀ x y, w x y = w y x) (hw0 : ∀ x y, 0 ≤ w x y)
    (hh : lapMatrix w *ᵥ h = g • h) (hg : 0 < g) (habs : ∀ x, |h x| ≤ 1) (R : Finset V) :
    ∑ τ : Perm V, (1 : ℝ) / (Fintype.card V).factorial * redSum h R τ ^ 2 ≤ Fintype.card V := by
  have h1 : ∑ τ, (deckLap w *ᵥ redPairs h R) τ = 0 := by
    have h2 := dotProduct_mulVec_comm (deckLap_isSymm w) (fun _ => (1 : ℝ)) (redPairs h R)
    have h3 : deckLap w *ᵥ (fun _ => (1 : ℝ)) = 0 := by
      ext τ; rw [deckLap_mulVec]; simp
    rw [h3, zero_dotProduct] at h2
    simpa [dotProduct] using h2.symm
  have h2 : ∑ τ, redPairs h R τ ≤ 0 := by
    have h3 := Finset.sum_le_sum fun τ (_ : τ ∈ (Finset.univ : Finset (Perm V))) =>
      le_deckLap_redPairs hw hw0 hh R τ
    rw [h1, ← Finset.mul_sum] at h3
    by_contra h4
    push Not at h4
    have h5 : 0 < 2 * g * ∑ τ, redPairs h R τ := by positivity
    linarith
  set c : ℝ := (1 : ℝ) / (Fintype.card V).factorial with hc
  have hc0 : 0 ≤ c := by positivity
  have h3 : ∑ τ : Perm V, c * redSum h R τ ^ 2 =
      c * ∑ τ, redPairs h R τ + ∑ τ : Perm V, c * ∑ d ∈ R, h (τ⁻¹ d) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun τ _ => by rw [redPairs_eq]; ring
  have h4 : ∑ τ : Perm V, c * ∑ d ∈ R, h (τ⁻¹ d) ^ 2 ≤ Fintype.card V := by
    calc ∑ τ : Perm V, c * ∑ d ∈ R, h (τ⁻¹ d) ^ 2 ≤ ∑ _τ : Perm V, c * Fintype.card V :=
          Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (sum_sq_red_le habs R τ) hc0
      _ = Fintype.card V := by rw [← Finset.sum_mul, hc, sum_uniform, one_mul]
  have h5 := mul_nonneg hc0 (neg_nonneg.2 h2)
  rw [h3]
  linarith

/-! ### The lower bound -/

/-- **The lower bound.** While the mean of `φ` is at least `m`, the distance is at least `1 - 8 N / m ^ 2`. -/
theorem le_deckDistance_of_eigenfunction (hw : ∀ x y, w x y = w y x) (hw0 : ∀ x y, 0 ≤ w x y)
    (hh : lapMatrix w *ᵥ h = g • h) (hg : 0 < g) (habs : ∀ x, |h x| ≤ 1) {t m : ℝ} (ht : 0 ≤ t)
    (hm0 : 0 < m) (hm : m ≤ Real.exp (-t * g) * ∑ x ∈ Finset.univ.filter fun x => 0 < h x, h x)
    (σ : Perm V) : 1 - 8 * Fintype.card V / m ^ 2 ≤ deckDistance w t σ := by
  classical
  -- the red cards
  set R : Finset V := Finset.univ.filter fun c => 0 < h (σ⁻¹ c) with hR
  have hstart : redSum h R σ = ∑ x ∈ Finset.univ.filter fun x => 0 < h x, h x := by
    rw [redSum, hR, Finset.sum_filter, Finset.sum_filter]
    exact Fintype.sum_equiv σ⁻¹ _ _ fun c => rfl
  set M : ℝ := Real.exp (-t * g) * redSum h R σ with hM
  have hmM : m ≤ M := by rw [hM, hstart]; exact hm
  have hM0 : 0 < M := hm0.trans_le hmM
  set N : ℝ := (Fintype.card V : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hmean := mean_redSum hw hh R t σ
  have hsecond := second_moment_redSum hw hw0 hh habs R ht σ
  have hunif := second_moment_uniform hw hw0 hh hg habs R
  rw [← hM] at hmean hsecond
  rw [← hN] at hsecond hunif
  -- the event that `φ` is larger than half of its mean
  set E : Finset (Perm V) := Finset.univ.filter fun τ => M / 2 < redSum h R τ with hE
  have hM2 : 0 < M ^ 2 := by positivity
  have hvar : ∑ τ, deckLaw w t σ τ * (redSum h R τ - M) ^ 2 ≤ N := by
    have h1 : ∑ τ, deckLaw w t σ τ * (redSum h R τ - M) ^ 2 =
        ∑ τ, deckLaw w t σ τ * redSum h R τ ^ 2 - 2 * M * ∑ τ, deckLaw w t σ τ * redSum h R τ +
          M ^ 2 * ∑ τ, deckLaw w t σ τ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun τ _ => by ring
    rw [h1, hmean, sum_deckLaw]
    linarith
  have hout : ∑ τ ∈ Eᶜ, deckLaw w t σ τ ≤ 4 * N / M ^ 2 := by
    rw [le_div_iff₀ hM2, Finset.sum_mul]
    calc ∑ τ ∈ Eᶜ, deckLaw w t σ τ * M ^ 2
        ≤ ∑ τ ∈ Eᶜ, 4 * (deckLaw w t σ τ * (redSum h R τ - M) ^ 2) := by
          refine Finset.sum_le_sum fun τ hτ => ?_
          have h1 : redSum h R τ ≤ M / 2 := by
            by_contra h2
            push Not at h2
            exact (Finset.mem_compl.1 hτ) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩)
          have h2 : M ^ 2 ≤ 4 * (redSum h R τ - M) ^ 2 := by nlinarith
          have h3 := mul_le_mul_of_nonneg_left h2 (deckLaw_nonneg hw0 ht σ τ)
          linarith
      _ ≤ ∑ τ, 4 * (deckLaw w t σ τ * (redSum h R τ - M) ^ 2) :=
          Finset.sum_le_univ_sum_of_nonneg fun τ =>
            mul_nonneg (by norm_num) (mul_nonneg (deckLaw_nonneg hw0 ht σ τ) (sq_nonneg _))
      _ ≤ 4 * N := by rw [← Finset.mul_sum]; linarith
  have hin : ∑ _τ ∈ E, (1 : ℝ) / (Fintype.card V).factorial ≤ 4 * N / M ^ 2 := by
    have hc0 : (0 : ℝ) ≤ 1 / (Fintype.card V).factorial := by positivity
    rw [le_div_iff₀ hM2, Finset.sum_mul]
    calc ∑ _τ ∈ E, (1 : ℝ) / (Fintype.card V).factorial * M ^ 2
        ≤ ∑ τ ∈ E, 4 * ((1 : ℝ) / (Fintype.card V).factorial * redSum h R τ ^ 2) := by
          refine Finset.sum_le_sum fun τ hτ => ?_
          have h1 : M / 2 < redSum h R τ := (Finset.mem_filter.1 hτ).2
          have h2 : M ^ 2 ≤ 4 * redSum h R τ ^ 2 := by nlinarith
          have h3 := mul_le_mul_of_nonneg_left h2 hc0
          linarith
      _ ≤ ∑ τ : Perm V, 4 * ((1 : ℝ) / (Fintype.card V).factorial * redSum h R τ ^ 2) :=
          Finset.sum_le_univ_sum_of_nonneg fun τ =>
            mul_nonneg (by norm_num) (mul_nonneg hc0 (sq_nonneg _))
      _ ≤ 4 * N := by rw [← Finset.mul_sum]; linarith
  have hsplit := Finset.sum_add_sum_compl E fun τ => deckLaw w t σ τ
  rw [sum_deckLaw] at hsplit
  have hfin := le_deckDistance w t σ E
  have h8 : 8 * N / M ^ 2 ≤ 8 * N / m ^ 2 := by gcongr
  have h9 : 8 * N / M ^ 2 = 4 * N / M ^ 2 + 4 * N / M ^ 2 := by ring
  linarith

end

end GroupApproximation.FullDeck
