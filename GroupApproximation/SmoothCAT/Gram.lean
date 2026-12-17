import GroupApproximation.SmoothCAT.MetricParts

/-!
# Gram matrices

* `gramForm` is bilinear, and symmetric if the matrix is; `abs_gramForm_le_one` is the inequality of
  Cauchy and Schwarz for vectors of length 1.
* `gramForm_threeValues`: the form of a matrix with three values, in terms of sums.
* `gramForm_linkGram_pos`: the matrix `linkGram z` is positive definite for every `z`, on all vectors.
  So `isGram_linkGram`: each complex becomes a complex of spherical simplices.
-/

namespace SmoothCAT

section Bilinear

variable {U : Type*} [Fintype U] {G : Matrix U U ℝ}

theorem gramForm_add_left (x y w : U → ℝ) :
    gramForm G (x + y) w = gramForm G x w + gramForm G y w := by
  unfold gramForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Pi.add_apply]
  ring

theorem gramForm_smul_left (t : ℝ) (x w : U → ℝ) :
    gramForm G (t • x) w = t * gramForm G x w := by
  unfold gramForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  ring

theorem gramForm_comm (h : ∀ a b, G a b = G b a) (x y : U → ℝ) :
    gramForm G x y = gramForm G y x := by
  unfold gramForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [h b a]
  ring

theorem gramForm_add_right (x y w : U → ℝ) :
    gramForm G w (x + y) = gramForm G w x + gramForm G w y := by
  unfold gramForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Pi.add_apply]
  ring

theorem gramForm_smul_right (t : ℝ) (x w : U → ℝ) :
    gramForm G w (t • x) = t * gramForm G w x := by
  unfold gramForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  ring

theorem gramForm_zero_left (w : U → ℝ) : gramForm G 0 w = 0 := by
  have k := gramForm_smul_left (G := G) 0 0 w
  rwa [zero_smul, zero_mul] at k

theorem gramForm_zero_right (w : U → ℝ) : gramForm G w 0 = 0 := by
  have k := gramForm_smul_right (G := G) 0 0 w
  rwa [zero_smul, zero_mul] at k

/-- The inequality of Cauchy and Schwarz for two vectors of length 1. -/
theorem abs_gramForm_le_one (hs : ∀ a b, G a b = G b a) {x y : U → ℝ} (hx : gramForm G x x = 1)
    (hy : gramForm G y y = 1) (h1 : 0 ≤ gramForm G (x + y) (x + y))
    (h2 : 0 ≤ gramForm G (x + (-1 : ℝ) • y) (x + (-1 : ℝ) • y)) : |gramForm G x y| ≤ 1 := by
  have c := gramForm_comm hs y x
  rw [gramForm_add_left, gramForm_add_right, gramForm_add_right, hx, hy, c] at h1
  rw [gramForm_add_left, gramForm_add_right, gramForm_add_right, gramForm_smul_left,
    gramForm_smul_left, gramForm_smul_right, gramForm_smul_right, hx, hy, c] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Bilinear

/-! ### Matrices with three values -/

section ThreeValues

theorem sum_sum_ite {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (x y : ι → ℝ) :
    ∑ a, ∑ b, x a * (if a = b then 1 else p) * y b =
      (1 - p) * ∑ a, x a * y a + p * ((∑ a, x a) * ∑ b, y b) := by
  have e : ∀ a b, x a * (if a = b then 1 else p) * y b =
      p * (x a * y b) + if a = b then (1 - p) * (x a * y b) else 0 := by
    intro a b
    split_ifs <;> ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

theorem gramForm_threeValues (p q r : ℝ) (x y : V ⊕ W → ℝ) :
    gramForm (threeValues p q r) x y =
      (1 - p) * ∑ a, x (Sum.inl a) * y (Sum.inl a) +
        p * ((∑ a, x (Sum.inl a)) * ∑ a, y (Sum.inl a)) +
      ((1 - r) * ∑ j, x (Sum.inr j) * y (Sum.inr j) +
        r * ((∑ j, x (Sum.inr j)) * ∑ j, y (Sum.inr j))) +
      q * ((∑ a, x (Sum.inl a)) * ∑ j, y (Sum.inr j) +
        (∑ j, x (Sum.inr j)) * ∑ a, y (Sum.inl a)) := by
  have t1 : ∀ a b : V, threeValues (W := W) p q r (Sum.inl a) (Sum.inl b) =
      if a = b then 1 else p := fun a b => by simp [threeValues]
  have t2 : ∀ a b : W, threeValues (V := V) p q r (Sum.inr a) (Sum.inr b) =
      if a = b then 1 else r := fun a b => by simp [threeValues]
  have t3 : ∀ (a : V) (b : W), threeValues p q r (Sum.inl a) (Sum.inr b) = q := fun a b => by
    simp [threeValues]
  have t4 : ∀ (a : W) (b : V), threeValues p q r (Sum.inr a) (Sum.inl b) = q := fun a b => by
    simp [threeValues]
  have s3 : ∑ a : V, ∑ b : W, x (Sum.inl a) * q * y (Sum.inr b) =
      q * ((∑ a, x (Sum.inl a)) * ∑ j, y (Sum.inr j)) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have s4 : ∑ a : W, ∑ b : V, x (Sum.inr a) * q * y (Sum.inl b) =
      q * ((∑ j, x (Sum.inr j)) * ∑ a, y (Sum.inl a)) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  unfold gramForm
  simp only [Fintype.sum_sum_type, t1, t2, t3, t4, Finset.sum_add_distrib]
  rw [sum_sum_ite, sum_sum_ite, s3, s4]
  ring

/-- A lower bound for the form of `linkGram z`. -/
theorem le_gramForm_linkGram (z : ℝ) (x : V ⊕ W → ℝ) :
    (∑ a, x (Sum.inl a) * x (Sum.inl a)) / (Real.cosh z + 1) +
      (∑ j, x (Sum.inr j) * x (Sum.inr j)) / Real.cosh z ^ 2 ≤ gramForm (linkGram z) x x := by
  obtain ⟨C, hC⟩ : ∃ C, C = Real.cosh z := ⟨_, rfl⟩
  have C1 : 1 ≤ C := by
    rw [hC]
    exact Real.one_le_cosh z
  have C0 : 0 < C := by linarith
  have hS : Real.sinh z ^ 2 = C ^ 2 - 1 := by
    rw [hC]
    exact Real.sinh_sq z
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ a, x (Sum.inl a) * x (Sum.inl a) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ j, x (Sum.inr j) * x (Sum.inr j) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ a, x (Sum.inl a) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = ∑ j, x (Sum.inr j) := ⟨_, rfl⟩
  unfold linkGram
  rw [gramForm_threeValues, ← hA, ← hB, ← hs, ← ht, ← hC, hS]
  have e : (1 - C / (C + 1)) * A + C / (C + 1) * (s * s) +
      ((1 - (C ^ 2 - 1) / C ^ 2) * B + (C ^ 2 - 1) / C ^ 2 * (t * t)) +
        (C - 1) / C * (s * t + t * s) =
      A / (C + 1) + B / C ^ 2 +
        ((C ^ 2 * s + (C ^ 2 - 1) * t) ^ 2 + (C ^ 2 - 1) * (C + 1) * t ^ 2) /
          (C ^ 3 * (C + 1)) := by
    have c1 : C + 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [e]
  refine le_add_of_nonneg_right ?_
  have c2 : 0 ≤ C ^ 2 - 1 := by nlinarith
  have c3 : 0 ≤ C + 1 := by linarith
  exact div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg c2 c3) (sq_nonneg _)))
    (mul_nonneg (pow_nonneg C0.le 3) c3)

/-- `linkGram z` is positive definite. -/
theorem gramForm_linkGram_pos (z : ℝ) {x : V ⊕ W → ℝ} (hx : x ≠ 0) :
    0 < gramForm (linkGram z) x x := by
  have C0 := Real.cosh_pos z
  have k := le_gramForm_linkGram z x
  have A0 : 0 ≤ (∑ a, x (Sum.inl a) * x (Sum.inl a)) / (Real.cosh z + 1) :=
    div_nonneg (Finset.sum_nonneg fun a _ => mul_self_nonneg _) (by linarith)
  have B0 : 0 ≤ (∑ j, x (Sum.inr j) * x (Sum.inr j)) / Real.cosh z ^ 2 :=
    div_nonneg (Finset.sum_nonneg fun a _ => mul_self_nonneg _) (pow_pos C0 2).le
  by_contra hn
  push Not at hn
  have a0 : ∑ a, x (Sum.inl a) * x (Sum.inl a) = 0 := by
    have e : (∑ a, x (Sum.inl a) * x (Sum.inl a)) / (Real.cosh z + 1) = 0 := by linarith
    exact (div_eq_zero_iff.1 e).resolve_right (by linarith)
  have b0 : ∑ j, x (Sum.inr j) * x (Sum.inr j) = 0 := by
    have e : (∑ j, x (Sum.inr j) * x (Sum.inr j)) / Real.cosh z ^ 2 = 0 := by linarith
    exact (div_eq_zero_iff.1 e).resolve_right (pow_pos C0 2).ne'
  apply hx
  funext i
  rcases i with i | i
  · exact mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_self_nonneg _).1 a0 i (Finset.mem_univ i))
  · exact mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_self_nonneg _).1 b0 i (Finset.mem_univ i))

/-- The coordinates of the vectors of length 1 are bounded. -/
theorem coord_le_of_gramForm_eq_one (z : ℝ) {x : V ⊕ W → ℝ} (h : gramForm (linkGram z) x x = 1)
    (i : V ⊕ W) : x i ≤ Real.cosh z + 1 := by
  have C1 := Real.one_le_cosh z
  have k := le_gramForm_linkGram z x
  rw [h] at k
  have A0 : 0 ≤ ∑ a, x (Sum.inl a) * x (Sum.inl a) := Finset.sum_nonneg fun a _ => mul_self_nonneg _
  have B0 : 0 ≤ ∑ j, x (Sum.inr j) * x (Sum.inr j) := Finset.sum_nonneg fun a _ => mul_self_nonneg _
  have A1 := div_nonneg A0 (by linarith : 0 ≤ Real.cosh z + 1)
  have B1 := div_nonneg B0 (by positivity : 0 ≤ Real.cosh z ^ 2)
  have sq : x i * x i ≤ (Real.cosh z + 1) ^ 2 := by
    rcases i with i | i
    · have m : x (Sum.inl i) * x (Sum.inl i) ≤ ∑ a, x (Sum.inl a) * x (Sum.inl a) :=
        Finset.single_le_sum (f := fun a => x (Sum.inl a) * x (Sum.inl a))
          (fun b _ => mul_self_nonneg _) (Finset.mem_univ i)
      have q := (div_le_iff₀ (by linarith : 0 < Real.cosh z + 1)).1
        (by linarith : (∑ a, x (Sum.inl a) * x (Sum.inl a)) / (Real.cosh z + 1) ≤ 1)
      nlinarith
    · have m : x (Sum.inr i) * x (Sum.inr i) ≤ ∑ a, x (Sum.inr a) * x (Sum.inr a) :=
        Finset.single_le_sum (f := fun a => x (Sum.inr a) * x (Sum.inr a))
          (fun b _ => mul_self_nonneg _) (Finset.mem_univ i)
      have q := (div_le_iff₀ (by positivity : 0 < Real.cosh z ^ 2)).1
        (by linarith : (∑ j, x (Sum.inr j) * x (Sum.inr j)) / Real.cosh z ^ 2 ≤ 1)
      nlinarith
  rw [← pow_two] at sq
  exact (abs_le_of_sq_le_sq' sq (by linarith)).2

theorem gramForm_linkGram_nonneg (z : ℝ) (x : V ⊕ W → ℝ) : 0 ≤ gramForm (linkGram z) x x := by
  by_cases h : x = 0
  · rw [h, gramForm_zero_left]
  · exact (gramForm_linkGram_pos z h).le

theorem isGram_linkGram (z : ℝ) (L : Cx (V ⊕ W)) : IsGram L (linkGram z) :=
  ⟨threeValues_symm _ _ _, fun _ _ _ _ h => gramForm_linkGram_pos z h⟩

theorem abs_gramForm_linkGram_le (z : ℝ) {x y : V ⊕ W → ℝ}
    (hx : gramForm (linkGram z) x x = 1) (hy : gramForm (linkGram z) y y = 1) :
    |gramForm (linkGram z) x y| ≤ 1 :=
  abs_gramForm_le_one (threeValues_symm _ _ _) hx hy (gramForm_linkGram_nonneg z _)
    (gramForm_linkGram_nonneg z _)

end ThreeValues

end SmoothCAT
