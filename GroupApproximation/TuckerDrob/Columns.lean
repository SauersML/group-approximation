import Mathlib

/-!
# An isoperimetric inequality in `SL₂(ℤ)`, read off from the columns of a matrix

Let `a = U 1 = (1 2; 0 1)` and `b = V 1 = (1 0; 2 1)`. For every function `f ≥ 0` on `SL₂(ℤ)` with
finite support,

`∑ f x ≤ ∑ max 0 (f (x a) - f x) + ∑ max 0 (f (x b) - f x)`.

The reason: let `u, v` be the columns of `x`, and let `|·|` be the Euclidean length. Then `x * U k`
has the columns `u, v + 2 k u`. If `|v| ≤ |u|`, then `|⟨u, v⟩| < |u|²`, and so `x` is the only
element of its coset `x ⟨a⟩` with this property (`eq_zero_of_mul_U`). Going down from `x` along
`x a⁻¹, x a⁻², …` the function `f` falls from `f x` to `0`, and different elements `x` use different
steps. The elements with `|u| ≤ |v|` do the same with `b`.

The inequality is stated in `exists_finset` for functions on a finite quotient of `SL₂(ℤ)` that are
supported on the image of a small set, since this is how it is used.
-/

set_option autoImplicit false

namespace GroupApproximation.TuckerDrob

open scoped MatrixGroups

/-- The matrix `(1 2k; 0 1)`. -/
def U (k : ℤ) : SL(2, ℤ) := ⟨!![1, 2 * k; 0, 1], by rw [Matrix.det_fin_two_of]; ring⟩

/-- The matrix `(1 0; 2k 1)`. -/
def V (k : ℤ) : SL(2, ℤ) := ⟨!![1, 0; 2 * k, 1], by rw [Matrix.det_fin_two_of]; ring⟩

theorem mul_U_zero (x : SL(2, ℤ)) (k : ℤ) (i : Fin 2) : (x * U k).1 i 0 = x.1 i 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  change x.1 i 0 * 1 + x.1 i 1 * 0 = x.1 i 0
  ring

theorem mul_U_one (x : SL(2, ℤ)) (k : ℤ) (i : Fin 2) :
    (x * U k).1 i 1 = x.1 i 1 + 2 * k * x.1 i 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  change x.1 i 0 * (2 * k) + x.1 i 1 * 1 = x.1 i 1 + 2 * k * x.1 i 0
  ring

theorem mul_V_zero (x : SL(2, ℤ)) (k : ℤ) (i : Fin 2) :
    (x * V k).1 i 0 = x.1 i 0 + 2 * k * x.1 i 1 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  change x.1 i 0 * 1 + x.1 i 1 * (2 * k) = x.1 i 0 + 2 * k * x.1 i 1
  ring

theorem mul_V_one (x : SL(2, ℤ)) (k : ℤ) (i : Fin 2) : (x * V k).1 i 1 = x.1 i 1 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  change x.1 i 0 * 0 + x.1 i 1 * 1 = x.1 i 1
  ring

theorem ext_columns {x y : SL(2, ℤ)} (h0 : ∀ i, x.1 i 0 = y.1 i 0) (h1 : ∀ i, x.1 i 1 = y.1 i 1) :
    x = y := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  have h : ∀ j, x.1 i j = y.1 i j := Fin.forall_fin_two.mpr ⟨h0 i, h1 i⟩
  exact h j

theorem U_mul (k l : ℤ) : U k * U l = U (k + l) := by
  refine ext_columns (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [mul_U_zero]
    rfl
  · rw [mul_U_zero]
    rfl
  · rw [mul_U_one]
    change 2 * k + 2 * l * 1 = 2 * (k + l)
    ring
  · rw [mul_U_one]
    change 1 + 2 * l * 0 = (1 : ℤ)
    ring

theorem V_mul (k l : ℤ) : V k * V l = V (k + l) := by
  refine ext_columns (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [mul_V_zero]
    change 1 + 2 * l * 0 = (1 : ℤ)
    ring
  · rw [mul_V_zero]
    change 2 * k + 2 * l * 1 = 2 * (k + l)
    ring
  · rw [mul_V_one]
    rfl
  · rw [mul_V_one]
    rfl

theorem U_injective : Function.Injective U := by
  intro k l h
  have h1 : 2 * k = 2 * l := congrArg (fun x : SL(2, ℤ) => x.1 0 1) h
  omega

theorem V_injective : Function.Injective V := by
  intro k l h
  have h1 : 2 * k = 2 * l := congrArg (fun x : SL(2, ℤ) => x.1 1 0) h
  omega

/-! ### Short columns -/

/-- The squared length of the column `c`. -/
def len (x : SL(2, ℤ)) (c : Fin 2) : ℤ := x.1 0 c ^ 2 + x.1 1 c ^ 2

/-- The inner product of two integral vectors with determinant `1` is smaller than the squared
length of the longer one. -/
theorem inner_lt {p q r s : ℤ} (hdet : p * s - r * q = 1) (h : r ^ 2 + s ^ 2 ≤ p ^ 2 + q ^ 2) :
    |p * r + q * s| < p ^ 2 + q ^ 2 := by
  refine abs_lt_of_sq_lt_sq ?_ (by positivity)
  have h1 : (p * r + q * s) ^ 2 + (p * s - r * q) ^ 2 = (p ^ 2 + q ^ 2) * (r ^ 2 + s ^ 2) := by
    ring
  rw [hdet] at h1
  have h2 : (p ^ 2 + q ^ 2) * (r ^ 2 + s ^ 2) ≤ (p ^ 2 + q ^ 2) * (p ^ 2 + q ^ 2) :=
    mul_le_mul_of_nonneg_left h (by positivity)
  nlinarith

/-- If the column `v` is not longer than `u`, and `v + 2 k u` is not longer than `u` either, then
`k = 0`. -/
theorem eq_zero_of_columns {p q r s k : ℤ} (hdet : p * s - r * q = 1)
    (h : r ^ 2 + s ^ 2 ≤ p ^ 2 + q ^ 2)
    (h' : (r + 2 * k * p) ^ 2 + (s + 2 * k * q) ^ 2 ≤ p ^ 2 + q ^ 2) : k = 0 := by
  have hdet' : p * (s + 2 * k * q) - (r + 2 * k * p) * q = 1 := by
    rw [← hdet]
    ring
  have h1 := abs_lt.mp (inner_lt hdet h)
  have h2 := abs_lt.mp (inner_lt hdet' h')
  have h3 : p * (r + 2 * k * p) + q * (s + 2 * k * q)
      = p * r + q * s + 2 * (k * (p ^ 2 + q ^ 2)) := by ring
  rw [h3] at h2
  have hn : 0 ≤ p ^ 2 + q ^ 2 := by positivity
  rcases lt_trichotomy k 0 with hk | hk | hk
  · have h4 : k * (p ^ 2 + q ^ 2) ≤ -1 * (p ^ 2 + q ^ 2) :=
      mul_le_mul_of_nonneg_right (by omega) hn
    linarith [h1.2, h2.1]
  · exact hk
  · have h4 : 1 * (p ^ 2 + q ^ 2) ≤ k * (p ^ 2 + q ^ 2) :=
      mul_le_mul_of_nonneg_right (by omega) hn
    linarith [h1.1, h2.2]

theorem det_eq (x : SL(2, ℤ)) : x.1 0 0 * x.1 1 1 - x.1 0 1 * x.1 1 0 = 1 :=
  (Matrix.det_fin_two x.1).symm.trans x.2

theorem eq_zero_of_mul_U {x : SL(2, ℤ)} {k : ℤ} (h : len x 1 ≤ len x 0)
    (h' : len (x * U k) 1 ≤ len (x * U k) 0) : k = 0 := by
  unfold len at h h'
  rw [mul_U_zero, mul_U_zero, mul_U_one, mul_U_one] at h'
  exact eq_zero_of_columns (det_eq x) h h'

theorem eq_zero_of_mul_V {x : SL(2, ℤ)} {k : ℤ} (h : len x 0 ≤ len x 1)
    (h' : len (x * V k) 0 ≤ len (x * V k) 1) : k = 0 := by
  unfold len at h h'
  rw [mul_V_zero, mul_V_zero, mul_V_one, mul_V_one] at h'
  have hdet : -x.1 0 1 * x.1 1 0 - x.1 0 0 * -x.1 1 1 = 1 := by
    linear_combination det_eq x
  have h1 : x.1 0 0 ^ 2 + x.1 1 0 ^ 2 ≤ (-x.1 0 1) ^ 2 + (-x.1 1 1) ^ 2 := by
    rw [neg_sq, neg_sq]
    exact h
  have h2 : (x.1 0 0 + 2 * (-k) * -x.1 0 1) ^ 2 + (x.1 1 0 + 2 * (-k) * -x.1 1 1) ^ 2
      ≤ (-x.1 0 1) ^ 2 + (-x.1 1 1) ^ 2 := by
    have h3 : (x.1 0 0 + 2 * (-k) * -x.1 0 1) ^ 2 + (x.1 1 0 + 2 * (-k) * -x.1 1 1) ^ 2
        = (x.1 0 0 + 2 * k * x.1 0 1) ^ 2 + (x.1 1 0 + 2 * k * x.1 1 1) ^ 2 := by ring
    rw [h3, neg_sq, neg_sq]
    exact h'
  have h4 := eq_zero_of_columns hdet h1 h2
  omega

/-! ### Going down along a coset -/

section Descent

variable {Γ G : Type*} [Group Γ] [Group G] [Fintype G]

/-- Let `T` be a one-parameter family, and let `E` be a finite set that meets each coset of `T` in
at most one element. If `f` vanishes at the ends `x * T (-J)` of the paths that start in `E`, then
the sum of `f` over `E` is at most the sum of all increments of `f` in the direction `T 1`. -/
theorem descent (π : Γ →* G) (T : ℤ → Γ) (hT : ∀ k l, T k * T l = T (k + l)) (E : Finset Γ)
    (hE : ∀ x ∈ E, ∀ k, x * T k ∈ E → k = 0) (J : ℕ) (D : Set Γ)
    (hD : ∀ x ∈ E, ∀ j ≤ J, x * T (-(j : ℤ)) ∈ D) (hinj : Set.InjOn π D) (f : G → ℝ)
    (hJ : ∀ x ∈ E, f (π (x * T (-(J : ℤ)))) = 0) :
    ∑ x ∈ E, f (π x) ≤ ∑ v, max 0 (f (v * π (T 1)) - f v) := by
  classical
  have hT0 : T 0 = 1 := by
    have h := hT 0 0
    rw [add_zero] at h
    exact mul_eq_left.mp h
  have hstep : ∀ x ∈ E, f (π x) ≤ ∑ j ∈ Finset.range J,
      max 0 (f (π (x * T (-((j : ℤ) + 1))) * π (T 1)) - f (π (x * T (-((j : ℤ) + 1))))) := by
    intro x hx
    have h := Finset.sum_range_sub' (fun j : ℕ => f (π (x * T (-(j : ℤ))))) J
    have h0 : f (π (x * T (-((0 : ℕ) : ℤ)))) = f (π x) := by
      rw [Nat.cast_zero, neg_zero, hT0, mul_one]
    rw [h0, hJ x hx, sub_zero] at h
    rw [← h]
    refine Finset.sum_le_sum fun j _ => ?_
    have e1 : -((j : ℤ) + 1) + 1 = -(j : ℤ) := by ring
    have e2 : π (x * T (-((j : ℤ) + 1))) * π (T 1) = π (x * T (-(j : ℤ))) := by
      rw [← map_mul, mul_assoc, hT, e1]
    rw [e2, Nat.cast_add, Nat.cast_one]
    exact le_max_right _ _
  have hφ : Set.InjOn (fun p : Γ × ℕ => π (p.1 * T (-((p.2 : ℤ) + 1))))
      ((E ×ˢ Finset.range J : Finset (Γ × ℕ)) : Set (Γ × ℕ)) := by
    rintro ⟨x, j⟩ hp ⟨y, l⟩ hq hxy
    obtain ⟨hx, hj⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
    obtain ⟨hy, hl⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hq)
    have hmem : ∀ z ∈ E, ∀ i ∈ Finset.range J, z * T (-((i : ℤ) + 1)) ∈ D := by
      intro z hz i hi
      have h := hD z hz (i + 1) (Finset.mem_range.mp hi)
      rw [Nat.cast_add, Nat.cast_one] at h
      exact h
    have h1 : x * T (-((j : ℤ) + 1)) = y * T (-((l : ℤ) + 1)) :=
      hinj (hmem x hx j hj) (hmem y hy l hl) hxy
    have h2 : x * T ((l : ℤ) - j) = y := by
      have e1 : (l : ℤ) - j = -((j : ℤ) + 1) + (l + 1) := by ring
      have e2 : -((l : ℤ) + 1) + (l + 1) = 0 := by ring
      rw [e1, ← hT, ← mul_assoc, h1, mul_assoc, hT, e2, hT0, mul_one]
    have h3 : (l : ℤ) - j = 0 := hE x hx _ (by rw [h2]; exact hy)
    have h4 : j = l := by omega
    rw [h3, hT0, mul_one] at h2
    rw [h2, h4]
  calc ∑ x ∈ E, f (π x)
      ≤ ∑ x ∈ E, ∑ j ∈ Finset.range J,
          max 0 (f (π (x * T (-((j : ℤ) + 1))) * π (T 1)) - f (π (x * T (-((j : ℤ) + 1))))) :=
        Finset.sum_le_sum hstep
    _ = ∑ p ∈ E ×ˢ Finset.range J, max 0 (f (π (p.1 * T (-((p.2 : ℤ) + 1))) * π (T 1))
          - f (π (p.1 * T (-((p.2 : ℤ) + 1))))) :=
        (Finset.sum_product E (Finset.range J) (fun p : Γ × ℕ =>
          max 0 (f (π (p.1 * T (-((p.2 : ℤ) + 1))) * π (T 1))
            - f (π (p.1 * T (-((p.2 : ℤ) + 1))))))).symm
    _ = ∑ v ∈ (E ×ˢ Finset.range J).image (fun p : Γ × ℕ => π (p.1 * T (-((p.2 : ℤ) + 1)))),
          max 0 (f (v * π (T 1)) - f v) :=
        (Finset.sum_image (f := fun v => max 0 (f (v * π (T 1)) - f v)) hφ).symm
    _ ≤ ∑ v, max 0 (f (v * π (T 1)) - f v) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => le_max_left _ _

end Descent

/-! ### The inequality -/

/-- For a finite set `E` in `SL₂(ℤ)` there is a finite set `D` with the following property. Let `π`
be a homomorphism to a finite group that is injective on `D`, and let `f` be a function that
vanishes outside `π E`. Then the sum of `f` is at most the sum of its increments in the two
directions `U 1` and `V 1`. -/
theorem exists_finset (E : Finset SL(2, ℤ)) :
    ∃ D : Finset SL(2, ℤ), ∀ (G : Type) [Group G] [Fintype G] (π : SL(2, ℤ) →* G),
      Set.InjOn π (D : Set SL(2, ℤ)) → ∀ f : G → ℝ, (∀ v, (∀ x ∈ E, v ≠ π x) → f v = 0) →
        ∑ v, f v ≤ ∑ v, max 0 (f (v * π (U 1)) - f v) + ∑ v, max 0 (f (v * π (V 1)) - f v) := by
  classical
  have hfin : ∀ T : ℤ → SL(2, ℤ), Function.Injective T → ∀ x : SL(2, ℤ),
      {J : ℕ | x * T (-(J : ℤ)) ∈ E}.Finite := by
    intro T hT x
    have hi : Function.Injective fun J : ℕ => x * T (-(J : ℤ)) := by
      intro J L h
      have h1 : -(J : ℤ) = -(L : ℤ) := hT (mul_left_cancel h)
      omega
    exact Set.Finite.preimage hi.injOn E.finite_toSet
  obtain ⟨J, hJ⟩ := Set.Finite.exists_notMem (Set.Finite.biUnion E.finite_toSet fun x _ =>
    (hfin U U_injective x).union (hfin V V_injective x))
  have hJU : ∀ x ∈ E, x * U (-(J : ℤ)) ∉ E := fun x hx h =>
    hJ (Set.mem_biUnion (Finset.mem_coe.mpr hx) (Or.inl h))
  have hJV : ∀ x ∈ E, x * V (-(J : ℤ)) ∉ E := fun x hx h =>
    hJ (Set.mem_biUnion (Finset.mem_coe.mpr hx) (Or.inr h))
  let D₁ : Finset SL(2, ℤ) :=
    (E ×ˢ Finset.range (J + 1)).image fun p => p.1 * U (-(p.2 : ℤ))
  let D₂ : Finset SL(2, ℤ) :=
    (E ×ˢ Finset.range (J + 1)).image fun p => p.1 * V (-(p.2 : ℤ))
  refine ⟨E ∪ (D₁ ∪ D₂), fun G _ _ π hinj f hf => ?_⟩
  have hED : ∀ x ∈ E, x ∈ ((E ∪ (D₁ ∪ D₂) : Finset SL(2, ℤ)) : Set SL(2, ℤ)) := fun x hx =>
    Finset.mem_coe.mpr (Finset.mem_union_left _ hx)
  have hUD : ∀ x ∈ E, ∀ j ≤ J,
      x * U (-(j : ℤ)) ∈ ((E ∪ (D₁ ∪ D₂) : Finset SL(2, ℤ)) : Set SL(2, ℤ)) := fun x hx j hj =>
    Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(x, j), Finset.mem_product.mpr
        ⟨hx, Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩, rfl⟩)))
  have hVD : ∀ x ∈ E, ∀ j ≤ J,
      x * V (-(j : ℤ)) ∈ ((E ∪ (D₁ ∪ D₂) : Finset SL(2, ℤ)) : Set SL(2, ℤ)) := fun x hx j hj =>
    Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(x, j), Finset.mem_product.mpr
        ⟨hx, Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩, rfl⟩)))
  have hzero : ∀ y ∈ ((E ∪ (D₁ ∪ D₂) : Finset SL(2, ℤ)) : Set SL(2, ℤ)), y ∉ E → f (π y) = 0 := by
    intro y hy hyE
    refine hf _ fun x hx h => hyE ?_
    rw [hinj hy (hED x hx) h]
    exact hx
  have hsum : ∑ v, f v = ∑ x ∈ E, f (π x) := by
    have h1 : ∑ v ∈ E.image π, f v = ∑ x ∈ E, f (π x) :=
      Finset.sum_image fun x hx y hy h => hinj (hED x hx) (hED y hy) h
    rw [← h1]
    refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hf v fun x hx h => hv ?_).symm
    rw [h]
    exact Finset.mem_image_of_mem π hx
  have hA : ∑ x ∈ E with len x 1 ≤ len x 0, f (π x) ≤ ∑ v, max 0 (f (v * π (U 1)) - f v) := by
    refine descent π U U_mul _ ?_ J _ (fun x hx => hUD x (Finset.mem_filter.mp hx).1) hinj f
      fun x hx => ?_
    · intro x hx k hk
      exact eq_zero_of_mul_U (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hk).2
    · have hxE := (Finset.mem_filter.mp hx).1
      exact hzero _ (hUD x hxE J le_rfl) (hJU x hxE)
  have hB : ∑ x ∈ E with ¬len x 1 ≤ len x 0, f (π x) ≤ ∑ v, max 0 (f (v * π (V 1)) - f v) := by
    refine descent π V V_mul _ ?_ J _ (fun x hx => hVD x (Finset.mem_filter.mp hx).1) hinj f
      fun x hx => ?_
    · intro x hx k hk
      exact eq_zero_of_mul_V (not_le.mp (Finset.mem_filter.mp hx).2).le
        (not_le.mp (Finset.mem_filter.mp hk).2).le
    · have hxE := (Finset.mem_filter.mp hx).1
      exact hzero _ (hVD x hxE J le_rfl) (hJV x hxE)
  rw [hsum, ← Finset.sum_filter_add_sum_filter_not E (fun x => len x 1 ≤ len x 0)
    (fun x => f (π x))]
  exact add_le_add hA hB

/-! ### Finite quotients -/

/-- The group `SL₂(ℤ)` has finite quotients that are injective on a given finite set. -/
theorem exists_finite_quotient (D : Finset SL(2, ℤ)) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (π : SL(2, ℤ) →* G),
      Set.InjOn π (D : Set SL(2, ℤ)) := by
  classical
  let N : ℕ := ∑ x ∈ D, ∑ y ∈ D, ∑ i : Fin 2, ∑ j : Fin 2, (y.1 i j - x.1 i j).natAbs
  have hN : ∀ x ∈ D, ∀ y ∈ D, ∀ i j, (y.1 i j - x.1 i j).natAbs ≤ N := by
    intro x hx y hy i j
    calc (y.1 i j - x.1 i j).natAbs
        ≤ ∑ j : Fin 2, (y.1 i j - x.1 i j).natAbs :=
          Finset.single_le_sum (f := fun j => (y.1 i j - x.1 i j).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, (y.1 i j - x.1 i j).natAbs :=
          Finset.single_le_sum (f := fun i => ∑ j : Fin 2, (y.1 i j - x.1 i j).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ ≤ ∑ y ∈ D, ∑ i : Fin 2, ∑ j : Fin 2, (y.1 i j - x.1 i j).natAbs :=
          Finset.single_le_sum
            (f := fun y : SL(2, ℤ) => ∑ i : Fin 2, ∑ j : Fin 2, (y.1 i j - x.1 i j).natAbs)
            (fun _ _ => Nat.zero_le _) hy
      _ ≤ N :=
          Finset.single_le_sum
            (f := fun x : SL(2, ℤ) => ∑ y ∈ D, ∑ i : Fin 2, ∑ j : Fin 2,
              (y.1 i j - x.1 i j).natAbs)
            (fun _ _ => Nat.zero_le _) hx
  refine ⟨SL(2, ZMod (N + 1)), inferInstance, inferInstance,
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (N + 1))), fun x hx y hy h => ?_⟩
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  have h1 : ((x.1 i j : ℤ) : ZMod (N + 1)) = ((y.1 i j : ℤ) : ZMod (N + 1)) :=
    congrArg (fun z : SL(2, ZMod (N + 1)) => z.1 i j) h
  have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1
  have h3 : |y.1 i j - x.1 i j| < ((N + 1 : ℕ) : ℤ) := by
    have h4 := hN x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) i j
    rw [Int.abs_eq_natAbs]
    exact Nat.cast_lt.mpr (Nat.lt_succ_of_le h4)
  exact (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd h2 h3)).symm

end GroupApproximation.TuckerDrob
