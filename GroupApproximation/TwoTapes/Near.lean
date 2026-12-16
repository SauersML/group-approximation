import GroupApproximation.TwoTapes.Model

/-!
# Unitaries that approximate a group element

`Near u g` says that the unitary `u M`, built in each model `M`, approaches the image of `g` as models improve.
It passes to products and inverses, so any fixed word may be compared with the group element it represents.
-/

open Filter Matrix
open scoped Matrix ComplexOrder

namespace GroupApproximation.TwoTapes

set_option linter.unusedSectionVars false

noncomputable section

section norm
variable {d : ℕ}

theorem mnorm_add_le (x y : Mat d) : mnorm (x + y) ≤ mnorm x + mnorm y := by
  have h := lnorm_add_le (fun _ : Unit => x) fun _ => y
  rwa [show ((fun _ : Unit => x) + fun _ => y) = fun _ => x + y from rfl, lnorm_unit, lnorm_unit, lnorm_unit] at h
theorem mnorm_sub_rev (x y : Mat d) : mnorm (x - y) = mnorm (y - x) := by
  have h := lnorm_sub_rev (fun _ : Unit => x) fun _ => y
  rwa [show ((fun _ : Unit => x) - fun _ => y) = fun _ => x - y from rfl,
    show ((fun _ : Unit => y) - fun _ => x) = fun _ => y - x from rfl, lnorm_unit, lnorm_unit] at h
theorem mnorm_sub_le (x y z : Mat d) : mnorm (x - z) ≤ mnorm (x - y) + mnorm (y - z) := by
  simpa using mnorm_add_le (x - y) (y - z)
theorem mnorm_mul_unitary (x : Mat d) (u : UMat d) : mnorm (x * (u : Mat d)) = mnorm x := by
  rw [mnorm, msq_mul_unitary, mnorm]
theorem mnorm_unitary_mul (u : UMat d) (x : Mat d) : mnorm ((u : Mat d) * x) = mnorm x := by
  rw [mnorm, msq_unitary_mul, mnorm]
theorem mnorm_mul_sub_le (u v a b : UMat d) :
    mnorm (((u * v : UMat d) : Mat d) - ((a * b : UMat d) : Mat d)) ≤ mnorm ((u : Mat d) - (a : Mat d)) + mnorm ((v : Mat d) - (b : Mat d)) := by
  have e : ((u * v : UMat d) : Mat d) - ((a * b : UMat d) : Mat d)
      = ((u : Mat d) - (a : Mat d)) * (v : Mat d) + (a : Mat d) * ((v : Mat d) - (b : Mat d)) := by
    change (u : Mat d) * (v : Mat d) - (a : Mat d) * (b : Mat d) = _
    rw [Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [e]
  refine (mnorm_add_le _ _).trans ?_
  rw [mnorm_mul_unitary, mnorm_unitary_mul]
end norm

variable {G : Type} [Group G]

/-- The unitaries `u M` approach the image of `g`. -/
def Near (u : ∀ M : Model G, UMat M.1) (g : G) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ M in late G, mnorm ((u M : Mat M.1) - (M.2 g : Mat M.1)) ≤ ε

theorem mnorm_zero {d : ℕ} : mnorm (0 : Mat d) = 0 := by
  rw [← lnorm_unit]; exact lnorm_zero

theorem Near.of (g : G) : Near (fun M => M.2 g) g := fun ε hε => Eventually.of_forall fun M => by
  rw [sub_self, mnorm_zero]; exact hε.le

theorem Near.mul {u v : ∀ M : Model G, UMat M.1} {g h : G} (hu : Near u g) (hv : Near v h) :
    Near (fun M => u M * v M) (g * h) := by
  intro ε hε
  have h3 : 0 < ε / 3 := by positivity
  filter_upwards [hu _ h3, hv _ h3, late_mul g h h3] with M h1 h2 h4
  have h5 := mnorm_mul_sub_le (u M) (v M) (M.2 g) (M.2 h)
  rw [mnorm_sub_rev] at h4
  linarith [mnorm_sub_le ((u M * v M : UMat M.1) : Mat M.1) ((M.2 g * M.2 h : UMat M.1) : Mat M.1) (M.2 (g * h) : Mat M.1),
    show mnorm (((M.2 g * M.2 h : UMat M.1) : Mat M.1) - (M.2 (g * h) : Mat M.1)) ≤ ε / 3 from h4]

theorem late_one {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in late G, mnorm ((M.2 (1 : G) : Mat M.1) - 1) ≤ ε := by
  filter_upwards [late_mul (1 : G) 1 hε] with M h1
  rw [mul_one] at h1
  have e : (M.2 (1 : G) : Mat M.1) - (M.2 (1 : G) : Mat M.1) * (M.2 (1 : G) : Mat M.1)
      = (M.2 (1 : G) : Mat M.1) * (1 - (M.2 (1 : G) : Mat M.1)) := by rw [Matrix.mul_sub, Matrix.mul_one]
  rwa [e, mnorm_unitary_mul, mnorm_sub_rev] at h1

theorem Near.inv {u : ∀ M : Model G, UMat M.1} {g : G} (hu : Near u g) : Near (fun M => (u M)⁻¹) g⁻¹ := by
  intro ε hε
  filter_upwards [(hu.mul (Near.of g⁻¹)) _ (half_pos hε), late_one (G := G) (half_pos hε)] with M h1 h2
  rw [mul_inv_cancel] at h1
  have e : mnorm ((((u M)⁻¹ : UMat M.1) : Mat M.1) - (M.2 g⁻¹ : Mat M.1))
      = mnorm (1 - ((u M * M.2 g⁻¹ : UMat M.1) : Mat M.1)) := by
    rw [← mnorm_unitary_mul (u M), Matrix.mul_sub, coe_inv_eq, coe_mul_conjTranspose]; rfl
  rw [e, mnorm_sub_rev]
  linarith [mnorm_sub_le ((u M * M.2 g⁻¹ : UMat M.1) : Mat M.1) (M.2 (1 : G) : Mat M.1) 1]

/-- Two approximations of the same element act alike on bounded lists. -/
theorem Near.lconj_sub {u v : ∀ M : Model G, UMat M.1} {g : G} (hu : Near u g) (hv : Near v g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z → lnorm (lconj (u M) Z - lconj (v M) Z) ≤ ε := by
  have h4 : 0 < ε / 4 := by positivity
  filter_upwards [hu _ h4, hv _ h4] with M h1 h2 ι _ Z hZ
  rw [mnorm_sub_rev] at h2
  linarith [lnorm_lconj_sub_le (u M) (v M) hZ, mnorm_sub_le (u M : Mat M.1) (M.2 g : Mat M.1) (v M : Mat M.1)]

/-- Images of commuting elements nearly commute. -/
theorem late_commute {g h : G} (hc : Commute g h) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in late G,
    mnorm ((M.2 g : Mat M.1) * (M.2 h : Mat M.1) - (M.2 h : Mat M.1) * (M.2 g : Mat M.1)) ≤ ε := by
  filter_upwards [((Near.of g).mul (Near.of h)) _ (half_pos hε), ((Near.of h).mul (Near.of g)) _ (half_pos hε)] with M h1 h2
  rw [hc.eq] at h1
  rw [mnorm_sub_rev] at h2
  have h3 := mnorm_sub_le ((M.2 g * M.2 h : UMat M.1) : Mat M.1) (M.2 (h * g) : Mat M.1) ((M.2 h * M.2 g : UMat M.1) : Mat M.1)
  change mnorm ((M.2 g : Mat M.1) * (M.2 h : Mat M.1) - (M.2 h : Mat M.1) * (M.2 g : Mat M.1)) ≤ _ at h3
  linarith

/-- If the commutator of `g` and `h` stays away from `1`, their images stay away from commuting. -/
theorem late_comm_lower (g h : G) {c : ℝ} (hc : 0 < c) : ∀ᶠ M in late G,
    c ≤ mnorm ((M.2 (g * h * (h * g)⁻¹) : Mat M.1) - 1) →
      c / 2 ≤ mnorm ((M.2 g : Mat M.1) * (M.2 h : Mat M.1) - (M.2 h : Mat M.1) * (M.2 g : Mat M.1)) := by
  have h6 : 0 < c / 6 := by positivity
  filter_upwards [late_mul (g * h * (h * g)⁻¹) (h * g) h6, late_mul g h h6, late_mul h g h6] with M h1 h2 h3 hM
  rw [inv_mul_cancel_right] at h1
  rw [mnorm_sub_rev] at h1 h3
  have e : mnorm ((M.2 (g * h * (h * g)⁻¹) : Mat M.1) - 1)
      = mnorm ((M.2 (g * h * (h * g)⁻¹) : Mat M.1) * (M.2 (h * g) : Mat M.1) - (M.2 (h * g) : Mat M.1)) := by
    rw [← mnorm_mul_unitary _ (M.2 (h * g)), Matrix.sub_mul, Matrix.one_mul]
  rw [e] at hM
  have t1 := mnorm_sub_le ((M.2 (g * h * (h * g)⁻¹) : Mat M.1) * (M.2 (h * g) : Mat M.1)) (M.2 (g * h) : Mat M.1) (M.2 (h * g) : Mat M.1)
  have t2 := mnorm_sub_le (M.2 (g * h) : Mat M.1) ((M.2 g : Mat M.1) * (M.2 h : Mat M.1)) (M.2 (h * g) : Mat M.1)
  have t3 := mnorm_sub_le ((M.2 g : Mat M.1) * (M.2 h : Mat M.1)) ((M.2 h : Mat M.1) * (M.2 g : Mat M.1)) (M.2 (h * g) : Mat M.1)
  linarith

end

end GroupApproximation.TwoTapes
