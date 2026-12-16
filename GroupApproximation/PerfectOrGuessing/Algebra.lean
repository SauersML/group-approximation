import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Tactic.NoncommRing

/-!
# The algebra behind "perfect or guessing"

Let `R` be a star ring, `E` a set of elements of a group `G`, `u` an element of `R` and `s a`, `r a` elements of `R`
for `a` in `E`.  Think of `u` as the matrix with the entries `u (x⁻¹ z)`, where `x` and `z` run through tuples of
elements of `E`, and of `s a` and `r a` as the operations "replace one fixed coordinate of `z`, or of `x`, by `a`".
Three rules are used:

* `shift`: moving the coordinate of `x` and that of `z` by the same `g` changes nothing;
* `row`, `col`: in the products `u* u` and `u u*` one coordinate is not felt.

Further `p` is a projection that commutes with `u* u`, and `b` is an inverse of `u* u` on `p`.

Then `rho g = p (s g)* (s 1) p` is nearly multiplicative: `rho_mul` computes the error, which comes only from the
part `1 - p`.  All equations here are exact.  They are used in the ring of bounded families of matrices modulo the
families that tend to `0`.
-/

namespace GroupApproximation.PerfectOrGuessing

variable {G : Type*} [Group G] {R : Type*} [Ring R] [StarRing R]

/-- The rules for the matrix `u`, the replacements `s`, `r`, the projection `p` and the inverse `b` on `p`. -/
structure Rules (E : Set G) (u b p : R) (s r : G → R) : Prop where
  shift : ∀ g h k, h ∈ E → g * h ∈ E → k ∈ E → g * k ∈ E →
    r (g * h) * u * star (s (g * k)) = r h * u * star (s k)
  row : ∀ a ∈ E, star u * (star (r a) * r a) * u = star u * u
  col : ∀ a ∈ E, u * (star (s a) * s a) * star u = u * star u
  inv_right : star u * u * b = p
  inv_left : b * (star u * u) = p
  proj_mul : p * p = p
  proj_star : star p = p
  proj_inv : p * b = b

/-- The approximate representation. -/
def rho (p : R) (s : G → R) (g : G) : R := p * (star (s g) * s 1) * p

namespace Rules

variable {E : Set G} {u b p : R} {s r : G → R}

theorem shift_star (H : Rules E u b p s r) {g h k : G} (h1 : h ∈ E) (h2 : g * h ∈ E) (h3 : k ∈ E) (h4 : g * k ∈ E) :
    s (g * k) * star u * star (r (g * h)) = s k * star u * star (r h) := by
  have h5 := congrArg star (H.shift g h k h1 h2 h3 h4)
  simpa only [star_mul, star_star, mul_assoc] using h5

/-- One coordinate is not felt after the projection. -/
theorem col_proj (H : Rules E u b p s r) {a : G} (ha : a ∈ E) : u * (star (s a) * s a) * p = u * p := by
  calc u * (star (s a) * s a) * p = u * (star (s a) * s a) * star u * (u * b) := by
        rw [← H.inv_right]; simp only [mul_assoc]
    _ = u * star u * (u * b) := by rw [H.col a ha]
    _ = u * p := by rw [← H.inv_right]; simp only [mul_assoc]

theorem proj_col (H : Rules E u b p s r) {a : G} (ha : a ∈ E) :
    p * (star (s a) * s a) * star u = p * star u := by
  have h := congrArg star (H.col_proj ha)
  simpa only [star_mul, star_star, H.proj_star, mul_assoc] using h

/-- A move on the side of `z` becomes a move on the side of `x`. -/
theorem move_right (H : Rules E u b p s r) {g h k : G} (h1 : h ∈ E) (h2 : g * h ∈ E) (h3 : k ∈ E)
    (h4 : g * k ∈ E) :
    star u * u * (star (s (g * k)) * s k) * p = star u * (star (r (g * h)) * r h) * u * p := by
  calc star u * u * (star (s (g * k)) * s k) * p
      = star u * (star (r (g * h)) * r (g * h)) * u * (star (s (g * k)) * s k) * p := by rw [H.row _ h2]
    _ = star u * star (r (g * h)) * (r (g * h) * u * star (s (g * k))) * (s k * p) := by simp only [mul_assoc]
    _ = star u * star (r (g * h)) * (r h * u * star (s k)) * (s k * p) := by rw [H.shift g h k h1 h2 h3 h4]
    _ = star u * star (r (g * h)) * r h * (u * (star (s k) * s k) * p) := by simp only [mul_assoc]
    _ = star u * star (r (g * h)) * r h * (u * p) := by rw [H.col_proj h3]
    _ = star u * (star (r (g * h)) * r h) * u * p := by simp only [mul_assoc]

/-- A move on the side of `x` becomes a move on the side of `z`. -/
theorem move_left (H : Rules E u b p s r) {g h k : G} (h1 : h ∈ E) (h2 : g * h ∈ E) (h3 : k ∈ E)
    (h4 : g * k ∈ E) :
    u * star u * (star (r (g * h)) * r h) * u * p = u * (star (s (g * k)) * s k) * (star u * u) * p := by
  calc u * star u * (star (r (g * h)) * r h) * u * p
      = u * (star (s (g * k)) * s (g * k)) * star u * (star (r (g * h)) * r h) * u * p := by rw [H.col _ h4]
    _ = u * star (s (g * k)) * (s (g * k) * star u * star (r (g * h))) * (r h * (u * p)) := by
        simp only [mul_assoc]
    _ = u * star (s (g * k)) * (s k * star u * star (r h)) * (r h * (u * p)) := by
        rw [H.shift_star h1 h2 h3 h4]
    _ = u * star (s (g * k)) * s k * (star u * (star (r h) * r h) * u) * p := by simp only [mul_assoc]
    _ = u * star (s (g * k)) * s k * (star u * u) * p := by rw [H.row _ h1]
    _ = u * (star (s (g * k)) * s k) * (star u * u) * p := by simp only [mul_assoc]

/-- The moves commute with `u* u`, seen through `u`, and do not depend on where one starts. -/
theorem commute_left (H : Rules E u b p s r) {g h k : G} (h1 : h ∈ E) (h2 : g * h ∈ E) (h3 : k ∈ E)
    (h4 : g * k ∈ E) :
    u * (star u * u * (star (s (g * k)) * s k)) * p = u * (star (s (g * h)) * s h * (star u * u)) * p := by
  calc u * (star u * u * (star (s (g * k)) * s k)) * p
      = u * (star u * u * (star (s (g * k)) * s k) * p) := by simp only [mul_assoc]
    _ = u * (star u * (star (r (g * h)) * r h) * u * p) := by rw [H.move_right h1 h2 h3 h4]
    _ = u * star u * (star (r (g * h)) * r h) * u * p := by simp only [mul_assoc]
    _ = u * (star (s (g * h)) * s h) * (star u * u) * p := H.move_left h1 h2 h1 h2
    _ = u * (star (s (g * h)) * s h * (star u * u)) * p := by simp only [mul_assoc]

theorem commute_proj (H : Rules E u b p s r) {g h k : G} (h1 : h ∈ E) (h2 : g * h ∈ E) (h3 : k ∈ E)
    (h4 : g * k ∈ E) :
    p * (star u * u * (star (s (g * k)) * s k)) * p = p * (star (s (g * h)) * s h * (star u * u)) * p := by
  have h5 := congrArg (fun x => b * star u * x) (H.commute_left h1 h2 h3 h4)
  have h6 : ∀ x : R, b * star u * (u * x * p) = p * x * p := by
    intro x
    rw [← H.inv_left]
    simp only [mul_assoc]
  rw [← h6, ← h6]
  exact h5

theorem proj_right (H : Rules E u b p s r) : star u * u * p * b = p := by
  rw [mul_assoc, H.proj_inv, H.inv_right]

/-- The compressed move does not depend on where one starts. -/
theorem base_indep (H : Rules E u b p s r) {g h k : G} (h1 : h ∈ E) (h2 : g * h ∈ E) (h3 : k ∈ E)
    (h4 : g * k ∈ E) :
    p * (star (s (g * k)) * s k) * p = p * (star (s (g * h)) * s h) * p := by
  have h5 := (H.commute_proj h3 h4 h3 h4).symm.trans (H.commute_proj h1 h2 h3 h4)
  have h6 : ∀ x : R, p * (x * (star u * u)) * p * b = p * x * p := by
    intro x
    rw [show p * (x * (star u * u)) * p * b = p * x * (star u * u * p * b) by simp only [mul_assoc], H.proj_right]
  rw [← h6 (star (s (g * k)) * s k), ← h6 (star (s (g * h)) * s h), h5]

/-- One coordinate is not felt inside of the projection. -/
theorem inner_eq (H : Rules E u b p s r) {a : G} (ha : a ∈ E) : p * (star (s a) * s a) * p = p := by
  calc p * (star (s a) * s a) * p = b * star u * (u * (star (s a) * s a) * p) := by
        rw [← H.inv_left]; simp only [mul_assoc]
    _ = b * star u * (u * p) := by rw [H.col_proj ha]
    _ = b * (star u * u) * p := by simp only [mul_assoc]
    _ = p := by rw [H.inv_left, H.proj_mul]

theorem rho_one (H : Rules E u b p s r) (h1 : (1 : G) ∈ E) : rho p s 1 = p := H.inner_eq h1

/-- One coordinate is not felt outside of the projection, seen through `u`. -/
theorem outer_eq (H : Rules E u b p s r) {a : G} (ha : a ∈ E) :
    u * (1 - p) * (star (s a) * s a) * (1 - p) * star u = u * (1 - p) * star u := by
  have e1 := H.col a ha
  have e2 : u * (star (s a) * s a) * p * star u = u * p * star u := by rw [H.col_proj ha]
  have e3 : u * p * (star (s a) * s a) * star u = u * p * star u := by
    rw [mul_assoc u p, mul_assoc u, H.proj_col ha, mul_assoc u p]
  have e4 : u * p * (star (s a) * s a) * p * star u = u * p * star u := by
    rw [mul_assoc u p, mul_assoc u, H.inner_eq ha]
  calc u * (1 - p) * (star (s a) * s a) * (1 - p) * star u
      = u * (star (s a) * s a) * star u - u * (star (s a) * s a) * p * star u
          - u * p * (star (s a) * s a) * star u + u * p * (star (s a) * s a) * p * star u := by noncomm_ring
    _ = u * star u - u * p * star u - u * p * star u + u * p * star u := by rw [e1, e2, e3, e4]
    _ = u * (1 - p) * star u := by noncomm_ring

theorem rho_star (H : Rules E u b p s r) (g : G) : star (rho p s g) = p * (star (s 1) * s g) * p := by
  simp only [rho, star_mul, star_star, H.proj_star, mul_assoc]

/-- Two moves, with `u* u` in between, make one move. -/
theorem move_mul (H : Rules E u b p s r) {g h : G} (h1 : (1 : G) ∈ E) (h2 : h ∈ E) (h3 : g * h ∈ E) :
    p * (star (s (g * h)) * s h) * (star u * u) * (star (s h) * s 1) * p
      = p * (star u * u) * (star (s (g * h)) * s 1) * p := by
  have e1 := H.shift h 1 1 h1 (by rwa [mul_one]) h1 (by rwa [mul_one])
  have e2 := H.move_right (g := g * h) h1 (by rwa [mul_one]) h1 (by rwa [mul_one])
  rw [mul_one] at e1 e2
  calc p * (star (s (g * h)) * s h) * (star u * u) * (star (s h) * s 1) * p
      = p * (star (s (g * h)) * s h) * (star u * (star (r h) * r h) * u) * (star (s h) * s 1) * p := by
        rw [H.row _ h2]
    _ = p * star (s (g * h)) * (s h * star u * star (r h)) * (r h * u * star (s h)) * (s 1 * p) := by
        simp only [mul_assoc]
    _ = p * star (s (g * h)) * (s (g * h) * star u * star (r (g * h))) * (r 1 * u * star (s 1)) * (s 1 * p) := by
        rw [e1, H.shift_star h2 h3 h2 h3]
    _ = p * (star (s (g * h)) * s (g * h)) * star u * (star (r (g * h)) * r 1)
          * (u * (star (s 1) * s 1) * p) := by simp only [mul_assoc]
    _ = p * star u * (star (r (g * h)) * r 1) * (u * p) := by rw [H.proj_col h3, H.col_proj h1]
    _ = p * (star u * (star (r (g * h)) * r 1) * u * p) := by simp only [mul_assoc]
    _ = p * (star u * u * (star (s (g * h)) * s 1) * p) := by rw [e2]
    _ = p * (star u * u) * (star (s (g * h)) * s 1) * p := by simp only [mul_assoc]

/-- **The error of the approximate representation.**  It comes only from the part outside of the projection. -/
theorem rho_mul (H : Rules E u b p s r) {g h : G} (h1 : (1 : G) ∈ E) (h2 : h ∈ E) (h3 : g * h ∈ E) :
    p * (star (s (g * h)) * s h) * p * rho p s h - rho p s (g * h)
      = -(p * (star (s (g * h)) * s h) * ((1 - p) * (star u * u) * (star (s h) * s 1) * p) * b) := by
  have e1 := H.commute_proj (g := h) h1 (by rwa [mul_one]) h1 (by rwa [mul_one])
  have e2 := H.commute_proj (g := g * h) h1 (by rwa [mul_one]) h1 (by rwa [mul_one])
  rw [mul_one] at e1 e2
  have h6 : ∀ x : R, p * (x * (star u * u)) * p * b = p * x * p := by
    intro x
    rw [show p * (x * (star u * u)) * p * b = p * x * (star u * u * p * b) by simp only [mul_assoc], H.proj_right]
  have h7 : rho p s h = p * (star u * u * (star (s h) * s 1)) * p * b := by rw [e1, h6, rho]
  have h8 : rho p s (g * h) = p * (star u * u * (star (s (g * h)) * s 1)) * p * b := by rw [e2, h6, rho]
  have h9 : rho p s (g * h) = p * (star (s (g * h)) * s h) * (star u * u) * (star (s h) * s 1) * p * b := by
    rw [h8, H.move_mul h1 h2 h3]
    simp only [mul_assoc]
  have h10 : p * (star (s (g * h)) * s h) * p * rho p s h
      = p * (star (s (g * h)) * s h) * p * (star u * u) * (star (s h) * s 1) * p * b := by
    rw [h7, show p * (star (s (g * h)) * s h) * p * (p * (star u * u * (star (s h) * s 1)) * p * b)
      = p * (star (s (g * h)) * s h) * (p * p) * (star u * u) * (star (s h) * s 1) * p * b by
        simp only [mul_assoc], H.proj_mul]
  rw [h9, h10]
  noncomm_ring

/-- The product rule for the approximate representation. -/
theorem rho_mul_rho (H : Rules E u b p s r) {g h : G} (h1 : (1 : G) ∈ E) (h2 : h ∈ E) (h3 : g * h ∈ E) (h4 : g ∈ E) :
    rho p s g * rho p s h - rho p s (g * h)
      = -(p * (star (s (g * h)) * s h) * ((1 - p) * (star u * u) * (star (s h) * s 1) * p) * b) := by
  have e := H.base_indep (g := g) h2 h3 h1 (by rwa [mul_one])
  rw [mul_one] at e
  have e' : rho p s g = p * (star (s (g * h)) * s h) * p := e
  rw [e', H.rho_mul h1 h2 h3]

/-- The approximate representation is nearly unitary on the range of the projection. -/
theorem rho_star_mul_rho (H : Rules E u b p s r) {g : G} (h1 : (1 : G) ∈ E) (hg : g ∈ E) :
    star (rho p s g) * rho p s g - p
      = -(p * (star (s 1) * s g) * ((1 - p) * (star u * u) * (star (s g) * s 1) * p) * b) := by
  have e := H.rho_mul (g := g⁻¹) h1 hg (by rwa [inv_mul_cancel])
  rw [inv_mul_cancel, H.rho_one h1] at e
  rw [H.rho_star, e]

end Rules

end GroupApproximation.PerfectOrGuessing
