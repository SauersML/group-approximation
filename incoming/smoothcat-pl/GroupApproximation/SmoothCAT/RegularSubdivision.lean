import Mathlib

/-!
# Regular subdivisions of a tetrahedron, certified by a finite table

Points of the tetrahedron are written in barycentric coordinates, as vectors `Fin 4 → ℝ`. Let `p b` be
finitely many points with heights `h b`, and let `vtx t` be the four vertices of the simplex `t`. For
each simplex let `form t` be the linear form with the values `h` at its vertices, and let `lam t i` be
the four coordinates with respect to its vertices. Suppose:

* `form t ≤ h` at all points, with equality only at the vertices of `t` (the height is convex);
* each face of a simplex lies in a face of the tetrahedron, or there is a second simplex behind it.

Then every point with nonnegative coordinates is a nonnegative combination of the vertices of one
simplex (`Cert.exists_simplex`), and it has only one such combination (`Cert.unique`).

For the existence take the simplex whose form is largest at the point. For the uniqueness compare the
heights of two combinations.
-/

namespace SmoothCAT.Regular

open Finset Matrix

variable {B T : Type*} [Fintype B] [Fintype T]

/-- The table of a regular subdivision of the tetrahedron. -/
structure Cert (p : B → Fin 4 → ℝ) (h : B → ℝ) (vtx : T → Fin 4 → B) (form : T → Fin 4 → ℝ)
    (lam : T → Fin 4 → Fin 4 → ℝ) : Prop where
  below : ∀ t b, form t ⬝ᵥ p b ≤ h b
  touch : ∀ t b, form t ⬝ᵥ p b = h b → ∃ i, vtx t i = b
  on : ∀ t i, form t ⬝ᵥ p (vtx t i) = h (vtx t i)
  dual : ∀ t i j, lam t i ⬝ᵥ p (vtx t j) = if i = j then 1 else 0
  wall : ∀ t i, (∃ k, ∃ c : ℝ, 0 < c ∧ ∀ y : Fin 4 → ℝ, lam t i ⬝ᵥ y = c * y k) ∨
    ∃ t', ∃ c : ℝ, 0 < c ∧ ∀ y : Fin 4 → ℝ, form t' ⬝ᵥ y = form t ⬝ᵥ y - c * (lam t i ⬝ᵥ y)

/-- The point with the weights `x`. -/
def point (p : B → Fin 4 → ℝ) (x : B → ℝ) : Fin 4 → ℝ := fun k => ∑ b, x b * p b k

omit [Fintype T] in
theorem dotProduct_point (p : B → Fin 4 → ℝ) (x : B → ℝ) (a : Fin 4 → ℝ) :
    a ⬝ᵥ point p x = ∑ b, x b * (a ⬝ᵥ p b) := by
  simp only [dotProduct, point, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring

variable {p : B → Fin 4 → ℝ} {h : B → ℝ} {vtx : T → Fin 4 → B} {form : T → Fin 4 → ℝ}
  {lam : T → Fin 4 → Fin 4 → ℝ}

namespace Cert

omit [Fintype B] [Fintype T] in
theorem vtx_injective (H : Cert p h vtx form lam) (t : T) : Function.Injective (vtx t) := by
  intro i j hij
  by_contra hne
  have h1 := H.dual t i i
  have h2 := H.dual t i j
  rw [← hij, h1] at h2
  simp [hne] at h2

omit [Fintype B] [Fintype T] in
/-- A point is the combination of the vertices of `t` with its coordinates `lam t`. -/
theorem expand (H : Cert p h vtx form lam) (t : T) (y : Fin 4 → ℝ) (k : Fin 4) :
    ∑ i, (lam t i ⬝ᵥ y) * p (vtx t i) k = y k := by
  have h1 : (Matrix.of (lam t)) * (Matrix.of fun i => p (vtx t i))ᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply', Matrix.one_apply]
    exact H.dual t i j
  have h2 := mul_eq_one_comm.mp h1
  have h3 : ((Matrix.of fun i => p (vtx t i))ᵀ * Matrix.of (lam t)) *ᵥ y = y := by
    rw [h2, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec] at h3
  calc ∑ i, (lam t i ⬝ᵥ y) * p (vtx t i) k
      = ((Matrix.of fun i => p (vtx t i))ᵀ *ᵥ (Matrix.of (lam t) *ᵥ y)) k := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ = y k := by rw [h3]

omit [Fintype B] in
/-- Every point with nonnegative coordinates lies in one of the simplices. -/
theorem exists_simplex [Nonempty T] (H : Cert p h vtx form lam) (y : Fin 4 → ℝ)
    (hy : ∀ k, 0 ≤ y k) : ∃ t, ∀ i, 0 ≤ lam t i ⬝ᵥ y := by
  obtain ⟨t, ht⟩ := Finite.exists_max fun t => form t ⬝ᵥ y
  refine ⟨t, fun i => ?_⟩
  by_contra hneg
  push Not at hneg
  rcases H.wall t i with ⟨k, c, hc, hk⟩ | ⟨t', c, hc, hk⟩
  · rw [hk] at hneg
    exact absurd (mul_nonneg hc.le (hy k)) (not_le.mpr hneg)
  · have h1 := ht t'
    simp only [hk] at h1
    nlinarith [mul_pos_of_neg_of_neg (neg_lt_zero.mpr hc) hneg]

omit [Fintype T] in
/-- The weights of a point with respect to a simplex that contains it are its coordinates. -/
theorem weight_eq (H : Cert p h vtx form lam) {x : B → ℝ} {t : T}
    (hx : ∀ b, x b ≠ 0 → ∃ i, vtx t i = b) (i : Fin 4) : lam t i ⬝ᵥ point p x = x (vtx t i) := by
  rw [dotProduct_point]
  rw [← Fintype.sum_of_injective (vtx t) (H.vtx_injective t)
    (fun j => x (vtx t j) * (lam t i ⬝ᵥ p (vtx t j))) (fun b => x b * (lam t i ⬝ᵥ p b))
    (fun b hb => ?_) (fun _ => rfl)]
  · simp [H.dual]
  · by_cases h0 : x b = 0
    · simp [h0]
    · exact absurd (hx b h0) hb

omit [Fintype T] in
theorem height_eq (H : Cert p h vtx form lam) {x : B → ℝ} {t : T}
    (hx : ∀ b, x b ≠ 0 → ∃ i, vtx t i = b) : form t ⬝ᵥ point p x = ∑ b, x b * h b := by
  rw [dotProduct_point]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h0 : x b = 0
  · simp [h0]
  · obtain ⟨i, rfl⟩ := hx b h0
    rw [H.on]

omit [Fintype T] in
theorem height_le (H : Cert p h vtx form lam) {x : B → ℝ} (h0 : ∀ b, 0 ≤ x b) (t : T) :
    form t ⬝ᵥ point p x ≤ ∑ b, x b * h b := by
  rw [dotProduct_point]
  exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (H.below t b) (h0 b)

omit [Fintype T] in
/-- A point has only one combination of the vertices of a simplex. -/
theorem unique (H : Cert p h vtx form lam) {x x' : B → ℝ} (h0 : ∀ b, 0 ≤ x b)
    (h0' : ∀ b, 0 ≤ x' b) {t t' : T} (hx : ∀ b, x b ≠ 0 → ∃ i, vtx t i = b)
    (hx' : ∀ b, x' b ≠ 0 → ∃ i, vtx t' i = b) (he : point p x = point p x') : x = x' := by
  have e1 : ∑ b, x b * h b ≤ ∑ b, x' b * h b := by
    rw [← H.height_eq hx, he]
    exact H.height_le h0' t
  have e2 : ∑ b, x' b * h b ≤ ∑ b, x b * h b := by
    rw [← H.height_eq hx', ← he]
    exact H.height_le h0 t'
  have e3 : ∑ b, x' b * (h b - form t ⬝ᵥ p b) = 0 := by
    have h1 := H.height_eq hx
    rw [he, dotProduct_point] at h1
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  have e4 : ∀ b, x' b ≠ 0 → ∃ i, vtx t i = b := by
    intro b hb
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
      mul_nonneg (h0' b) (sub_nonneg.mpr (H.below t b))).mp e3 b (Finset.mem_univ b)
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hb
    · exact H.touch t b (by linarith)
  funext b
  by_cases hb : ∃ i, vtx t i = b
  · obtain ⟨i, rfl⟩ := hb
    rw [← H.weight_eq hx, he, H.weight_eq e4]
  · have h1 : x b = 0 := by
      by_contra h2
      exact hb (hx b h2)
    have h2 : x' b = 0 := by
      by_contra h2
      exact hb (e4 b h2)
    rw [h1, h2]

end Cert

end SmoothCAT.Regular
