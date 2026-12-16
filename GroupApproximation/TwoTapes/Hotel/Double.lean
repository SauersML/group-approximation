import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Seminorm
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Prod

/-!
# The switch doubles the space

This is Step 2 of the counting proof that the group is not MF, as linear algebra.  `U` is a space of quiet
vectors, `Λ` is an average that hardly moves them, `X` is the multiplication by the hidden switch `x'`, and `Z`
is the check `z'`, which hardly moves the quiet vectors and turns `X` almost into `-X`.

For `v, w` in `U` let `a = Λ v` and `b = X (Λ w)`.  The check carries `a + b` nearly to `a - b` and makes no
vector longer.  So the diagonals `a + b` and `a - b` of the parallelogram with the sides `a` and `b` are nearly
equally long, and `a` and `b` cannot cancel:

* `sq_add_sq_le`: `|v|² + |w|² ≤ 4 |a + b|²`;
* `exists_double`: the sums `a + b` form a space of twice the dimension of `U`;
* `exists_double_of_turn`: both together, with the numbers of the text (more than `3/4 D` gives more than
  `3/2 D`).

The length is a seminorm `p` that vanishes at `0` only; no inner product is used.  In the text the errors are
`1/20 + o(1)` and `o(1)`; here `1/17` and `1/10` are enough.
-/

namespace GroupApproximation.TwoTapes.Hotel.Count

noncomputable section

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] {p : Seminorm 𝕜 E}

theorem sub_le_add (p : Seminorm 𝕜 E) (x y : E) : p (x - y) ≤ p x + p y := by
  have h := map_add_le_add p x (-y)
  rwa [map_neg_eq_map p y, ← sub_eq_add_neg] at h

/-- **A crooked rectangle.**  If the diagonal `a - b` is hardly longer than the diagonal `a + b`, then neither
side is much longer than the diagonal `a + b`. -/
theorem le_of_diagonals {a b : E} {r : ℝ} (h : p (a - b) ≤ p (a + b) + 2 * r) :
    p a ≤ p (a + b) + r ∧ p b ≤ p (a + b) + r := by
  have h2 : ∀ y : E, p (y + y) = 2 * p y := fun y => by
    rw [← two_smul 𝕜 y, map_smul_eq_mul, RCLike.norm_two]
  have ea : a + b + (a - b) = a + a := by abel
  have eb : a + b - (a - b) = b + b := by abel
  have ha := map_add_le_add p (a + b) (a - b)
  have hb := sub_le_add p (a + b) (a - b)
  rw [ea, h2] at ha
  rw [eb, h2] at hb
  exact ⟨by linarith, by linarith⟩

/-- **No cancellation.**  The check `Z` hardly moves `Λ v`, but turns `X (Λ w)` almost into its negative. -/
theorem sq_add_sq_le {Λ X Z : E →ₗ[𝕜] E} {U : Submodule 𝕜 E} (hZ : ∀ v, p (Z v) ≤ p v) (hX : ∀ v, p (X v) = p v)
    (hΛ : ∀ v ∈ U, p (Λ v - v) ≤ p v / 17) (hU : ∀ v ∈ U, p (Z v - v) ≤ p v / 17)
    (hturn : ∀ v, p (Z (X v) + X (Z v)) ≤ p v / 10) {v w : E} (hv : v ∈ U) (hw : w ∈ U) :
    p v ^ 2 + p w ^ 2 ≤ 4 * p (Λ v + X (Λ w)) ^ 2 := by
  -- the averages have nearly the same length, and the check hardly moves them
  have hle : ∀ y ∈ U, p (Λ y) ≤ 18 / 17 * p y := fun y hy => by
    have h1 := map_add_le_add p (Λ y - y) y
    have h2 := hΛ y hy
    rw [sub_add_cancel] at h1
    linarith
  have hge : ∀ y ∈ U, 16 / 17 * p y ≤ p (Λ y) := fun y hy => by
    have h1 := sub_le_add p (Λ y) (Λ y - y)
    have h2 := hΛ y hy
    rw [sub_sub_cancel] at h1
    linarith
  have hstill : ∀ y ∈ U, p (Z (Λ y) - Λ y) ≤ 3 / 17 * p y := fun y hy => by
    have e : Z (Λ y) - Λ y = Z (Λ y - y) + (Z y - y) - (Λ y - y) := by
      rw [map_sub Z]
      abel
    have h1 := sub_le_add p (Z (Λ y - y) + (Z y - y)) (Λ y - y)
    have h2 := map_add_le_add p (Z (Λ y - y)) (Z y - y)
    have h3 := hZ (Λ y - y)
    have h4 := hΛ y hy
    have h5 := hU y hy
    rw [e]
    linarith
  -- the length of the longer one of the two vectors
  obtain ⟨m, hvm, hwm, hm⟩ : ∃ m, p v ≤ m ∧ p w ≤ m ∧ (m = p v ∨ m = p w) := by
    rcases le_total (p v) (p w) with h | h
    · exact ⟨p w, h, le_rfl, Or.inr rfl⟩
    · exact ⟨p v, le_rfl, h, Or.inl rfl⟩
  -- the check carries the sum nearly to the difference
  have hdiag : p (Λ v - X (Λ w)) ≤ p (Λ v + X (Λ w)) + 2 * (39 / 170 * m) := by
    have e : Λ v - X (Λ w) = Z (Λ v + X (Λ w)) - (Z (Λ v) - Λ v) - (Z (X (Λ w)) + X (Z (Λ w)))
        + X (Z (Λ w) - Λ w) := by
      rw [map_add Z, map_sub X]
      abel
    have h1 := map_add_le_add p (Z (Λ v + X (Λ w)) - (Z (Λ v) - Λ v) - (Z (X (Λ w)) + X (Z (Λ w))))
      (X (Z (Λ w) - Λ w))
    have h2 := sub_le_add p (Z (Λ v + X (Λ w)) - (Z (Λ v) - Λ v)) (Z (X (Λ w)) + X (Z (Λ w)))
    have h3 := sub_le_add p (Z (Λ v + X (Λ w))) (Z (Λ v) - Λ v)
    have h4 := hX (Z (Λ w) - Λ w)
    have h5 := hZ (Λ v + X (Λ w))
    have h6 := hstill v hv
    have h7 := hstill w hw
    have h8 := hturn (Λ w)
    have h9 := hle w hw
    rw [e]
    linarith
  obtain ⟨ha, hb⟩ := le_of_diagonals hdiag
  have hu : 121 / 170 * m ≤ p (Λ v + X (Λ w)) := by
    rcases hm with hm | hm
    · have h1 := hge v hv
      rw [← hm] at h1
      linarith
    · have h1 := hge w hw
      rw [← hm, ← hX (Λ w)] at h1
      linarith
  have hm0 : 0 ≤ m := (apply_nonneg p v).trans hvm
  have h1 : p v ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (apply_nonneg p v) hvm 2
  have h2 : p w ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (apply_nonneg p w) hwm 2
  have h3 : (121 / 170 * m) ^ 2 ≤ p (Λ v + X (Λ w)) ^ 2 := pow_le_pow_left₀ (by positivity) hu 2
  have h4 : (121 / 170 * m) ^ 2 = 14641 / 28900 * m ^ 2 := by ring
  rw [h4] at h3
  linarith [sq_nonneg m]

/-- The sum map `(v, w) ↦ Λ v + X (Λ w)`. -/
def sumMap (Λ X : E →ₗ[𝕜] E) (U : Submodule 𝕜 E) : U × U →ₗ[𝕜] E :=
  (Λ.comp U.subtype).coprod ((X.comp Λ).comp U.subtype)

theorem sumMap_apply (Λ X : E →ₗ[𝕜] E) (U : Submodule 𝕜 E) (v w : U) :
    sumMap Λ X U (v, w) = Λ (v : E) + X (Λ (w : E)) := rfl

/-- If `Λ v` and `X (Λ w)` never cancel, then their sums form a space of twice the dimension. -/
theorem exists_double (h0 : ∀ v, p v = 0 → v = 0) {Λ X : E →ₗ[𝕜] E} {U : Submodule 𝕜 E} [FiniteDimensional 𝕜 U]
    (h : ∀ v ∈ U, ∀ w ∈ U, p v ^ 2 + p w ^ 2 ≤ 4 * p (Λ v + X (Λ w)) ^ 2) :
    ∃ U₂ : Submodule 𝕜 E, Module.finrank 𝕜 U₂ = 2 * Module.finrank 𝕜 U ∧
      ∀ u ∈ U₂, ∃ v ∈ U, ∃ w ∈ U, u = Λ v + X (Λ w) ∧ p v ^ 2 + p w ^ 2 ≤ 4 * p u ^ 2 := by
  have hinj : Function.Injective (sumMap Λ X U) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨v, w⟩ hvw
    rw [sumMap_apply] at hvw
    have h1 := h v v.2 w w.2
    rw [hvw, map_zero p, zero_pow two_ne_zero, mul_zero] at h1
    have h2 := sq_nonneg (p (v : E))
    have h3 := sq_nonneg (p (w : E))
    have h4 : p (v : E) ^ 2 = 0 := by linarith
    have h5 : p (w : E) ^ 2 = 0 := by linarith
    have h6 : (v : E) = 0 := h0 _ ((pow_eq_zero_iff two_ne_zero).1 h4)
    have h7 : (w : E) = 0 := h0 _ ((pow_eq_zero_iff two_ne_zero).1 h5)
    exact Prod.ext (Subtype.ext h6) (Subtype.ext h7)
  refine ⟨LinearMap.range (sumMap Λ X U), ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, two_mul]
  · rintro _ ⟨⟨v, w⟩, rfl⟩
    exact ⟨v, v.2, w, w.2, sumMap_apply Λ X U v w, h v v.2 w w.2⟩

/-- **Step 2 of the counting proof.**  A space of quiet vectors of dimension more than `3/4 D` gives a space of
dimension more than `3/2 D`, and no member of the new space is much shorter than its two parts. -/
theorem exists_double_of_turn (h0 : ∀ v, p v = 0 → v = 0) {Λ X Z : E →ₗ[𝕜] E} {U : Submodule 𝕜 E}
    [FiniteDimensional 𝕜 U] (hZ : ∀ v, p (Z v) ≤ p v) (hX : ∀ v, p (X v) = p v)
    (hΛ : ∀ v ∈ U, p (Λ v - v) ≤ p v / 17) (hU : ∀ v ∈ U, p (Z v - v) ≤ p v / 17)
    (hturn : ∀ v, p (Z (X v) + X (Z v)) ≤ p v / 10) {D : ℕ} (hD : 3 * D < 4 * Module.finrank 𝕜 U) :
    ∃ U₂ : Submodule 𝕜 E, 3 * D < 2 * Module.finrank 𝕜 U₂ ∧
      ∀ u ∈ U₂, ∃ v ∈ U, ∃ w ∈ U, u = Λ v + X (Λ w) ∧ p v ^ 2 + p w ^ 2 ≤ 4 * p u ^ 2 := by
  obtain ⟨U₂, h1, h2⟩ := exists_double h0 (Λ := Λ) (X := X) (U := U)
    fun v hv w hw => sq_add_sq_le hZ hX hΛ hU hturn hv hw
  exact ⟨U₂, by omega, h2⟩

end

end GroupApproximation.TwoTapes.Hotel.Count
