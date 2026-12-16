import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Imitating a group by matrices, with errors

`ntr` is the normalised trace of a matrix and `nrm X = (ntr (X* X))^(1/2)`.  A group `G` is *imitated with errors
`(D, t)`* if for every finite subset `S` of `G` that contains `1` and every `ε > 0` there are unitary matrices `u x`
of one size, with `u 1 = 1`,

* `nrm (u y * u z - u (y * z)) ≤ D + ε` whenever `y`, `z` and `y * z` are in `S`, and
* `|ntr ((u y)* u z)| ≤ t + ε` for different `y`, `z` in `S`.

The number `quality G` is the smallest `c ≥ 0` such that `G` is imitated with errors `(c, c)`.  (That it is attained
is `imitated_quality` in the file `Guess`.)
-/

namespace GroupApproximation.PerfectOrGuessing

open Matrix

noncomputable section

/-! ### The normalised trace and the normalised norm -/

variable {d : ℕ}

/-- The normalised trace. -/
def ntr (A : Matrix (Fin d) (Fin d) ℂ) : ℂ := A.trace / d

/-- The normalised norm: the root of the normalised trace of `A* A`. -/
def nrm (A : Matrix (Fin d) (Fin d) ℂ) : ℝ := √(ntr (Aᴴ * A)).re

theorem ntr_one (hd : 0 < d) : ntr (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  rw [ntr, trace_one, Fintype.card_fin, div_self (Nat.cast_ne_zero.2 hd.ne')]

theorem ntr_add (A B : Matrix (Fin d) (Fin d) ℂ) : ntr (A + B) = ntr A + ntr B := by
  rw [ntr, ntr, ntr, trace_add, add_div]

theorem ntr_sub (A B : Matrix (Fin d) (Fin d) ℂ) : ntr (A - B) = ntr A - ntr B := by
  rw [ntr, ntr, ntr, trace_sub, sub_div]

theorem ntr_conjTranspose (A : Matrix (Fin d) (Fin d) ℂ) : ntr Aᴴ = star (ntr A) := by
  rw [ntr, ntr, trace_conjTranspose, star_div₀, star_natCast]

theorem nrm_nonneg (A : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ nrm A := Real.sqrt_nonneg _

theorem nrm_zero : nrm (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
  rw [nrm, mul_zero, ntr, trace_zero, zero_div, Complex.zero_re, Real.sqrt_zero]

/-- The distance of two unitary matrices, by their inner product. -/
theorem nrm_sub_eq (hd : 0 < d) {A B : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    nrm (A - B) = √(2 - 2 * (ntr (Bᴴ * A)).re) := by
  have h1 : (A - B)ᴴ * (A - B) = 1 - (Bᴴ * A)ᴴ - Bᴴ * A + 1 := by
    rw [conjTranspose_sub, sub_mul, mul_sub, mul_sub, hA, hB, conjTranspose_mul, conjTranspose_conjTranspose]
    abel
  have h2 : (ntr ((A - B)ᴴ * (A - B))).re = 2 - 2 * (ntr (Bᴴ * A)).re := by
    rw [h1, ntr_add, ntr_sub, ntr_sub, ntr_one hd, ntr_conjTranspose, Complex.add_re, Complex.sub_re, Complex.sub_re,
      Complex.star_def, Complex.conj_re, Complex.one_re]
    ring
  rw [nrm, h2]

/-! ### The definition -/

variable (G : Type*) [Group G]

/-- `G` is imitated with errors `(D, t)`: error `D` for products and error `t` for traces. -/
def Imitated (D t : ℝ) : Prop :=
  ∀ (S : Finset G) (ε : ℝ), 1 ∈ S → 0 < ε → ∃ (d : ℕ) (u : G → unitaryGroup (Fin d) ℂ), 0 < d ∧ u 1 = 1 ∧
    (∀ y ∈ S, ∀ z ∈ S, y * z ∈ S → nrm ((u y).1 * (u z).1 - (u (y * z)).1) ≤ D + ε) ∧
    ∀ y ∈ S, ∀ z ∈ S, y ≠ z → ‖ntr ((u y).1ᴴ * (u z).1)‖ ≤ t + ε

/-- The best error with which `G` can be imitated, for products and traces at once. -/
def quality : ℝ := sInf {c : ℝ | 0 ≤ c ∧ Imitated G c c}

variable {G}

theorem Imitated.mono {D t D' t' : ℝ} (h : Imitated G D t) (hD : D ≤ D') (ht : t ≤ t') : Imitated G D' t' := by
  intro S ε h1 hε
  obtain ⟨d, u, hd, hu, hmul, hsep⟩ := h S ε h1 hε
  exact ⟨d, u, hd, hu, fun y hy z hz hyz => (hmul y hy z hz hyz).trans (by linarith),
    fun y hy z hz hyz => (hsep y hy z hz hyz).trans (by linarith)⟩

/-- A subgroup is imitated as well as the group. -/
theorem Imitated.of_injective {H : Type*} [Group H] (f : H →* G) (hf : Function.Injective f) {D t : ℝ}
    (h : Imitated G D t) : Imitated H D t := by
  intro S ε h1 hε
  have hmem : ∀ x ∈ S, f x ∈ S.map ⟨f, hf⟩ := fun x hx => Finset.mem_map.2 ⟨x, hx, rfl⟩
  obtain ⟨d, u, hd, hu, hmul, hsep⟩ := h (S.map ⟨f, hf⟩) ε (by rw [← map_one f]; exact hmem 1 h1) hε
  refine ⟨d, fun x => u (f x), hd, (congrArg u (map_one f)).trans hu, fun y hy z hz hyz => ?_,
    fun y hy z hz hyz => hsep _ (hmem y hy) _ (hmem z hz) (hf.ne hyz)⟩
  have h2 := hmul _ (hmem y hy) _ (hmem z hz) (by rw [← map_mul f y z]; exact hmem _ hyz)
  rw [← map_mul f y z] at h2
  exact h2

theorem quality_nonneg : 0 ≤ quality G := Real.sInf_nonneg fun _ h => h.1

theorem quality_le {c : ℝ} (hc : 0 ≤ c) (h : Imitated G c c) : quality G ≤ c :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨hc, h⟩

end

end GroupApproximation.PerfectOrGuessing
