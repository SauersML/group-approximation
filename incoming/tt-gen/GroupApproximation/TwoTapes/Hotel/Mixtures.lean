import GroupApproximation.TwoTapes.Hotel.View

/-!
# Mixtures with any probabilities

Property (c) of the score, as it stands in the paper `notes/short-proof/lamps.tex` (version 14): the lists
`Z₁, …, Zₖ` may be mixed with any probabilities `q₁, …, qₖ`.  `avg_le_sc_lavg` and `sc_lavg_le_avg` in `View.lean` are
the case of equal probabilities, which is the one that the proofs use most.  Where the list is found that no quiet list
beats, `Unbeaten.lean` uses the concavity of the score directly.  So no other file needs this one; it is here because
the text states the property in this form.

| in the text | in Lean |
|---|---|
| the mixture of lists, with probabilities | `mixture` |
| `abs Z ^ 2` and `E(Z) ^ 2` of a mixture are averages | `lsq_mixture`, `esq_mixture` |
| (c), a mixture in the place of `Z` | `avg_le_sc_mixture` |
| (c), a mixture in the place of `X` | `sc_mixture_le_avg` |

As everywhere in Lean, the score `sc` is `d` times the score of the text.
-/

open Matrix
open scoped ComplexOrder

namespace GroupApproximation.TwoTapes.Hotel

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {ι μ ν τ σ : Type*} [Fintype ι] [Fintype μ] [Fintype ν] [Fintype τ] [Fintype σ]

/-- **The mixture** of the lists `Z k` with the probabilities `q k`: all members of all lists, those of `Z k` with the
factor `√(q k)`.  In Lean all `Z k` have the same number of members; zeros can be added to the shorter ones. -/
def mixture (q : μ → ℝ) (Z : μ → ι → Mat d) : μ × ι → Mat d := wcat (fun k => √(q k)) Z

theorem cov_mixture {q : μ → ℝ} (hq : ∀ k, 0 ≤ q k) (Z : μ → ι → Mat d) :
    cov (mixture q Z) = ∑ k, q k • cov (Z k) := by
  rw [mixture, cov_wcat]
  exact Finset.sum_congr rfl fun k _ => by rw [Real.sq_sqrt (hq k)]

/-- The squared length of a mixture is the average of the squared lengths. -/
theorem lsq_mixture {q : μ → ℝ} (hq : ∀ k, 0 ≤ q k) (Z : μ → ι → Mat d) :
    lsq (mixture q Z) = ∑ k, q k * lsq (Z k) := by
  rw [mixture, wcat, lsq_lcat]
  exact Finset.sum_congr rfl fun k _ => by rw [lsq_rsmul, Real.sq_sqrt (hq k)]

/-- The squared energy of a mixture is the average of the squared energies. -/
theorem esq_mixture {q : μ → ℝ} (hq : ∀ k, 0 ≤ q k) (u : σ → UMat d) (Z : μ → ι → Mat d) :
    esq u (mixture q Z) = ∑ k, q k * esq u (Z k) := by
  rw [mixture, wcat, esq_lcat]
  exact Finset.sum_congr rfl fun k _ => by rw [esq_rsmul, Real.sq_sqrt (hq k)]

/-- **(c) of the text, first half.**  A mixture in the place of `Z` scores at least the average: one rule must serve
all.  Here `v` is the list of the pieces of `X`, with the sizes `a`, and `Z k` are any lists. -/
theorem avg_le_sc_mixture {v : ι → Mat d} {a : ι → ℝ} (hv : IsOrth v a) {q : μ → ℝ} (hq : ∀ k, 0 ≤ q k)
    (hsum : ∑ k, q k = 1) (Z : μ → ν → Mat d) :
    ∑ k, q k * sc v a (cov (Z k)) ≤ sc v a (cov (mixture q Z)) := by
  have h2 := (score_concave (R := fun i => Rm (v i)) hv.pos).le_map_sum (t := Finset.univ)
    (w := q) (p := fun k => cov (Z k)) (fun k _ => hq k) hsum fun k _ => cov_posSemidef (Z k)
  simp only [smul_eq_mul] at h2
  rw [cov_mixture hq]
  exact h2

/-- **(c) of the text, second half.**  A mixture in the place of `X` scores at most the average.  Here `v k` is the list
of the pieces of `X k`, with the sizes `a k`; `r` is the list of the pieces of the mixture of the `X k`; and `w` is the
list of the pieces of `Z`. -/
theorem sc_mixture_le_avg {κ : μ → Type*} [∀ k, Fintype (κ k)] {X : μ → ι → Mat d} {v : ∀ k, κ k → Mat d}
    {a : ∀ k, κ k → ℝ} (hv : ∀ k, IsOrth (v k) (a k)) (hvX : ∀ k, cov (v k) = cov (X k)) {q : μ → ℝ}
    (hq : ∀ k, 0 ≤ q k) (hsum : ∑ k, q k = 1) {r : ν → Mat d} {b : ν → ℝ} (hr : IsOrth r b)
    (hrX : cov r = cov (mixture q X)) {w : τ → Mat d} {c : τ → ℝ} (hw : IsOrth w c) :
    sc r b (cov w) ≤ ∑ k, q k * sc (v k) (a k) (cov w) := by
  have h1 := avg_le_sc_mixture hw hq hsum X
  have h2 : ∀ k, sc w c (cov (X k)) = d - sc (v k) (a k) (cov w) := fun k => by
    rw [← hvX k]
    linarith [sc_recip (hv k) hw]
  have h3 : ∑ k, q k * sc w c (cov (X k)) = d - ∑ k, q k * sc (v k) (a k) (cov w) := by
    calc ∑ k, q k * sc w c (cov (X k)) = ∑ k, (q k * d - q k * sc (v k) (a k) (cov w)) :=
          Finset.sum_congr rfl fun k _ => by rw [h2 k, mul_sub]
      _ = d - ∑ k, q k * sc (v k) (a k) (cov w) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  rw [h3, ← hrX] at h1
  linarith [sc_recip hr hw]

end

end GroupApproximation.TwoTapes.Hotel
