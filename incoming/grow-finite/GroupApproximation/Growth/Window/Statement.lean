import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Paths in a window, a strong move, and small perturbations: statements

A window has `m` inner sites.  A path on the closed window (the inner sites and the two sites next to
them) has `m + 1` steps up or down, `Steps m`.  Its height after `k` steps is `height s k`.  Two paths
that start at the same height belong to the same *class* if they end at the same height, `SameEnds`.

The strong move `strong m = exp (flipGen m)`: let every local extremum at an inner site flip at rate
one, for one unit of time.  A perturbation is a real matrix `V` on the paths, with entries of any
sign, that connects only paths of one class and whose rows and columns sum to zero (`Balanced`).

* `Statement.lowerBound`: for increasing `F`, `G` the mean of `-F * (strong - 1) G` over a class is at
  least a constant times the oscillation of `F` times the oscillation of `G`.
* `Statement.upperBound`: the mean of `F * V G` is at most a constant times the same product, for all
  complex `F`, `G`.
* `Statement.compared`: so for increasing functions `V` is dominated by the strong move, without any
  error term.
* `Statement.keepsOrder`: if `|k|` is small, the matrix `strong + k V` maps increasing functions to
  increasing functions, also functions that look at the heights outside the window, and its entries
  are not negative.

Everything is about finitely many paths; the constants depend on `m` and `V` only.  The order criterion
behind the last statement is that of W. A. Massey, *Stochastic orderings for Markov processes on
partially ordered spaces* (1987), in the form that is needed here.

These are steps towards the Kardar-Parisi-Zhang limit for exclusion processes of finite range with
drift.  That theorem was stated by J. Quastel and S. Sarkar, *Convergence of exclusion processes and
the KPZ equation to the KPZ fixed point* (this part was withdrawn in May 2025).

According to Lingfu Zhang's account in a public project history (`HISTORY.md` in
`nitromannitol/KPZ-universality-history`, added on 15 December 2026), Zongrui Yang sent a draft on 4
November that aimed to repair the comparison, a 61-page note is dated 16 November, and Zhang had the
fixed-time theorem formalized in Lean by 13 December, assuming the convergence of TASEP.  We found none
of these texts in public, so we could not compare.  The theorem is neither stated nor proved here.
-/

set_option autoImplicit false

open Finset Matrix

namespace GroupApproximation.Growth.Window

/-- The steps of a path on a closed window with `m` inner sites; `true` is a step up. -/
abbrev Steps (m : ℕ) : Type := Fin (m + 1) → Bool

variable {m : ℕ}

/-- The height after `k` steps, if the path starts at height `0`. -/
def height (s : Steps m) (k : ℕ) : ℤ :=
  ∑ i : Fin (m + 1), if (i : ℕ) < k then (if s i then 1 else -1) else 0

/-- Two paths with the same start have the same end. -/
def SameEnds (s t : Steps m) : Prop :=
  height s (m + 1) = height t (m + 1)

instance (s t : Steps m) : Decidable (SameEnds s t) :=
  inferInstanceAs (Decidable (height s (m + 1) = height t (m + 1)))

/-- The path that starts at height `a` with the steps `s` lies nowhere above the path that starts at
height `b` with the steps `t`. -/
def Below (a : ℤ) (s : Steps m) (b : ℤ) (t : Steps m) : Prop :=
  ∀ k : ℕ, a + height s k ≤ b + height t k

/-- The flip at the inner site between the steps `j` and `j + 1`: these two steps change places.  If
the site is a minimum it rises by two, if it is a maximum it falls by two, otherwise nothing
happens. -/
def flip (j : Fin m) (s : Steps m) : Steps m :=
  s ∘ Equiv.swap j.castSucc j.succ

/-- The generator of the flips: every local extremum at an inner site flips at rate one. -/
def flipGen (m : ℕ) : Matrix (Steps m) (Steps m) ℝ :=
  Matrix.of fun s t ↦ ∑ j : Fin m, ((if flip j s = t then 1 else 0) - if s = t then 1 else 0)

/-- The strong move: run the flips in the window for one unit of time. -/
noncomputable def strong (m : ℕ) : Matrix (Steps m) (Steps m) ℝ :=
  NormedSpace.exp (flipGen m)

/-- A perturbation in the window: it connects only paths with the same ends, and all its rows and
columns sum to zero.  Entries may be negative. -/
structure Balanced (V : Matrix (Steps m) (Steps m) ℝ) : Prop where
  sameEnds : ∀ s t, V s t ≠ 0 → SameEnds s t
  row_sum : ∀ s, ∑ t, V s t = 0
  col_sum : ∀ t, ∑ s, V s t = 0

/-- `F` is increasing on the class of `o`. -/
def IncreasingOn (o : Steps m) (F : Steps m → ℝ) : Prop :=
  ∀ s t, SameEnds o s → SameEnds o t → Below 0 s 0 t → F s ≤ F t

/-- The uniform mean over the class of `o`. -/
noncomputable def classMean {𝕜 : Type*} [DivisionRing 𝕜] (o : Steps m) (f : Steps m → 𝕜) : 𝕜 :=
  (∑ s with SameEnds o s, f s) / (#{s : Steps m | SameEnds o s} : 𝕜)

/-- A matrix on the paths in the window *keeps order*.  Take two profiles, the lower one ordered below
the higher one, whose paths in the closed window start at `a` and `b` and have the steps `s` and `t`.
An increasing function of the profile, with everything outside the window fixed, is a function `φ` of
the steps in the lower profile and a function `ψ` of the steps in the higher one.  The matrix keeps
order if in this situation the value for the lower profile is at most that for the higher one. -/
def KeepsOrder (K : Matrix (Steps m) (Steps m) ℝ) : Prop :=
  ∀ (a b : ℤ) (s t : Steps m) (φ ψ : Steps m → ℝ), Even (b - a) → Below a s b t →
    IncreasingOn s φ → IncreasingOn t ψ →
    (∀ s' t', SameEnds s s' → SameEnds t t' → Below a s' b t' → φ s' ≤ ψ t') →
    (K *ᵥ φ) s ≤ (K *ᵥ ψ) t

namespace Statement

/-- The entries of the strong move are positive inside a class and zero outside, it is symmetric, its
rows sum to one, and it keeps order. -/
def strongMove : Prop :=
  ∀ m : ℕ, (∀ s t : Steps m, SameEnds s t → 0 < strong m s t) ∧
    (∀ s t : Steps m, ¬ SameEnds s t → strong m s t = 0) ∧ (strong m)ᵀ = strong m ∧
    (∀ s, ∑ t, strong m s t = 1) ∧ KeepsOrder (strong m)

/-- **Lemma 1.**  For increasing functions the strong move loses at least a constant times the product
of the oscillations. -/
def lowerBound : Prop :=
  ∀ m : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ (o : Steps m) (F G : Steps m → ℝ),
    IncreasingOn o F → IncreasingOn o G →
    ∀ s t s' t', SameEnds o s → SameEnds o t → SameEnds o s' → SameEnds o t' →
      c * (|F s - F t| * |G s' - G t'|) ≤
        -classMean o fun s ↦ F s * ((strong m - 1) *ᵥ G) s

/-- **Lemma 2.**  For a perturbation and arbitrary complex functions, the mean of `F * V G` is at most
a constant times the product of the oscillations. -/
def upperBound : Prop :=
  ∀ (m : ℕ) (V : Matrix (Steps m) (Steps m) ℝ), Balanced V →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (o : Steps m) (F G : Steps m → ℂ) (a b : ℝ),
      (∀ s t, SameEnds o s → SameEnds o t → ‖F s - F t‖ ≤ a) →
      (∀ s t, SameEnds o s → SameEnds o t → ‖G s - G t‖ ≤ b) →
      ‖classMean o fun s ↦ F s * ∑ t, (V s t : ℂ) * G t‖ ≤ C * (a * b)

/-- **(2.1) in one window.**  For increasing functions the perturbation is dominated by the strong
move. -/
def compared : Prop :=
  ∀ (m : ℕ) (V : Matrix (Steps m) (Steps m) ℝ), Balanced V →
    ∃ C : ℝ, 0 < C ∧ ∀ (o : Steps m) (F G : Steps m → ℝ), IncreasingOn o F → IncreasingOn o G →
      |classMean o fun s ↦ F s * (V *ᵥ G) s| ≤
        C * -classMean o fun s ↦ F s * ((strong m - 1) *ᵥ G) s

/-- **Lemma 3 in one window.**  A small perturbation of the strong move keeps order and has no
negative entries. -/
def keepsOrder : Prop :=
  ∀ (m : ℕ) (V : Matrix (Steps m) (Steps m) ℝ), Balanced V →
    ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ k : ℝ, |k| ≤ k₀ →
      KeepsOrder (strong m + k • V) ∧ ∀ s t, 0 ≤ (strong m + k • V) s t

end Statement

end GroupApproximation.Growth.Window
