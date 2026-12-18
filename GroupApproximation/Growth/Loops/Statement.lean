import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Logic.Relation

/-!
# Exclusion processes of finite range as growth rules: definitions and statements

These are definitions of propositions, not theorems.  The proofs are in the other files of this
folder: `twoPointLaws` and `loopOfPlaces` in `Law`, `loopBalance` in `Balance`, `windowForm` in
`WindowForm`, `chainsOfMoves` in `Chains`.

Particles sit on the steps of a height function on the ring `ZMod N`: the step from `i` to `i + 1`
goes down if it carries a particle, and up if it is empty.  In the exclusion process with the jump
law `q : ℤ →₀ ℝ` a particle on step `i` jumps to step `i + v` at rate `q v`, if that step is empty.
For `v > 0` this raises the heights at the `v` sites in between by two, for `v < 0` it lowers them.

Let `p` be a jump law of finite range with drift `d = ∑ v * p v > 0`, and let time run so that the
drift is one.  The statements say that this process is the process `L` in which every local minimum
rises at rate one, plus a perturbation that is a sum of local ones:

* `TwoPointLaws`: a law of finite range with mean zero is a combination, with nonnegative weights, of
  laws on two points `u > 0` and `-w < 0` and of the law at `0`.
* `LoopOfPlaces`: such a two-point law comes from a closed loop through different places, with steps
  `+u` and `-w`.
* `LoopBalance`: round any closed loop, the number of jumps out of a configuration is the number of
  jumps into it.
* `WindowForm`: the perturbation is the sum over all windows `x` of one and the same real matrix `W`
  on the paths in a window, which connects only paths with the same ends and whose rows and columns
  sum to zero.
* `ChainsOfMoves`: if the symmetrised law is irreducible, every flip of a local extremum is a chain of
  boundedly many moves inside a window, each with a symmetrised rate that is bounded below, and each
  move serves boundedly many flips.

The decomposition of mean-zero laws into loops is due to L. Xu and S. R. S. Varadhan.  Two things
are as in J. Quastel and S. Sarkar, *Convergence of exclusion processes and the KPZ equation to
the KPZ fixed point*, arXiv:2008.06584v6: the splitting of the perturbation into a mean-zero
process, that is, the given one plus the reversed `L`, minus the symmetric one, is their (4.5),
and the chains of exchanges are their Lemma 4.1.  Nothing from the literature is assumed.

These statements are the combinatorial part of a proof that such processes, from equilibrium at
density 1/2 and from starts with a density, have the KPZ fixed point as their limit.  That theorem
is not stated or proved here.  It was stated by Quastel and Sarkar (the arXiv version was
withdrawn in May 2025).  According to Lingfu Zhang's account in a public project history
(`HISTORY.md` in `nitromannitol/KPZ-universality-history`, added on 15 December 2026), Zongrui
Yang sent a draft on 4 November that aimed to repair the comparison, a 61-page note is dated 16
November, and Zhang had the theorem for one fixed time, from equilibrium at density 1/2,
formalized in Lean by 13 December, assuming the convergence of TASEP.  We found none of these
texts in public, so we could not compare.
-/

set_option autoImplicit false

open Finset

namespace GroupApproximation.Growth.Loops

/-! ### Laws on the integers -/

/-- The law `(w / g) δ_u + (u / g) δ_{-w}`, where `g` is the greatest common divisor of `u` and `w`.
Its mean is zero. -/
noncomputable def twoPoint (u w : ℕ) : ℤ →₀ ℝ :=
  Finsupp.single (u : ℤ) ((w / u.gcd w : ℕ) : ℝ) + Finsupp.single (-(w : ℤ)) ((u / u.gcd w : ℕ) : ℝ)

/-- The number of steps of the loop for `u` and `w`. -/
def loopLen (u w : ℕ) : ℕ :=
  u / u.gcd w + w / u.gcd w

/-- The place of the loop after `k` steps.  With `u = g a` and `w = g b` it is `g` times the remainder
of `k a` modulo `a + b`. -/
def loopPos (u w k : ℕ) : ℕ :=
  u.gcd w * (k * (u / u.gcd w) % loopLen u w)

/-- The drift of a jump law. -/
noncomputable def drift (p : ℤ →₀ ℝ) : ℝ :=
  p.sum fun v r ↦ r * v

/-- The symmetrised law is irreducible: any two places are joined by a chain of steps that have, in
one of the two directions, a positive rate. -/
def SymmIrreducible (p : ℤ →₀ ℝ) : Prop :=
  ∀ a b : ℤ, Relation.ReflTransGen (fun a b ↦ 0 < p (b - a) + p (a - b)) a b

/-! ### Heights on the ring -/

/-- Height functions on the ring: neighbours differ by one, and the height at `0` is even. -/
def IsHeight {N : ℕ} (h : ZMod N → ℤ) : Prop :=
  Even (h 0) ∧ ∀ i, h (i + 1) = h i + 1 ∨ h (i + 1) = h i - 1

/-- The step from `i` to `i + 1` goes up: it carries no particle. -/
abbrev Up {N : ℕ} (h : ZMod N → ℤ) (i : ZMod N) : Prop :=
  h (i + 1) = h i + 1

/-- The step from `i` to `i + 1` goes down: it carries a particle. -/
abbrev Down {N : ℕ} (h : ZMod N → ℤ) (i : ZMod N) : Prop :=
  h (i + 1) = h i - 1

/-- The heights after a particle has jumped from step `i` to step `i + v`.  For `v > 0` the heights at
the sites `i + 1, ..., i + v` rise by two, for `v < 0` those at `i, i - 1, ..., i + v + 1` fall by
two. -/
def hop {N : ℕ} (i : ZMod N) (v : ℤ) (h : ZMod N → ℤ) : ZMod N → ℤ := fun j ↦
  h j + (if ∃ k ∈ range v.toNat, j = i + 1 + (k : ZMod N) then 2 else 0)
    - (if ∃ k ∈ range (-v).toNat, j = i - (k : ZMod N) then 2 else 0)

section Generators

variable {N : ℕ} {E : Type*} [AddCommGroup E]

/-- The change of `F` when a particle jumps from step `i` to step `i + v`; it is zero if there is no
particle on step `i` or if step `i + v` is occupied. -/
def jump (i : ZMod N) (v : ℤ) (F : (ZMod N → ℤ) → E) (h : ZMod N → ℤ) : E :=
  if Down h i ∧ Up h (i + (v : ZMod N)) then F (hop i v h) - F h else 0

variable [Module ℝ E]

/-- The generator of the exclusion process with jump law `q`, as a process of heights. -/
noncomputable def exclusion [NeZero N] (q : ℤ →₀ ℝ) (F : (ZMod N → ℤ) → E) (h : ZMod N → ℤ) : E :=
  ∑ i, q.sum fun v r ↦ r • jump i v F h

/-- The rate at which the exclusion process goes from `h` to `h'`. -/
noncomputable def rate [NeZero N] (q : ℤ →₀ ℝ) (h h' : ZMod N → ℤ) : ℝ :=
  ∑ i, q.sum fun v r ↦ if Down h i ∧ Up h (i + (v : ZMod N)) ∧ hop i v h = h' then r else 0

/-! ### Windows -/

/-- The `n` steps of `h` from the site `x` to the site `x + n`; `true` is a step up. -/
def steps (n : ℕ) (x : ZMod N) (h : ZMod N → ℤ) : Fin n → Bool := fun k ↦
  decide (Up h (x + (k : ℕ)))

/-- The sum of the steps, that is, the height at the end minus the height at the start. -/
def rise {n : ℕ} (s : Fin n → Bool) : ℤ :=
  ∑ l, if s l then 1 else -1

/-- The heights at the inner sites `x + 1, ..., x + n - 1` of the window are replaced by those that
belong to the steps `s`.  If `s` and `steps n x h` have the same `rise`, this is a height function
again. -/
def put {n : ℕ} (x : ZMod N) (s : Fin n → Bool) (h : ZMod N → ℤ) : ZMod N → ℤ := fun j ↦
  if (j - x).val < n then
    h x + ∑ l : Fin n, if (l : ℕ) < (j - x).val then (if s l then 1 else -1) else 0
  else h j

/-- The matrix `W` on the paths in a window with `n` steps acts on functions of the heights, in the
window that begins at the site `x`. -/
noncomputable def window {n : ℕ} (W : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) (x : ZMod N)
    (F : (ZMod N → ℤ) → E) (h : ZMod N → ℤ) : E :=
  ∑ s, W (steps n x h) s • F (put x s h)

end Generators

/-! ### Statements -/

namespace Statement

/-- A nonnegative law of finite range with mean zero is a combination, with nonnegative weights, of
the law at `0` and of the laws `twoPoint u w`. -/
def TwoPointLaws : Prop :=
  ∀ q : ℤ →₀ ℝ, (∀ v, 0 ≤ q v) → drift q = 0 →
    ∃ (r : ℕ) (c : ℕ → ℕ → ℝ), (∀ u w, 0 ≤ c u w) ∧
      q = Finsupp.single 0 (q 0) + ∑ u ∈ Icc 1 r, ∑ w ∈ Icc 1 r, c u w • twoPoint u w

/-- For `u, w > 0` the loop starts at `0`, visits different places between `0` and `u + w`, and comes
back to `0`.  Each step is `+u` or `-w`, and in one round there are `w / g` steps `+u` and `u / g`
steps `-w`. -/
def LoopOfPlaces : Prop :=
  ∀ u w : ℕ, 0 < u → 0 < w →
    loopPos u w 0 = 0 ∧ loopPos u w (loopLen u w) = 0 ∧
    Set.InjOn (loopPos u w) (Set.Iio (loopLen u w)) ∧ (∀ k, loopPos u w k < u + w) ∧
    (∀ k, loopPos u w (k + 1) = loopPos u w k + u ∨ loopPos u w (k + 1) + w = loopPos u w k) ∧
    #{k ∈ range (loopLen u w) | loopPos u w (k + 1) = loopPos u w k + u} = w / u.gcd w ∧
    #{k ∈ range (loopLen u w) | loopPos u w (k + 1) + w = loopPos u w k} = u / u.gcd w

/-- Round a closed loop of places there are as many places with a particle such that the next place is
empty, as there are empty places such that the next place has a particle. -/
def LoopBalance : Prop :=
  ∀ {σ : Type} (η : σ → Bool) (x : ℕ → σ) (n : ℕ), x n = x 0 →
    #{k ∈ range n | η (x k) = true ∧ η (x (k + 1)) = false} =
      #{k ∈ range n | η (x k) = false ∧ η (x (k + 1)) = true}

/-- **The perturbation is local and balanced.**  There are a number `m` of inner sites and one matrix
`W` such that on every ring of more than `m + 1` sites the exclusion process with jump law `p`, run at
drift one, is the process in which particles jump by one to the right at rate one, plus the sum of the
matrix `W` over all windows. -/
def WindowForm : Prop :=
  ∀ p : ℤ →₀ ℝ, (∀ v, 0 ≤ p v) → 0 < drift p →
    ∃ (m : ℕ) (W : Matrix (Fin (m + 1) → Bool) (Fin (m + 1) → Bool) ℝ),
      (∀ s s', W s s' ≠ 0 → rise s = rise s') ∧ (∀ s, ∑ s', W s s' = 0) ∧
      (∀ s', ∑ s, W s s' = 0) ∧
      ∀ (N : ℕ) [NeZero N], m + 1 < N → ∀ (F : (ZMod N → ℤ) → ℂ) (h : ZMod N → ℤ), IsHeight h →
        exclusion ((drift p)⁻¹ • p) F h =
          exclusion (Finsupp.single 1 1) F h + ∑ x, window W x F h

/-- **Every flip is a chain of moves.**  There are `n` and `ε > 0` such that on every ring of more than
`n` sites there are maps `g i 0, ..., g i n` of the height functions, for each step `i`, with these
properties.  The chain `g i 0 h, ..., g i n h` starts at `h`, and if the steps `i`, `i + 1` of `h` go
down and up, it ends at `h` with the local minimum at `i + 1` raised.  It consists of height functions
that agree with `h` outside a window of at most `n` sites.  In each step of the chain nothing changes,
or the move has a symmetrised rate of at least `ε`.  Each pair of different height functions is step
number `k` for at most `n` of all these chains. -/
def ChainsOfMoves : Prop :=
  ∀ p : ℤ →₀ ℝ, (∀ v, 0 ≤ p v) → 0 < drift p → SymmIrreducible p →
    ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ∀ (N : ℕ) [NeZero N], n < N →
      ∃ (x : ZMod N → ZMod N) (g : ZMod N → ℕ → (ZMod N → ℤ) → ZMod N → ℤ),
        (∀ i h, IsHeight h → g i 0 h = h ∧ (Down h i → Up h (i + 1) → g i n h = hop i 1 h) ∧
          ∀ k, IsHeight (g i k h) ∧
            (∀ j, (∀ l ∈ range n, j ≠ x i + (l : ZMod N)) → g i k h j = h j) ∧
            (g i (k + 1) h = g i k h ∨
              ε ≤ (rate ((drift p)⁻¹ • p) (g i k h) (g i (k + 1) h) +
                rate ((drift p)⁻¹ • p) (g i (k + 1) h) (g i k h)) / 2)) ∧
        ∀ (k : ℕ) (h₁ h₂ : ZMod N → ℤ), h₁ ≠ h₂ → ∀ S : Finset (ZMod N × (ZMod N → ℤ)),
          (∀ e ∈ S, IsHeight e.2 ∧ g e.1 k e.2 = h₁ ∧ g e.1 (k + 1) e.2 = h₂) → S.card ≤ n

end Statement

end GroupApproximation.Growth.Loops
