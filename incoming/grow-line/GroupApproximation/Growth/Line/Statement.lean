import Mathlib.Probability.Kernel.Basic
import GroupApproximation.Growth.Line.Heights

/-!
# From rings to the line: the statements

First for arbitrary local moves (`Moves.lean`), on any set of sites:

* `OneEvolution`: Kolmogorov's equation for functions of finitely many sites has at most one solution.
* `Continues`: for a nearly local function the mean at time `t` is again nearly local in the start,
  and the means form a semigroup.  So influence does not come from infinity in finite time.
* `EvolutionExists`: if smaller systems approximate the moves and each has an evolution, then the
  moves have one.
* `EvolutionsFollow`: then the evolutions of the smaller systems converge to it, for each fixed time,
  uniformly over all starts; the same for products of functions at several times.
* `MeansFollow`: so do the means, if the laws of the starts converge at finitely many sites.
* `Displacement`: the height at a site moves by a bounded mean square in bounded time, uniformly in
  the start and in the system.

Then for heights.  A *rule* is a real matrix `Q` on the step patterns of a window: at each place `x`
the pattern `s` of the steps from `x` to `x + m + 1` is replaced by the pattern `t` at rate `Q s t`.
The same `Q` gives a process on the ring `ZMod N` and on the line `ℤ`.  Rates may be negative for a
single window, as long as the process on the ring exists.

* `RingsApproximate`: the rings approximate the line.
* `ShapesFollow`: a uniform shape on the ring of `N` sites, seen at finitely many sites, converges to
  the walk on the line with independent fair steps.
* `LineProcess`: the process on the line exists, as Markov kernels, if the processes on the rings do.
* `RingToLine`: the quantity `J` of the ring converges to that of the line, for finitely many times.
* `SizeToLine`: so does the mean absolute value of the centred height at the origin.

The last two hold for a fixed time, with no rate of convergence.  Existence and uniqueness of such
processes are classical (T. M. Liggett, *Interacting particle systems*, 1985, Chapter I); the proofs
here use only that the `n`-th power of the generator, applied to a function of finitely many sites, is
at most `C ^ n * n!`.
-/

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal

namespace GroupApproximation.Growth.Line

/-! ## Arbitrary local moves -/

/-- There is at most one evolution. -/
def OneEvolution : Prop :=
  ∀ {V J E Ω : Type} [DecidableEq V] (A : Moves V J E Ω) (b c : ℕ) (M : ℝ)
    (P Q : ℝ → (Ω → ℝ) → Ω → ℝ), A.Range b c M → A.Evolves P → A.Evolves Q →
    ∀ F, NearlyLocal A.val F → ∀ t, 0 ≤ t → ∀ h, P t F h = Q t F h

/-- The means of nearly local functions are nearly local, and they form a semigroup. -/
def Continues : Prop :=
  ∀ {V J E Ω : Type} [DecidableEq V] (A : Moves V J E Ω) (b c : ℕ) (M : ℝ)
    (P : ℝ → (Ω → ℝ) → Ω → ℝ), A.Range b c M → A.Evolves P →
    ∀ F, NearlyLocal A.val F → ∀ t, 0 ≤ t → NearlyLocal A.val (P t F) ∧
      ∀ s, 0 ≤ s → ∀ h, P (s + t) F h = P s (P t F) h

/-- The evolution exists if smaller systems with evolutions approximate it, and every state agrees at
any finitely many sites with states of the smaller systems. -/
def EvolutionExists : Prop :=
  ∀ {V J E Ω ι : Type} [DecidableEq V] {V' J' Ω' : ι → Type} [∀ i, DecidableEq (V' i)]
    (l : Filter ι) [l.NeBot] (A' : ∀ i, Moves (V' i) (J' i) E (Ω' i)) (A : Moves V J E Ω)
    (e : ∀ i, Ω' i → Ω) (b c : ℕ) (M : ℝ) (P' : ∀ i, ℝ → (Ω' i → ℝ) → Ω' i → ℝ),
    (∀ᶠ i in l, (A' i).Range b c M ∧ (A' i).Evolves (P' i)) → A.Range b c M →
    Approximates l A' A e →
    (∀ (h : Ω) (S : Finset V), ∀ᶠ i in l, ∃ g, ∀ v ∈ S, A.val (e i g) v = A.val h v) →
    ∃ P, A.Evolves P

/-- The evolutions of the smaller systems converge, for one time and for products of functions at
several times, uniformly over all starts. -/
def EvolutionsFollow : Prop :=
  ∀ {V J E Ω ι K : Type} [DecidableEq V] {V' J' Ω' : ι → Type} [∀ i, DecidableEq (V' i)]
    (l : Filter ι) (A' : ∀ i, Moves (V' i) (J' i) E (Ω' i)) (A : Moves V J E Ω)
    (e : ∀ i, Ω' i → Ω) (b c : ℕ) (M : ℝ) (P' : ∀ i, ℝ → (Ω' i → ℝ) → Ω' i → ℝ)
    (P : ℝ → (Ω → ℝ) → Ω → ℝ),
    (∀ᶠ i in l, (A' i).Range b c M ∧ (A' i).Evolves (P' i)) → A.Range b c M → A.Evolves P →
    Approximates l A' A e →
    ∀ (F' : ∀ i, K → Ω' i → ℝ) (F : K → Ω → ℝ),
      (∀ k, NearlyLocal A.val (F k) ∧ (∀ᶠ i in l, NearlyLocal (A' i).val (F' i k)) ∧
        Follows l e (fun i ↦ F' i k) (F k)) →
      ∀ (times : List (K × ℝ)) (k : K), (∀ p ∈ times, 0 ≤ p.2) →
        Follows l e (fun i ↦ chain (P' i) (times.map fun p ↦ (F' i p.1, p.2)) (F' i k))
          (chain P (times.map fun p ↦ (F p.1, p.2)) (F k))

/-- If the laws of the starts converge for functions of finitely many sites, then the means of
functions that come uniformly close to a nearly local function converge to its mean. -/
def MeansFollow : Prop :=
  ∀ {V E Ω ι : Type} {V' Ω' : ι → Type} (l : Filter ι) (val' : ∀ i, Ω' i → V' i → E)
    (val : Ω → V → E) (e : ∀ i, Ω' i → Ω) (m' : ∀ i, (Ω' i → ℝ) → ℝ) (m : (Ω → ℝ) → ℝ),
    (∀ i v, ∃ w, ∀ h h', val' i h w = val' i h' w → val (e i h) v = val (e i h') v) →
    (∀ᶠ i in l, IsMean (val' i) (m' i)) → IsMean val m →
    (∀ F, IsLocal val F → Tendsto (fun i ↦ m' i fun h ↦ F (e i h)) l (𝓝 (m F))) →
    ∀ (F' : ∀ i, Ω' i → ℝ) (F : Ω → ℝ), NearlyLocal val F →
      (∀ᶠ i in l, NearlyLocal (val' i) (F' i)) → Follows l e F' F →
      Tendsto (fun i ↦ m' i (F' i)) l (𝓝 (m F))

/-- The square of the way of the height at `v` up to time `t` has mean at most `exp (C * t) - 1`, with
the same `C` for all starts.  The square is cut off at `L`, so that only bounded functions occur, and
the bound does not depend on `L`.  The hypothesis on the moves says that a move changes a function `F`
at `h` by at most `M` times the largest change of `F` when the height at `v` changes by at most `D`. -/
def Displacement : Prop :=
  ∀ (b c : ℕ) (M D : ℝ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ {V J Ω : Type} [DecidableEq V] (A : Moves V J ℤ Ω) (P : ℝ → (Ω → ℝ) → Ω → ℝ) (v : V),
      A.Range b c M → A.Evolves P →
      (∀ j F B h, Sees A.val {v} F →
        (∀ g, |(A.val g v : ℝ) - A.val h v| ≤ D → |F g - F h| ≤ B) → |A.move j F h| ≤ M * B) →
      ∀ (L : ℝ) (t : ℝ), 0 ≤ L → 0 ≤ t → ∀ h,
        P t (fun g ↦ min (((A.val g v : ℝ) - A.val h v) ^ 2) L) h ≤ Real.exp (C * t) - 1

/-! ## Heights on the ring and on the line -/

/-- The rings approximate the line, with the same bounds for all of them. -/
def RingsApproximate : Prop :=
  ∀ {m : ℕ} (Q : Matrix (Pattern m) (Pattern m) ℝ), IsRule Q →
    (∃ (b c : ℕ) (M : ℝ), (ruleMoves Q ℤ).Range b c M ∧
      ∀ᶠ N in evens, (ruleMoves Q (ZMod N)).Range b c M) ∧
    Approximates evens (fun N ↦ ruleMoves Q (ZMod N)) (ruleMoves Q ℤ)
      fun N ↦ Height.unroll (N := N)

/-- Seen at finitely many sites, a uniform shape on a large ring is a walk with fair steps. -/
def ShapesFollow : Prop :=
  IsMean (fun h : Height ℤ ↦ h.1) walkMean ∧
    (∀ᶠ N in evens, IsMean (fun h : Height (ZMod N) ↦ h.1) (shapeMean N)) ∧
    ∀ F, IsLocal (fun h : Height ℤ ↦ h.1) F →
      Tendsto (fun N ↦ shapeMean N fun h ↦ F h.unroll) evens (𝓝 (walkMean F))

/-- **The process on the line.**  If the rule `Q` defines a process on the large rings, then it defines
one on the line: there are Markov kernels `κ t` whose means solve Kolmogorov's equation. -/
def LineProcess : Prop :=
  ∀ {m : ℕ} (Q : Matrix (Pattern m) (Pattern m) ℝ), IsRule Q →
    ∀ P' : ∀ N : ℕ, ℝ → (Height (ZMod N) → ℝ) → Height (ZMod N) → ℝ,
      (∀ᶠ N in evens, (ruleMoves Q (ZMod N)).Evolves (P' N)) →
      ∃ κ : ℝ≥0 → Kernel (Height ℤ) (Height ℤ), (∀ t, IsMarkovKernel (κ t)) ∧
        (ruleMoves Q ℤ).Evolves fun t F h ↦ ∫ g, F g ∂κ t.toNNReal h

/-- **From rings to the line.**  Fix the times, the sites `x k` and continuous profiles `ψ τ`.  The
quantity `J` for the process on the ring of `N` sites converges to `J` for the process on the line.
The centring `a' N τ` may depend on `N`. -/
def RingToLine : Prop :=
  ∀ {m : ℕ} (Q : Matrix (Pattern m) (Pattern m) ℝ), IsRule Q →
    ∀ (P' : ∀ N : ℕ, ℝ → (Height (ZMod N) → ℝ) → Height (ZMod N) → ℝ)
      (P : ℝ → (Height ℤ → ℝ) → Height ℤ → ℝ),
      (∀ᶠ N in evens, (ruleMoves Q (ZMod N)).Evolves (P' N)) → (ruleMoves Q ℤ).Evolves P →
      ∀ {K T : Type} [Fintype K] (x : K → ℤ) (ψ : T → (K → ℝ) → ℝ),
        (∀ τ, IsProfile (ψ τ) ∧ Continuous (ψ τ)) →
        ∀ (a' : ℕ → T → ℝ) (a : T → ℝ), (∀ τ, Tendsto (fun N ↦ a' N τ) evens (𝓝 (a τ))) →
          ∀ (times : List (T × ℝ)) (τ : T), (∀ p ∈ times, 0 ≤ p.2) →
            Tendsto (fun N ↦ excess (shapeMean N) (chain (P' N)
                (times.map fun p ↦ (look (fun k ↦ (x k : ZMod N)) (a' N p.1) (ψ p.1), p.2))
                (look (fun k ↦ (x k : ZMod N)) (a' N τ) (ψ τ)))) evens
              (𝓝 (excess walkMean (chain P
                (times.map fun p ↦ (look x (a p.1) (ψ p.1), p.2)) (look x (a τ) (ψ τ)))))

/-- **The size of the fluctuations.**  The mean absolute value of the centred height at the origin at
time `t` is finite on the line, and it is the limit of the values on the rings. -/
def SizeToLine : Prop :=
  ∀ {m : ℕ} (Q : Matrix (Pattern m) (Pattern m) ℝ), IsRule Q →
    ∀ (P' : ∀ N : ℕ, ℝ → (Height (ZMod N) → ℝ) → Height (ZMod N) → ℝ)
      (P : ℝ → (Height ℤ → ℝ) → Height ℤ → ℝ),
      (∀ᶠ N in evens, (ruleMoves Q (ZMod N)).Evolves (P' N)) → (ruleMoves Q ℤ).Evolves P →
      ∀ (t : ℝ), 0 ≤ t → ∀ (a' : ℕ → ℝ) (a : ℝ), Tendsto a' evens (𝓝 a) →
        BddAbove (Set.range fun L : ℕ ↦ walkMean (P t fun g ↦ min |(g.1 0 : ℝ) - a| L)) ∧
          Tendsto (fun N ↦ size (shapeMean N) (P' N) t (a' N)) evens (𝓝 (size walkMean P t a))

end GroupApproximation.Growth.Line
