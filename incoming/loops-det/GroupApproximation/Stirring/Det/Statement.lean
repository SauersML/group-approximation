import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Random permutation matrices: exterior moments and the next pin (statements)

The mathematics is Section 4.2 (Lemma 4.2 and Proposition 4.3) of OpenAI, *Spontaneous magnetization
in the quantum Heisenberg ferromagnet*, 24 September 2026. The determinant identity goes back to
Derezinski, Liang and Mahoney (determinant-preserving random matrices); the single-cycle case of the
all-hit probability is due to Alon and Kozma.

A random permutation `σ` of a finite set `V` is given on a probability space `(Ω, μ)`. Its law belongs
to the class `SwapLaw`: products of independent random swaps and fixed permutations, and limits of
such laws. Two things are proved about it.

* `ExteriorMoments`: every minor of the mean matrix is the mean of that minor (Lemma 4.2, (4.6)).
* `NextPinFormula`: for a set `J` of pins, the probability that every cycle meets `J`, and on that
  event the mean of the "next pin" matrix, which is the first-hitting matrix of the Markov chain
  whose steps are independent copies of `σ` (Proposition 4.3, (4.7) to (4.9)).

Matrices are column-forward: column `j` describes where `j` goes.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

noncomputable section

namespace GroupApproximation.Stirring

variable {V : Type*} {Ω : Type*}

/-! ### Laws of random permutations -/

section Laws

variable [Fintype V] [DecidableEq V]

/-- The column-forward matrix of a permutation: column `j` is the unit vector at `π j`. -/
def permMat (π : Equiv.Perm V) : Matrix V V ℝ :=
  Matrix.of fun i j => if π j = i then 1 else 0

/-- The mean matrix of a law `p` on permutations. -/
def meanMat (p : Equiv.Perm V → ℝ) : Matrix V V ℝ :=
  ∑ π, p π • permMat π

/-- The law of `σ * τ` (first `τ`, then `σ`) for independent `σ` with law `p` and `τ` with law `q`. -/
def conv (p q : Equiv.Perm V → ℝ) (π : Equiv.Perm V) : ℝ :=
  ∑ a, p a * q (a⁻¹ * π)

/-- The law that is concentrated at one permutation. -/
def pointLaw (π : Equiv.Perm V) (ρ : Equiv.Perm V) : ℝ :=
  if ρ = π then 1 else 0

/-- The law of one random swap: `Equiv.swap i j` with probability `u`, otherwise the identity. -/
def coinSwap (i j : V) (u : ℝ) (ρ : Equiv.Perm V) : ℝ :=
  (1 - u) * pointLaw 1 ρ + u * pointLaw (Equiv.swap i j) ρ

/-- Laws of finite products of independent random swaps and fixed permutations, and their limits. -/
inductive SwapLaw : (Equiv.Perm V → ℝ) → Prop
  | point (π : Equiv.Perm V) : SwapLaw (pointLaw π)
  | coin (i j : V) (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) : SwapLaw (coinSwap i j u)
  | mul {p q : Equiv.Perm V → ℝ} (hp : SwapLaw p) (hq : SwapLaw q) : SwapLaw (conv p q)
  | lim {p : ℕ → Equiv.Perm V → ℝ} {q : Equiv.Perm V → ℝ} (hp : ∀ n, SwapLaw (p n))
      (h : Tendsto p atTop (𝓝 q)) : SwapLaw q

/-- Lemma 4.2, (4.6): the mean of every minor is the minor of the mean. -/
def ExteriorMoments (p : Equiv.Perm V → ℝ) : Prop :=
  ∀ (k : ℕ) (f g : Fin k → V),
    ∑ π, p π * ((permMat π).submatrix f g).det = ((meanMat p).submatrix f g).det

/-- The same property written with one matrix parameter. It is what products preserve at once, and
what the next-pin formula uses. -/
def DetMean (p : Equiv.Perm V → ℝ) : Prop :=
  ∀ D : Matrix V V ℝ, ∑ π, p π * (1 - D * permMat π).det = (1 - D * meanMat p).det

end Laws

/-! ### Pins, the all-hit event and the next pin -/

section Pins

/-- Every cycle of `π` meets `J`. -/
def AllHit (J : Finset V) (π : Equiv.Perm V) : Prop :=
  ∀ v, ∃ n : ℕ, (π ^ n) v ∈ J

theorem exists_return [Finite V] (J : Finset V) (π : Equiv.Perm V) (j : {v // v ∈ J}) :
    ∃ n : ℕ, (π ^ (n + 1)) (j : V) ∈ J := by
  refine ⟨orderOf π - 1, ?_⟩
  rw [Nat.sub_add_cancel (orderOf_pos π), pow_orderOf_eq_one, Equiv.Perm.one_apply]
  exact j.2

/-- The next pin after the pin `j`: the first `π ^ (n + 1) j` that lies in `J`. A pin that is alone
on its cycle is its own next pin. -/
def nextPin [Finite V] [DecidableEq V] (J : Finset V) (π : Equiv.Perm V) (j : {v // v ∈ J}) :
    {v // v ∈ J} :=
  ⟨(π ^ (Nat.find (exists_return J π j) + 1)) (j : V), Nat.find_spec (exists_return J π j)⟩

/-- The column-forward matrix of the next pin. -/
def nextMat [Finite V] [DecidableEq V] (J : Finset V) (π : Equiv.Perm V) :
    Matrix {v // v ∈ J} {v // v ∈ J} ℝ :=
  Matrix.of fun i j => if nextPin J π j = i then 1 else 0

/-- The four blocks of a matrix for the splitting of `V` into pins and nonpins. -/
def inIn (J : Finset V) (K : Matrix V V ℝ) : Matrix {v // v ∈ J} {v // v ∈ J} ℝ :=
  K.submatrix Subtype.val Subtype.val

/-- From nonpins (columns) to pins (rows). -/
def inOut (J : Finset V) (K : Matrix V V ℝ) : Matrix {v // v ∈ J} {v // v ∉ J} ℝ :=
  K.submatrix Subtype.val Subtype.val

/-- From pins (columns) to nonpins (rows). -/
def outIn (J : Finset V) (K : Matrix V V ℝ) : Matrix {v // v ∉ J} {v // v ∈ J} ℝ :=
  K.submatrix Subtype.val Subtype.val

/-- From nonpins to nonpins. -/
def outOut (J : Finset V) (K : Matrix V V ℝ) : Matrix {v // v ∉ J} {v // v ∉ J} ℝ :=
  K.submatrix Subtype.val Subtype.val

/-- The matrix `H = K_JJ + K_JQ (1 - K_QQ)⁻¹ K_QJ` of (4.8). By `NextPinFormula.series` its entry
`(i, j)` is the probability that the chain with column-forward transition matrix `K`, started at the
pin `j`, has its first later visit to `J` at `i`. -/
def firstHit [Fintype V] [DecidableEq V] (J : Finset V) (K : Matrix V V ℝ) :
    Matrix {v // v ∈ J} {v // v ∈ J} ℝ :=
  inIn J K + inOut J K * (1 - outOut J K)⁻¹ * outIn J K

end Pins

/-! ### The formula for a random permutation -/

section Random

variable [MeasurableSpace Ω]

/-- The law of a random permutation. -/
def law (μ : Measure Ω) (σ : Ω → Equiv.Perm V) (π : Equiv.Perm V) : ℝ :=
  μ.real (σ ⁻¹' {π})

/-- The mean matrix of a random permutation: entry `(i, j)` is the probability that `j` goes to
`i`. -/
def mean (μ : Measure Ω) (σ : Ω → Equiv.Perm V) : Matrix V V ℝ :=
  Matrix.of fun i j => μ.real {ω | σ ω j = i}

/-- Proposition 4.3. The formulas `next` and `det` are written without a division, so they hold also
when the all-hit event has probability zero. -/
structure NextPinFormula [Fintype V] [DecidableEq V] (μ : Measure Ω) (σ : Ω → Equiv.Perm V)
    (J : Finset V) : Prop where
  /-- (4.7): the probability that every cycle meets `J`. -/
  prob : μ.real {ω | AllHit J (σ ω)} = (1 - outOut J (mean μ σ)).det
  /-- (4.8): on the all-hit event the next pin has the first-hitting matrix as its mean. -/
  next : ∀ i j, μ.real {ω | AllHit J (σ ω) ∧ nextPin J (σ ω) j = i} =
    μ.real {ω | AllHit J (σ ω)} * firstHit J (mean μ σ) i j
  /-- (4.9): the same for the determinants with an arbitrary matrix `W`. -/
  det : ∀ W : Matrix {v // v ∈ J} {v // v ∈ J} ℝ,
    ∫ ω in {ω | AllHit J (σ ω)}, (1 - W * nextMat J (σ ω)).det ∂μ =
      μ.real {ω | AllHit J (σ ω)} * (1 - W * firstHit J (mean μ σ)).det
  /-- The Markov meaning of the first-hitting matrix: the direct step, plus the sum over the number
  of intermediate steps outside `J`. -/
  series : 0 < μ.real {ω | AllHit J (σ ω)} → ∀ i j,
    HasSum (fun n : ℕ => (inOut J (mean μ σ) * outOut J (mean μ σ) ^ n * outIn J (mean μ σ)) i j)
      (firstHit J (mean μ σ) i j - mean μ σ i j)

end Random

/-!
What is proved in the files beside this one:

* `SwapLaw.detMean : SwapLaw p → DetMean p`
* `SwapLaw.exteriorMoments : SwapLaw p → ExteriorMoments p`
* `nextPinFormula : (∀ π, MeasurableSet (σ ⁻¹' {π})) → DetMean (law μ σ) → NextPinFormula μ σ J`
  for a probability measure `μ`
* `law_mul`: the law of a product of two independent random permutations is `conv` of the laws.
-/

end GroupApproximation.Stirring
