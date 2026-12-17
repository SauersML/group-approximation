import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Local moves on infinitely many sites, and their evolution: definitions

A state gives a value to every site, for instance the height at every point of the line.  There are
infinitely many local moves; each looks at few sites and changes few sites, and only few of them
change a given site.  Their sum `gen` acts on functions that see finitely many sites only, because
then all but finitely many moves do nothing.

`Evolves A P` says that the means `P t F h` of the functions `F` at time `t` for the start `h` belong
to the process with the moves `A`: they are means, at time `0` they are `F h`, and the derivative in
`t` is the mean of `A.gen F`.  This is Kolmogorov's equation for functions of finitely many sites, and
nothing else is asked.  `Statement.lean` says that it determines `P`, that the process exists, and
that processes on large rings or intervals converge to it.
-/

set_option autoImplicit false

open Filter

namespace GroupApproximation.Growth

variable {V J E Ω : Type*}

/-- The value of `F` is determined by the values of the state at the sites in `S`. -/
def Sees (val : Ω → V → E) (S : Finset V) (F : Ω → ℝ) : Prop :=
  ∀ h h', (∀ v ∈ S, val h v = val h' v) → F h = F h'

/-- `F` is bounded and sees finitely many sites. -/
def IsLocal (val : Ω → V → E) (F : Ω → ℝ) : Prop :=
  (∃ S, Sees val S F) ∧ ∃ B, ∀ h, |F h| ≤ B

/-- `F` is bounded, and up to any error it is determined by finitely many sites. -/
def NearlyLocal (val : Ω → V → E) (F : Ω → ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ S : Finset V, ∀ h h', (∀ v ∈ S, val h v = val h' v) → |F h - F h'| ≤ ε) ∧
    ∃ B, ∀ h, |F h| ≤ B

/-- A mean for functions that are nearly local: it respects differences and bounds. -/
structure IsMean (val : Ω → V → E) (m : (Ω → ℝ) → ℝ) : Prop where
  sub : ∀ F G, NearlyLocal val F → NearlyLocal val G → m (fun h ↦ F h - G h) = m F - m G
  bound : ∀ F B, NearlyLocal val F → (∀ h, |F h| ≤ B) → |m F| ≤ B

/-- States with a value at every site, and moves.  A move is given by its generator, that is, by the
rate at which it changes the mean of a function. -/
structure Moves (V J E Ω : Type*) where
  /-- the value of the state at a site -/
  val : Ω → V → E
  /-- the generator of the move `j` -/
  move : J → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)

namespace Moves

variable (A : Moves V J E Ω)

/-- The moves are local: they are bounded by `M`; a site is changed by at most `b` moves, and a
function that sees none of the sites changed by the move `j` does not feel it; and the move `j` looks
at no more than `c` sites. -/
structure Range [DecidableEq V] (b c : ℕ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  bound : ∀ j F B, (∀ h, |F h| ≤ B) → ∀ h, |A.move j F h| ≤ M * B
  near : ∃ near : V → Finset J, (∀ v, (near v).card ≤ b) ∧
    ∀ j S F, Sees A.val S F → (∀ v ∈ S, j ∉ near v) → A.move j F = 0
  look : ∃ look : J → Finset V, (∀ j, (look j).card ≤ c) ∧
    ∀ j S F, Sees A.val S F → Sees A.val (S ∪ look j) (A.move j F)

/-- The generator of all moves together.  For a function that sees finitely many sites only finitely
many terms are not zero. -/
noncomputable def gen (F : Ω → ℝ) (h : Ω) : ℝ :=
  ∑ᶠ j, A.move j F h

/-- `P t F h` is the mean of `F` at time `t`, for the start `h`, under the evolution with the moves
`A`. -/
structure Evolves (P : ℝ → (Ω → ℝ) → Ω → ℝ) : Prop where
  mean : ∀ t, 0 ≤ t → ∀ h, IsMean A.val fun F ↦ P t F h
  zero : ∀ F, IsLocal A.val F → ∀ h, P 0 F h = F h
  deriv : ∀ F, IsLocal A.val F → ∀ h t, 0 ≤ t →
    HasDerivWithinAt (fun s ↦ P s F h) (P t (A.gen F) h) (Set.Ici 0) t

end Moves

/-- `F₀ * P_(t₁) (F₁ * P_(t₂) (F₂ * ...))`: the mean of a product of functions of the states at the
times `0, t₁, t₁ + t₂, ...` for the start `h`. -/
def chain (P : ℝ → (Ω → ℝ) → Ω → ℝ) : List ((Ω → ℝ) × ℝ) → (Ω → ℝ) → Ω → ℝ
  | [], G => G
  | (F, t) :: l, G => fun h ↦ F h * P t (chain P l G) h

/-! ## Smaller systems that approximate a large one -/

section Follows

variable {ι : Type*} {Ω' : ι → Type*}

/-- Along the maps `e i : Ω' i → Ω` the functions `F' i` come uniformly close to `F`. -/
def Follows (l : Filter ι) (e : ∀ i, Ω' i → Ω) (F' : ∀ i, Ω' i → ℝ) (F : Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ h, |F' i h - F (e i h)| ≤ ε

variable {V' J' : ι → Type*}

/-- The systems `A' i` approximate `A`: a state of `A' i` is read as a state of `A`, the value at one
site comes from the value at one site, and for a function of finitely many sites the generators agree
as soon as `i` is large. -/
structure Approximates (l : Filter ι) (A' : ∀ i, Moves (V' i) (J' i) E (Ω' i)) (A : Moves V J E Ω)
    (e : ∀ i, Ω' i → Ω) : Prop where
  site : ∀ i v, ∃ w, ∀ h h', (A' i).val h w = (A' i).val h' w →
    A.val (e i h) v = A.val (e i h') v
  gen : ∀ F, IsLocal A.val F → ∀ᶠ i in l, ∀ h, (A' i).gen (fun g ↦ F (e i g)) h = A.gen F (e i h)

end Follows

end GroupApproximation.Growth
