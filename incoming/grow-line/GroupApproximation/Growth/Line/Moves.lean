import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Local moves on infinitely many sites

A state gives a value to every site, for instance the height at every point of the line.  There are
infinitely many moves.  Each looks at few sites and changes few sites, and only few of them change a
given site (`Moves.Range`).  Their sum `Moves.gen` acts on functions that see finitely many sites, because
for such a function all but finitely many terms are zero.
-/

set_option autoImplicit false

namespace GroupApproximation.Growth.Line

variable {V J E Ω : Type*}

/-- The value of `F` is determined by the values of the state at the sites in `S`. -/
def Sees (val : Ω → V → E) (S : Finset V) (F : Ω → ℝ) : Prop :=
  ∀ h h', (∀ v ∈ S, val h v = val h' v) → F h = F h'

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
  ∑' j, A.move j F h

end Moves

end GroupApproximation.Growth.Line
