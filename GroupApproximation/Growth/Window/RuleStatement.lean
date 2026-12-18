import GroupApproximation.Growth.Analytic.Blend
import GroupApproximation.Growth.Loops.Statement
import GroupApproximation.Growth.Window.RingStatement

/-!
# Two rules with Poisson clocks on a ring: statement

Two rules for the heights on the ring `ZMod N` are given by finitely many Poisson clocks.

* `exclusionRings N q`: the exclusion process with jump law `q`.  There is one clock for each step `i`
  and each jump `v`.
* `strongRule N m`: every local minimum rises by two at rate one, and in every window with `m` inner
  sites the strong move happens at rate one.  For the strong move there is one clock for each window and
  each pair of paths.

`Statement.comparable`: let `p` be a jump law of finite range with positive drift whose symmetrised law is
irreducible, and let `q` be `p` divided by its drift.  Then there is a window for which the two rules have
the following properties, with constants that do not depend on the size of the ring.

* Both leave the counting measure on the height functions invariant.
* The energies of both are at least `ε` times the sum over all local minima of the squared differences
  `|G (h raised) - G h| ^ 2`, and the quadratic form of the difference of their generators is at most `C`
  times this sum.
* For small `k ≥ 0` the quantity `J` for the mixture `(1 - k) strongRule + k exclusionRings` lies between
  its values for growth with strong moves at the rates `1 - k ± C' k`.

The first two points are the hypotheses about the rules in `Rings.tendsto_of_small_blend`, which carries a
limit from small `k` to `k = 1`, that is, to the exclusion process.  The third point is not one of them.  It
serves to find the limit for small `k`, which that theorem asks for.  The lower rate `1 - k - C' k` is
nonnegative only for `k ≤ 1 / (1 + C')`; whoever needs this has to take `k` so small.

The Kardar-Parisi-Zhang limit for these processes was stated by J. Quastel and S. Sarkar, *Convergence of
exclusion processes and the KPZ equation to the KPZ fixed point* (this part was withdrawn in May 2025).

According to Lingfu Zhang's account in a public project history (`HISTORY.md` in
`nitromannitol/KPZ-universality-history`, added on 15 December 2026), Zongrui Yang sent a draft on 4
November that aimed to repair the comparison, a 61-page note is dated 16 November, and Zhang had the
fixed-time theorem formalized in Lean by 13 December, assuming the convergence of TASEP.  We found none
of these texts in public, so we could not compare.  The theorem is neither stated nor proved here.
-/

set_option autoImplicit false

open Finset Matrix

namespace GroupApproximation.Growth

/-- Two rules at once: the clocks of both. -/
def Rings.both {Ω I J : Type*} (A : Rings Ω I) (B : Rings Ω J) : Rings Ω (I ⊕ J) where
  rate := Sum.elim A.rate B.rate
  move := Sum.elim A.move B.move

namespace Window

open Sign (J)

variable {N m : ℕ}

/-- A particle can jump from step `i` to step `i + v`: there is one on step `i` and none on
step `i + v`. -/
abbrev Allowed (i : ZMod N) (v : ℤ) (h : RingHeight N) : Prop :=
  Loops.Down h.1 i ∧ Loops.Up h.1 (i + (v : ZMod N))

open Classical in
/-- The heights after this jump.  If it is not possible, nothing happens. -/
noncomputable def jumpPath (i : ZMod N) (v : ℤ) (h : RingHeight N) : RingHeight N :=
  if e : Allowed i v h ∧ Loops.IsHeight (Loops.hop i v h.1) then ⟨Loops.hop i v h.1, e.2⟩ else h

/-- The exclusion process with jump law `q`: the clock `(i, v)` rings at rate `q v`, and then a particle
on step `i` jumps to step `i + v`, if this is possible. -/
noncomputable def exclusionRings (N : ℕ) (q : ℤ →₀ ℝ) :
    Rings (RingHeight N) (ZMod N × q.support) where
  rate e := q e.2.1
  move e := jumpPath e.1 e.2.1

/-- The process with the time reversed: the clock `(i, v)` brings a particle from step `i + v` back to
step `i`. -/
noncomputable def exclusionBack (N : ℕ) (q : ℤ →₀ ℝ) :
    Rings (RingHeight N) (ZMod N × q.support) where
  rate e := q e.2.1
  move e := jumpPath (e.1 + ((e.2.1 : ℤ) : ZMod N)) (-e.2.1)

/-- The matrix `K` in all windows: the clock `(x, s, t)` rings at rate `K s t`, and then the path in the
window at `x` becomes `t`, if it is `s`. -/
noncomputable def windowRings (N : ℕ) (K : Matrix (Steps m) (Steps m) ℝ) :
    Rings (RingHeight N) (ZMod N × Steps m × Steps m) where
  rate e := if e.2.1 = e.2.2 then 0 else K e.2.1 e.2.2
  move e h := if stepsAt m e.1 h = e.2.1 then insertPath e.1 e.2.2 h else h

/-- Growth, and the strong move at rate one in all windows. -/
noncomputable def strongRule (N m : ℕ) : Rings (RingHeight N)
    ((ZMod N × (Finsupp.single (1 : ℤ) (1 : ℝ)).support) ⊕ (ZMod N × Steps m × Steps m)) :=
  (exclusionRings N (Finsupp.single 1 1)).both (windowRings N (strong m - 1))

/-- The same rule with the time reversed: local maxima fall. -/
noncomputable def strongBack (N m : ℕ) : Rings (RingHeight N)
    ((ZMod N × (Finsupp.single (1 : ℤ) (1 : ℝ)).support) ⊕ (ZMod N × Steps m × Steps m)) :=
  (exclusionBack N (Finsupp.single 1 1)).both (windowRings N (strong m - 1)ᵀ)

/-- The sum of `|G (h raised) - G h| ^ 2` over all height functions `h` and all local minima of `h`. -/
noncomputable def raiseEnergy (N : ℕ) [NeZero N] (G : RingHeight N → ℂ) : ℝ :=
  ∑ i : ZMod N, ∑' h, ‖G (jumpPath i 1 h) - G h‖ ^ 2

namespace Statement

/-- **The exclusion process and growth with strong moves are comparable**, uniformly in the size of the
ring. -/
def comparable : Prop :=
  ∀ p : ℤ →₀ ℝ, (∀ v, 0 ≤ p v) → 0 < Loops.drift p → Loops.SymmIrreducible p →
    ∃ (m N₀ : ℕ) (ε C C' k₁ : ℝ), 0 < ε ∧ 0 < C ∧ 0 < C' ∧ 0 < k₁ ∧
      ∀ (N : ℕ) [NeZero N], N₀ < N → ∀ q : ℤ →₀ ℝ, q = (Loops.drift p)⁻¹ • p →
        Rings.IsAdjoint (fun _ ↦ 1) (strongRule N m) (strongBack N m) 0 ∧
        Rings.IsAdjoint (fun _ ↦ 1) (exclusionRings N q) (exclusionBack N q) 0 ∧
        (∀ G : RingHeight N → ℂ, (Summable fun h ↦ ‖G h‖ ^ 2) →
          ε * raiseEnergy N G ≤ 1 / 2 * ∑' e : RingHeight N × RingHeight N,
              (strongRule N m).kernel e.1 e.2 * ‖G e.2 - G e.1‖ ^ 2 ∧
            ε * raiseEnergy N G ≤ 1 / 2 * ∑' e : RingHeight N × RingHeight N,
              (exclusionRings N q).kernel e.1 e.2 * ‖G e.2 - G e.1‖ ^ 2 ∧
            ‖∑' h, inner ℂ (G h)
                (∑ j, ((exclusionRings N q).rate j : ℂ) * (G ((exclusionRings N q).move j h) - G h) -
                  ∑ i, ((strongRule N m).rate i : ℂ) * (G ((strongRule N m).move i h) - G h))‖ ≤
              C * raiseEnergy N G) ∧
        ∀ k : ℝ, 0 ≤ k → k ≤ k₁ → ∀ (l : List ((RingHeight N → ℝ) × ℝ)) (G : RingHeight N → ℝ),
          Tests l G →
            J (fun _ ↦ 1) front (grow N + (1 - k + C' * k) • total N (strong m - 1)) l G ≤
                J (fun _ ↦ 1) front ((strongRule N m).blend (exclusionRings N q) k).gen l G ∧
              J (fun _ ↦ 1) front ((strongRule N m).blend (exclusionRings N q) k).gen l G ≤
                J (fun _ ↦ 1) front (grow N + (1 - k - C' * k) • total N (strong m - 1)) l G

end Statement

end Window

end GroupApproximation.Growth
