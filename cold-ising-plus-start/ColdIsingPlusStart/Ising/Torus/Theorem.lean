/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Torus.HasPlusPhase
public import ColdIsingPlusStart.Ising.Torus.Main

/-!
# The torus at low temperature, started from all plus or from all minus

`randomStart`: for each `d ≥ 2` there are `b₁` and an exponent `c` such that for each `b ≥ b₁` the
Glauber dynamics on `(ℤ/n)^d`, started from all plus or from all minus with probability `1 / 2`
each, is within `ε` of its equilibrium at all times `t ≥ (n / ε) ^ c`, for all large `n` and each
`ε` between `exp (-a * n)` and `1`, where `a > 0` may depend on `b`.

The plus phase comes from the contours (`hasPlusPhase`), and the bound for the time from the box
with plus outside (`randomStart_of_hasPlusPhase`).

The question comes from R. Gheissari and A. Sinclair, *Low-temperature Ising dynamics with random
initializations*, arXiv:2106.11296v4.  From this start they prove a quasi-polynomial bound for
`d ≥ 3`, and in section 1.4 they ask for a polynomial one.  For `d = 2` they have the stronger bound
`N ^ (1 + o(1))`, with `N` sites, at every temperature below the critical one.  The parameter `b` is
their `β`.

The plan of the proof is theirs too (section 1.1): the dynamics stays in its phase for a long
time, within the phase spins that are far away have little influence, and so the torus can be
compared with a small box with plus outside.  For that box their Theorem 3.1 needs only a bound
from the start from all plus, and they put in known bounds from the worst start.  Here a bound
from all plus is proved (`PlusStart.tv_plus_start_le`).  It does not give the exponential rate at
all times that their condition (3.1) asks for, but the proof needs it only at one time.

The theorem is about this one random start and says nothing about other starts.  It needs a low
temperature, `b ≥ b₁`, and does not reach the critical one.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Torus

/-- **The theorem on the torus.** -/
theorem randomStart {d : ℕ} (hd : 2 ≤ d) : RandomStart d :=
  randomStart_of_hasPlusPhase hd (hasPlusPhase hd)

end ColdIsing.Torus
