---
rg: 2
id: gem-bounded-climb-averages-to-zero
kind: claim
title: On a finite set, a product of commutators cannot raise a height at most points if the generators change it by a bounded amount at most points
distinct_from:
  gem-local-point-counts-balance-in-every-group: "That page says that a local count on the group itself always balances. This one is about a height on a finite model, and on many groups such a height exists although no finite model can have it."
---
**Statement.** Let `V` be a finite set, let `s` in `S` be permutations of `V`, and let `w = u_m ... u_2 u_1` be a word in the letters `s` and `s^-1` in
which every `s` occurs as often as `s^-1` (for example a product of commutators). Let `h : V -> R` be any function, and let `C > 0` and `e >= 0` with

1. for each `s` in `S`, `|h(sx) - h(x)| <= C` for all `x` outside a share `e` of `V`;
2. `h(wx) >= h(x) + 1` for all `x` outside a share `e` of `V`.

Then `(m + 1)(1 + mC) e >= 1`. So for small `e` this is impossible, however large `V` is and however far `h` jumps at the bad points.

**Proof (not reviewed).** For `s` in `S` let `c(s, x)` be `h(sx) - h(x)` cut off to the interval `[-C, C]`, and let `c(s^-1, x) = -c(s, s^-1 x)`, which is
`h(s^-1 x) - h(x)` cut off in the same way. Let `a(u)` be the average of `c(u, x)` over `x` in `V`. Then `a(s^-1) = -a(s)`.
Let `x_0 = x` and `x_j = u_j x_(j-1)`, and call `c(u_1, x_0) + ... + c(u_m, x_(m-1))` the clipped climb at `x`. Each `x_(j-1)` runs once through `V` when
`x` does. So the average of the clipped climb is `a(u_1) + ... + a(u_m) = 0`.
Outside a share `(m + 1) e` of `V` no step is cut off and 2 holds, so there the clipped climb is `h(wx) - h(x) >= 1`. At the other points it is at
least `-mC`. If `(m + 1) e <= 1`, then `0 >= 1 - (m + 1)e - (m + 1)e mC`, which is the claim. If `(m + 1) e > 1`, the claim is clear.

**Many groups carry such a height themselves.** Let `Q` be a group of homeomorphisms of the line that commute with `x -> x + 1`, and let the translation
by a whole number `k >= 1` be a product of commutators in `Q`. The central extensions of surface groups of genus at least 2 are examples. Then
`h(g) = g(0)` has bounded change under left multiplication by each generator, and it grows by `k` under the translation. So "there is such an `h`"
is true on the infinite group and false on every good finite model. This is no contradiction: these groups are residually finite, and nothing
forces their finite models to carry an `h`.

## Attempts
What it was for: a group in which every good finite model is forced to carry such a height, for a product of commutators `w`.

- **Height as the logarithm of a multiplicity or an orbit size.** Take `H`, a move `t` with `t H t^-1` inside `H`, and let `h(x)` be the logarithm of the
  size of the `H`-orbit of `x`. One known difficulty is that `h` may fall very far at a few bad points. The clipping above removes this difficulty
  when `t` is a product of commutators. What stays open is condition 1 for the other generators `s`: it asks that the orbits of `H` and of
  `s H s^-1` have comparable size at most points. The obvious way to ensure it is that the two subgroups are commensurable. But if this holds for
  all `s` and `t H t^-1` has finite index `> 1` in `H`, then the index gives a homomorphism from the group to the positive numbers that is not 1
  at `t`, so `t` is not a product of commutators. The two wishes exclude each other.
- **Finiteness is not used in the lemma.** It holds, with the same proof, for a measure preserving action on a probability space and a measurable `h`.
  So the finite size of the model would have to enter in the reason why `h` exists.
- **Only shuffles.** No version for unitary matrices is written here.
- **What would revive it.** A subgroup `H`, not commensurable with its conjugates, for which the relations of the group still bound the change of
  some finite quantity of the model under every generator.
