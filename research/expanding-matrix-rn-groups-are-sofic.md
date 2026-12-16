---
rg: 2
id: expanding-matrix-rn-groups-are-sofic
kind: claim
title: The Röver–Nekrashevych group of Z^r for any expanding integer matrix is sofic, in particular V_4(Z^2)
distinct_from:
  subexponential-activity-rn-groups-are-sofic: that needs every element of the self-similar group to have subexponential activity; here a unit translation of Z^2 for the matrix 2I has activity at least 2^m, so that theorem does not apply.
  thompson-v-is-sofic: that is the case of the trivial self-similar group; the group here contains V_d, so this gives another proof that V is sofic (r = 1, A = 2); it shares the random pointer idea with the first proof but does not use that theorem.
  amenable-orbit-full-group-subgroups-are-sofic: that needs an invariant probability measure; the groups here have none on Cantor space.
---

**Setting.** Let `L = Z^r`, `r >= 1`, let `A` be an integer `r x r` matrix all of whose complex eigenvalues have
absolute value `> 1`, and `d = |det A|`, so `d >= 2`. Let `X` be a set of representatives of `L/AL`. Every element of
`Lhat = lim L/A^m L` is uniquely `sum_i A^i x_(i+1)` with `x_i` in `X`, which identifies `Lhat` with the Cantor space
`X^omega`. The translations by `L` form a self-similar group. Its Röver–Nekrashevych group `V_d(L)` is the group of all
homeomorphisms `g` of `Lhat` for which there is an `m` such that on each coset of `A^m Lhat`

```text
g(p + A^m y) = p' + A^(m') y      for all y in Lhat,   with p' in L and m' >= 0 depending on the coset p + A^m Lhat.
```

**Theorem.** `V_d(L)` is sofic.

**Special case.** For `r = 2`, `A = 2I` this is `V_4(Z^2)`, the group of all homeomorphisms of `Z_2^2` that are
locally of the form `x -> 2^s x + b` with `s` in `Z` and `b` in `Z[1/2]^2`.

**Relation to the activity theorem.** For `r = 1` the theorem already follows from `subexponential-activity-rn-groups-are-sofic`:
`V_d(L)` does not depend on `X`, and for `A = d` or `-d` and `X = {0,...,d-1}` the `[w]` with `|w| = m` form an interval, so the translation by `k` has
at most `|k|` nontrivial sections at each level. The new content is `r >= 2`. For `A = 2I`, `r = 2`, there are at least `2^m` words among the
`4^m` of length `m` at which the translation by `(1,0)` has a nontrivial section, whatever the digit set `X`: the points `[w] = sum_i 2^(i-1) w_i`, `|w| = m`,
represent `Z^2/2^m Z^2`, so they meet at least `2^m` horizontal lines, and the section at the rightmost point on each line is not trivial.
For `X = {0,1}^2` the number is exactly `2^m`. So subexponential activity is not the boundary of soficity
for these groups.

**More general.** `amenable-self-similar-rn-groups-are-sofic` proves this for every countable amenable self-similar group. The proof here is separate and simpler.

**What is new in the proof.** The random pointer model of Chaudkhari, Juschenko and Muliarchyk (arXiv:2610.25415) moves
whole cells. Here each cell is a finite torus `L/A^M L` of frames. When a group element cuts a cell into pieces, whatever
is attached to that cell is moved frame by frame, by the honest action of the group on pairs (point, scale). Dividing a
frame by `A` is not defined on a finite torus, but it is defined up to an error at the boundary of a fundamental domain,
which is a small part of the torus because `Z^r` is amenable.

Literature checked 2026-12-15: no statement on soficity of these groups was found. The searches were for
Röver–Nekrashevych groups in general, so they include `r = 1`.
