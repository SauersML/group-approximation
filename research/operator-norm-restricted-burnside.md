---
rg: 2
id: operator-norm-restricted-burnside
kind: claim
title: Every finitely generated bounded-exponent subgroup of a norm matrix corona is finite
distinct_from:
  corona-restricted-burnside-equals-power-law-moduli: that is the established equivalence of this statement with a finite family of dimension-free matrix inequalities; this is one side of that equivalence, stated as the structural question.
  corona-commuting-torsion-lifts: that concerns commuting torsion families, where finiteness of the generated subgroup is automatic (a f.g. abelian group of exponent N is finite) and the content is exact lifting; here finiteness is the whole question and no lifting is claimed.
  finite-group-corona-tail-exactification: that assumes the group is finite and exactifies; this asks whether it is finite.
artifacts:
  - research/artifacts/opnorm-burnside-dossier-2026-08-24.md
---

Let `Q = (prod_n M_(d_n)) / (oplus_n M_(d_n))` be a norm matrix corona. Then
every finitely generated subgroup of `U(Q)` of finite exponent is finite.

This is the structural statement that remains after stripping the program of
property `(T)`, Leavitt coefficients, traces, normalized Hilbert--Schmidt
norms, Hamming distance, corners, rank, lamps, amplification and the
compression: it mentions only a corona, a generating set and an exponent.

## Attempts

1. **Reduce to finitely many matrix inequalities.** Done, and it is the
   established `corona-restricted-burnside-equals-power-law-moduli`: for each
   `(m,N)` this statement is *equivalent* to
   `matrix-restricted-burnside-gap`. That is the live route
   (`corona-burnside-from-power-law-moduli`), and it moves the hole out of
   the corona and into a single dimension. The remaining difficulty is
   recorded there, not here.

2. **Exactify first, then quote restricted Burnside.** If a corona subgroup
   of exponent `N` could be represented by coordinatewise exact exponent-`N`
   matrix groups, Schur's theorem (a f.g. periodic linear group is finite)
   plus `restricted-burnside-finiteness` would bound each coordinate group by
   `|R(m,N)|` and finish. Exactification is available for commuting families
   (`corona-commuting-torsion-lifts`) and for representations of a group
   already known finite (`finite-group-corona-tail-exactification`), and in
   neither form does it apply. Dies at the same point as attempt 1.

3. **Look for a counterexample instead.** Nothing found, and several natural
   sources are ruled out. Exact finite-dimensional representations cannot
   witness a failure (Schur plus Mal'cev). The left regular representation of
   an infinite bounded-exponent group is infinite-dimensional, so it is no
   counterexample -- but it does show no purely C*-algebraic argument can
   assert that bounded exponent is incompatible with unitaries, which is the
   content of `universal-relations-cannot-force-proper-infiniteness`. Large
   trivial blocks and tensor amplification are defeated by
   `finite-order-unitary-has-uniform-opnorm-gap`. Normalized Hilbert--Schmidt
   or Hamming approximations of periodic groups do not become operator-norm
   approximations -- a permutation moving one point already has operator-norm
   defect of order one -- so known periodic sofic/hyperlinear phenomena do
   not refute it either.

4. **LEF free Burnside groups.** A bounded-exponent LEF group would be
   directly relevant, since exact finite local models give operator-norm
   local models. The status of LEF and soficity for the large free Burnside
   groups is delicate in exactly the range that matters here, and no theorem
   supplying the counterexample was found. This is the check to run before
   investing in a proof: a proof of `matrix-restricted-burnside-gap` may turn
   out to be equivalent to a strong LEF statement for Burnside groups.

- **What it would cost, and small elements** (17 December 2026, by one AI agent, read by a second one, who found no error). This is not an attempt: no engine was found.
  1. *It is at least as hard as a hyperbolic group that is not MF.* For `m ≥ 2` and large odd `N` the free Burnside group `B(m,N)` is a limit of hyperbolic groups, by `free-burnside-is-a-limit-of-hyperbolic-groups`, and being MF passes to limits, by `local-approximation-properties-are-marked-closed`. For such `N` the group `B(m,N)` is infinite, so the statement of this page would say that it is not MF. So if `B(m,N)` is not MF, some hyperbolic group is not MF, and that group is not residually finite either. The same holds for every single group of finite exponent that is a limit of hyperbolic groups. Compare `nonsofic-free-burnside-gives-nonsofic-hyperbolic-group`.
  2. *The basic form of compression cannot be hidden in it.* In a group in which every element has finite order, no subgroup is conjugate to a proper part of itself: if `t H t^(-1) ⊂ H` and `t^k = 1`, then `H = t^k H t^(-k) ⊂ t H t^(-1)`. This does not cover the form with two commuting subgroups that branch into each other.
  3. *Small elements.* Let `P` be a group of exponent `N` in the unitary group of a matrix corona, and `g` in `P` with `||g - 1|| < 1/2`. Then the normal closure of `g` in `P` is nilpotent. So if `P` is infinite and simple, every element other than 1 has distance at least 1/2 from 1.
     *Proof.* Put `r = ||g - 1||`. For unitaries `||[a,b] - 1|| ≤ 2 ||a-1|| ||b-1||`. So a commutator of `j` conjugates of `g` and `g^(-1)`, bracketed from the left, has distance at most `(2r)^(j-1) r` from 1. An element of `P` other than 1 has an `N`-th root of unity other than 1 in its spectrum, so its distance from 1 is at least `2 sin(π/N)`. Since `2r < 1`, for some `j` all these commutators are 1, and the group generated by the conjugates of `g` is nilpotent. If `P` is infinite and simple, this group is `P` or 1, and `P` is not nilpotent. QED
     For finite linear groups arguments of this kind are classical (from memory, no source looked up). It is no engine: nothing in a group of bounded exponent forces an element to be small, and every finite simple group of exponent `N` obeys the lemma.
  4. *Paths.* (a) A group of finite exponent that is not a limit of hyperbolic groups, so that point 1 does not apply. (b) A hyperbolic group that is not MF, directly. (c) The other direction: an infinite finitely generated group of finite exponent that is locally embeddable into finite groups, see `lef-burnside-groups-iff-finite-simple-limits`. It would close the question with "no".
