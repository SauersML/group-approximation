---
rg: 2
id: magnus-staggered-chain-sofic
kind: claim
title: The staggered Magnus chain of a one-relator kernel is sofic
distinct_from:
  linton-shell-sofic: that is the rational-derived picture of the same difficulty — a semidirect product of the radical by a free group; this is the Magnus picture — a bi-infinite amalgam over free edge groups. Fox--Magnus descent now links their first-order quotients, but no second-order translation across `R'` is known, so a proof of either open claim is still not a proof of the other.
  one-relator-fox-magnus-descent-to-derived-linton-radical: that uses the relation module to close the quotient modulo `R'`; this asks for soficity of the full bi-infinite nonabelian chain beyond exactly that first-order boundary.
  one-relator-groups-sofic: that is the question in full; this is the specific amalgamation theorem that would close it through the Magnus hierarchy, and is strictly weaker than closure under amalgamation over arbitrary free subgroups.
  sofic-radical-soficization: that identifies the sofic radical as the kernel of soficization, a construction applied to an arbitrary group; this is an amalgamation statement about a specific bi-infinite chain of one-relator pieces, and no radical or soficization appears in it.
  no-magnus-hierarchy-one-relator-groups-sofic: that is the rigid remainder, torsion-free groups whose Magnus piece admits no relative amenable hierarchy in any basis; this asks for every staggered kernel, with no rigidity hypothesis, so that class is contained in this one.
artifacts:
  - research/artifacts/one-relator-soficity-audit-2026-08-17.md
---

**ESTABLISHED (2026-12-15)** through `magnus-staggered-chain-sofic-via-son`. Every one-relator group is sofic, by Son, arXiv:2610.02213, Theorem 1.1, a preprint.

Let `G = <a, t | w>` be a two-generator one-relator group with an
epimorphism `χ : G ↠ Z` arranged (after Nielsen moves) so that the exponent sum
of `t` in `w` is zero.  Put `a_i = t^{-i} a t^i`, write the relator as
`W_0 = W_0(a_m, …, a_n)` with `m` and `n` the extreme indices occurring, and let
`W_i` be its shifts.  Then

    K = ker χ = < a_i (i ∈ Z) | W_i (i ∈ Z) >

is the bi-infinite iterated amalgam of the one-relator pieces
`B_i = <a_{m+i}, …, a_{n+i} | W_i>` over the free Magnus subgroups
`C_i = <a_{m+i+1}, …, a_{n+i}>` (Freiheitssatz).

By [[groups-with-staggered-presentations-are-coherent]], every such infinite
staggered chain `K` is coherent. This is a genuine finiteness theorem for all
of its finitely generated subgroups, but it does not imply the finite
permutation approximations required below.

Claim: every such `K` is sofic.

Because `G/K ≅ Z` is amenable and soficity passes to subgroups, `G` is sofic
**iff** `K` is.  So this is not a convenience reformulation — for such a `χ` it
is the whole question, and it routes to [[one-relator-groups-sofic]] via
`one-relator-sofic-via-magnus-staggered-amalgam`.

## Why it is weaker than what one would otherwise ask for

The obvious sufficient statement — "an amalgam of sofic groups over a free
subgroup is sofic" — is a general permanence property nobody has and which would
be a major theorem in its own right.  This claim asks for it only for chains
that actually arise from a one-relator kernel: the vertex groups are shorter
one-relator groups, the edge groups are Magnus subgroups of them, and the
embeddings are the two Freiheitssatz inclusions of consecutive windows.  That is
a much smaller class, and the one-relator origin is the only leverage available.

## Attempts

1. **Rank-one edge groups.**  *Reduces to a shorter relator, does not close.*
   If `n - m <= 1`, every edge group `C_i` is cyclic. Amalgams of sofic groups
   over amenable subgroups are sofic, and soficity passes to directed unions and
   to extensions by `Z`. So `G` is sofic **iff** the piece
   `B_0 = <a_m, a_{m+1} | W_0>` is sofic. The earlier wording said the claim was
   "already established" on `n - m <= 1`, but it overlooked that the vertex
   groups must themselves be sofic. `B_0` is again a one-relator group on at most
   two generators, so this step is a descent: the overlap-rank-one descent of
   [[unpeelable-extreme-one-relator-groups-sofic]] attempt 5.
   - If `n = m`, `B_0` is cyclic.
   - Otherwise `w` has at least two `t`-letters, so `|W_0| <= |w| - 2`.

   With that attempt's census (every `<a,t | w>` with `|w| <= 14` is sofic), the
   sub-family `n - m <= 1` is sofic whenever `|w| <= 16`. Beyond that it is open,
   exactly as far as shorter relators are.
2. **Induct on relator length.**  *Dies on the window, not on the edge.*  The
   pieces `B_i` are shorter one-relator groups, so induction looks available —
   but a finite interval of the chain is **not** a one-relator group. It carries
   several staggered relators `W_i`. Jaikin-Zapirain--Linton now prove that
   every such finite staggered window is coherent, but the induction hypothesis
   needed here is soficity, so the induction still never starts. The distinction
   matters because "each piece is a smaller one-relator group" is true and
   misleading in the same breath.
3. **Rank `>= 2` edge groups via general amalgamation permanence.**  *Dies for
   want of a theorem.*  When `rank C_i = n - m >= 2` the edge group is a
   nonamenable free group and nothing in the standard permanence toolkit
   applies.
4. **Recent graph-of-groups soficity results.**  *Dies on hypothesis mismatch.*
   Gao--Kunnawalkam Elayavalli--Mj (arXiv:2408.11724) handle doubles and graphs
   with identical or separability-controlled edge embeddings.  A Magnus HNN uses
   **two distinct** embeddings of the free associated subgroup into the base,
   and nothing identifies them or supplies the separability hypothesis.  This is
   the same wall Berlai reports, and the same one the earlier Magnus/HNN
   experiments in this corpus keep meeting. This is a failure of that
   general shortcut, not a negative conclusion about each example:
   [[berlai-mixed-conjugator-example-is-sofic]] now closes the asymmetric
   three-index example through a different sequence of cyclic amalgams.
5. **Turn the obstruction into a witness.**  *Deferred, and the negative
   counterpart.*  Rather than prove the chain sofic, show for a specific
   `π(w) = 2` relator that the finite permutation models of the free-edge
   amalgam violate a rigidity inequality — the shape of attack in
   [[nonsofic-one-relator-group]] attempt 6.  No candidate inequality exists, and
   local indicability rules out the Kun--Thom style of one.
6. **Pass to first-order Fox lamps.**  *Completed, but not a completion of this
   claim.*  [[one-relator-fox-magnus-descent-to-derived-linton-radical]] shows
   that the mod-`k` Magnus map has kernel exactly `R'` in the Linton picture and
   gives a finite-lamp wreath embedding of the quotient.  The free-edge
   coupling that remains here is therefore genuinely second-order and cannot
   be removed by iterating abelian relation modules in the `k = 1` perfect
   regime.

## Additional positive families (2026-09-07)

[[triangular-conjugate-bs-chains-are-sofic]] proves that every strictly
triangular chain of conjugated Baumslag-Solitar relations is sofic by
processing finite relator sets backwards. The conjugator must be a
conjugate of a nonzero power of a later generator; this ensures every
cyclic attaching map is injective.

[[one-sided-conjugator-one-relator-groups-are-sofic]] applies that theorem
to cyclic kernels. [[single-block-conjugator-one-relator-groups-are-sofic]]
also handles all orders and collisions of the three indices arising from
`w=b^p a^s b^q`, using cyclic HNN extensions and root adjunctions where
needed. These results close concrete higher-overlap cases. The assertion
about all staggered kernels remains open.

## Peelable extremes (2026-09-11)

[[peelable-extreme-one-relator-groups-are-sofic]] closes every chain whose top
or bottom letter forms one syllable, or two syllables of equal absolute
exponent, in `W_0`. The window step `S_(j-1) *_(F_j) B_j` is then at most two
cyclic amalgams or HNN extensions of `S_(j-1)`, whatever the overlap rank.
What remains open is the unpeelable class
[[unpeelable-extreme-one-relator-groups-sofic]].
