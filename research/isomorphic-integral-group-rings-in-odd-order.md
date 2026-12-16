---
rg: 2
id: isomorphic-integral-group-rings-in-odd-order
kind: claim
title: "For all distinct odd primes p and q there are p nonisomorphic groups of the same order p^a q^b with isomorphic integral group rings (Garcia-Lucas and Claude, Lean proof registered)"
---
**In plain words.** Take a finite group and form all sums of its elements with integer coefficients. Does this ring, the integral group ring, remember the group? M. Hertweck (Ann. of Math. 154 (2001)) showed that it need not. The groups there have even order, and the method uses the prime 2. This result gives examples of odd order.

**Source.** *Infinite families of odd-order groups with isomorphic integral group rings*, 5 December 2026, [`odd_iso_family.tex`](https://github.com/diegog-l/oddiso/blob/c7a48a90b12910bffead870e2003bd22c2c8e316/odd_iso_family.tex), Theorem A; named author Diego García-Lucas. Lean: [`lean/Challenge.lean`](https://github.com/diegog-l/oddiso/blob/c7a48a90b12910bffead870e2003bd22c2c8e316/lean/Challenge.lean), registered on 9 December 2026 as [PALOMAR-2026-12-09-000028](https://palomar-registry.org/entry?id=PALOMAR-2026-12-09-000028&version=1).

**Status.** Reported, with a Lean proof. Not refereed. The source says that constructions, proofs, text and Lean files were produced by Claude in sessions with the named author, who "declares not to have read the paper in full yet" and plans a human account for the arXiv. The registry records that its own run accepted the Lean proof, with two proof checkers; the only reviewer it names is an AI model, with the outcome "neutral".

**What we checked** (16 December 2026). We read the four Lean statements, the abstract, the introduction and the statements on AI and Lean in the paper, and the registry entry. We did not run Lean and did not check the proof.

## Statement

Let `p` and `q` be distinct odd primes. Put `e = 2` if `p = 3` and `e = 1` if `p ≥ 5`. Let `γ = e + 1 + v`, where `p^v` is the largest power of `p` that divides `q - 1`, and let `f` be the order of `q` in the multiplicative group modulo `p^γ`.

1. There are `p` groups of order `p^(11 + e + γ) · q^(f(p + 3p^2))`, no two of them isomorphic and none a direct product of two smaller groups, whose integral group rings are all isomorphic as rings.
2. The smallest order in this family is `3^16 · 53^60`, and it occurs only for `p = 3`, `q = 53`.

## The question and what was known, by the source

- The isomorphism problem for integral group rings goes back to G. Higman's thesis (1940), with a positive answer for abelian groups. The answer is also yes for metabelian groups (Whitcomb 1968) and for nilpotent groups (Roggenkamp and Scott 1987, Weiss 1988).
- Hertweck's two groups have order `2^21 · 97^28`. The key step there, a counterexample to the normalizer problem, cannot occur in odd order (Jackowski and Marciniak 1987). Hertweck's Habilitationsschrift (2004) lists what a `p`-group for such a construction must satisfy for any prime `p`; the examples here grow out of that analysis.
- Whether the answer is yes for groups of odd order is asked as Problem 2.10 in a survey by L. Margolis. By this result the answer is no.
- Still open, as far as the source knows: whether two nonisomorphic finite `p`-groups can have isomorphic group algebras over a field of characteristic `p`, for odd `p`.

## What it gives us

- If the integral group rings of two groups are isomorphic, so are their group rings over every commutative ring. So nothing that depends only on a group ring as a ring tells these groups apart.
- The groups are finite, so the result says nothing about approximation of infinite groups. We know of no use in this graph yet.
