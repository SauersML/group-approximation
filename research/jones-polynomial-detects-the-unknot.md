---
rg: 2
id: jones-polynomial-detects-the-unknot
kind: claim
root: true
title: "Jones unknot conjecture: a knot whose Jones polynomial is 1 can be untied (open)"
---

**OPEN, as far as we know.** One paper of June 2026 announces a proof; we found no check of it by others. No counterexample is known. This page is a record of 17 December 2026 and proves nothing new.

**In plain words.** To every knot in a closed loop of string one can assign a polynomial, the Jones polynomial, which does not change when the string is moved about. For the loop without a knot it is 1. Is it 1 only for that loop? If so, a simple calculation would tell whether a loop is really knotted.

**The question** goes back to V. Jones, who found the polynomial in 1984. In the K3 problem list of 2026 it is Problem 1.24.

## What is known, all by others

* **All knots with at most 24 crossings:** R. Tuzun and A. Sikora, [Verification of the Jones unknot conjecture up to 24 crossings](https://arxiv.org/abs/2003.06724), J. Knot Theory Ramifications 30 (2021), by computer. Before it, up to 22 and 23 crossings by the same authors.
* **An announced proof for all knots:** A. Carmi and E. Cohen, [On trivial Jones-Vassiliev polynomials](https://arxiv.org/abs/2606.22410), 21 June 2026, by finite-type invariants. We have not read it.
* **Braids with four strands,** the smallest case that is left open among closed braids: D. Korzun, E. Lanina and others, [Closed 4-braids and the Jones unknot conjecture](https://arxiv.org/abs/2402.02553), 2026.
* **Links are different:** there are links with more than one component that cannot be pulled apart and have the Jones polynomial of separate circles (M. Thistlethwaite; S. Eliahou, L. Kauffman and M. Thistlethwaite).
* **A richer invariant does it:** Khovanov homology, from which the Jones polynomial can be read off, detects the unknot (P. Kronheimer and T. Mrowka, 2011). So the question is whether the shorter version of this information is enough.

The last two points are well known; we did not look them up for this page.

## Where to look for a counterexample

A. Sikora, [Tangle equations, the Jones conjecture, slopes of surfaces in tangle complements, and q-deformed rationals](https://arxiv.org/abs/2005.08162), suggests a search that uses topology only. F. C. Köse, [On amphichirality of symmetric unions](https://arxiv.org/abs/2111.08765), excludes one family of candidates.

## Attempts

No road to a proof of our own was worked out. A computer search for a counterexample through closed braids with 3 to 5 strands found none; it was stopped on 17 December 2026 and proves nothing (`experiments/jones-unlink-bands-2026-12-17/`).

**Status (2026-12-17).** Compiled by an AI agent from two web searches; the papers were seen in search results, not read.
