---
rg: 2
id: a-simple-exchange-ring-is-not-separative
kind: claim
title: "Some simple exchange ring is not separative, so the separativity problem for exchange rings has the answer no"
---

**ESTABLISHED (2026-12-16)** by `non-separative-exchange-ring-from-finite-corner`, given the preprint arXiv 2612.22470. This rests on a preprint that was two days old when we wrote this. We read the statement, not the proof.

A unital ring `R` is an *exchange ring* if for every `a` in `R` there is an idempotent `e` in `aR` with `1 - e` in `(1 - a)R`. It is *separative* if
`A ⊕ A ≅ A ⊕ B ≅ B ⊕ B` implies `A ≅ B` for all finitely generated projective modules `A` and `B`. Ara, Goodearl, O'Meara and Pardo asked in
1998 whether every exchange ring is separative.

**No.** There is a simple unital C\*-algebra `C` that is an exchange ring and is not separative. Its unit is finite, and `M_2(C)` is
properly infinite.

**Whose result this is.** The algebra is due to An, Gong and Liu (Q. An, G. Gong and Z. Liu, [*On simple C\*-algebras of real rank zero*](https://arxiv.org/abs/2612.22470), arXiv 2612.22470, 14 December 2026, Corollary 6.6). That such an algebra settles the problem was
known before: Ara and Goodearl say so in *Leavitt path algebras of separated graphs* ([arXiv 1004.4979](https://arxiv.org/abs/1004.4979)).
The new paper does not mention separativity. We found no place where the two are put together.

**Still open.** The same question for von Neumann regular rings, and for nuclear C\*-algebras of real rank zero.
