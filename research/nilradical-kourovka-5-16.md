---
rg: 2
id: nilradical-kourovka-5-16
kind: claim
title: Some countable group embeds in no finitely presented group although each of its finitely generated subgroups is a group of complex matrices (Kourovka 5.16, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 14 December 2026:
[record](https://nilradical.ai/results/kourovka-5-16/),
[Lean theorem `K516.kourovka_5_16`](https://github.com/alunik/kourovka-lean/blob/a46e19a0c3c2b6f007b5635072a08af9f70796c5/Kourovka/Problem516/K516/Theorem.lean#L16),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/docs/walkthroughs/5.16.md).
Their record gives credit for earlier work to G. Baumslag, F. B. Cannonito and C. F. Miller III (the bounded case), I. Kazachkov (free subgroups with undecidable membership), J. Yang and X. Zhang (undecidability of free generation, and the cyclic shift), Dugongue (a related shift for braids), F. Berlai and J. de la Nuez González (linearity of graph products).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below, and we followed the proof sketch by hand (see "The idea"). Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

There is a countable group `G` such that

1. every finitely generated subgroup of `G` embeds in `GL_n(C)` for some `n` (which depends on the subgroup);
2. `G` embeds in no finitely presented group.

## The question

Kourovka Notebook 5.16 (arXiv:1401.0300v52), F. B. Cannonito, C. F. Miller III, 1976: is every countable locally linear group embeddable in a finitely presented group? Baumslag, Cannonito and Miller proved in 1977 that it is, even with solvable word problem, if one `n` works for all finitely generated subgroups. **Answer: no** without this bound, as printed.

## The idea

**Labels.** Lean constructs a finitely presented matrix group `L` with a computable list of pairs of words `(p_n, q_n)` such that no program can list the set `S` of all `n` for which `p_n, q_n` generate a free group of rank 2 (a *free pair*). This is close to a recent theorem of Yang and Zhang.

**One step.** For a group `X` let `T(X)` be the group `(L * X)^3` with a letter `r` of order 3 that turns the three coordinates in a circle. For a pair `x, y` in `X` and a number `n` put `A = (p_n, q_n, x)` and `B = (1, 1, y) r`. The words in `A, B` in which `B` has total exponent divisible by 3 form a free group on four words, and in the first coordinate these four words are `p_n, q_n, x, y`.

- *Forward.* If `n ∈ S` and `(x, y)` is a free pair, then so is `(A, B)`, because `p_n, q_n, x, y` are free generators in `L * X`.
- *Backward, through any homomorphism.* Let `f: T(X) → H` be a homomorphism, injective or not, such that `f(A), f(B)` is a free pair. Then `n ∈ S`, and the images of `x, y` (in the first coordinate) are a free pair in `H`. Otherwise some word dies in the first coordinate. By the rotation some word dies in each of the other two. Three nontrivial normal subgroups of a free group have a common element that is not 1, and this word dies in `H`.

**The group.** Let `s_0, s_1, ...` be all elements of `S`. Start with the free group `F` on `a, b`, and embed `F` in `T(F)` by `a ↦ A`, `b ↦ B` with label `s_0`; then `T(F)` in `T(T(F))` in the same way inside the first coordinate with label `s_1`; and so on. `G` is the union. Each step is a matrix group, because free products and finite extensions of complex matrix groups are matrix groups again.

**No finitely presented host.** Suppose `G ≤ H` with `H` finitely presented. A program can list all homomorphisms `T(F) → H`: it writes down images of the generators and waits for proofs of the relations. So it can list all chains that start with the pair `a, b` in `H`, where each member is a homomorphism `T(F) → H` with some label `n` that sends `A, B` to the present pair, and the images of `a, b` in the first coordinate are the next pair. By *backward* only labels from `S` occur. The inclusions of `G` show that every `s_i` occurs. So `S` could be listed, a contradiction.

## What it means for us

- **More than asked:** one field, the complex numbers, is enough, and the finitely presented group may have an unsolvable word problem.
- **Our pages:** (1) Finitely generated matrix groups are residually finite. So `G` is locally residually finite, and therefore LEF and sofic. Being well approximated by finite groups gives no embedding in a finitely presented group, not even if all finitely generated subgroups are linear. (2) By Higman's theorem (relative versions: `kourovka-20-33-higman-relativizes-by-ziegler`) `G` has no presentation that a program can list, on any generating set. Compare `no-universal-lef-group-has-listable-rules`, where a program that lists relations is the obstacle in the other direction.
- **Next question:** can the finitely generated subgroups be groups of *integral* matrices, or even lie in groups in which a right-angled Artin group has finite index? The recent work they build on (Kazachkov, arXiv:2611.37215; Yang and Zhang, arXiv:2612.10525) starts from right-angled Artin groups, and the operation `T` seems to keep this class.
