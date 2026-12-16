---
rg: 2
id: nilradical-kourovka-9-65
kind: claim
title: Some locally soluble group with elements of infinite order is a product AB of two periodic subgroups (Kourovka 9.65, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-9-65/),
[Lean theorem `K965.kourovka_9_65`](https://github.com/alunik/kourovka-lean/blob/340752ade95cb80178f70ec1ad95d8204a9adef1/Kourovka/Problem965/K965/Theorem.lean#L122),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/docs/walkthroughs/9.65.md).
Their record credits Ya. P. Sysak for the question and for earlier work with B. Amberg, R. Grigorchuk and Z. Šunić for the Hanoi Towers actions, S. Godillon for the dihedral action, and L. Bartholdi and S. N. Sidki for the layered closure.

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement, and we followed the proof sketch by hand (see "The idea"). Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

There are a group `G` and subgroups `A, B` such that

1. every finitely generated subgroup of `G` is soluble;
2. every element of `A` and every element of `B` has finite order;
3. every element of `G` is a product `ab` with `a ∈ A`, `b ∈ B`;
4. `G` has an element of infinite order.

This is all in the Lean statement. In the written sketch only: `G` is countable, `A` and `B` are locally finite, and every finitely generated subgroup of `G` has an abelian subgroup of finite index.

## The question

Kourovka Notebook 9.65, Ya. P. Sysak, 1984: is a locally soluble group periodic if it is a product of two periodic subgroups? **Answer: no.** The question is answered as printed. For soluble groups the answer is yes (the Notebook says so in Problem 16.38). So no example is finitely generated: a finitely generated locally soluble group is soluble.

## The idea

Two reflections `a, b` generate an infinite dihedral group, which has elements of infinite order. But `⟨a⟩⟨b⟩` has only four elements. The idea is to let the choice between `a` and `b` be made separately in each branch of a tree.

**The two reflections.** Words in the letters 0, 1, 2 form a tree with three branches at each vertex. The involution `a` passes over the zeros at the beginning and exchanges 1 and 2 in the first other letter. The involution `b` passes over the ones and exchanges 0 and 2. Put `t = ab` (first `b`, then `a`). Then

`t(0w) = 1w`, `t(1w) = 2b(w)`, `t(2w) = 0a(w)`, so `t³(0w) = 0t(w)`.

If `t` had finite order `m`, then `m = 3k`, because `t` permutes the first letters in a cycle of length 3, and then `t^k = 1`. So `t` has infinite order. Let `D = ⟨a, b⟩`.

**The groups.** Below each vertex `v` a tree automorphism `g` acts by another one, its section `g_v`. For a group `H` with the sections of its elements again in `H`, let `L_n(H)` be the group of all `g` with `g_v ∈ H` for the words `v` of length `n`, and `L(H)` the union of these groups. Put

`G = L(D)`, `A = L(⟨a⟩)`, `B = L(⟨b⟩)`.

Since `L_{n+1}(H) = L_n(H)³ ⋊ S_3`, each `L_n(D)` is soluble, and each `L_n(⟨a⟩)` and `L_n(⟨b⟩)` is finite.

**Why G = AB.** The sections of `ab` and `ba` at the first level lie in `{1, a, b}`. So a word of length `m` in `a, b` has sections of length at most `(m+1)/2`, and deep enough in the tree every section of a given `g ∈ G` is 1, `a` or `b`. Let `y` fix all words of that length and act below each of them by `b` where `g` does, and trivially elsewhere. Then `y ∈ B`, and all sections of `gy^{-1}` at this level are 1 or `a`, so `gy^{-1} ∈ A`.

## What it means for us

- **More than asked:** `A` and `B` are locally finite and `G` is locally virtually abelian, so `G` is even elementary amenable (our remark). An exact factorisation into two locally finite groups therefore does not make a group periodic, even when every finitely generated subgroup is virtually abelian.
- **Our pages:** none is touched. We have no page on factorised groups.
- **Worth learning:** a factorisation that fails for a group can hold for its closure under independent choices in the branches. All that is needed is that long words have short sections. The same recipe gives a group `G = AB` for every contracting group whose nucleus is the union of two finite groups that are closed under taking sections. If the contracting group is soluble and the root permutations are kept soluble, `G` is locally soluble (our remark, by the same proof).
- **Next question:** in the example the orders of the elements of `A` and `B` are not bounded, and the primes 2 and 3 both occur. Is `G = AB` periodic if `G` is locally soluble and `A`, `B` are `p`-groups for the same prime `p`, or have finite exponent? We did not find this in the Notebook. We have not searched the literature on factorised groups.
