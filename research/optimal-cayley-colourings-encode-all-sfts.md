---
rg: 2
id: optimal-cayley-colourings-encode-all-sfts
kind: claim
title: "Optimal colourings of Cayley graphs of G x Z encode every subshift of finite type over G: invariant random optimal colourings characterise amenability, and the chromatic number of Cayley graphs of Z^3 is not computable"
---

For a finite symmetric generating set `T` of a group `Γ`, not containing `1`, the Cayley graph `Cay(Γ,T)` has the edges `{γ, γt}`. Its chromatic number `χ` is finite. An *optimal colouring* is a proper colouring with `χ` colours. The group acts on the compact space of optimal colourings by left translation. An *invariant random optimal colouring* is a probability measure on this space that is invariant under the action.

**Theorem.** Let `G` be a finitely generated group.

1. If `G` is amenable, every Cayley graph of `G x Z` has an invariant random optimal colouring. If `G` is not amenable, some Cayley graph of `G x Z` has none; it has not even one that is invariant under `G` alone.
2. There is no algorithm that computes the chromatic number of `Cay(Z^3,T)` from the finite set `T`. The same holds for `Z^d` with any fixed `d >= 3`.
3. There is a Cayley graph of `Z^3` for which every optimal colouring has a cyclic group of periods: no optimal colouring is periodic in two independent directions. And there is a Cayley graph of `Z^3` that has no computable optimal colouring.

So a finitely generated group `G` is amenable if and only if all Cayley graphs of `G x Z` have invariant random optimal colourings.

**The principle behind it.** Let `X` be a nearest neighbour subshift of finite type over `G`, possibly empty: a finite alphabet `A`, a finite symmetric generating set `S`, and for each `s` in `S` a rule which pairs of letters may stand at `g` and `gs` (the rule for `s^{-1}` is the reversed rule for `s`; this is no restriction). Every subshift of finite type can be rewritten in this form, with patterns on a large ball as new letters. Let `X^-` be the subshift with all rules reversed (the letter at `gs` and the letter at `g` have to satisfy the rule for `s`). There are a number `k` and a finite symmetric generating set `T` of `G x Z`, both computed from the rules, such that

- `χ(Cay(G x Z, T)) >= k`, with equality if and only if `X` or `X^-` is not empty;
- in every `k`-colouring, the set of points of one colour is a drawing of one configuration of `X` or of `X^-`, and this configuration depends continuously and equivariantly on the colouring.

So whatever local rules can force in `G`, optimal colourings of a homogeneous graph can force as well: *for every nonempty `X` there is a Cayley graph of `G x Z` whose space of optimal colourings has a continuous equivariant map to `X`.* If `X^-` is empty, the graph above does it. If not, use the graph for `Y = X x X^-` (pairs of letters, both rules at once): `Y` is not empty, `Y^-` is `X^- x X`, and both `Y` and `Y^-` project to `X`. (This last remark is due to the AI agent that read the page.)

**In plain words.** A colouring with as few colours as possible has no freedom along the factor `Z`: the graph contains complete graphs with `k` points there, so each colour must appear exactly once in each of them. The points of one colour therefore form a pattern above each `g`. The connection set is made so that, up to translation, only finitely many patterns are allowed, one for each letter and its mirror image, and so that neighbouring patterns have to fit like dominoes.

**The question behind part 1.** R. Lyons and O. Schramm asked in 1997 (unpublished; printed in Lyons and Nazarov, *Perfect matchings as IID factors on non-amenable groups*, [arXiv:0911.0092](https://arxiv.org/abs/0911.0092), Section 5): *if `G` is a Cayley graph of chromatic number `χ`, then is there a random invariant `χ`-coloring?* It is also Problem 6.66 in Kechris and Marks, *Descriptive graph combinatorics* (version of 2020). **The first negative answer that we know is not ours.** It is due to A. Ferudun, *A Cayley graph with chromatic number three and no invariant random three-coloring*, [doi:10.5281/zenodo.23309994](https://doi.org/10.5281/zenodo.23309994) (12 October 2026), for the group `(C_5 * (C_2 x C_2)) x C_2`, with `χ = 3` and degree 7. By its own description it is an AI-assisted preprint without independent review. We have read only its abstract, and we do not use it. Part 1 says in which groups `G x Z` the phenomenon occurs: exactly where `G` is not amenable. In particular it occurs in groups without torsion, such as `F_2 x Z`. The amenable half is the easy half and was known (Lyons and Nazarov say so in the same place).

**The question behind part 2.** For Cayley graphs of abelian groups, Cervantes and Krebs, *Chromatic numbers of Cayley graphs of abelian groups: a matrix method*, [arXiv:2303.06262](https://arxiv.org/abs/2303.06262), write: "no set of methodical procedures for determining the chromatic number of an abelian Cayley graph currently exists". By part 2 no procedure can exist that works for all of them. It was known that the chromatic number is NP-hard to compute for finite cyclic groups (Codenotti, Gerace and Vigna, quoted in the same paper), and that many problems about periodic graphs in the plane are undecidable. A Cayley graph looks the same from each of its points, so the dominoes cannot be drawn into the graph itself; they have to appear in the colour classes.

**What was known about the method.** That one set in `Z^2 x (finite group)` can carry the rules of a domino problem, through conditions on the differences of the values of a function, is the idea of Greenfeld and Tao, *Undecidable translational tilings with only two tiles, or one nonabelian tile*, [arXiv:2108.07902](https://arxiv.org/abs/2108.07902), who call such conditions functional equations. We use conditions of the type `h(gs) - h(g) in D_s`. The inputs from outside are Berger's theorem (the domino problem in `Z^2` is undecidable, 1966), the existence of aperiodic sets of dominoes, and the theorem of Hanf and Myers (1974) that some finite set of dominoes tiles the plane but has no computable tiling.

**What stays open.**

- Is the chromatic number of Cayley graphs of `Z^2` computable? For `Z` it is, because there an optimal colouring can be chosen periodic.
- Can the factor `Z` be left out in part 1? That is, does every finitely generated non-amenable group itself have a Cayley graph without an invariant random optimal colouring? We do not know this for free groups.
- The sets `T` here are huge. Ferudun's graph has degree 7.

**Search.** On 16 December 2026 we looked with several web searches and in the titles on arXiv and in the DataCite registry (which contains Zenodo) for a characterisation of amenability by optimal colourings, for undecidability of chromatic numbers of Cayley graphs, and for Cayley graphs with only non-periodic optimal colourings. We found no earlier text with parts 1, 2 or 3, apart from Ferudun's example. We did not search MathSciNet or zbMATH.

**Status.** Proved in `optimal-cayley-colourings-encode-all-sfts-proof`, by hand, by an AI agent. Read by one fresh AI agent, by hand, who found the mathematics correct and asked for repairs of wording and for the argument with `Y` above (see the review file); these were made afterwards and not read again. No human expert so far. The theorems of Berger and of Hanf and Myers are cited, not checked. A first version of the two lemmas, with a vector space over `Z/5` in place of `Z/k`, was confirmed by exact enumeration in 18 cases with at most 3 letters (9 rules for each of the groups `Z/6` and `S_3` in the role of `Z/6`; for `S_3` the mirror images do not occur); the version printed here has not been run on a computer.
