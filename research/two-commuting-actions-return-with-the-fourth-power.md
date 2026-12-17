---
rg: 2
id: two-commuting-actions-return-with-the-fourth-power
kind: claim
title: For two commuting, jointly ergodic actions of any group, the triple intersection has measure at least μ(A)^4 - ε for a set of g that K(ε) translates cover; so every dense subset of G × G, G any finite group, has popular corners
distinct_from:
  multiple-averages-converge-for-every-countable-group: that is the convergence theorem for averages; this is a sharp lower bound for return probabilities that is proved with it.
  szemeredi-theorem-for-all-countable-groups: that gives, for any number of actions and without ergodicity, some positive lower bound; this gives the bound μ(A)^4 - ε for two jointly ergodic actions.
---
Let `Γ` be any group. Let `T_1` and `T_2` be measure-preserving actions of `Γ` on a probability space `(X, μ)` such that `T_1^g` and `T_2^h` commute for all `g, h ∈ Γ`. They are *jointly ergodic* if every set that is invariant under both actions has measure 0 or 1.

**Theorem.** For every `ε > 0` there is a number `K(ε)` with the following property. For every group `Γ`, all commuting and jointly ergodic actions `T_1, T_2` of `Γ` and every measurable set `A`, let

    R = { g ∈ Γ : μ(A ∩ T_1^g A ∩ T_1^g T_2^g A) > μ(A)^4 - ε }.

Then there are sets `F, F' ⊂ Γ` with at most `K(ε)` elements such that `RF = Γ` and `F'R = Γ`.

The number `K(ε)` does not depend on the group, the actions or the set. The group need not be amenable or countable.

**Status.** Proved by hand on 2026-12-16, on the page `two-commuting-actions-return-with-the-fourth-power-proof`. It uses Theorem C of `multiple-averages-converge-for-every-countable-group`. Read by nobody else yet.

**All finite groups.** *Let `G` be a finite group and `B ⊂ G × G` a set with `β|G|²` elements. For at least `|G|/K(ε)` elements `g` of `G`,*

    |{ (x, y) : (x, y), (gx, y), (gx, gy) ∈ B }| >= (β^4 - ε)|G|².

This is the theorem for `X = G × G`, where `T_1` and `T_2` are the left multiplications in the first and in the second coordinate. They are jointly ergodic, since `G × G` acts transitively on itself. (The theorem speaks of `g^{-1}` in place of `g`; this does not change the number of elements.) If `|G| > K(ε)`, there is such a `g ≠ 1`. In other words, a dense subset of `G × G` has many corners with the *same* `g`. For a compact group `G` with Haar measure the same holds, with "a set of measure at least `1/K(ε)`" in place of "at least `|G|/K(ε)` elements": the theorem allows every group, so take `G` without its topology.

These are the corners of Bergelson, McCutcheon and Zhang. In the variables `x^{-1}g^{-1}`, `y` in place of `x`, `y` they are the triples `(a, b), (ag, b), (a, gb)` that Solymosi studied. The triples `(x, y), (gx, y), (x, gy)` are another pattern if `G` is not abelian, and nothing is said about them here.

**Dense sets in groups that are not amenable.** S. Farhangi's paper (hexagonmath.org, 2612.01756v2) defines a density `d(B)` for all subsets `B` of a countable group; for amenable groups it is the upper Banach density. Its Theorem 1.2 is a correspondence principle for this density with an *ergodic* system. Take this for the group `Γ × Γ`, for example for `Γ` a free group. The actions `T_1^g = T_{(g,1)}` and `T_2^g = T_{(1,g)}` are then jointly ergodic, and we get: *for every countable group `Γ` and `B ⊂ Γ × Γ` let `R'` be the set of all `g` with*

    d( B ∩ (g,1)^{-1}B ∩ (g,g)^{-1}B ) > d(B)^4 - ε.

*Then `K(ε)` left translates of `R'` cover `Γ`, and so do `K(ε)` right translates.* For amenable groups this is Theorem 0.2 of Chu and Zorin-Kranich, except for the uniform `K(ε)`.

**Why all countable groups are needed even for finite groups.** The constant `K(ε)` for all finite groups comes from a limit: if there were no such constant, bad examples `G_1, G_2, ...` would give one bad example for a countable subgroup of their ultraproduct. Such a subgroup is in general not amenable; it can contain a free group. So the theorem for amenable groups is not enough, and one needs a theorem for groups about which nothing is assumed. The same step turns every statement "for each countable group the set of good `g` is syndetic" into one with a constant, if the hypotheses pass to ultraproducts. Joint ergodicity does.

**The bound.** The exponent 4 is the right one for finite groups: for every sequence of finite *abelian* groups with `|G| -> ∞` the best possible bound is at most `β^{4-o(1)}` for `β -> 0` (J. Fox, A. Sah, M. Sawhney, D. Stoner and Y. Zhao, *Triforce and corners*, arXiv:1903.04863, the corollary on popular corners). For infinite amenable groups the exponent cannot be 3 (Chu and Zorin-Kranich, Theorem B.1). Joint ergodicity cannot be left out: V. Bergelson, B. Host and B. Kra (*Multiple recurrence and nilsequences*, Invent. Math. 160 (2005)) showed that already for `Γ = Z` and `T_1 = T_2` not ergodic no power of `μ(A)` is a lower bound. For four commuting actions no power works even with ergodicity (the same paper, Theorem 1.3, as quoted by Chu and Zorin-Kranich). For three actions the finite form of such a bound fails for corners in `{1, ..., N}³` (Fox and others, the theorem on corners in dimension 3).

**What was known.**
- `Γ = Z`: Q. Chu, *Multiple recurrence for two commuting transformations*, Ergodic Theory Dynam. Systems 31 (2011).
- Countable amenable `Γ`, without the uniform constant: Q. Chu and P. Zorin-Kranich, *Lower bound in the Roth theorem for amenable groups*, arXiv:1309.6095, Theorem 0.1. **Our proof follows theirs.** New ingredients are the mean of Theorem C in place of averages over Følner sets, and the ultraproduct at the end. Satedness is due to T. Austin.
- Groups without unitary representations of finite dimension, countable or not, and classes of finite groups whose ultraproducts are of this kind, such as the finite simple groups: V. Bergelson, D. Robertson and P. Zorin-Kranich, *Triangles in Cartesian squares of quasirandom groups*, arXiv:1410.5385 (Theorem 1.5 and Corollary 1.6, as quoted by Jamneshan and Pan), with a constant that depends on the class. Their step from finite groups to an ultraproduct is the model for ours. In that case much less structure is needed, since there are no almost periodic functions.
- Corners in all large finite groups, without a bound for a single `g`: J. Solymosi, *Roth type theorems in finite groups* (arXiv:1201.3670, Theorem 2.1 in our count), by triangle removal.
- The same `g` for many corners, *abelian* groups: M. Mandache (arXiv:1804.03972) for `F_p^n`; A. Berger, *Popular differences for corners in abelian groups* (arXiv:1909.12350, Theorem 1.1 in our count) for all compact abelian groups, with a constant that depends only on `β` and `ε`. By the work of Fox and others the bound there is even somewhat better than `β^4` for small `β`. **So for finite abelian groups our statement is known.**
- The same `g` for many corners, *quasirandom* groups, that is, groups without nontrivial representations of small dimension: T. Austin, *Ajtai-Szemerédi theorems over quasirandom groups* (arXiv:1503.08746), Theorems C and D, with the bound `β^4 - ε` and with explicit constants, which we do not have.
- What is left for finite groups is the range between these two: groups that are neither abelian nor quasirandom. There we found no earlier bound for a single `g`.
- Any number of actions of any countable group, not necessarily ergodic, with some positive bound in place of `μ(A)^4`: S. Farhangi's Theorem 1.3, see `szemeredi-theorem-for-all-countable-groups`. Its constants depend only on the number of actions and on `μ(A)`. So it also answers the question of A. Jamneshan and M. Pan (*Uniform syndeticity in multiple recurrence*, arXiv:2208.02833, Section 1.2) whether their constants can be chosen for all amenable groups at once.

**Search** (2026-12-16): this repository; the titles of OpenAI's preprints; eight web searches (popular corners in finite groups, Khintchine type recurrence without amenability, uniform syndeticity); the texts of the papers of Chu and Zorin-Kranich, of Bergelson, Robertson and Zorin-Kranich, of Jamneshan and Pan, and of Farhangi; the introductions of the papers of Mandache, Berger, Solymosi, Austin, of Fox and others, and of Sah, Sawhney and Zhao on patterns without a popular difference (arXiv:2004.07722). We found no earlier proof for groups that are neither amenable nor without representations of finite dimension, and none for all finite groups. The papers that cite these have not been looked through; a separate search is under way. This is not a priority claim.
