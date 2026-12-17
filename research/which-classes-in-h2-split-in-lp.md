---
rg: 2
id: which-classes-in-h2-split-in-lp
kind: claim
title: "The classes in H^2 that split measurably in L^p form a filtration: jumps at 1/D for nilpotent groups, exactly at 1 for surface groups, and no splitting at all for some lattices"
distinct_from:
  untwisting-a-central-extension-costs-its-distortion: "That gives the critical exponent of one extension from its distortion; this puts all classes of a group together and treats surface groups and some lattices."
---

**Setting.** Let `Γ` be a finitely generated group, and `c` a class in `H^2(Γ; Z)`, given by a cocycle `c(g, g')`. We say that `c` *splits in `L^p`* if there are an action of `Γ` on a standard probability space `(X, μ)` that preserves `μ`, and measurable functions `β_g: X -> R`, all in `L^p`, with

```text
β_g(g'x) + β_g'(x) - β_(gg')(x)  =  c(g, g')     for almost all x.
```

For `p = 0` the functions need only be measurable. Let `F_p(Γ)` be the set of all classes that split in `L^p`. This is the same as an untwisting of the central extension `E_c` of `Γ` by the integers that belongs to `c`, up to the sign of the class.

**Theorem.**

1. `F_p(Γ)` is a subgroup of `H^2(Γ; Z)`, it contains all torsion classes, and it gets smaller when `p` grows. For `p >= 1` it consists of the torsion classes only. If a class is in `F_p(Γ)`, its restriction to a finitely generated subgroup `Γ'` is in `F_p(Γ')`.
2. If `|e^m| <= C m^(1/D)` in `E_c` for infinitely many `m`, with `D > 1`, then `c` is not in `F_(1/D)(Γ)`. In particular a class whose restriction to some subgroup `Z^2` is not 0 never splits in `L^(1/2)`.
3. Let `Γ` be virtually nilpotent and `0 < p < 1`. Then `F_p(Γ)` consists of those `c` for which the distortion exponent `D` of the centre of `E_c` satisfies `D < 1/p`. Here `D` is a whole number, and `D = 1` holds exactly for the torsion classes. So `F_p(Γ)` changes only at `p = 1/2, 1/3, 1/4, ...`
4. Let `Γ` be the fundamental group of a closed orientable surface of genus at least 2. Then `F_p(Γ)` is all of `H^2(Γ; Z) = Z` for `p < 1`, and 0 for `p = 1`. There is even a splitting with `μ(|β_g| > m) <= C_g / m` for all `m > 0`.
5. Let `A` be a finitely generated subgroup of `Γ` such that the pair `(Γ, A)` has relative property (T). If `c` is in `F_0(Γ)`, then the restriction of `c` to `A` is a torsion class. The action need not be free or ergodic. So:
   - if `Γ` has property (T), then `F_0(Γ)` consists of the torsion classes only, and every other class does not split measurably over any action; an example is `Γ = Sp(2n, Z)`, `n >= 2`, with the class of its preimage in the universal cover of `Sp(2n, R)`;
   - if `Γ` is the semidirect product of `Z^2` with a free subgroup of rank at least 2 of `SL(2, Z)`, then a class that is not 0 on `Z^2` does not split measurably over any action. There are such classes: the free group `F` also acts on the Heisenberg group `H` and fixes its centre, and `H ⋊ F` is a central extension of `Z^2 ⋊ F` whose class generates `H^2(Z^2; Z)` when restricted to `Z^2`.

**What it says.** Each class that is not torsion has a critical exponent between 0 and 1, and it tells how the class sits in the group. For nilpotent groups it is 1/`D`, so one reads the distortion from it. The class of a surface group is not distorted, and its exponent is 1. The tail `C/m` in part 4 is the best possible: for every group and every class that is not torsion the tail is at least `ε/m`, by Theorem 2 of `integral-test-for-random-primitives`. At the other end are classes that no action can split.

**What was known.** Part 4 is essentially due to K. Das and R. Tessera, https://arxiv.org/abs/1405.2667 (2014), after a suggestion of Y. Shalom: the extension of a surface group and the direct product with the integers have a coupling in `L^p` for all `p < 1` (their Theorem 1.3), built from a free lattice as here, and none in `L^1` (Theorem 1.1). Here the splitting lies over the identity of `Γ`, and the tail is `C/m`. For `p = 0` see Y. Kida, *Splitting in orbit equivalence, treeable groups, and the Haagerup property*, https://arxiv.org/abs/1403.0688, Theorem 1.1: every central extension splits measurably over every free action whose orbit relation is treeable.

Part 5 is a short step from known theorems. The pair of an extension and its central subgroup `<e>` does not have relative property (T) if the class splits measurably; this is a few lines. The rest is Corollary 1.6 of I. Chatterji, D. Witte Morris and R. Shah, *Relative property (T) for nilpotent subgroups*, Doc. Math. 23 (2018), 353-382, https://arxiv.org/abs/1702.01801; the case `A = Γ` is a theorem of J.-P. Serre. It also seems to follow from Lemma 1.1 of R. Nicoara, S. Popa and R. Sasyk, https://arxiv.org/abs/math/0401139 (2007), which we know as quoted by A. Ioana, P. Spaas and M. Wiersma, https://arxiv.org/abs/2006.01874. Relative property (T) for the pair of an extension and its centre is also the subject of Y. Kida, *Stable actions of central extensions and relative property (T)*, https://arxiv.org/abs/1309.3739; in its introduction and in a word search we found no statement like part 5.

We found the filtration as such nowhere, in searches by an AI agent on 2026-12-16. MathSciNet, zbMATH, Google Scholar and MathOverflow were not searched. This is not a claim of priority.

**What stays open.** Which numbers between 0 and 1 occur? What is the exponent for lattices in `SU(n, 1)`? Is there an amenable group with a class of critical exponent 0 that is not already excluded by part 2?

**Status.** Proved in `which-classes-in-h2-split-in-lp-proof`. Parts 1 to 4 were read by hand by a second AI reader, who found no gap. Part 5 is due to this reader. A third one read it with a longer proof, found no gap, and pointed out the known theorem that makes the present proof short. No human expert has read it.
