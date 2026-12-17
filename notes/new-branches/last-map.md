# When does the last map die?

New branch, programme E, first page of a theory of random quotients. Written 2026-12-16. *Proved here* means a written proof in this repository, reviewed by one AI agent; no human expert, not in Lean. *Known* means a cited theorem.

## The question

A group can be studied through its maps to other groups. Take a group and add random relations, one after the other. At first it still has nontrivial maps to finite groups, to matrices, to whatever you like. In the end it is trivial and has none.

**Fix a class `P` of targets. After how many random relations does the last nontrivial map to a group in `P` die?**

Here the group at the start is free on `M >= 2` generators, `q = 2M-1`, and the relations are independent random reduced words of odd length `l`. *Density* `d` means `q^(dl)` relations. The group itself becomes trivial at density `1/2` (Gromov).

## The tool: the dimension of a target

A map `φ` sorts the words of length `l` into those that it kills and those that it does not. A set of words is *shattered* by the class `P` if every way to sort it into two parts is done by some nontrivial map to a group in `P`. The largest size of a shattered set is the VC dimension, known from learning theory. One may throw away maps whose kernel lies in the kernel of another map; the smallest dimension
that can be reached in this way is the **dimension** `v_l(P)`.

**Theorem** (`dimension-of-a-target-bounds-its-last-map`). For every `t >= 1`, a constant times `(v_l(P) + t)` random relations kill all nontrivial maps to groups in `P`, except with probability at most `2^-t`. The constant depends on the number of generators only.

The reason is a known theorem, on ε-nets (Haussler and Welzl, Discrete Comput. Geom. 2 (1987) 127–151; Vapnik and Chervonenkis). In the language of learning, the random relations are examples, the maps are hypotheses, and a map survives if it agrees with all examples. The only fact about groups is that a nontrivial map kills a random word with probability at most `1 - 1/q`.

**Theorem** (`density-one-half-is-a-vc-dimension`). For the class of all groups the dimension is `q^((1/2+o(1)) l)`. So Gromov's critical density `1/2` is the exponent of a dimension.

## What is known for concrete targets

| target | random relations that are enough | source |
|---|---|---|
| a fixed finite group `H` | a constant times `log|H|`; for a fixed number of relations there is an exact limit law | `finite-targets-die-after-boundedly-many-relators`; for free groups [Liu and Wood](https://arxiv.org/abs/1708.08509) |
| `GL_n(Z)`, `Aut(F_n)`, `Out(F_n)`; mapping classes of a closed surface of genus `n/2` | a constant times `n^2`, for every `l` | `one-finite-group-decides-maps-to-mapping-classes` |
| rooted trees with at most `n` branches at each vertex | a constant times `n log n`, for every `l` | same page |
| abelian and solvable groups | a little more than `log log l` | `dimension-of-a-target-bounds-its-last-map` |
| matrices of size `s` over all fields of one characteristic | a constant times `s^2 log(ls)` | same page; for fixed `s` [Kozma and Lubotzky](https://arxiv.org/abs/1810.01529); for all fields at once they need `(3l)^(7M^2s^4)` relations |
| actions on trees without a global fixed point | density `d > 0` is enough | Dahmani, Guirardel and Przytycki |
| torsion-free groups with the Haagerup property | threshold between density `1/6` and `1/4` | Ollivier and Wise; [2609.21255](https://arxiv.org/abs/2609.21255) |
| all finite groups | threshold between density `1/6` and `1/2`; not known | Ollivier and Wise; Agol; Gromov |
| all groups; one finitely presented group that contains every finitely presented group | density `1/2` | Gromov; Higman |

In the rows without a density or `l`, "enough" means up to a small probability fixed in advance.

So at every positive density a random group has no nontrivial orientation-preserving action, up to isotopy, on a closed oriented surface unless the genus is exponential in `l`. The same holds for maps to `Out(F_n)`, and for matrices over fields of one given characteristic, unless `n` or the size is exponential in `l`.

**Why a surface is as easy as a finite group.** A map to `Out(F_n)` that dies modulo `2` on homology lands in a group that is residually a 2-group. Then there is already a map to `Z/2`. So the finite group `GL_n(F_2)` decides, for every group `Q`, not only for random ones.

**About the Haagerup line.** Below `1/6` the random group is torsion-free and acts properly on a cube complex, so its identity map survives. Above `1/4` it has a fixed point property that allows only finite images in such groups. The second source uses cyclically reduced words; we have not checked that its proof covers all reduced words.

## Is the threshold sharp, and is there a formula?

- **Finite target.** No, not sharp: the probability passes through intermediate values while the number of relations grows by a bounded amount. There is a formula: a finite sum over sets of maximal kernels of the maps. The growth of the group does not occur in it.
- **Class of targets.** The dimension is an upper bound for the threshold. For the class of all groups it is the truth. We do not know a natural class for which it is wrong on the exponential scale.
- **The base group is not free.** If the base group is torsion-free hyperbolic and not cyclic, and some nontrivial element is killed by all maps to `P`, then all maps die strictly before the group does: see [All or nothing](typical-groups.md). The dimension is the tool for the other case, in which `P` detects every element.

**How hard are these theorems?** The dimension theorem is a known theorem applied to a new family of sets, and the surface theorem is an exercise. We have not seen either stated; our searches were short. What we find useful is that one number treats all targets at once.

## Why it may matter

Whether every [hyperbolic group](../thin-triangles.md) is residually finite is an old question, and the answer is no (`torsion-free-non-residually-finite-hyperbolic-group`, OpenAI, September 2026, a preprint with a Lean proof). The dimension turns another road to a counterexample into a question about finite simple groups only.

**Consequence** (`density-one-half-is-a-vc-dimension`). Take the maps from a free group onto finite simple groups. If the largest set of words of length `l` that they shatter has at most `q^(cl)` elements, for some `c < 1/2` and infinitely many odd `l`, then there are infinite hyperbolic groups without nontrivial finite quotients. If every hyperbolic group is residually finite, then for every `c < 1/2` and every large odd `l` (how large depends on `M` and `c`) some set of more than `q^(cl)` words is shattered. (This condition is now known to fail (`torsion-free-non-residually-finite-hyperbolic-group`, OpenAI, September 2026, a preprint with a Lean proof), so what follows from it here says nothing; it is kept as written.)

Counting quotients cannot decide this, because the expected number of finite simple quotients is infinite (`density-random-simple-quotient-first-moment-diverges`). The dimension counts what the maps do on one finite set of words. What matters are alternating groups, classical groups of very large rank, and groups over fields of very large characteristic.

## Open problems

1. **The dimension of the finite simple groups.** Which sets of words of length `l` can be shattered by maps onto finite simple groups? The exponent lies between `1/6` and `1/2`; for `M >= 3` generators it is at least `log M / (4 log(2M-1))`, which tends to `1/4` as `M` grows (`finite-group-dimension-is-near-a-quarter-or-more`). Already the alternating groups are open here: how many words can be made trivial or nontrivial at will by permutations?
2. **Is the dimension the truth?** For which classes does a random group keep a map until the number of relations reaches the dimension? Find a natural class for which it does not.
3. **A fixed hyperbolic target.** Let `H` be a hyperbolic group. Do random groups at every positive density have only trivial maps to `H`? If `H` is torsion-free, there are only finitely many maps up to conjugacy (Dahmani, Guirardel and Przytycki, [0904.3854](https://arxiv.org/abs/0904.3854), Corollary 1.6). None survives if `H` is virtually residually `p`, for example linear. A proof for all `H` probably needs the method for actions on trees.
4. **A threshold strictly inside, computed.** Find a natural class of targets with a threshold strictly between `0` and `1/2` that can be determined. The torsion-free groups with the Haagerup property are a candidate, with `1/6` and `1/4` as bounds.
5. **Learning a group.** If the random words are not all trivial, but each comes with the answer whether it is trivial in an unknown group from `P`, the VC dimension of the full family of kernels, with none thrown away, bounds how many answers one needs to predict the next one with small error. This number can be much larger than the dimension above, as for finite 3-groups. For which classes can one also compute the prediction quickly?

## What did not work

- *A formula by growth for finite targets.* The first plan was a threshold density for each pair of a group and a target, given by growth rates. For a fixed finite target the threshold density is `0`, so growth cannot enter. For kernels of single quotients the growth formula fails too, see [All or nothing](typical-groups.md).
- *Dimension of all kernels, without throwing any away.* For finite 3-groups it is exponential in `l`, although boundedly many relations kill all maps to 3-groups. Only the largest kernels should be counted. This is why the definition has the clause about kernels inside other kernels.
