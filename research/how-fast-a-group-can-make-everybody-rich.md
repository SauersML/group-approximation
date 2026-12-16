---
rg: 2
id: how-fast-a-group-can-make-everybody-rich
kind: claim
title: "If every place of an infinite group passes its coin on over a distance of at most r, everybody can have m(r) coins in the end (rounded down), where m(r) is exactly the largest value of 1/‖P‖^2 for random walks P with jumps of length at most r whose rule may depend on the place; m(r) grows like γ^r, where γ = 1 exactly for amenable groups, γ is the full growth rate for hyperbolic groups and for free products with the natural generators, and amenable subgroups are invisible to m(r)"
---

![In a tree every place passes its coin two steps towards the root; the marked place receives nine coins](artifacts/ga-tarski/coins.svg)

**The question.** Every place of an infinite group `G` holds one coin. Everybody may pass the coin on to a place at distance at most `r`. In a finite world nobody gets rich this way without somebody else getting poor. In an infinite group it can happen that *everybody* has two coins in the end. How many coins can everybody have, and how fast does this number grow with `r`?

**Translation (Hall's marriage theorem).** Let `B(r)` be the ball of radius `r` around 1, for a finite symmetric generating set `S`, and `β(r) = |B(r)|`. A finite set `F` of places can only receive coins from `F·B(r)`. Let

`m(r) = inf |F·B(r)|/|F|` over all finite non-empty sets `F ⊂ G`.

By Hall's theorem everybody can have `M` coins if and only if `M ≤ m(r)`. So the answer is `m(r)`, rounded down. This step is known: Deuber, Simonovits and Sós (1995) used it to show that a discrete countable metric space is paradoxical if and only if `m(r) ≥ 2` for some `r`. We ask for the *speed*. Since `m(r+s) ≥ m(r)m(s)`, the limit

`γ = γ(G,S) = lim m(r)^{1/r} = sup m(r)^{1/r}`

exists. Let us call it the *rate of enrichment*. It lies between 1 and the growth rate `v = lim β(r)^{1/r}`, and `γ = 1` if and only if `G` is amenable.

**Theorem 1 (everything that growth allows).**

1. In a free group with `d` free generators `m(r) = (2d-1)^r` exactly.
2. In every hyperbolic group that is not virtually cyclic there is a `c > 0` with `m(r) ≥ c·β(r)` for all `r`: everybody can have a fixed share of all coins in reach. So `γ = v`.
3. In every free product `A * B` of nontrivial finitely generated groups `γ = v`, whatever `A` and `B` are, with the union of generating sets of `A` and `B`.
4. In every group with rapid decay (for the word length) `γ = v`.

**Theorem 2 (amenable subgroups are invisible).** Let `A` be an amenable subgroup of `G`. Then for every `r` the number `m(r)` of `G` is the same as for the space `A\G` of cosets: `m(r) = inf |T·B(r)|/|T|` over all finite non-empty `T ⊂ A\G`. In particular, if `A` is normal, then `G` and `G/A`, with the images of the generators, have the same numbers `m(r)` and the same rate `γ`.

In particular `m(r)` is at most the number of cosets `Ag` with `|g| ≤ r`, for every amenable subgroup `A`. This gives groups with `1 < γ < v`:

- The group `Z/2 ≀ F_2`, with the free generators of `F_2` and the switch of one lamp, has `m(r) = 3^r` exactly, so `γ = 3`, but its balls grow at least like `3.79^r`.
- The gap needs neither an amenable normal subgroup nor special generators. Take the 3-regular tree, drawn in the plane, and the group of all its automorphisms that preserve the cyclic order of the edges at all but finitely many vertices. Le Boudec (arXiv:1507.03452) showed that this group is finitely generated and has no amenable normal subgroup except the trivial one. It has `1 < γ < v` for *every* finite generating set. For three natural generators `γ = √2 = 1.414...`, but `v ≥ 1.769`. The same holds for many groups that act on trees, see `groups-that-flip-half-trees-stay-below-their-growth`.

**Theorem 3 (random walks).** A *walk with jumps at most `r`* is a rule that tells a walker at each place `g` with which probability `P(g,h)` to jump to `h`, where `P(g,h) = 0` if the distance of `g` and `h` is larger than `r`. The rule may be different at different places. Let `‖P‖` be the norm of the operator `(Pf)(g) = Σ_h P(g,h)f(h)` on `ℓ²(G)`.

1. `m(r)` is exactly the largest value of `‖P‖^{-2}` for walks `P` with jumps at most `r`.
2. So for the simple random walk, with the spectral radius `ρ = lim p_{2k}(1)^{1/2k}`, we get `m(r) ≥ ρ^{-2r}` for all `r`, and `γ ≥ 1/ρ²`.
3. For the simple random walk there is no inequality in the other direction: `ρ` can be as close to 1 as one likes while `γ` stays away from 1, even if the number of generators is fixed. There are virtually free groups `G_1, G_2, ...` with two generators and with `ρ(G_n) → 1` and `γ(G_n) ≥ 1.618` for all `n`.

In the groups `G_n` one gets rich very late: for each fixed `r` the number `m(r)` tends to 1 as `n` grows. But in the end the number of coins grows at least like the powers of the golden ratio.

**A lower bound that knows the group.** For every infinite group `m(r) ≥ (1 + 2b)^r` for all `r`, and so `γ ≥ 1 + 2b`, where `b` is the first L2-Betti number (Lyons, Pichot, Vassout). When is this an equality? For two or more steps (`r ≥ 2`), and for `γ`, exactly if `G` is amenable or the Cayley graph is a tree; see `enrichment-rate-betti-number-and-trees`. For one step (`r = 1`) exactly if `G = A * F`, where `A` is amenable and `F` is a free product of finitely many copies of `Z` and `Z/2` (both may be trivial), with generators of `A` and the natural generators of `F`; see `one-step-equality-bridges-and-amenable-islands`.

**Why it is so.** In a tree everybody passes the coin `r` steps towards the root (who is too near to the root keeps it). Then every place gets the coins of all its descendants in the `r`-th generation. In a hyperbolic group "towards the root" still makes sense, up to a bounded error. For Theorem 2 take a set `F` that is spread out evenly along `A`; then the coins that come from the direction of `A` are no gain. In the group of the planar tree one can turn over a part of the tree behind one's back, at many moments of a long way. This gives very many new elements, but no new places in the tree. For Theorem 3.1 let the walker run against the stream of the coins: from each place to one of the places from which its coins came. For Theorem 3.3 the groups `G_n` look like the amenable lamplighter group `Z/2 ≀ Z` in a large ball, so a random walker returns often; but far out they are trees.

**The generators.** If each generator of `S` is a product of at most `k` generators of `S'`, then `γ(G,S) ≤ γ(G,S')^k`. The growth rate has the same property. Whether `γ > 1` does not depend on the generators.

**Open.**

1. In the group of the planar tree the gap comes from elements that fix one half of the tree. For linear groups over number fields there is no such gap: there `γ` is the growth rate of the quotient by the largest amenable normal subgroup, for every finite generating set (`linear-groups-get-as-rich-as-their-balls-grow`). There is a C*-simple group in which `γ < v` for some finite generating set (`groups-that-flip-half-trees-stay-below-their-growth`). Is there one in which `γ < v` for every finite generating set?
2. How much better is the best rule in Theorem 3.1 if it may depend on the place? If it is the same everywhere, it is given by a probability measure `μ` on `B(r)`. Let `θ(r)` be the largest value of `‖P‖^{-2}` for these rules. So `θ(r) ≤ m(r)`, and the two numbers can be different: in `F_2` with free generators `θ(1) = 4/3`, but `m(1) = 3`. It increases with `r`, and `θ(kr) ≥ θ(r)^k` (take the `k`-th convolution power), so `lim θ(r)^{1/r}` exists, and it is at most `γ`. Is this limit equal to `γ` in every group? For groups with rapid decay the answer is yes. For the uniform measures on the balls the asymptotics of the norm is a question of Juschenko and Nagnibeda (arXiv:1206.2183, Question 8, for quasi-transitive graphs).

**Earlier work.** The connection of such coin games with amenability is classical (Tarski, Følner; Gromov's "Ponzi schemes"). For metric spaces see Deuber, Simonovits and Sós (Studia Sci. Math. Hungar. 30 (1995)), Elek and Sós (Combin. Probab. Comput. 14 (2005)), who define the number `m(k) - 1` under the name `k`-isoperimetric constant, and Ceccherini-Silberstein, Grigorchuk and de la Harpe (arXiv:1603.04212).

Several parts of the theorems are in the paper *Uniform non-amenability* of Arzhantseva, Burillo, Lustig, Reeves, Short and Ventura (Adv. Math. 197 (2005)), in other words. Their Følner constant `Føl_X G` for the finite generating set `X = B(r)` is `1 - 1/m(r)`. So `m(r) ≤ v^r` is their Proposition 1.4; the value `m(1) = 2d-1` for free groups is their Proposition 5.3, and Theorem 1.1 follows from these two; the inequality `m_G(r) ≥ m_{G/A}(r)` for normal subgroups is their Theorem 4.1; the comparison of a group with a subgroup, which we use in the second example, is their Theorem 3.2; and that `m(r)` tends to 1 for the groups `G_n` is a case of their Corollary 13.2.

Theorem 2 is the counterpart of one half of a theorem of Kesten (1959): the spectral radius of `G/A` is the same as that of `G` if and only if the normal subgroup `A` is amenable. For amenable subgroups that need not be normal see Abért, Glasner and Virág (arXiv:1201.3399, Lemma 17). The other half has no counterpart: `F_2 × F_2` and its quotient `F_2` both have `m(r) = 3^r` for all `r` (for the product `≥` holds as for every group with this quotient, and `≤` because the balls satisfy `β(k+r)/β(k) → 3^r`), but the kernel is not amenable. Rapid decay is due to Haagerup and Jolissaint. We found no earlier work on the rate `γ` (search of 2026-12-16; MathSciNet was not used).
