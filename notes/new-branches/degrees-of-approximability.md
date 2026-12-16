# Degrees of approximability

*A programme page. The theorems are in six claims with proofs: `imitation-order-carries-the-sofic-radical`, `lamp-degrees-are-ordered-by-divisibility`, `copies-of-a-hyperbolic-group-are-logarithmically-apart`, `top-imitation-degree-is-never-decidable`, `sofic-radical-does-not-determine-the-imitation-degree`, `imitation-degree-detects-sofic-actions`.*

**What is known and what is new.** The strongest form of the relation studied here is in print: it is the *relative soficity* of Ji, Ogle and Ramsey ([arXiv:1807.07600](https://arxiv.org/abs/1807.07600), withdrawn for an error in a later theorem that we do not use). They ask when one group inherits soficity from another. New here, as far as we found, are the use of the relation to *compare* nonsofic groups, a number that says how well one
group imitates another, an obstruction, and the first computed cases. AI agents proved the theorems, and other AI agents checked them; no human expert has.

## The picture

A group is sofic if finite permutations can imitate it. We now know that some groups are not. The old question had two answers, yes and no. The new question is: **if finite things are not enough, what else is needed?**

Turing asked the same about computation. Some problems cannot be solved by a machine. So he gave the machine an oracle, a black box that answers one unsolvable problem, and asked what else becomes solvable. This orders all unsolvable problems by strength.

Here the machine is a finite set of points that are permuted. The oracle is a group `H`: every arrow between two points also carries a label in `H`. A loop counts as closed only if the product of its labels is `1`. If a group `G` can be imitated in this way, to any accuracy, then `G` is **below** `H`. With `H` trivial, this is "sofic".

## The definition

`H wr Sym(n)` is the group of all permutations of `n` points with labels in `H`. The distance of two elements is the share of points at which they differ, in the target or in the label. `G` is imitated by `H` **with share `c`** if there are maps `G -> H wr Sym(n)` that are multiplicative up to `eps` on any given finite set and move every element `g != 1` of it at a share at least
`c - eps` of the points. The best `c` is `c(G|H)`. `G` is below `H` if `c(G|H) > 0`, and below `H` in one piece if `c(G|H) = 1`.

The metric is the natural one: the Hamming distance of bijections of `n` free `H`-orbits. The relation "in one piece" is relative soficity.

The shares multiply along chains, `c(G|K) >= c(G|H) c(H|K)`. So `-log c` is a distance between groups, with a direction. It is `0` or infinite when `H` is sofic. Otherwise it can be a number in between.

## What we can prove

| Question | Answer |
|---|---|
| Is it an order? | Yes, both versions. Sofic groups are the lowest degree. A group and its subgroups of finite index have the same degree. For the first version, `G x H` is the least upper bound of `G` and `H`. |
| What can prevent it? | **The sofic radical**, the part of `G` that no permutation model can see. The labels must carry it, and there the sofic radical of `H` must carry it. So every law of `Rad(H)` holds in `Rad(G)`. For simple groups, and for the lamp groups below, this condition decides the matter. |
| Is the radical the only obstacle? | **No.** The labels must also carry the way in which `G` moves its radical around. Two groups can have isomorphic radicals although one cannot imitate the other. For lamps `D` over an action of a sofic group the exact condition is known: the lamp group is below a sum of copies of `D` **exactly if the action is sofic**. |
| Is there a greatest degree? | Yes, a finitely presented group has it. But **no group with solvable word problem has it**, and above each group with solvable word problem there is a strictly higher one. |
| Are there groups that cannot imitate each other? | Yes. The lamp groups of Kun and Thom with lamps `Z/2` and with lamps `Z/3`. Also the lamp group and the hyperbolic group `D` of Sandhu and Thom. There is a set of continuum many pairwise incomparable degrees. |
| Can the order be computed? | For lamps `Z/n`: **`Z/m` is below `Z/n` exactly if `m` divides `n`.** All abelian lamps are done. |
| Are two copies stronger than one? | For the first relation never. For the second they can be: for the hyperbolic group `D`, `m` copies imitate `k >= m` copies with share **exactly `m/k`**. This is about direct products. The free product `D * D` costs nothing: one copy of `D` imitates it with share `1`. |
| Is anything between "sofic" and the lamps? | Below lamps `Z/4` there are lamps `Z/2`. Below lamps `Z/2` we do not know. |

These results rest on preprints: Kun and Thom (arXiv:2608.06222) for the lamps, Sandhu and Thom (arXiv:2610.24836) for `D`. The statements on the greatest degree need some nonsofic group, so they rest on one of the two. The basic facts on the order and the theorem on the radical need neither.

## A ladder or a web?

Every group `H` gives a notion of approximation: "can be imitated by permutations with labels in `H`". For `H` trivial it is "sofic". For the greatest degree it is no condition at all. So one can ask what lies between, and the answer is **a web**:

- "Labels in `W_(Z/2)`" and "labels in `W_(Z/3)`" are two notions, and neither contains the other. All sets of prime numbers, ordered by inclusion, embed in the order.
- One can make a group exactly between two given steps in some cases: `W_(Z/2)` lies strictly between "sofic" and `W_(Z/4)`. We do not know this for arbitrary steps.
- The classical notions (sofic, hyperlinear, linear sofic, MF, ...) form a web too: there are sofic groups that are not MF, and MF groups that are not sofic. That picture, with a named group for each gap, is in `approximation-classes-have-only-known-inclusions`.

## Old results in one line each

- *A group with a sofic normal subgroup and amenable quotient is sofic* (Elek and Szabo): `G` and `M` have the same degree if `G/M` is amenable.
- *A simple nonsofic group has no nontrivial map to a sofic group*: its radical is everything, so it lies below `H` exactly if `H` contains all its finite pieces.
- *Sofic groups are closed under free products*: the lowest degree has this property, and so has the greatest. The degrees of the lamp groups do not: the free product of a lamp group with itself is strictly higher.

## Open problems

1. **Minimal degrees (the main question).** Is there a nonsofic group with nothing but sofic groups strictly below it? A first case: is there a nonsofic group strictly below `W_(Z/2)`? The two known ways to be nonsofic, compression in Kazhdan groups and the direct count of Sandhu and Thom, would be good places to look.
2. **Size against degree.** For a nonsofic group `G` let `t(G)` be the size of the smallest finite set in `G` whose multiplication table alone rules out permutation models. For a degree take the smallest `t(G)` of its groups. A higher degree never needs a larger table: if `G` is below `H`, then `G x H` has the degree of `H` and contains every table of `G`. So the greatest degree has the smallest table of all. Is that the only
   relation between the two? Are there degrees whose smallest table is as large as we like, or does one number bound them all? For example, does it grow with `p` for the lamps `Z/p`?
3. **Does every nonsofic group lie above one of a short list?** For graphs, "not planar" means "contains one of two graphs". Is there a finite or a countable list of nonsofic groups such that every nonsofic group is above one of them?
4. **Which numbers are shares?** We know `0`, `1` and all fractions `m/k`. Is there a pair of finitely generated groups with an irrational `c(G|H)`?
5. **Is the degree an invariant of measure equivalence?** Finite index and amenable quotients do not change it.
6. **The quantum version.** Replace permutations with labels in `H` by unitary matrices over the group von Neumann algebra of `H`. The lowest degree is then "hyperlinear". Does the radical theorem survive?
7. **The size of the models.** If `G` is below `H` in one piece, how many points does a model need that is good on the ball of radius `r`? For sofic groups this is the sofic profile. We have not studied it for labels.
8. **Free products.** For which groups `H` is `H * H` below `H`? It holds for sofic groups, for the greatest degree and for the hyperbolic group `D`. It fails for the lamps, and also for `D x W_(Z/2)`, whose radical contains a free group.

## Who could use it

- **Graph theory and computer science.** A permutation model with labels is a finite graph with voltages in `H`. So `G` is below `H` in one piece exactly if the Cayley graph of `G` is a local limit of graphs on which `H` acts freely with finitely many orbits. This is the natural setting for "finite description, infinite symmetric object", as in lifts of graphs and periodic
  constraint problems.
- **Dynamics.** Sofic entropy counts the finite models of an action. With labels in `H` one can count models for every group below `H`, relative to `H`. Whether this gives a useful invariant is open; we have not studied it. Soficity of an action on a countable set is already a statement about degrees, by the theorem above.
- **Logic.** The order compares groups by what can be hidden in them, and the decidable groups are not cofinal in it.

## What is already known

- *Relative soficity*: Ji, Ogle and Ramsey also prove that the relation "in one piece" is transitive and that co-amenable subgroups have the same degree. We prove again what we need.
- *Approximation by a fixed family of metric groups*: Thom; Holt and Rees, arXiv:1601.01836; Alekseev and Bradford, arXiv:2601.18742.
- *Sofic actions* on countable sets: Gao, Kunnawalkam Elayavalli and Patchell, arXiv:2401.04945.
- *Groups that contain every finite table* are called locally universal: Goldbring, arXiv:1901.02445. For word problems see Boone and Rogers (1966) and Miller's survey.
- *Not found*: the shares, the first relation, the theorem on the radical, the divisibility theorem, the number `m/k`. We searched the web and this repository on 2026-12-16; the queries are in the review of `imitation-order-carries-the-sofic-radical`. This is not a claim of priority. One search on orbit equivalence and measured groupoids found no dynamical version of the order; that literature deserves a closer look.
