# Which tool, when: a path through an infinite group

*16 December 2026. For somebody who has an infinite group `G` in hand and wants to know something about it. Nine questions in a useful order. Each has a main tool, with its exact hypothesis and its source. Six of them also name a question that is open as far as we know. After that, one group from beginning to end.*

For what the questions mean, see [At the crossroads](new-branches/crossroads-for-infinite-groups.md). For ten newer tools with recipes, see the [toolbox](toolbox.md).

| You want to know whether `G` | Go through |
|---|---|
| can be cut into simpler groups | 1, 2, 3 |
| is amenable | 1 to 6 |
| contains a free group with two generators, `F_2` | 1 to 6 |
| has enough finite quotients | 1, 3, 7 |
| has finite models | 1, 2, 3, then 6, 7, 8; among these three the first yes ends the search |
| can be handled by a program | 1, 9 |

**Why this order.** Steps 1 to 3 cut `G` into pieces. They often cost little, and every later question is easier for a piece. After each cut go back to step 1 with the pieces; a finite piece is finished. If a later step is quicker, jump. Steps 4 to 6 ask how strongly a piece branches. Steps 7 to 9 ask what finite things and programs see of it.

**Marks.** *P*: published or standard. *Pre*: preprint, not refereed. *O*: OpenAI, 2026, preprints that are not refereed, some with a Lean proof by their authors. *H*: proved in this repository, read by AI agents and by no human expert.

## The path

### 1. Is it finitely generated?

- **Tool: finite pieces.** `G` is amenable, sofic, hyperlinear, left-orderable, torsion-free or without `F_2` exactly if all its finitely generated subgroups are (P; for sofic groups Elek and Szabó, [arXiv:math/0305352](https://arxiv.org/abs/math/0305352)). No hypothesis on `G`.
- **No:** take its finitely generated subgroups one by one.
- **Careful:** finite quotients do not work like this. Every finitely generated subgroup of the rational numbers is `Z` or trivial, but the rational numbers have no finite quotient except the trivial one.

### 2. Does something commute with everything?

- **Tool if no: [primes](../research/spectrum-of-a-group.md)** (H). *Hypothesis:* `G` is finitely generated, not trivial, and has trivial centre. Then `G` is put together, in one way only, from groups that are not products. `G` is sofic, hyperlinear, torsion-free or without `F_2` exactly if all its primes are. [This table](../research/properties-decided-prime-by-prime.md) says which other properties can be checked prime by prime.
- **Yes:** divide by the centre `C`. `G` is amenable, or contains `F_2`, exactly if `G/C` is or does (P). If `C` is infinite, the number in step 4 is 0 (P), and step 3 finds at most two ends (P).
- **Careful:** finite models can be lost. For `g >= 5` and `m >= 3` there is a group `G` with a central subgroup `Z/m` and quotient `Sp(2g,Z)`. This quotient is a group of matrices with enough finite quotients, and still [`G` is not sofic](../research/soficity-not-visible-in-unlabelled-cayley-graphs.md) (Thom, Pre).
- **Open:** if all primes are amenable, is `G` amenable? Yes if there are only countably many points in its space of primes (H).

### 3. In how many ways can one go to infinity?

- **Tool: Stallings' theorem** (P, 1968 and 1971). *Hypothesis:* `G` is finitely generated and infinite. It has one end, two ends or infinitely many. Two: a copy of the integers `Z` has finite index, and everything is known. Infinitely many: `G` is glued from smaller groups along a finite subgroup, as `A *_C B` or as an HNN extension of `A` with `C` finite.
- **Infinitely many:** `G` contains `F_2`, the number in step 4 is positive, and `G` is sofic exactly if the pieces are (P; Elek and Szabó, [arXiv:1010.3424](https://arxiv.org/abs/1010.3424), and Collins and Dykema). It is residually finite exactly if the pieces are (P; Gruenberg for free products, G. Baumslag for `A *_C B`, B. Baumslag and Tretkoff for HNN extensions). Go back to step 1 with the pieces. For finitely presented groups the cutting always stops (Dunwoody, P, 1985), for finitely generated ones not always (Dunwoody, P, 1993).
- **To measure it: [islands and bridges](../research/one-step-equality-bridges-and-amenable-islands.md)** (H). Let `S` be a finite symmetric generating set without 1, and `b` the number in step 4. For finite nonempty sets `K` the ratio (neighbours of `K` outside `K`)/(elements of `K`) is always at least `2b` (Lyons, Pichot and Vassout, P). Its infimum is `2b` exactly if `G = A * F`, with `A` amenable and `F` a free product of finitely many copies of `Z` and `Z/2` (one of the two may be trivial), and `S` consists of generators of `A` and the natural generators of `F`.
- **Careful:** one end only excludes cuts along finite subgroups. A group with one end may still be glued along an infinite one.
- **Open:** can a group with one end and `b > 0` come as close to `2b` as one likes, if `S` may change?

### 4. How strongly does it branch? (First L²-Betti number `b`, cost)

`b` is `d - 1` for a free group with `d` generators, and 0 for infinite amenable groups.

- **Tool: [what a positive `b` says](what-does-one-number-know-about-an-infinite-group.md)** (P). *Hypothesis:* `G` is countable and infinite, and `b > 0`. Then `G` is not amenable, has no infinite amenable normal subgroup, and is not a product of two infinite groups. Every infinite, finitely generated normal subgroup has finite index. If also 1 is the only finite normal subgroup, `G` is C*-simple. If `G` is finitely generated, then for every generating set the balls grow at least like `(1 + 2b)^n` (P, Lyons, Pichot and Vassout); [here](../research/enrichment-rate-betti-number-and-trees.md) is when this is exact (H).
- **`b = 0`:** for finitely generated `G` this excludes infinitely many ends. It decides no other question on this page. A quick way to see it: `G` is generated by elements of infinite order `g_1, ..., g_n`, and `g_i` commutes with `g_(i+1)` (P, Gaboriau; proof on the page above).
- **Cost** (how many links per point one needs to connect all orbits of an action): `cost >= 1 + b` for every free action that preserves a probability measure, if `G` is infinite (P, Gaboriau). Always name the action: [two such actions of one group can have different costs](../research/fpbs-fixed-price-counterexample-exists.md) (O).
- **Open:** is the smallest cost of an infinite group equal to `1 + b`? (Gaboriau)

### 5. Is there a free subgroup?

- **Tool: the Tits alternative** (P, 1972). *Hypothesis:* `G` is a finitely generated group of matrices over a field. Then it contains `F_2`, or a solvable group has finite index in it.
- **If `G` is given by an action: ping-pong** (P, Klein). *Hypothesis:* `G` acts on a set, and there are `x, y in G` and disjoint nonempty subsets `U, V` such that every power `x^n`, `n != 0`, maps `V` into `U`, and every `y^n`, `n != 0`, maps `U` into `V`. Then `x` and `y` generate a free group with this basis.
- **If step 4 gave `b > 0`:** a finitely presented, residually finite group with `b > 0` contains `F_2` (P, Osin, [arXiv:1501.03066](https://arxiv.org/abs/1501.03066)).
- **To prove that there is none:** show that `G` is amenable, or that all elements have finite order, or that `G` satisfies a law.
- **Open:** does every torsion-free group with `b > 0` contain `F_2`? For groups with torsion the answer is [no](../research/residually-finite-torsion-groups-take-every-value.md) (Osin; Lück and Osin, P).

### 6. Is it amenable?

- `F_2` inside, or `b > 0`: no. Slower than exponential growth, or built from finite and abelian groups by extensions and unions: yes (P).
- **Tool: [Kesten's theorem](runs-away.md)** (P, 1959). *Hypothesis:* `G` is finitely generated; take the simple random walk. `G` is amenable exactly if the chance to be back after `2n` steps does not shrink exponentially.
- **To prove "no" when you find no `F_2`: [one cheap copy](../research/proper-actions-make-every-copying-expensive.md)** (H). *Hypothesis:* `G` is finitely generated, not abelian, and its largest abelian quotient is finite. Look for a homomorphism `D` from `G` to itself that does `g` in `N` commuting copies of `G` inside `G` at once. If for each generator `s` in one fixed finite set the element `D(s)` is a word with fewer than `sqrt(N)` letters, `G` is not amenable. For example, [a contracting group](../research/contracting-group-that-is-not-amenable.md) makes 82 copies for 9 letters.
- **Not amenable, but no `F_2`?** For countable `G` there is still one in the sense of measure: almost all orbits of `G` on `[0,1]^G` are cut into orbits of a free action of `F_2` (Gaboriau and Lyons, P, [arXiv:0711.1643](https://arxiv.org/abs/0711.1643)). Thompson's group `F` [is of this kind](../research/thompson-f-not-amenable-via-openai.md) (O).
- **Open:** is a finitely generated contracting group amenable if its limit space has [conformal dimension exactly 2](../research/dimension-two-decides-amenability-for-marked-groups.md)? Below 2 it is (Matte Bon, Nekrashevych and Zheng, [arXiv:2305.14545](https://arxiv.org/abs/2305.14545)), above 2 both cases occur.

### 7. Does it have enough finite quotients?

- **Tool: Malcev's theorem** (P, 1940). *Hypothesis:* `G` is a finitely generated group of matrices over a field. Then every element except 1 survives in some finite quotient (`G` is *residually finite*).
- **To prove "no": a map onto itself** (P, Malcev). *Hypothesis:* `G` is finitely generated, and some homomorphism from `G` onto `G` kills an element `w != 1`. Then `w` dies in every finite quotient.
- **Careful:** no program can tell for every finite presentation whether the group has a finite quotient except the trivial one (Bridson and Wilton, P, [arXiv:1401.2273](https://arxiv.org/abs/1401.2273)). And negative curvature does not help: [some torsion-free hyperbolic group is not residually finite](../research/torsion-free-nonrf-hyperbolic-via-openai.md) (O).

### 8. Does it have finite models?

*Sofic*: permutations of finite sets imitate each finite piece of the multiplication table with few mistakes, and different elements stay far apart. *Hyperlinear*: the same with unitary matrices.

- **Tool to prove "yes": extensions** (P, Elek and Szabó, [arXiv:math/0305352](https://arxiv.org/abs/math/0305352)). *Hypothesis:* a normal subgroup `M` is sofic and `G/M` is amenable. Then `G` is sofic. Start from amenable groups and from residually finite groups. Groups with one relation are sofic too (Son, Pre, [arXiv:2610.02213](https://arxiv.org/abs/2610.02213)).
- **Tool to prove "no": [cheap copies with a mirror](../research/one-mirrored-cheap-copy-excludes-matrix-models.md)** (H). *Hypothesis:* conditions (1) to (3) on that page. In short: a subgroup that is not abelian and commutes with its mirror image; as many places for it as one likes, each of which can be exchanged with the place of the whole subgroup; and `N` copies for fewer than `sqrt(N)` letters. Then `G` is not hyperlinear, so not sofic. The [toolbox](toolbox.md) has the recipe (tool 1).
- **Careful:** for "yes" it is not enough that `G/M` is residually finite, even if `M` is finite (step 2). For "no", cheap copies alone are not enough: [some sofic group](../research/cheap-copying-one-way-in-a-sofic-group.md) has cheap copies and a mirror, but too few places (H).
- **Open:** is every [hyperbolic group hyperlinear](../research/nonhyperlinear-hyperbolic-group.md)? Not every one is sofic (Sandhu and Thom, Pre, [arXiv:2610.24836](https://arxiv.org/abs/2610.24836)).

### 9. Can a program handle it?

- **Tool: [Boone and Higman's criterion](../research/boone-higman-conjecture.md)** (one direction P, the other O). *Hypothesis:* `G` is finitely generated. A program can decide which words are 1 in `G` exactly if `G` is a subgroup of a finitely presented simple group.
- In practice, for finitely presented groups: residually finite, or simple, is enough (P).
- **Careful:** other questions about the same group can still be undecidable. In [Brin's group `2V`](../research/belk-bleak-2v-torsion-problem-is-undecidable.md) a program knows which words are 1, but none knows which have finite order (Belk and Bleak, P).

## One group from beginning to end

    W  =  < a, t, z, s  |  t a^2 t^-1 = a^3,   z a = a z,   z t = t z >

We want to know everything in the table at the top.

**First round: `W`.**

- *1.* Finitely generated: yes.
- *3.* The letter `s` is in no relation. So `W = K * <s>`, with `K = < a, t, z >`. There are infinitely many ends. `W` contains `F_2` and is not amenable; it is sofic exactly if `K` is, and residually finite exactly if `K` is (P).
- *2.* A free product of two nontrivial groups has trivial centre and is not a direct product (P). So `W` is one single prime, and step 2 does not cut.
- *4.* `b(W) = b(K) + b(Z) + 1 = 1` as soon as we know that `b(K) = 0`; see the next round.

**Second round: `K`.**

- *2.* `z` commutes with everything, and it has infinite order. So `b(K) = 0`. Dividing by `z` leaves `B = < a, t | t a^2 t^-1 = a^3 >`. The warning in step 2 does not apply here, because `K` is simply `B x Z`: it is sofic, or residually finite, exactly if `B` is.
- *3.* The centre is infinite, so there are at most two ends. `K` contains `F_2` (see below), so there are not two. One end.

**Third round: `B`.** This is a group of Baumslag and Solitar (1962). *Britton's lemma* (P) says: a word that contains `t` or `t^-1`, but no part `t a^(2k) t^-1` and no part `t^-1 a^(3k) t` with a whole number `k` (also 0), is not 1.

- *2.* `B` has trivial centre and is not a direct product (an exercise with its tree), so it is one prime.
- *5.* `B` acts on a tree, but here Britton's lemma is quicker than ping-pong. In a product of powers of `t` and of `a t a^-1`, taken in turn, only `a` or `a^-1` stands between two powers of `t`. So it is not 1: `t` and `a t a^-1` generate a free group. *6.* So `B` is not amenable.
- *4.* `b(B) = 0`. In the language of the page on `b`: let `f` be a cocycle with values in the ring `U`. After subtracting a trivial one, `f(a) = 0`, so `f(a^2) = f(a^3) = 0`. From `t a^2 = a^3 t` we get `f(t) = a^3 f(t)`. As `a` has infinite order, `a^3 - 1` is invertible in `U`, so `f(t) = 0`. *3.* So `B` does not have infinitely many ends, and as it contains `F_2`, it has one.
- *7.* Let `D(a) = a^2` and `D(t) = t`. This respects the relation. It is onto: the image contains `a^2` and `t a^2 t^-1 = a^3`, hence `a`. Now take

      w  =  (t a t^-1) a (t a t^-1)^-1 a^-1 .

  By Britton's lemma `w != 1`. But `D(w)` is the commutator of `t a^2 t^-1 = a^3` with `a^2`, and this is 1. So `w` dies in every finite quotient of `B`, and by Malcev's first theorem in every group of matrices over a field.
- *8.* Send `a` to the map `x -> x + 1` of the line and `t` to `x -> (3/2) x`. The relation holds. The image is solvable, so amenable. The kernel contains no power of `a` and no conjugate of one except 1, so it acts freely on the tree of the HNN extension, and it is a free group. Free groups are sofic. So `B` is sofic by the tool for "yes".
- *9.* Britton's lemma gives a program that decides which words are 1 in `B`, and so in `B x Z` and in the free product `W`.

**The answers for `W`.**

| Question | Answer | Step that decided |
|---|---|---|
| Can it be cut? | `W = (B x Z) * Z`. `B` has one end and is prime; it is still glued along an infinite subgroup | 3, 2 |
| Amenable? `F_2`? | no; yes | 3 |
| `b` | 1. So `W` is C*-simple: it is torsion-free, as HNN extensions and free products of torsion-free groups are, so 1 is its only finite normal subgroup | 4 |
| Do some finite sets have only `2b = 2` neighbours per element? | Not in the limit for any fixed `S`: the piece `B x Z` is neither amenable nor `Z`. But one comes as close to 2 as one likes if `S` may change | 3 (islands) |
| Residually finite? | no: `w` dies in every finite quotient | 7 |
| Finite models? | yes, `W` is sofic | 8 |
| A program for words? A finitely presented simple group around it? | yes; yes (O) | 9 |

**What one can learn from it.** Steps 7 and 8 are different questions. No finite quotient of `W` can see `w`. But there are permutations of finite sets that obey the three rules at almost all points, and in which `w` moves almost every point. And the order matters: for `W` as a whole steps 7 and 8 look hard, and after two cuts they are short.

*Everything about `W` is standard, except the row on neighbours (H) and the simple group (O).*

**How this page was checked.** One AI agent that had not seen it before read it, worked out the example again by hand and found it correct, and named about ten sentences that were false, too strong or misleading. They are repaired; the repairs were not read again. Classical theorems are cited from memory, and no human expert has read the page.
