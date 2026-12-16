# When a prime opens

*Written 2026-12-16. Names in code style are pages under `research/`.*

![Two pictures: a subgroup of finite index, and a quotient by a finite normal subgroup](when-a-prime-opens.svg)

## The primes of a group

Call a group *prime* if it is not trivial, has trivial centre and cannot be written as a direct product of two smaller groups. All groups in this note are finitely generated. Every finitely generated group `G` with trivial centre is made of primes in exactly one way (`spectrum-of-a-group`). There can be infinitely many. Then they sit at the points of a compact space `X(G)`, and `G` consists of the continuous functions on this space with values in the primes.

In the study of infinite groups, two groups are often treated as equal if they share a subgroup of finite index, or if they differ by a finite normal subgroup. Do the primes survive this?

**Two small surprises.** Let `P` be prime. The pairs `(a,b)` of elements of `P`, together with the swap of the two places, form a group that is prime. Its subgroup without the swap is `P x P`, with two primes. So a prime can open into two. In the other direction, `F x F` has two primes, for a free group `F` on two generators. But the pairs `(u,v)` in which `u` and `v` have the same parity (an element of `F` is even or odd like the length of a word for it) form a prime group. So two primes can melt into one.

## What happens in general

**A finite change touches only finitely many primes** (`finite-changes-touch-finitely-many-primes`).

- *Finite index.* Let `H` have finite index in `G`, both with trivial centre. All but finitely many primes of `G` are primes of `H`, at the same places. What lies below the touched primes of `G` is a subgroup of finite index in their finite product.
- *Finite kernel.* Let `N` be a finite normal subgroup of `G`, and let `G` and `G/N` have trivial centre. Then the two spaces of primes are the same outside finitely many points on both sides.

It is like changing finitely many digits in an infinite row of digits: at all other places everything stays as it was. But one changed digit can turn into infinitely many new ones, as we see below.

The reason is short. If infinitely many separate parts of `G` had their own share in a finite change, each share would give a new homomorphism from `G` to one fixed finite group. A finitely generated group has only finitely many of these.

**A touched prime can turn into anything** (`every-space-of-primes-lies-below-one-prime`). For every nonempty compact metrizable totally disconnected space `Y`, for example the Cantor set, there is a finitely generated prime group with a subgroup of index 2 whose space of primes is `Y`. So the number of touched primes is finite, but there is no limit to what is hidden in one of them.

**Finitely presented groups.** Here too a prime can hide infinitely many others. There is a finitely presented group `G` with trivial centre whose primes form a Cantor set (`fp-groups-with-infinitely-many-primes`). The pairs of elements of `G`, together with the swap, form a finitely presented prime group. Its subgroup `G x G` of index 2 has again a Cantor set of primes.

**An example with two generators.** In all groups `Sym(5), Sym(7), Sym(9), ...` at once, take the swap `s = (1 2)` and the rotation `b = (1 2 ... n)`. They generate a group that is prime. Half of it, the even elements, has the primes `Alt(5), Alt(7), Alt(9), ...` and one more at their limit. In the whole group all these are tied together by one single sign: an element is even everywhere or odd everywhere.

**Many spaces in one family.** Take any list `Y_1, Y_2, ...` of such spaces. There are groups with these spaces of primes that all share one subgroup of index 2. So up to finite index the space of primes says very little about a group: one point, a Cantor set and all the others on the list belong to the same family.

## The right notion

So "prime" depends on the group, and not only on the group up to finite index. This is like the situation for abelian groups, where one asks for groups that stay indecomposable in all subgroups of finite index: *strongly indecomposable* groups. The same word is used for groups (Paris 2004). Here one can say *strongly prime*: all subgroups of finite index are prime. Infinite simple groups are examples.

Let every element `!= 1` of `G` have infinitely many conjugates. Then the direct factors of all subgroups of finite index, taken up to finite index, form again a Boolean algebra (Caprace, Reid and Willis). Its space, the *virtual spectrum*, is the same for all groups that share a subgroup of finite index. `G` is strongly prime exactly if this space is one point. If some subgroup of finite index is a product of finitely many strongly prime groups, these are unique up to order and finite index.

**A warning.** Such a subgroup need not exist. Grigorchuk's group is prime. Its subgroups of finite index have finitely many primes each, but the numbers grow without bound, and every one of these primes opens again further down. The virtual spectrum is a Cantor set.

**Nothing is excluded.** Every nonempty compact metrizable totally disconnected space is the virtual spectrum of some group. The group can even be chosen without any proper subgroup of finite index.

## An open question

Take all groups with trivial centre that share a subgroup of finite index with a given group. Which spaces of primes do they have? The result above finds given spaces in one family, but it does not say what else is there.

## What is known, and what is not

The virtual Boolean algebra is due to Caprace, Reid and Willis ([arXiv:1304.5144](https://arxiv.org/abs/1304.5144), Theorem 4.5), after ideas of J. S. Wilson, who also found the Cantor set for groups like Grigorchuk's. The uniqueness for finitely many factors is an analogue of a theorem of Jónsson on abelian groups; Paris proved it for Coxeter groups ([arXiv:math/0412214](https://arxiv.org/abs/math/0412214)). That a group of pairs with the swap is indecomposable is well known. For the statements on finitely many touched primes, on arbitrary spaces below one prime and on many spaces in one family we found no earlier source, in a short search. The step from spaces with isolated points to all spaces was found by the first AI referee. The proofs were read by AI referees, not all by the same one. No human expert has read them.
