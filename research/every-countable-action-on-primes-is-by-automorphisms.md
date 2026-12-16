---
rg: 2
id: every-countable-action-on-primes-is-by-automorphisms
kind: claim
title: "Every action of a countable group on a nonempty compact metrizable totally disconnected space comes from automorphisms of a finitely generated group with this space of primes; so every countable commutative semigroup occurs among direct products of finitely generated groups"
distinct_from:
  spectrum-of-a-group: "That shows that every space occurs as a space of primes. Here a given countable group of homeomorphisms of the space is realized by automorphisms as well."
---

For a finitely generated group `G` with trivial centre let `X(G)` be its space of primes (`spectrum-of-a-group`): open and closed sets `U` in `X(G)` correspond to the direct factors `G_U` of `G`. Automorphisms of `G` act on `X(G)`.

**Theorem 1.** Let `X` be a nonempty compact metrizable totally disconnected space, and let a countable group `F` act on `X` by homeomorphisms. There is a finitely generated group `G` with trivial centre, with `X(G) = X`, and an action of `F` on `G` by automorphisms that induces the given action on `X`.

**Theorem 2 (not continued).** Let `S` be a nonempty countable commutative semigroup. There are a finitely generated group `G` with trivial centre and direct factors `G_s` of `G`, one for every `s in S`, such that

    G_s x G_t = G_(s+t),    and   G_s = G_t  only if  s = t

(`=` between groups means isomorphic).

For example, there are finitely generated groups `G` with `G^2 = G^3` and `G != G^2`: take for `S` the semigroup `{1, 2}` with `1+1 = 1+2 = 2+2 = 2`.

**What this says about an open question.** The third open question of `spectrum-of-a-group` asks which groups of homeomorphisms arise from `Aut(G)`. We show only this: every countable group of homeomorphisms is contained in one that arises. (The image of `Aut(G)` is always countable, because `G` is finitely generated. It is also always *full*: a homeomorphism that is given by automorphisms on the pieces of a finite partition into open and closed sets comes from an automorphism. We do not know whether every countable full group is exactly the image of some `Aut(G)`.)

**Idea.** The group `G` consists of matrices over a ring of lamps. The lamps stand at the elements of a finitely generated group `Lambda` that contains `F`. Whether two lamps `a_l`, `a_m` commute or anticommute at a point `x` depends on `l^-1 m` and `x`. `Lambda` moves the lamps from the left, and this makes the ring finitely generated. `F` moves the lamps from the right, and if it moves the points of `X` at the same time, nothing changes.

**Known before, and credit.**

- Theorem 2 may be known. J. M. Tyrer Jones, *On isomorphisms of direct powers*, in: Word Problems II (1980), 215-245, is about this subject. By G. Ervin, *Every linear order isomorphic to its cube is isomorphic to its square*, [arXiv:1609.07872](https://arxiv.org/abs/1609.07872), it contains a finitely generated group that is isomorphic to its cube and not to its square; this is the case of Theorem 2 in which `S` is the group of order 2. We have not been able to read the chapter. If all of Theorem 2 is there, the credit belongs to that paper, and what remains here is a short proof that uses the space of primes.
- The semigroup part rests on J. Ketonen, *The structure of countable Boolean algebras*, Annals of Math. 108 (1978), 41-89: every countable commutative semigroup occurs among the countable Boolean algebras with the direct product. Similar theorems for other structures: V. Trnkova and others.
- The ring of lamps is a variant of the ring in `spectrum-of-a-group`, Theorem B.

**What is not continued.** Theorem 2 stays as it is. Questions about which powers of one group can be isomorphic are not pursued further in this project. Theorem 1 does not depend on them.

**Status.** Proved in `every-countable-action-on-primes-is-by-automorphisms-proof`. One AI agent that had not seen it before read it line by line and tried to break it. It found it correct after small repairs, which are included; the treatment of neutral elements in Section 4 is the reader's. No human expert has read it, and there is no formalization.
