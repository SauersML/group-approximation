---
rg: 2
id: fp-groups-with-prescribed-coincidences-of-powers
kind: claim
title: "For every m there is a finitely presented group G with G^a = G^b exactly if a = b mod m; so G = G x G x G does not imply G = G x G"
distinct_from:
  fp-group-isomorphic-to-its-direct-square: "That constructs G = G x G (the case m = 1). Here the powers are told apart: the new part is a proof that G^a and G^b are NOT isomorphic."
  spectrum-of-a-group: "That defines the space of primes of a group. Here a number read off from that space, a p-adic volume modulo p-1, decides which powers are isomorphic."
---

**Not continued.** This page is finished and stays as it is. The question which powers of one group can be isomorphic is not pursued further in this project.

`=` between groups means isomorphic. `G^a` is the direct product of `a` copies of `G`, and `a, b >= 1`.

**Theorem.** Let `p` be an odd prime. There is a finitely presented group `G_p` with

    G_p^a = G_p^b   if and only if   a = b mod p-1.

**Corollary 1.** For every `m >= 1` there is a finitely presented group `G` with `G^a = G^b` if and only if `a = b mod m`. (Take a prime `p = 1 mod m` and `G = G_p^((p-1)/m)`.)

**Corollary 2 (the cube problem for finitely presented groups).** `G = G_3` is finitely presented, `G = G x G x G`, and `G` is not isomorphic to `G x G`. With `K = G x G`:

- `G` is a direct factor of `K`, `K` is a direct factor of `G`, and `G` is not isomorphic to `K`;
- `G x G = K x K`, and `G` is not isomorphic to `K`.

These are the analogues, for finitely presented groups, of the two test problems that Kaplansky posed for abelian groups. We claim nothing about who first answered them for finitely presented groups; the new statement is the theorem.

**The idea: count the primes with a p-adic ruler.** `G_p` is the Steinberg group `St_5(R)` of a finitely presented ring `R`. The centre of `R` cuts `R` into infinitely many pieces, one for each point of a compact space `X`. `X` is an open piece of the plane `Z_p^2` over the `p`-adic integers, divided by a group of scalars.

1. *`G = G^p`.* A central element of order `p` cuts `R` into `p` pieces, each isomorphic to `R`. On `X` this cuts a disc into `p` smaller discs.
2. *No other coincidence.* An isomorphism from `G^a` to `G^b` gives a homeomorphism between `b` copies and `a` copies of `X`. A homeomorphism alone says nothing, because all these spaces are Cantor sets. But this one is rigid: near every point it is a linear map of the plane `Q_p^2`. A linear map multiplies volumes by a power of `p`. Modulo `p - 1` a power of `p` is 1. So the volume modulo `p - 1` does not change, and `a = b mod p-1`.

The volume modulo `p - 1` is Serre's invariant of compact `p`-adic manifolds (*Classification des varietes analytiques p-adiques compactes*, Topology 3 (1965), 409-412). There it says into how many balls a manifold can be cut. Here it says into how many copies of itself a group can be cut.

**What makes step 2 work.** Three facts, all proved in `fp-groups-with-prescribed-coincidences-of-powers-proof`:

- Every nontrivial homomorphism from `St_n(S)` to `GL_n(D)`, where `S` is any ring of characteristic 2, `D` a division ring of characteristic 2 and `n >= 5`, comes from a ring homomorphism `S -> D` or from an antihomomorphism. So an isomorphism of groups is seen by the rings, one point of `X` at a time.
- The ring at each point of `X` lies in a division ring of power series over an ordered group. The leading exponent of a power series is a homomorphism to that ordered group, and it does not change when the point moves a little.
- The point itself can be read off from one commutator, `[x12(1), x24(w)] = x14(w)`. This makes the dependence on the point linear.

**The question.** *Is there a finitely presented group with `G = G^3` that is not isomorphic to `G^2`?* is our own question; it was listed as open on our page `fp-group-isomorphic-to-its-direct-square`. We know no place in print where it is asked for finitely presented groups. For all groups, for Boolean algebras and for other classes of structures it is known as the cube problem; its history is told in G. Ervin, *Every linear order isomorphic to its cube is isomorphic to its square*, [arXiv:1609.07872](https://arxiv.org/abs/1609.07872).

**Known before, and credit.**

- Groups without any condition: Tarski and Jonsson, after Hanf's Boolean algebra (see Ervin's introduction).
- Finitely generated groups: J. M. Tyrer Jones, *On isomorphisms of direct powers*, in: Word Problems II (1980), 215-245. The list World of Groups, [Problem FP2](https://shpilrain.ccny.cuny.edu/gworld/problems/probFP.html), credits Jones with finitely generated groups `G = G^n` such that `G` is not `G^k` for `1 < k < n`; Ervin credits the same chapter with a finitely generated group isomorphic to its cube and not to its square. We have not seen the chapter itself.
- Abelian groups of infinite rank: A. L. S. Corner (1964). Countable Boolean algebras: J. Ketonen, Annals of Math. 108 (1978).
- `G = G x G` finitely presented: a preprint of Wei Ji and Jiang Yang, registered on 14 December 2026, *A universal finitely presented Kazhdan group isomorphic to its direct square* ([DOI 10.13140/RG.2.2.26320.14080](https://doi.org/10.13140/RG.2.2.26320.14080)), announced and, as far as we can see, proved this before us, with another ring. Our own page is `fp-group-isomorphic-to-its-direct-square`. The ring `R`, the finite presentation and the first step are taken from there, with 2 replaced by `p`.
- We found no finitely presented group with `G = G^3` and `G != G^2` in print (five web searches on 16 December 2026, the titles of the public list of OpenAI preprints, and the titles and abstracts of about 5000 papers and preprints on groups from 2026 that we have collected). This is a short search.

**Status.** Proved in `fp-groups-with-prescribed-coincidences-of-powers-proof`. One AI agent that had not seen it before read it line by line and tried to break it. It found no wrong step; its small repairs are included. No human expert has read it, and there is no formalization.

**Not pursued by us.** Which other patterns of coincidences between powers occur for finitely presented groups.
