---
rg: 2
id: malnormal-embeddings-in-simple-co-hopfian-groups
kind: claim
title: "Every group G is a malnormal subgroup of a simple, complete, co-Hopfian group, finitely generated if G is countable; so an endomorphism that extends along every embedding of G is inner or trivial: Kourovka 21.14, Bergman's question (Fournier-Facio)"
---
**Source.** Francesco Fournier-Facio, *An improved characterisation of inner automorphisms of groups*, [arXiv:2604.05728v2](https://arxiv.org/abs/2604.05728v2), version 2 of 8 May 2026, Theorems A and B.

**Status.** Preprint. The [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), version of 14 December 2026, marks Problem 21.14 as solved by it. The route below writes the proof out in our words. It uses embedding theorems of V. N. Obraztsov and, for uncountable groups, a construction of S. M. Corson, as the source quotes them; we have not read those papers. For uncountable torsion-free `G` the source needs a variant of Corson's theorem, of which it says only that the same proof works.

## Statement

A group is *complete* if its centre and its outer automorphism group are trivial, and *co-Hopfian* if every injective endomorphism is surjective. A subgroup `G` of `H` is *malnormal* if `h G h^-1 ∩ G = 1` for every `h` in `H` outside `G`.

**Theorem B.** Every group `G` is a malnormal subgroup of a group `H` that is simple, complete and co-Hopfian. If `G` is countable, `H` can be chosen finitely generated.

**Theorem A.** Let `G ≤ H` be as in Theorem B. A nontrivial endomorphism `α` of `G` is an inner automorphism if and only if it is the restriction of an endomorphism of `H`.

## What it answers

- Problem 21.14 (G. M. Bergman): let `α` be an endomorphism of `G` such that for every homomorphism `f : G → H` there is an endomorphism `β` of `H` with `β f = f α`. Is `α` inner or trivial? Yes: apply this to the embedding of Theorem B.
- By the source P. E. Schupp (1987) proved this for automorphisms `α` and `β`, and Bergman (2012) for endomorphisms that extend functorially. The countable case of Theorem B follows an idea of A. Minasyan, who used an embedding theorem of A. Yu. Olshanskii.
- By the source `H` cannot always be chosen finitely presented for finitely presented `G`: a finitely presented group that contains a copy of every finitely presented group lies in no finitely presented co-Hopfian group. And for uncountable `G` the group `H` must in general be larger than `G`.
