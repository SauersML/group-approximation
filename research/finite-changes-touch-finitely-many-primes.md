---
rg: 2
id: finite-changes-touch-finitely-many-primes
kind: claim
title: Passing to a subgroup of finite index, or dividing by a finite normal subgroup, changes only finitely many prime factors of a finitely generated group without centre
distinct_from:
  spectrum-of-a-group: that defines the space of prime factors of one group; here two groups are compared that differ by a finite index or by a finite kernel.
---

**Words** (from `spectrum-of-a-group`). A group is *prime* if it is not trivial, has trivial centre and is not a direct product of two nontrivial groups. If `G` is finitely generated with trivial centre, its direct factors form a countable Boolean algebra with Stone space `X(G)`, the *spectrum*. A clopen set `U` belongs to a direct factor `G_U`, a point `x` to a prime quotient `S_x`, and `G` is the group of continuous sections of these primes. We put `X(1) = ∅`.

**Theorem 1 (finite index).** Let `G` be finitely generated with trivial centre, and `H` a subgroup of finite index. There is a finite set `E` of points of `X(G)`, the *touched* primes, such that, for clopen sets `U`, `H` contains `G_U` if and only if `U` does not meet `E`. If `G` has `d` generators and `Q` is the quotient of `G` by the intersection of the conjugates of `H`, then `|E| < |Q|^d`.

Let `H` have trivial centre too. Then `X(G) \ E` is an open subset of `X(H)`, with the same primes. The rest of `X(H)` is the spectrum of the image `H_E` of `H` in the finite product of the touched primes, and `H_E` has finite index there.

**Theorem 2 (finite kernels).** Let `G` be finitely generated and `N` a finite normal subgroup, such that `G` and `G/N` have trivial centre. There are finite sets `E` in `X(G)` and `F` in `X(G/N)` and a homeomorphism from `X(G) \ E` onto `X(G/N) \ F` that takes each prime to an isomorphic prime.

**What this means.**

- If `X(G)` is infinite, then `X(H)` is infinite for every `H` of finite index with trivial centre. So a group with infinitely many primes has no prime subgroup of finite index.
- The other direction is completely different: a prime group can have a subgroup of index 2 with any nonempty spectrum (`every-space-of-primes-lies-below-one-prime`). So in Theorem 1 the touched primes are few, but there is no bound for what is found below them.
- For finite kernels there is no such difference. `X(G)` and `X(G/N)` agree outside finite sets.

**Touched primes do change.** Let `F` be the free group on two generators, `c : F -> {1,-1}` a homomorphism onto, and `F_0` its kernel.

- `F x F` has two primes. Its subgroup of index 2 of the pairs `(u,v)` with `c(u) = c(v)` is prime. Its subgroup `F_0 x F_0` of index 2 has two primes again.
- Let `G` be the group of all `(s,u,v)` in `Sym(5) x F x F` with `sign(s) = c(u) c(v)`. It is prime, and `G/Alt(5) = F x F` has two primes.

**The centre.** A subgroup of finite index in a group with trivial centre can have a centre, for example `Z` in the infinite dihedral group. All subgroups of finite index in `G` have trivial centre if and only if every element `!= 1` of `G` has infinitely many conjugates.

**Attribution.** The spectrum is from `spectrum-of-a-group`, with the credits given there. We found no earlier source for Theorems 1 and 2, in a short search on 16 December 2026 (this graph, a few web searches by the author and by the referee, the texts of Caprace, Reid and Willis, arXiv:1304.5144, and of Paris, arXiv:math/0412214, and excerpts of Cornulier and de la Harpe, arXiv:math/0507366). Neighbours are the papers on Boolean powers of groups: B. H. Neumann and Yamamuro (1965, normal subgroups of Boolean powers of simple groups), Apps (1982), Mayr and Ruskuc (arXiv:2404.17322). We saw only excerpts of them, and a special case of Theorem 1 could be there. The short proof that `E` is finite, with the bound, came from the referee, an AI agent of the project, who notes that the idea appeared in a comment of a search tool.

Proof in `characters-count-the-touched-primes`.
