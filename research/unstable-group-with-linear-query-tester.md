---
rg: 2
id: unstable-group-with-linear-query-tester
kind: claim
title: Baumslag's one-relator group with only cyclic finite quotients is not permutation stable, but it is testable with O(1/eps) queries by one fixed local test
distinct_from:
  rf-frobenius-stable-kazhdan-group-without-t2: that is about stability in the Frobenius norm on unitary groups; this is about permutations, the normalized Hamming metric and query complexity.
---
**Setting** (Becker--Lubotzky--Mosheiff). Let `S` be a finite set and `E` a set of words in the free
group `F_S`. `Sol_E(n)` is the set of tuples `(sigma_s)_(s in S)` in `Sym(n)^S` that satisfy every
relator in `E`. The distance of two tuples is the sum over `s` of the normalized Hamming distances,
and `Sol_E^(>= eps)(n)` is the set of tuples at distance at least `eps` from `Sol_E(n)`. For a finite
set `P` of words, `N_(sigma,P)` is the distribution of `{w in P : w(sigma) x = x}` for uniform `x`
in `{1,...,n}`. `E` is *fixed radius BS-rigid* if there is one finite `P` such that for every `eps`
there is `delta > 0` with `d_TV(N_(sigma,P), N_(tau,P)) >= delta` for all `n`, all `sigma` in
`Sol_E^(>= eps)(n)` and all `tau` in `Sol_E(n)`.

**Statement.** Let

    Gamma = < a, b | (b a b^(-1)) a (b a b^(-1))^(-1) = a^2 >.

1. A pair `(A, B)` in `Sym(n)^2` satisfies the relation if and only if `A = 1`.
2. `Gamma` is not permutation stable. For every `r >= 1` and `n = 3^r` there is a pair `(A_r, B_r)` in `Sym(n)^2` that
   violates the relation on at most `2(r+1)` points and has distance at least 1 from every solution.
3. For every finite generating set `S` of `Gamma`, the set `E` of all relators of `Gamma` in `F_S` is
   fixed radius BS-rigid, with `delta = eps/|S|`. The same holds for every set of defining relators in
   `F_S`, in particular for the single relator above, because it has the same solutions. There is a tester that makes `O(1/eps)` queries,
   where the implied constant depends on `S`. It repeats one fixed test, which looks at a bounded
   neighbourhood of one random point. It always accepts solutions, and it rejects tuples in
   `Sol_E^(>= eps)(n)` with probability at least 0.99.

Item 3 holds for every finitely generated group whose homomorphisms to finite groups all factor
through one homomorphism onto a free group of finite rank (possibly the trivial group).

**The questions it answers.**

- H. Bradford, *Groups with arbitrarily poor permutation stability*, arXiv:2604.14903v1, Question 5.3:
  "Does there exist a finitely generated group which is not stable but which is polynomially testable?
  Does there exist a finitely presented example?" Yes, to both. The paper allows two meanings of the
  complexity: that of the best algorithm, and that of the Local Statistics Matcher. The answer is yes for
  both meanings: every solution satisfies all words of one fixed finite set `P`, so the Local Statistics
  Matcher with this `P`, `k = O(1/eps)` samples and proximity parameter `1/(2k)` is the same test.
- O. Becker, A. Lubotzky, J. Mosheiff, *Testability in group theory*, Israel J. Math. 256 (2023),
  Problem 7: "Is there an unstable FR-BS-rigid finitely-generated group?" (arXiv:2204.04539 prints
  "instable".) Yes.
- The same authors, *Testability of relations between permutations* (FOCS 2021; long version
  arXiv:2011.05234v4), Problem 2.20: "Determine which of the inclusions arising from (2.1), if any, are
  equalities", where (2.1) is stability => POT-testability => FRS-testability => testability. We settle
  only the first, which is strict: the relation above is POT-testable and not stable.

We found no earlier answer to these in arXiv and web searches on 2026-12-15.

**Limits.** The reason is simple: the relation has very few exact solutions. The questions stay
interesting for groups with many finite quotients, for example residually finite groups. Item 3 uses the
same remark as the proof of Proposition 1.23 in *Testability in group theory*: the solutions depend only on
the quotient by the finite residual.

## Credit: the answers also follow from published theorems

Added 2026-12-16. Problem 7 and both parts of Question 5.3 follow in a few lines from published theorems, so
no priority is claimed for the answers. We know no text that says so.

- *A finitely generated group.* K. Juschenko and N. Monod, *Cantor systems, piecewise translations and simple
  amenable groups*, arXiv:1204.2132, Corollary B, give infinite, finitely generated, simple, amenable groups.
  Such a group acts on finite sets only trivially. So the only solution is the tuple of identities, and item 3
  above applies, with the generators as test words. By Theorem 1.14(2) of *Testability in group theory* the
  group is not stable.
- *A finitely presented group.* Thompson's group `V` is finitely presented, infinite and simple, so it also acts
  on finite sets only trivially, and item 3 applies in the same way. It is not permutation stable by
  M. Chaudkhari, K. Juschenko and K. Muliarchyk, arXiv:2610.25415 (October 2026), Corollary 1.2.
- *The group `Gamma` above.* A stable sofic group is residually finite (G. Arzhantseva and L. Paunescu,
  arXiv:1410.2626, Theorem 7.2(ii)), and `Gamma` is not. So `Gamma` is not stable once it is known to be sofic.

What this page adds is an elementary proof with explicit pairs `(A_r, B_r)`. A complete Lean proof is on the
folder `palomar-packages/older/unstable-rigid` of this repository.
