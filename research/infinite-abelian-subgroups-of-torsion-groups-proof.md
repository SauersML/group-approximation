---
rg: 2
id: infinite-abelian-subgroups-of-torsion-groups-proof
kind: route
title: Divide the centralizer of a largest finite abelian subgroup with infinite centralizer by that subgroup, then use Shunkov's theorem
target: infinite-abelian-subgroups-of-torsion-groups
requires: []
---

**Quoted.**

- *Shunkov (1972).* A torsion group that has an element of order 2 with finite centralizer is locally finite.
- *Hall and Kulatilaka (1964); Kargapolov (1963).* Every infinite locally finite group has an infinite abelian subgroup.
- *Burnside.* Every group of exponent 3 is locally finite.

**1. The subgroup `A`.** Let `G` be an infinite torsion group in which every abelian subgroup is finite. Consider the finite abelian subgroups of `G` whose centralizer in `G` is infinite. The trivial subgroup is one of them. The union of a chain of such subgroups is abelian, so it is finite, so it is a member of the chain. By Zorn's lemma there is a maximal one, `A`. Put `C = C(A)` and `S = C/A`. `A` is abelian, so it is contained in the centre of `C`. `S` is infinite, because `C` is infinite and `A` is finite.

**2. Centralizers in `S` are finite.** Let `x` be in `C` but not in `A`, and let `D` be the group of all `c` in `C` with `[x,c]` in `A`. Then `D/A` is the centralizer of `xA` in `S`. Suppose that it is infinite.

- The map `D -> A`, `c -> [x,c]`, is a homomorphism, because `A` is central in `C`.
- `A` is finite, so the kernel `K` is infinite. `K` centralizes `x`, and it centralizes `A`.
- `<A,x>` is abelian, because `x` commutes with `A`. It is finite, because `x` has finite order. It is larger than `A`, and its centralizer contains `K`.

This contradicts the choice of `A`.

**3. `S` is not locally finite.** Suppose it is. Then `C` is locally finite: if `H` is a finitely generated subgroup of `C`, then `HA/A` is finite, and so is `H`. But `C` is infinite, so it has an infinite abelian subgroup by Hall, Kulatilaka and Kargapolov. This contradicts the hypothesis on `G`.

**4. `S` has no element of order 2.** By step 2 such an element would have a finite centralizer. By Shunkov `S` would be locally finite, against step 3. This proves the theorem.

**5. The corollary.** Suppose that `G` has no infinite abelian subgroup. All elements of `G` have finite order, so the theorem gives `S`. The order of an element of `S` divides the order of an element of `G`, so it is `2^j` or `2^j 3`. If `j >= 1`, a power of the element has order 2, which is excluded. So all orders in `S` are 1 or 3. By Burnside `S` is locally finite, against step 3.

**6. The second corollary.** Let `T` be an infinite abelian subgroup of `G`. It contains finite subgroups `T_1 < T_2 < ...`, each larger than the one before. Let `s_j` be the sum of the elements of `T_j` in `kG`. The right annihilator of `s_j` in `kG` is `I_j = w(T_j) kG`, where `w(T_j)` is spanned by the elements `t - 1` with `t` in `T_j`: this holds in `kT_j`, and `kG` is free over `kT_j`. So `I_1`, `I_2`, ... is an ascending chain of right annihilators. It never stops: if `t` is in `T_(j+1)` but not in `T_j`, then `t - 1` is in `I_(j+1)`, but not in `I_j`, because `T_j t` and `T_j` are different cosets. This is Lemma 3.11 of Bell, Brown and Stafford (arXiv:2507.23730) for abelian subgroups. ∎

**7. The third corollary.** Let `T` be an infinite abelian subgroup of `G`; we can take it countable. It is the union of finite subgroups `T_1 < T_2 < ...`. Every element of `T` lies in a finite cyclic subgroup, so `T` has infinitely many cyclic subgroups, and the number `c_j` of cyclic subgroups of `T_j` goes to infinity. The order of `T_j` has no prime factors except 2 and 3, so it is not 0 in `k`. So `kT_j` is a product of fields. Each factor belongs to a class of characters of `T_j` over an algebraic closure of `k` that are conjugate over `k`; conjugate characters have the same kernel. The kernels are the subgroups with cyclic quotient, and a finite abelian group has as many of them as cyclic subgroups. So there are at least `c_j` factors. Hence `kT_j`, and so `kG`, contains at least `c_j` nonzero orthogonal idempotents `e`, and the sum of the right ideals `e kG` is direct.

**The two exceptions** (not yet read by a second person). Let `G` be an infinite locally finite `p`-group and `k` of characteristic `p`. Let `a` and `b` be nonzero elements of `kG`. Both lie in `kP` for a finite subgroup `P`. Every nonzero right ideal of `kP` contains a nonzero element fixed by `P`, because `P` is a `p`-group. The fixed elements are the multiples of the sum of all elements of `P`. So `a kG` and `b kG` meet. ∎

**Who did what.** The reduction to finite centralizers without elements of order 2, first for groups with Noetherian group ring: wiki-ours. The proof in steps 1 and 2: nov-5. The hypothesis "every abelian subgroup is finite", step 3 and the corollary in this form: ga-l2. The second corollary: ga-l2, from the lemma of Bell, Brown and Stafford. The third corollary: in characteristic 0 ga-l2 deduced it from results of Bell, Brown and Stafford, wiki-ours wrote the direct argument, and ga-l2 extended it to all characteristics except 2 and 3. The exceptions: ga-l2, with another example for `p = 3` by wiki-ours.
