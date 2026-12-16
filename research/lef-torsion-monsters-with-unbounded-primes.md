---
rg: 2
id: lef-torsion-monsters-with-unbounded-primes
kind: claim
title: "There are LEF, hence sofic, infinite finitely generated simple groups in which every nontrivial proper subgroup has prime order; the primes are unbounded"
distinct_from:
  sofic-torsion-free-tarski-monsters-exist: "that claim is about torsion-free Tarski monsters; here all elements have finite order"
  periodic-minimal-nonsofic-unbounded-exponent: "that claim gives non-sofic periodic groups of unbounded exponent; here the groups are sofic"
---

A group is *LEF* if it is locally embeddable into finite groups. For finitely generated groups this means that it is a limit of finite groups in the space of marked groups. LEF groups are sofic.

**Theorem.** Let `G` be a torsion-free non-elementary hyperbolic group that acts properly and cocompactly on a CAT(0) cube complex, for example a free group of rank 2, and `Q ⊂ G` finite. Then `G` has a quotient `T` such that

1. `T` is infinite and simple, and every nontrivial proper subgroup of `T` is cyclic of prime order;
2. infinitely many primes occur as orders of elements of `T`;
3. `T` is LEF, so it is sofic;
4. `G -> T` is injective on `Q`.

There are `2^aleph_0` isomorphism classes of such groups `T`.

**What this says about Question 6.1** of K. Ersoy, *Non-sofic Tarski monsters* (arXiv:2610.42140): "Does there exist a sofic Tarski monster of prime exponent? Does there exist a sofic torsion-free Tarski monster?" The second question is answered in `sofic-torsion-free-tarski-monsters-exist`. The theorem here is the torsion case *without* a bound for the exponent. It does not answer the first question: there all nontrivial elements must have the same prime order `p`. In our construction the prime has to be chosen large at every step, depending on the group that was constructed before.

**Both kinds exist.** There are also periodic groups of unbounded exponent, all of whose proper subgroups are sofic, that are not sofic (`periodic-minimal-nonsofic-unbounded-exponent`). So for periodic groups of unbounded exponent, too, soficity of all proper subgroups does not decide soficity of the group.

**Earlier work.** The first groups with property 1 are due to Ol'shanskii (*An infinite group with subgroups of prime orders*, Izv. Akad. Nauk SSSR Ser. Mat. 44 (1980), 309–321). That such groups would be limits of finite groups if all hyperbolic groups were residually finite is a known principle: see Ol'shanskii–Osin (arXiv:math/0601589, Problem 3.4 and the text after it), Pestov (arXiv:0804.3968, Question 9.4 and the remark after it, credited to Arzhantseva), Caprace (arXiv:1709.05949, Corollary 5.17). Here no such assumption is needed, because all groups in the construction are
virtually special. Iterated quotients of virtually special hyperbolic groups with a residually finite limit were used by Fournier-Facio (arXiv:2603.12095). Finitely generated infinite simple torsion groups that are sofic, even amenable, were known (Nekrashevych, arXiv:1601.01033); residually finite infinite groups in which every finitely generated subgroup is finite or of finite index are due to Ershov–Jaikin-Zapirain (arXiv:1007.1489). The new point is the subgroup structure together with soficity. We found no earlier example with property 1 that is known to be sofic (search of
2026-12-16).
