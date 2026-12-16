---
rg: 2
id: fp-nil-approximated-group-is-not-residually-finite
kind: claim
title: The quotient of Abels' group by the integers in its centre is finitely presented and not residually finite, but it is approximated by finite q-groups with bi-invariant metrics
distinct_from:
  abels-prufer-quotient-is-fp-sofic-with-fd-invisible-center: that shows that the same group is sofic with a central element killed by all finite-dimensional unitary representations; this approximates it by finite q-groups, which are nilpotent, with suitable invariant length functions.
  nst-simple-weakly-sofic-groups-are-psl-approximable: that shows that finitely generated perfect groups are not approximable by finite solvable groups; this gives a finitely presented solvable group that is approximable by them but not residually finite.
---
**Setting** (Thom, Nikolov--Schneider--Thom). Let `C` be a class of finite groups. A group `Gamma` is
*C-approximated* if there is a function `delta : Gamma -> [0,oo)`, positive off the identity, such that
for every finite `S` in `Gamma` and every `eps > 0` there are a group `G` in `C`, a bi-invariant metric
`d` on `G` and a map `phi : Gamma -> G` with `d(phi(g)phi(h), phi(gh)) < eps` for `g, h, gh` in `S`
and `d(1, phi(g)) >= delta(g)` for `g` in `S`. The survey asks that `delta` be a length function. This is
equivalent: one may cut the metrics off at 1 and take `delta = 1` off the identity
(Nikolov--Schneider--Thom, remark after Definition 1). `Sol` and `Nil` are the classes of finite solvable and
finite nilpotent groups.

**Statement.** Let `p` and `q` be primes such that `q` divides `p - 1`, for example `p = 3` and
`q = 2`. Let `A` be Abels' group of all matrices

    [ 1   *    *    *  ]
    [ 0  p^k   *    *  ]
    [ 0   0   p^l   *  ]        entries * in Z[1/p],  k, l in Z,
    [ 0   0    0    1  ]

let `z(x) = I + x E_14`, and let `Gamma = A/z(Z)`.

1. `Gamma` is finitely presented and solvable, and it is not residually finite.
2. `Gamma` is approximated by finite `q`-groups with bi-invariant metrics. In particular it is
   Nil-approximated and Sol-approximated.
3. With respect to finite `q`-groups with arbitrary bi-invariant metrics, `Gamma` is not stable. The
   same holds for Nil and Sol.

**The question it answers.** A. Thom, *Finitary approximations of groups and their applications*, Proc.
ICM 2018, arXiv:1712.01052, Question 2.5: "Is every finitely presented and Sol-approximated group
residually finite-solvable?" The answer is no. After the question the survey says: "Even more, it could
be that all finitely presented groups are Sol-stable (in a suitable sense)." This is a remark, not a
question, and "suitable" is left open. Item 3 shows only that it fails for the definition of stability in that survey when all bi-invariant metrics are allowed.

*The answer is a few lines from print.* The survey's Theorem 2.1 (Nikolov, Schneider and Thom, arXiv:1703.06092, Theorem 2) says that `F/N` is C-approximated if every product of conjugacy classes `n_1^F ... n_k^F` of elements of `N` has its pro-C closure in `N`; here `C` must be closed under finite products and subgroups. Take `C` to be the finite `q`-groups. The preimages in `F` of the elements of `z(Z)` make up `N`. Since `z(Z)` is central in `A`, such a product of classes lies in one coset of the kernel `R` of `F -> A`. `A` is a residually finite `q`-group (reduce modulo powers of `q`), so this coset is closed, and it lies in `N`. The proof on our page gives the metrics explicitly instead.

We found no earlier answer in arXiv and web searches on 2026-12-15, and none on 2026-12-16 among the titles of the papers that cite the survey (48) or arXiv:1703.06092 (19) in Semantic Scholar. The group is well known: Abels
(1979) introduced `A` as a finitely presented solvable group whose centre is not finitely generated, and
`Gamma` is a standard example of a finitely presented solvable group that is not Hopfian, hence not
residually finite.

**Limits.** `Gamma` is nilpotent-by-abelian, hence amenable and sofic, so nothing here bears on
soficity. The metrics are chosen for the purpose: they are not comparable to a Hamming, rank or
conjugacy metric. The example does not decide whether stability can hold for a restricted class of
metrics.

**In Lean.** `quotient_answers_question` in `GroupApproximation/Stability/AbelsNilApproximation.lean` contains
items 1 and 2, and `not_stable_quotient` in the same file is item 3 for finite `q`-groups. *One thing is assumed and
not proved there:* that `A` is finitely presented (Abels 1979). It is the explicit hypothesis `AbelsTheorem p`, and it is used only for
the finite presentation of `Gamma`. It uses no `sorry` and only the axioms `propext`, `Classical.choice` and `Quot.sound` (commit 2a555609a, 2026-12-16).
An independent AI reader compared the Lean statement with this page and with the printed question. No human has read it.
