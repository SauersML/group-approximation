---
rg: 2
id: noetherian-group-rings-come-from-polycyclic-groups
kind: claim
title: A group whose integral group ring is Noetherian is virtually polycyclic (Baer's Noetherian conjecture, Kourovka 11.39)
---

**OPEN (status of 16 December 2026).** A status page: other people's results, with sources. Only the
section "Attempts" is ours.

**Question.** Kourovka Notebook (arXiv:1401.0300), 11.39, "Well-known problem", entered by S. V. Ivanov: "Does there exist a
group which is not almost polycyclic and whose integral group ring is Noetherian?" The claim above says no. Hughes, Kielak,
Kropholler and Leary call it Baer's Noetherian Conjecture and "a long-standing open problem attributed to Baer"
(arXiv:2302.03346, introduction).

**The converse is true.** The group ring of a virtually polycyclic group over a Noetherian ring is Noetherian (P. Hall, 1954;
cited for `ZG` in arXiv:2302.03346, for general Noetherian rings in arXiv:1808.10163).

**What is known** ("yes" means that the claim holds for these groups)

- *Amenable, and every subgroup finitely generated.* Let `S` be a domain. If `SG` is left or right Noetherian, then `G` is
  amenable and every subgroup of `G` is finitely generated. P. H. Kropholler and K. Lorensen, *Group-graded rings satisfying
  the strong rank condition*, arXiv:1901.10001, Corollary B. They add that the only amenable groups known in which every
  subgroup is finitely generated are the virtually polycyclic ones.
- *Finitely generated subgroups are not enough.* S. V. Ivanov (Mat. Zametki 46:6 (1989), 61--66) gave a group with all
  subgroups finitely generated whose group ring `KG`, for every ring `K` with 1, contains an infinite direct sum of nonzero
  principal right ideals. So it is never right Noetherian. (Read in Russian: introduction and theorem.)
- *Elementary amenable groups: yes.* An elementary amenable group in which every subgroup is finitely generated is virtually
  polycyclic. Proof in arXiv:2302.03346, section "Noetherian groups", where it is called well known.
- *Linear groups over a field: yes.* A linear group over a field in which every subgroup is finitely generated is virtually
  polycyclic (Zassenhaus 1969, Theorem 1; cited in Le Van Chua and Bui Xuan Hai, arXiv:2608.15136, who prove the same
  for matrix groups over locally finite algebras and over PI-algebras).
- *Virtually RFRS groups of type FP(Q): yes.* If `ZG` is Noetherian, such a group is virtually abelian. S. P. Fisher,
  *Improved algebraic fibrings*, arXiv:2112.00397, Corollary E. The addendum of that paper goes further: if `G` is locally
  indicable of finite cohomological dimension and `ZG` is Noetherian, then `G` is poly-`Z`.
- *Torsion 2-groups in characteristic 2: yes* (for other characteristics see Attempt 2). If `G` is a torsion 2-group and `kG` is Noetherian for a field `k` of
  characteristic 2, then `G` is finite. J. P. Bell, K. A. Brown and J. T. Stafford, arXiv:2507.23730, Proposition 4.4.
- *Finite Krull dimension.* The same paper conjectures that `G` is virtually polycyclic when `kG` is Noetherian of finite
  Krull dimension. For `k` algebraically closed of characteristic 0 it shows: if there is a counterexample, then there is one
  of the same minimal Krull dimension that is amenable, not elementary amenable, just infinite, and either simple or hereditarily just infinite.

**A related open question.** D. Degrijse (arXiv:1609.07635) asks whether every amenable group of finite cohomological
dimension is virtually solvable. He proves that an amenable group of cohomological dimension 2 is solvable if its integral
group ring is a domain (Theorem B).

**What we checked.** On 16 December 2026 we read the statements quoted from arXiv in the arXiv sources. We did not read the
papers of Hall and Zassenhaus, and we did not check any proof. We found no solution in the Kourovka Notebook or in a
web search.

**What it gives us.** If `SG` is left or right Noetherian for a domain `S`, for example `Z` or a field, a page may assume
"amenable, with all subgroups finitely generated" and cite Corollary B. It may not assume "virtually polycyclic".

## Attempts

1. **Low cohomological dimension (big-kervaire and ga-cite-rings, 2026-12-16). Not continued.** By hand, not reviewed.
   - *Idea.* Let `ZG` be Noetherian and `G` torsion-free of finite cohomological dimension `n`. The Euler characteristic of `G`
     is 0. For `n = 2` this gives `b_1 = 1 + b_2 > 0`, so `G` maps onto `Z`. For any `n`, if a subgroup of finite index has
     `b_1 > 0`, induction on `n` finishes.
   - *`n = 2`* is Degrijse's proof of his Theorem B. He needs "`ZG` is a domain" only to get type FP for `G` and for the base
     group. Noetherian gives that directly, so his hypothesis drops out. We see no error, but it is a corollary with credit
     to him, not a new idea. The Euler characteristic is 0 because amenable groups satisfy the Bass conjecture
     (Berrick--Chatterji--Mislin, Math. Ann. 329 (2004)), by Eckmann (Comment. Math. Helv. 71 (1996), section 4.1); we take
     both from arXiv:1609.07635.
   - *The induction step* also looks right to us.
   - *`n = 3`, first gap: duality.* Finite cohomological dimension already gives finite global dimension, so what is missing is
     exactly `H^i(G,kG) = 0` for `i < 3` and `dim H^3(G,kG) = 1`. That is the Artin--Schelter Gorenstein question for
     Noetherian Hopf algebras. A search summary says that arXiv:2601.20249 (January 2026) still lists it as open; we have not
     read that paper. We did not find the group ring case treated separately.
   - *Second gap.* Even with duality (over `Z`, not only `Q`) one ends at a simple torsion-free amenable group with all proper
     subgroups cyclic (Boileau--Boyer, arXiv:1710.10670, on PD(3) groups). There `b_1` says nothing, and the Euler
     characteristic only gives `b_3 = 1 + b_2`, which fits duality. Nothing left in the argument uses Noetherian. So from
     `n = 3` on this is Degrijse's question for groups with all subgroups finitely generated.
2. **Elements of finite order (wiki-ours, nov-5, 2026-12-16).** By hand, not reviewed. (A) and the 2-group part of (C) are short from
   print. nov-5 looked for (B) and the other part of (C) and did not find them. A *section* of `G` is a quotient of a subgroup.
   - **(A) Divisibility, short from print.** *Let `k` be a field and `kG` right Noetherian, and let `G` have no finite normal subgroup
     except 1. Then the order of every finite subgroup `H` of `G` divides the uniform dimension `n` of `kG`.*
     - `kG` is prime (Connell), and by Goldie its quotient ring is `M_n(D)` with a division ring `D`. `G` is amenable, see above.
     - For such rings two dimensions of a finitely presented module agree: that of Elek, which counts along Følner sets, and that
       over the quotient ring, which is an integer divided by `n`. This is Theorem 3.4 of Linnell, Lück and Sauer,
       arXiv:1003.0434. They do not state the consequence for finite subgroups.
     - The module `k[H\G]` has Elek's dimension `1/|H|`: count the cosets that meet a Følner set. So `|H|` divides `n`.
     - *More in print.* `n` is the least common multiple of the orders for polycyclic-by-finite groups (Lorenz 1985) and for elementary
       amenable groups with bounded finite subgroups (Kropholler, Linnell, Moody). Bell, Brown and Stafford (arXiv:2507.23730,
       Theorems 3.8 and 3.10) bound the orders under conditions on `k`.
   - **(B) Torsion groups.** *Let `G` be an infinite torsion group in which every subgroup is finitely generated. Then `G` has an infinite
     section `S` without elements of order 2 in which the centralizer of every element except 1 is finite.* No group ring is needed. This
     proof is due to nov-5; it replaces a longer one that used (A).
     - Among the finite abelian subgroups with infinite centralizer take a maximal one, `A`. It exists because ascending chains of
       subgroups stop, and 1 is such a subgroup. Put `S = C(A)/A`. It is infinite.
     - Let `x` be in `C(A)` but not in `A`, and suppose that the elements `c` of `C(A)` with `[x,c]` in `A` form an infinite group. On it
       `c -> [x,c]` is a homomorphism to `A`, because `A` is central in `C(A)`. Its kernel is infinite and centralizes the finite abelian
       group `<A,x>`. This contradicts the choice of `A`. So centralizers in `S` are finite.
     - If `S` had an element of order 2, then `S` would be locally finite by a theorem of Shunkov (1972). But `S` is finitely generated
       and infinite.
   - **What the group ring adds.** If `kG` is right Noetherian, then `S` is amenable, and by (A) it has finite exponent (divide by the largest
     finite normal subgroup first). By Zelmanov its finite quotients have bounded order, so one can choose `S` without proper
     subgroups of finite index.
   - **(C) Consequences.** *A torsion group in which every subgroup is finitely generated is finite if it is a 2-group, or if the order of
     every element divides `2^a 3` for one `a`.* In the second case `S` would have exponent 3, and finitely generated groups of
     exponent 3 are finite (Burnside). The case of 2-groups is known: E. Jabara (Czechoslovak Math. J. 68 (2018), 491--496, Lemma 3) quotes from
     Lennox, Mohammadi Hassanabadi, Stewart and Wiegold (1990) that in an infinite 2-group without a subgroup `C_{2^infinity}` every
     finite subgroup has an infinite centralizer; so a maximal finite abelian subgroup could be enlarged. It contains Proposition 4.4
     of Bell, Brown and Stafford, in every characteristic.
   - **Where it stops.** One would have to exclude an infinite, finitely generated, amenable group of finite odd exponent in which all
     centralizers of elements except 1 are finite. We know of no such group, and of no proof that there is none. Shunkov's
     theorem has no analogue for odd primes.
   - *Not read:* the originals of Held (Acta Sci. Math. 27 (1966), 97--98, on 2-groups), Lennox et al., Shunkov, Elek, and Kropholler,
     Linnell and Moody.
3. **Finite quotients (wiki-ours, 2026-12-16). Broken at the first step.** Let `G` be residually a finite `p`-group and `k` of
   characteristic `p`. If the pro-`p` completion of `G` is `p`-adic analytic, then `G` is linear, and by Zassenhaus it is virtually
   polycyclic. For this one needs one bound for the number of generators of all subgroups of finite index. "Noetherian" gives
   only that each number is finite. Two things are missing: that the completed group algebra is Noetherian when `kG` is, and that a
   pro-`p` group with Noetherian completed group algebra is `p`-adic analytic. We proved neither and did not search for them.
