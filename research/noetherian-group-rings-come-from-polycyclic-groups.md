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
  subgroups finitely generated whose group ring is not right Noetherian over any right Noetherian ring; we take this from
  the introduction of arXiv:1808.10163.
- *Elementary amenable groups: yes.* An elementary amenable group in which every subgroup is finitely generated is virtually
  polycyclic. Proof in arXiv:2302.03346, section "Noetherian groups", where it is called well known.
- *Linear groups over a field: yes.* A linear group over a field in which every subgroup is finitely generated is virtually
  polycyclic (Zassenhaus 1969, Theorem 1; cited in Le Van Chua and Bui Xuan Hai, arXiv:2608.15136, who prove the same
  for matrix groups over locally finite algebras and over PI-algebras).
- *Virtually RFRS groups of type FP(Q): yes.* If `ZG` is Noetherian, such a group is virtually abelian. S. P. Fisher,
  *Improved algebraic fibrings*, arXiv:2112.00397, Corollary E. The addendum of that paper goes further: if `G` is locally
  indicable of finite cohomological dimension and `ZG` is Noetherian, then `G` is poly-`Z`.
- *Torsion 2-groups in characteristic 2: yes.* If `G` is a torsion 2-group and `kG` is Noetherian for a field `k` of
  characteristic 2, then `G` is finite. J. P. Bell, K. A. Brown and J. T. Stafford, arXiv:2507.23730, Proposition 4.4.
- *Finite Krull dimension.* The same paper conjectures that `G` is virtually polycyclic when `kG` is Noetherian of finite
  Krull dimension. For `k` algebraically closed of characteristic 0 it shows: if there is a counterexample, then there is one
  of the same minimal Krull dimension that is amenable, not elementary amenable, just infinite, and either simple or hereditarily just infinite.

**A related open question.** D. Degrijse (arXiv:1609.07635) asks whether every amenable group of finite cohomological
dimension is virtually solvable. He proves that an amenable group of cohomological dimension 2 is solvable if its integral
group ring is a domain (Theorem B).

**What we checked.** On 16 December 2026 we read the statements quoted from arXiv in the arXiv sources. We did not read the
papers of Hall, Zassenhaus and Ivanov, and we did not check any proof. We found no solution in the Kourovka Notebook or in a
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
