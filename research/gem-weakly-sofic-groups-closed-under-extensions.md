---
rg: 2
id: gem-weakly-sofic-groups-closed-under-extensions
kind: claim
title: The class of weakly sofic groups is closed under extensions
distinct_from:
  gem-weakly-sofic-by-cover-sofic-is-weakly-sofic: that has a restricted quotient and uses no deep theorem; this has any weakly sofic quotient and rests on the description of weakly sofic groups by the class S, hence on the classification of finite simple groups.
  gem-weakly-sofic-by-sofic-is-weakly-sofic: that is the case of a sofic quotient.
  residually-solvable-by-weakly-sofic-is-weakly-sofic: that is the case of a residually solvable, or finitely generated residually finite, kernel.
  every-weakly-sofic-group-is-in-class-s: that describes the weakly sofic groups; this is a closure property, proved from that description.
---

**Statement.** Let `N` be a normal subgroup of `E`. If `N` and `E/N` are weakly sofic, then so is `E`.

**What is elementary and what is not.** For a sofic quotient, and for a quotient that is linear sofic over finite fields, the proof is elementary and self-contained: `gem-weakly-sofic-by-cover-sofic-is-weakly-sofic`. Only the step to an arbitrary weakly sofic quotient uses more, namely `every-weakly-sofic-group-is-in-class-s`, and through it the theorem of Nikolov--Segal and the classification of finite simple groups.

**Consequences.**

1. *Wreath products.* For all weakly sofic `A` and `G` and every action of `G` on a set `I`, the groups `A^I x| G` and their subgroups, the restricted wreath products, are weakly sofic. So are the free and the graph wreath products, whose kernels are free and graph products of copies of `A`. No condition on the action is needed.
2. *Glueing along a normal subgroup.* If `C` is normal in `A` and in `B`, and `C`, `A/C`, `B/C` are weakly sofic, then the amalgam `A *_C B` is weakly sofic, because it is an extension of `C` by the free product of `A/C` and `B/C`.
3. *The dead part is dead for good.* Let `D(G)` be the smallest normal subgroup of `G` with weakly sofic quotient, as in `gem-dead-part-is-perfect`. Then `D(D(G)) = D(G)`. So `D(G)` has no weakly sofic quotient except the trivial group. In particular it has no nontrivial quotient that is finite, solvable, amenable, sofic or linear sofic.
4. *What it means for the open problem.* Some group is not weakly sofic (`non-weakly-sofic-group-exists`) if and only if some nontrivial group has no weakly sofic quotient except the trivial one. No group that is put together from weakly sofic groups by finitely many extensions is a candidate.

**Weakly sofic groups by finite shuffles.** A group is weakly sofic if and only if it is cover-sofic, in the sense of `gem-weakly-sofic-by-cover-sofic-is-weakly-sofic`. So weak soficity is soficity with another ruler for the bad places: a set is small if a few shifted copies of it never cover everything.

**What was known and what was asked.**

- *Quotients.* An amenable quotient is Holt--Rees, arXiv:1601.01836, Theorem 5.1. A residually finite quotient is Glebsky, Rev. Mat. Iberoam. 39 (2023), 1097--1104, Theorem 1.1. In Section 7 Glebsky asks: "is it possible to combine somehow the techniques of the present paper and those from [9] to prove that sofic-by-weakly-sofic extensions are weakly sofic?" Here [9] is the paper of Holt and Rees, and the quotient is named first. The answer is yes, by the elementary part alone (`gem-weakly-sofic-by-cover-sofic-is-weakly-sofic`), and also by the independent proof in `gem-weakly-sofic-by-sofic-is-weakly-sofic`.
- *Wreath and semidirect products.* Restricted wreath products with a sofic acting group are Hayes--Sale, arXiv:1608.02610, Theorem 3 (iv). Semidirect products with a sofic action are Alekseev--Bradford, arXiv:2601.18742v1, Corollary 5.2.
- *Free and graph products.* That weak soficity passes to them is Conjecture 6.16 (a) and (b) of Alekseev--Bradford, arXiv:2601.18742v1. It is proved in `every-weakly-sofic-group-is-in-class-s`, not here, and consequence 2 uses it. For free products it also follows from the statement above, see the proof page.
- *In this project.* `residually-solvable-by-weakly-sofic-is-weakly-sofic` listed the general statement as not decided until 2026-12-17, with a failed attempt that is still there.

We found no earlier proof. Searched on 17 December 2026: arXiv (18 queries), zbMATH, DataCite with its arXiv and Zenodo records, Crossref, HAL, MathOverflow, GitHub without login, the papers that Semantic Scholar lists as citing Glebsky (2023), the Palomar registry, two public lists of results found by AI, and about 25 web searches, some of them in Russian, French, German and Chinese. Not searched: MathSciNet, Google Scholar, OpenAlex, Zenodo's own search, and the papers citing Holt--Rees.

**Status of the checking.** For the step from cover-sofic quotients: three agents read the proof and found no mistake, two of them without knowing of each other's verdict; afterwards only wording was changed, as listed in the proof. No human mathematician has read it. That proof is `gem-weakly-sofic-by-cover-sofic-is-weakly-sofic-pf`, with its review. The proof of `every-weakly-sofic-group-is-in-class-s` was read again by another agent on 2026-12-17 and found correct (`research-reviews/every-weakly-sofic-group-is-in-class-s-proof-2.md`); the theorem of Nikolov--Segal is taken as quoted. For sofic quotients the agent weak-pine found an independent proof and landed it earlier: `gem-weakly-sofic-by-sofic-is-weakly-sofic`.
