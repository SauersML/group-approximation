---
rg: 2
id: gem-weakly-sofic-by-cover-sofic-is-weakly-sofic
kind: claim
title: An extension with weakly sofic kernel is weakly sofic if the quotient shuffles finite sets whose bad places are never covered by a few shifted copies, as sofic and linear sofic groups do
distinct_from:
  gem-weakly-sofic-by-sofic-is-weakly-sofic: that is the case of a sofic quotient, found independently and landed earlier, with another proof that records walks in a finite group; this allows a larger class of quotients and writes down a length on a wreath product.
  closure-weakly-sofic-class-permanence: that has a residually finite or amenable quotient.
  gem-weakly-sofic-groups-closed-under-extensions: that is the statement for all weakly sofic quotients, which needs a deep theorem in addition; this needs none.
---

**Theorem A (elementary).** Let `N` be a normal subgroup of `E`. If `N` is weakly sofic and `E/N` is sofic, then `E` is weakly sofic. The proof is self-contained and uses no deep theorem. It gives more: `E/N` only has to be cover-sofic, which means the following.

**Definition.** Q is *cover-sofic* if for all finite sets A in ker(pi) and B in F \ ker(pi) and every k there is a nonempty finite F-set Y that is
not the union of k or fewer sets of the form t Mov(a), t Fix(b) with a in A, b in B, t in T.


Here `F` is the free group on the set `Q`, `pi : F -> Q` is the obvious map, `T` is the image of `F` in `Sym(Y)`, and `Mov`, `Fix` are the sets of moved and of fixed points. So bad places are measured by the number of shifted copies that are needed to cover everything, not by their percentage.

**Statement.** Let `N` be a normal subgroup of `E`. If `N` is weakly sofic and `E/N` is cover-sofic, then `E` is weakly sofic. Cover-sofic are, each by a few lines: sofic groups; groups that are linear sofic over finite fields; the groups of the class `S` of `closure-weakly-sofic-class-permanence`.

**The question behind it.** Glebsky, Rev. Mat. Iberoam. 39 (2023), 1097--1104, proves the case of a residually finite quotient, recalls the case of an amenable quotient (Holt--Rees, Pacific J. Math. 287 (2017), 393--409), and asks in Section 7: "is it possible to combine somehow the techniques of the present paper and those from [9] to prove that sofic-by-weakly-sofic extensions are weakly sofic?" There [9] is Holt--Rees, and the quotient is named first. For sofic quotients see also `gem-weakly-sofic-by-sofic-is-weakly-sofic`.

**Compare soficity.** With "sofic" in place of "weakly sofic" for `E` and `N` the statement is false (`kun-thom-nonsofic-wreath`, given a preprint). The proof shows the difference: the length used here takes a maximum over all places outside a small set, the length for soficity takes an average.

**Literature.** We found no earlier answer for linear sofic quotients: web searches in general terms on 2026-12-17, and Alekseev--Bradford, arXiv:2601.18742v1, whose Corollary 5.2 and Theorem 6.17 (a) treat split extensions with a sofic action. MathSciNet and zbMATH were not searched.

**Status of the checking.** Three agents read the proof and found no mistake, two of them without knowing of each other's verdict; afterwards only wording was changed, as listed in the proof. No human mathematician has read it. The text is in `research/artifacts/drafts-1217/gem-weakly-sofic-by-cover-sofic-is-weakly-sofic-pf-draft.md`; it becomes a route here when its review file is on main.
