---
rg: 2
id: residually-solvable-by-weakly-sofic-is-weakly-sofic
kind: claim
title: An extension of a weakly sofic group by a residually solvable kernel, or by a finitely generated residually finite kernel, is weakly sofic
distinct_from:
  closure-weakly-sofic-class-permanence: that has an arbitrary weakly sofic kernel and a residually finite or amenable quotient; this has an arbitrary weakly sofic quotient and a restricted kernel.
  every-weakly-sofic-group-is-in-class-s: that describes the weakly sofic groups; this is a closure property, proved from that description.
---

**Statement.** Let `K` be a normal subgroup of a group `E` such that `E/K` is weakly sofic. If `K` is residually solvable, or if `K` is finitely generated and residually finite, then `E` is weakly sofic.

Here `K` is residually solvable if the intersection of its derived series is trivial. This covers abelian, solvable and free kernels of any rank.

**Examples.**

- *Wreath products over arbitrary actions.* Let `G` be weakly sofic, let `G` act on a set `I`, and let `A` be residually solvable, for example abelian. Then the restricted and the unrestricted generalized wreath products of `A` by `G` over `I`, and the free wreath product (free product of copies of `A` over `I`, extended by `G`), are weakly sofic. No condition on the action is needed. For arbitrary weakly sofic `A`
  Alekseev--Bradford, arXiv:2601.18742, Theorem 6.17 (a) and (b), assume that the action is sofic, and for the free wreath product also their Conjecture 6.16 (a).
- *Compare soficity.* For sofic groups the statement is false already for abelian kernels and residually finite quotients: `kun-thom-nonsofic-wreath`, given a preprint of 2026.

**What it rests on.** If `E/K` is a quotient known to be in the class `S`, for example a sofic group, then no deep theorem is used. For an arbitrary weakly sofic `E/K` the proof uses the theorem of Nikolov--Segal, and so the classification of finite simple groups.

**Literature.** The reduction from finitely generated residually finite kernels to finite kernels is Arzhantseva--Gal, arXiv:1312.7682, Theorem 1; with their Lemma 2 it gives the case of split extensions. We found the non-split case and residually solvable kernels in no source (web searches and arXiv listings, 2026-12-15 and 16; MathSciNet was not searched).
Glebsky, Rev. Mat. Iberoam. 39 (2023), 1097--1104, Theorem 1.1, has the roles exchanged: there the kernel is weakly sofic and the quotient is residually finite. For soficity the case of a finite cyclic kernel and a sofic quotient is Question 4.1 of Arzhantseva--Berlai--Finn-Sell--Glebsky, arXiv:1802.04688; this page treats only the weakly sofic analogue.

**Arbitrary weakly sofic kernels.** This page does not treat them. Glebsky (2023), Section 7, asks about a sofic quotient; see `gem-weakly-sofic-by-sofic-is-weakly-sofic`. For all weakly sofic kernels and quotients see `gem-weakly-sofic-groups-closed-under-extensions` (2026-12-17).

## Attempts

**Arbitrary weakly sofic kernel and quotient, 2026-12-16 (this attempt failed; the statement was proved on 2026-12-17, see `gem-weakly-sofic-groups-closed-under-extensions`).** By Krasner--Kaloujnine an extension of `N` by `Q` embeds in the unrestricted wreath product `N^Q x| Q`, so this is the case to decide. The first test is a finite nonabelian simple group `N` and a weakly sofic `Q` that is not known to be sofic.

- *What was tried.* Take a finite group `K` with an invariant length that approximates `Q`, and map a function `f : Q -> N` to a function on `K` that agrees with `f` near the identity and is cut off gradually further away, in a power of `N` with the normalized Hamming length. For residually finite `Q` this works, because the relations of `Q` hold exactly in `K`.
- *Where it breaks.* For other `Q` some relator of `Q` goes to an element `r != 1` of `K` of small length, and no invariant length `L` on `N^K x| K` allows that without being small on all of `N^K`. Let `E` be a subset of `K` with `rE` disjoint from `E`, and let `b, c in N^E`. Then `[r, b] = (r.b) b^-1` has length at most `2 L(r)` and
  equals `b^-1` on `E`. So `[[r, b], c] = [b^-1, c]`, and its length is at most `4 L(r)`. Every element of `N` is a product of at most `s` commutators, where `s` depends only on `N`, and `K` is a union of three such sets `E`. So `L <= 12 s L(r)` on `N^K`. The same holds for powers of `N`, with the same `s`.
- *What revived it (2026-12-17).* The obstruction uses that the finite group `K` acts freely on the places of the lamps, so that `r` moves all of them. Let it act on another finite set, on which small relators move only few places, where "few" means that a few shifted copies never cover the set: `gem-weakly-sofic-by-cover-sofic-is-weakly-sofic`.
- *What seemed necessary before.* Finite groups in which lamps at different places commute only approximately, so that the lamps do not generate a full direct power on which `K` acts freely. For abelian `N` the commutators vanish and the obstruction disappears, in agreement with the statement above.
