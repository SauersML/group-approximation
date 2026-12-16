---
rg: 2
id: kervaire-invariant-problem-at-the-prime-three
kind: claim
title: "At the prime three the standard Kervaire classes survive exactly in the stems 10, 106 and 322 (OpenAI)"
---
**ESTABLISHED (literature import)** by `kervaire-invariant-problem-at-prime-three-via-openai`. The theorem is due to
OpenAI, [*The Kervaire invariant problem at the prime three*](https://github.com/openai/math/tree/main/preprints/The-Kervaire-Invariant-Problem-at-the-Prime-Three-September-24-2026), 24 September 2026.

**In plain words.** The ways to wrap a high-dimensional sphere around another one are computed by a machine, the Adams spectral
sequence. It first offers candidates, and later many of them turn out to be unreal. For one famous family of candidates at the prime
three it is now decided which ones are real: three of them.

**Statement.** Let `b_j`, for `j >= 0`, be the standard Kervaire classes on the two-line of the mod-3 Adams spectral sequence of the sphere.
Then `b_j` survives, and so comes from an element of the stable homotopy groups of spheres, exactly for `j = 0, 2, 3`. The stems
are `10`, `106` and `322`. In each of the three cases there is such an element of order three.

Consequence (their Corollary 1.2, with work of Amelotte and Selick; everything localized at three): for `n > 1` the fibre
`Omega S^(2n+1){3}` of the degree-three map, looped once, is a nontrivial product exactly for `n = 3, 27, 81`.

**History, as told in the paper.** Toda excluded `b_1`. For primes `p >= 5` Ravenel excluded all `b_j` with `j >= 1`. At the prime three
the class in stem `106` was known. Hill, Hopkins and Ravenel proposed to attack the problem with the group `C_9` acting on
Morava E-theory of height six, and Belmont and Ray proved a detection theorem for this. New are the class in stem `322` and the exclusion of
all `j >= 4`. The exclusion uses that action, but not the vanishing that was conjectured along with it, which the paper shows to be
false. The class in stem `322` is built from the one in stem `106` by adapting a construction of Toda.

**What it gives us.** No page here depends on it yet. It has nothing to do with the Kervaire--Laudenbach problem on equations over
groups, which has several pages here; only the name is the same.

**Not said.** The classical problem at the prime two is about another family of classes, and the theorem says nothing about it. It is not
claimed that every element found by `b_0`, `b_2` or `b_3` has order three, only that one of them has.
