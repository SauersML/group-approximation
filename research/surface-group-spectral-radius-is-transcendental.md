---
rg: 2
id: surface-group-spectral-radius-is-transcendental
kind: claim
root: true
title: "For every closed orientable surface of genus at least 2, the spectral radius of the simple random walk on its fundamental group, with the standard generators, is a transcendental number (open)"
distinct_from:
  every-number-is-a-spectral-radius: "That page is about which numbers occur for some finitely generated group. This one asks about one number for each surface group."
---

**Status: open.** The title is the answer "yes" to the question below. It is not known, and nobody claims it. This page records a question of other people and where it stands. It proves nothing, and no result on it is claimed here.

**The question.** Let `g >= 2`, let `G_g` be the fundamental group of the closed orientable surface of genus `g`, and let `S_g` be the standard generators `a_1, b_1, ..., a_g, b_g` with their inverses; the one relation is `[a_1,b_1] ... [a_g,b_g] = 1`. Let `p_n` be the probability that the simple random walk is back at the identity after `n` steps, and `rho(G_g, S_g) = limsup p_n^(1/n)`. Is this number transcendental?

**Who asked, and when.** Peter Sarnak, as reported in print in 1997 by Grigorchuk and de la Harpe, in the section "Spectral radius of simple random walks on Cayley graphs" of their survey of problems. They say of this number (their `mu_g`) that "one does not know the value", and go on: "Is it transcendental ? (a question of P. Sarnak)". We do not know when Sarnak first asked it. Bodart and Osin (2026, Section 6.1) also credit it to Sarnak, for genus 2, and write: "Of course, we expect `rho(G,S)` to be transcendental even in this case." That is an expectation, not a theorem.

**What is known about the number.** Kassabov and Pak (arXiv version 2, Section 1.3) give `0.6624 <= rho(G_2, S_2) <= 0.6629` for genus 2 and call Sarnak's question unresolved. For the work on such bounds Bodart and Osin cite Nagnibeda (upper bound) and Gouëzel (lower bound).

**The general version is answered.** Is there any group with a transcendental spectral radius?

- *Kassabov and Pak* gave the first examples, among finitely generated groups. Their proof shows that such groups exist and does not name one. They then asked for a finitely presented group (Question 7.2).
- *Bodart and Osin, Theorem A:* "There exists a finitely presented group `G` such that the spectral radius `rho(G,S)` is transcendental for all finite symmetric generating sets `S`." This answers the question of Kassabov and Pak. The first version of that preprint (2024) is by Bodart alone.

As its authors say, the proof of Theorem A uses in a crucial way that the word problem of `G` is undecidable. Surface groups have a decidable word problem, so that proof does not apply to them. Theorem B of the same paper gives a finitely generated group with decidable word problem and a transcendental spectral radius, for one particular generating set.

**The link to a second open question.** [Question 6.1 of Bodart and Osin](https://arxiv.org/abs/2404.17840) reads: "Does there exist a finitely presented group `(G,S)` with decidable word problem and transcendental spectral radius `rho(G,S)`?" Surface groups are finitely presented and have a decidable word problem. So a yes to Sarnak's question for a single genus would also answer Question 6.1 with yes. The authors suggest that the free products `Z^d * Z^d` with `d >= 5` might be a better place to try.

**What was read.** All papers named here were read only in excerpts, namely the passages quoted or used above:

- R. Grigorchuk, P. de la Harpe, *On problems related to growth, entropy, and spectrum in group theory*, J. Dynam. Control Systems 3 (1997), 51-89; in the [authors' corrected copy](https://www.unige.ch/~laharpe/articles/18GrigoH1997.pdf), section (G), page 23.
- M. Kassabov, I. Pak, *Monotone parameters on Cayley graphs of finitely generated groups*, Groups Geom. Dyn. 20 (2026), 1493-1521; in the version [arXiv:2404.10870v2](https://arxiv.org/abs/2404.10870v2), Sections 1.3 and 7.5.
- C. Bodart, D. Osin, *Finitely presented groups with transcendental spectral radius*, Groups Geom. Dyn. 20 (2026), 1227-1243, [arXiv:2404.17840](https://arxiv.org/abs/2404.17840); in the [journal's version](https://ems.press/journals/ggd/articles/14300175), the introduction and Section 6.1.

The proofs in these papers were not checked here. The papers of Nagnibeda (Zap. Nauchn. Sem. POMI 240 (1997), 154-165) and Gouëzel (Combin. Probab. Comput. 24 (2015), 838-856) were not opened; they are named as Bodart and Osin cite them.

**Search.** On 17 December 2026 four web searches (surface groups, the spectral radius, transcendence, Sarnak's question, hyperbolic groups) showed no answer for any surface group, in either direction. This was a short search, not a full survey of the literature.

**See also.** [every-number-is-a-spectral-radius](every-number-is-a-spectral-radius.md), on which numbers occur as spectral radii of finitely generated groups.
