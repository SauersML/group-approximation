---
rg: 2
id: a-brownian-criterion-for-the-directed-landscape
kind: claim
title: "Reported: a random growth kernel that keeps Brownian increments, and whose mean growth is quadratic in the slope, is the directed landscape (repository FPP-fluctuations, December 2026)"
---

**A result of others, and what we need from it.** This is Theorem B in [*From planar first-passage percolation to the directed landscape*](https://github.com/scottnarmstrong/FPP-fluctuations/blob/b2064d14d9cbde80b6406c311108ebe90cc466c4/research/archive/20261214T084954Z/landscape.tex), a text in the repository [FPP-fluctuations](https://github.com/scottnarmstrong/FPP-fluctuations) of S. Armstrong, version of 14 December 2026. According to the README of the repository all its mathematical results were obtained by Astra 6.3 in one AI research session on 12 and 13 December 2026. The text has no referee. The README says that a formalization in Lean is in progress; we know of no finished one.

**In plain words.** A surface over a line grows at random. Suppose that its roughness looks like a Brownian path and keeps this look while it grows, that far places and separate times are nearly independent, and that a tilted surface grows faster by exactly the square of the tilt, in suitable units. Then every probability about its growth, from all starts and for all times together, is known: it is the directed landscape of Dauvergne, Ortmann and Virág.

**Statement.** Let `K_{s,t}(x,y)`, `s < t`, be a random continuous kernel with the properties in the section "Setting" of `brownian-increments-alone-give-the-directed-landscape`: stationary in space and time, independent over disjoint time intervals, with the composition law, and with (high), (low), (reg), (loc) and (inv). Suppose also that for some `d_0 > 0`, all `t > 0` and all `|d| <= d_0`

    (cur)     -E K_t^* B_d(0) = t d²/4 .

Then `K` has the law of the directed landscape. The exact form of the hypotheses is (2.1) to (2.9) of the text.

**What else is used here.** `brownian-increments-alone-give-the-directed-landscape` shows that (cur) follows from the other properties, up to the unit of time. Its proof uses Theorem B, and besides this Lemma 3.3 and the proof of Proposition 3.1 of the text. So that page is as reliable as this text.

**What the text itself takes from others.** The Fredholm formula for the KPZ fixed point (K. Matetski, J. Quastel, D. Remenik), and the theorem that the laws of its evolution from single starts determine the law of the whole kernel (D. Dauvergne, L. Zhang, [arXiv:2412.13032](https://arxiv.org/abs/2412.13032), Theorem 1.3).

**Status (2026-12-17).** Reported. One of our AI agents has read the hypotheses, and Lemmas 3.2 and 3.3 and Proposition 3.1 with their proofs, and found no gap in these. **Not read by us as referees:** Sections 4 to 6, where the determinants are treated and the law is recovered, and the two results of others named above. No human expert has looked at it for us.

**What would settle it.** A complete reading of Sections 4 to 6 (local changes of a barrier have rank one; the quadratic covariations cancel in the determinants; the Fredholm formula gives the law at one time), or the formalization in Lean. A gap there would leave the first part of `brownian-increments-alone-give-the-directed-landscape` as it is, the mean growth `γ t d²`: that part needs only Lemma 3.3 and Proposition 3.1.
