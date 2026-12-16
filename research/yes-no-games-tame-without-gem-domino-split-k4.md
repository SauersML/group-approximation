---
rg: 2
id: yes-no-games-tame-without-gem-domino-split-k4
kind: claim
title: A yes/no game can need infinite entanglement only if its graph has the gem, the domino or K_4 with one subdivided edge as a minor
distinct_from:
  yes-no-games-without-k4-gem-domino-minor-are-tame: that also excludes K_4; here K_4 is allowed, by the theorem of Gao, Yu and Zhi on four questions.
  five-yes-no-questions-do-not-need-infinity: that is about all games with five questions; this is about graphs of any size.
---

Tame graphs are defined in `yes-no-games-tame-graphs-are-minor-closed`. The *gem* is the 5-cycle with two chords that share a vertex. The *domino* is the 6-cycle with a chord that joins opposite vertices. `K_4'` is `K_4` with one edge replaced by a path of length 2.

## Statement

Every graph that has none of the gem, the domino and `K_4'` as a minor is tame.

So every graph on the finite list of forbidden minors for tameness has one of these three, with 5, 6 and 5 vertices, as a minor.

**What is used.** The theorem of M. Gao, T. Yu and L. Zhi (arXiv:2612.09484) that four questions never need infinity, and `yes-no-games-without-k4-gem-domino-minor-are-tame`.

**Improved since.** The gem and the domino are tame, and the 3-sun, which contains the gem, takes their place: `yes-no-games-without-3-sun-split-k4-are-tame`. The open cases are now the 3-sun and `K_4'`.
