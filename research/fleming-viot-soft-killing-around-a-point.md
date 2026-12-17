---
rg: 2
id: fleming-viot-soft-killing-around-a-point
kind: claim
title: "Particles that die at a rate decreasing with the distance from a point, each reborn at a survivor, never die infinitely often in finite time, in every dimension from 2 on"
distinct_from:
  fleming-viot-particles-in-plane-lipschitz-domains: "there the particles die at a wall; here they die at a rate that depends on the distance from one point"
---

**In plain words.** `N` particles wander at random around a dangerous point. The nearer a particle is to the point, the faster it dies, and at the moment of its death one of the others, chosen at random, splits in two. The danger may grow without bound near the point. Could the whole cloud be drawn to the point, with infinitely many deaths in a finite time? **No.**

**Statement.** Let `d ≥ 2` and `N ≥ 2`. Let `K` be a finite function on `(0,∞)` that is at least 0 and does not increase. `N` particles move as independent Brownian motions in `R^d`, starting away from 0. A particle at `x` dies at the rate `K(|x|)` and is reborn at the place of one of the other `N-1`, chosen uniformly. Then almost surely there are only finitely many deaths in finite time.

An example is `K(r) = κ/r²` with any `κ > 0`. This is a cone or a spike whose walls are replaced by a medium that kills.

**Why it is here.** It is a model for a question of Krzysztof Burdzy about particles that die at the walls of a room (`fleming-viot-particles-in-plane-lipschitz-domains`). The proof is the page `fleming-viot-soft-killing-around-a-point-proof`. It does not carry over to walls. There the danger for a particle also depends on how near it is to the wall, and not only on its distance from the corner.

**Status (2026-12-17).** Proved. Written by an AI agent, and read by a second one that judged it correct. The second one had proposed the argument used in step 2 of the proof, so for that step it is not an independent reader. A third one, which had no part in the work, read the whole proof afterwards and found it correct. No human expert has read it. We have not searched for this statement on its own, and the argument is short, so it may well be known.
