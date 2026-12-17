---
rg: 2
id: acute-scalene-triangles-can-have-efficient-couplings
kind: claim
title: "In the triangle with angles 50, 60 and 70 degrees, and in an open set of acute triangles around it, two reflected Brownian motions can be made to meet at the exact rate of the spectral gap without looking into the future"
---

**Proved** (17 December 2026): `acute-scalene-triangles-can-have-efficient-couplings-proof`. A second reader went through the proof line by line, by hand, and asked for small changes, which are made. There is no computer check. It bears on K. Burdzy's Problem 4, after Burdzy and Kendall 2000. A later proof covers all acute triangles with three different angles, without the conditions below: `efficient-coupling-in-acute-scalene-triangles`. This page is a special case of it, with a proof of its own.

## In plain words

Two particles wander at random in a triangular room and bounce off the walls. The second may react to the first, but neither may know the future, and each alone must look like an ordinary random walker. For rooms with an angle of at least 90 degrees and for isosceles rooms it was known that they can be made to meet as fast as heat evens out in the room, which is the best possible exponential rate. For sharp-angled rooms with three different angles only one attempt was on record, the mirror rule, and it fails. Here the mirror rule is changed at one place: when the midpoint of the two particles reaches one of two altitudes, they mirror each other in that altitude for a while. In many rooms this is enough.

## Statement

Let the triangle `D` have corners `N, P, R` with angles `α, β, γ`, all below 90 degrees, `γ > α` and `γ > β`. Put `e = tan γ/(tan γ + tan β)`, `w = cot α cot γ`, and suppose

- **(W1)** `cos²α (cos α - cos β cos γ)² < sin²β (cos²α - cos²γ)`;
- **(W2)** the same with `α` and `β` exchanged;
- **(W3)** `t(1 - e - t) < (2e - 1 + 2t) e w` for all `t ≥ 0`;
- **(W4)** the same with `α` and `β` exchanged, also in `e` and `w`.

Let `m` be the smallest positive eigenvalue of `-Δ/2` on `D` with Neumann boundary conditions. **Then there are different starting points `x, y`, a co-adapted coupling `(X, Y)` of two normally reflected Brownian motions in `D` started there, and a constant `C` with `P(X and Y have not met by time t) ≤ C exp(-mt)` for all `t ≥ 0`.**

The four conditions are strict, so they hold on an open set of angles. For `α = 60`, `β = 50`, `γ = 70` degrees: (W1) `0.020 < 0.078`; (W2) `0.092 < 0.222`; (W3) `e = 0.697`, `w = 0.210`, and `t² - 0.009t + 0.058 > 0`; (W4) `e = 0.613`, `w = 0.305`, and `t² - 0.012t + 0.042 > 0`.

## What it does not say

- It is not an answer for every acute triangle. If the two *largest* angles are nearly equal, (W1) or (W2) fails. These triangles are covered by `efficient-coupling-in-acute-scalene-triangles`. If the two *smallest* angles are equal or nearly equal, the conditions can hold, for example for 55, 55 and 70 degrees. For isosceles triangles this is not needed: there Shmalo's theorem gives efficient couplings from all starting points (8 December 2026, https://doi.org/10.5281/zenodo.24958425).
- The coupling is co-adapted, but its rule remembers which of four modes it is in, so the pair alone is not claimed to be a Markov process.
- The bound is shown for starting pairs in an explicit set, not for all pairs.

- The printed question asks for less in one way and for more in another. It wants only the rate `μ₂ - ε` for every `ε > 0`, but in all acute triangles. It does not name a class of couplings, and it does not say whether some or all starting points are meant. Here `m` is the eigenvalue of `-Δ/2`, half of that of the Laplacian.

## Credit

The question, the mirror coupling and the idea that an efficient coupling must keep the two points in order are due to Burdzy and Kendall (Ann. Appl. Probab. 10 (2000), 362-409). They prove that the plain mirror coupling is not efficient in acute triangles with three different angles, and ask whether any Markovian coupling is. Efficient couplings from all starting points, in every isosceles triangle and in every triangle with an angle of at least 90 degrees, are due to Shmalo (link above). On 16 and 17 December 2026 an AI agent searched arXiv (15 queries), the web (6 searches), DataCite and GitHub, looked through the titles of 100 papers citing Burdzy and Kendall, and found no earlier answer for acute triangles with three different angles, from some or from all starting points. This cannot exclude one.
