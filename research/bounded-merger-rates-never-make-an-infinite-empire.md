---
rg: 2
id: bounded-merger-rates-never-make-an-infinite-empire
kind: claim
title: "If adjacent regions of the plane merge at bounded rates, no infinite region appears in finite time; in particular rate 1 does not percolate (a question of David Aldous)"
artifacts:
  - experiments/merging-regions/check.py
  - experiments/merging-regions/torus.cpp
  - experiments/merging-regions/results.txt
---

**In plain words.** The plane is divided into small countries. Any two neighbouring countries may unite, at a random time. If every pair of neighbours unites at rate 1, does an infinite empire appear in finite time? The question is from David Aldous, who discussed it with Vlada Limic in 2001. Our proof gives the answer no. The same holds for every rule in which the rates have an upper bound, whatever else they depend on.

## The question

David Aldous, [*Empires and Percolation*](https://www.stat.berkeley.edu/~aldous/Research/OP/empires.html) (rated 2.6 in the list; read on 2026-12-16), and D. J. Aldous, J. R. Ong, W. Zhou, *Empires and percolation: stochastic merging of adjacent regions*, J. Phys. A 43 (2010) 025001, [arXiv:0911.0601](https://arxiv.org/abs/0911.0601).

Start with a partition of the plane into cells: squares, triangles, hexagons, or the Voronoi cells of a Poisson process. Two empires are adjacent if they share a piece of boundary of positive length. Adjacent empires `A, B` merge at rate `r(A,B)`. The process *percolates* if at some finite time there is an infinite empire. The page asks

1. for conditions on `r` that are sufficient for percolation, and for conditions that are sufficient for non-percolation;
2. in particular, whether `r = 1` percolates. The page says: "In the case r = 1 we conjecture that percolation does occur." By the theorem below it does not.

Known before (Proposition 1 of the paper, with `L(A,B)` the length of the common boundary):

* `r ≥ c L` with `c > 0` percolates. The case `r = L` on the square lattice is bond percolation, with critical time `log 2`.
* If `Σ_j r(A,B_j) peri(B_j) ≤ C peri(A)` for every `A` with neighbours `B_j`, there is no percolation.

A partial result before ours: A. Kriebel, 10 October 2026, [pull request 1106](https://github.com/AlecKriebel/Math/pull/1106) (AI-assisted, not refereed; we read its summary and its file `CONTOUR_GAP.md`), constructs the process with `r = 1` and shows that on the square lattice there is no infinite empire up to the time `log 2`; whether one appears later is left open there.

A related model: N. Berger, E. B. Procaccia, D. Schmid and D. Sharon, *Cluster-Cluster model in Z^d* ([arXiv:2608.05105](https://arxiv.org/abs/2608.05105), 5 August 2026). In `Z^d` each cluster `C` has one clock of rate `|C|^(-α)`; when it rings, the cluster moves by one step, or merges with a cluster that is in the way. Theorem 1 there: for `α ≥ 0` all clusters stay finite for ever, in every dimension and for every stationary ergodic start. At density 1 no cluster can move, so this is a model of merging neighbours as well. The difference is the clock. There each cluster has one, so its total rate is bounded. Here each pair has one, and an empire with many neighbours merges often. In the plane, at density 1 and started from single sites, every pair merges at rate at most 2 in their model, so this case is also contained in our theorem. In three and more dimensions, and at densities below 1, their theorem covers cases that ours does not. Their proof is different: it bounds the flow of mass between dyadic sizes. Their argument may also give the theorem of this page. It follows a smoothed mass, and a merger of `A` and `B` moves at most about `min(|A|,|B|)` of it. In a planar graph the sum of these minima over all pairs of neighbours is at most three times the total mass, because the edges of a planar graph can be divided into three forests. We have not carried this out.

The case `r = 1` lies between the two conditions of the paper of 2010. For it the paper has an argument for percolation, which it calls non-rigorous though convincing, and simulations on an 81 x 81 grid. A note of October 2009 on the page says that the problems remain open.

## Theorem

Let the starting partition be stationary under the translations of a lattice, with bounded cells and a finite mean number of cells per unit area. Let adjacent empires merge at rates `r ≤ c`, where `c` is a constant. The rates may depend on the shapes, on the rest of the configuration, on time and on the past, as long as the whole process stays stationary.

**A. No percolation.** Almost surely all empires are finite at every time `t < ∞`.

**B. The same in finite volume, uniformly.** On the torus `(Z/nZ)^2`, let `C_t(0)` be the empire of the cell 0. For every `t`,

`lim_{R→∞} sup_n P_n(|C_t(0)| ≥ R) = 0`.

So at a fixed time no empire has a positive share of a large torus.

**Consequences.**

* `r = 1` does not percolate.
* `r = min(L, K)`, with `L` the length of the common boundary, does not percolate, however large the constant `K` is. With `r = L` it percolates at `log 2`. So what makes bond percolation percolate is only that long borders fall faster and faster.
* The paper asks whether there is a critical scaling exponent `γ`, where `r(cA, cB) = c^(2γ) r(A,B)`. By A, all rates that are bounded and have `γ = 0` are on the side without percolation, in particular `r = 1`.
* The second example on the page, `r(A,B) = (min area / max area) / N(A,B)`, has rates at most 1 and is contained in A.

**C. The tool (any finite graph).** Let `G` be a finite graph whose adjacent vertices merge at rates at most 1, and fix `D` and `s ≤ 1/D`. Compare with a *ghost process*: again and again one picks, by any rule one likes, a vertex with at most `D` neighbours; it is merged into each of its neighbours with probability `s`, and otherwise it is deleted. Then for `t < s` the expected number of original vertices that lie in clusters of size at least `R` at time `t` is at most the expected number of original vertices that are not deleted in the ghost process, where clusters of size at least `R` may not be picked. Planarity is not used here.

DERIVATION
bounded-merger-rates-never-make-an-infinite-empire-proof

## Why it works

* **Bond percolation is the wrong comparison.** Suppose two large empires `A` and `B` have a thousand small countries between them, each touching both. In bond percolation `A` and `B` are joined almost at once. Here they are not: as soon as one of the small countries has joined `A`, the empires `A` and `B` are neighbours, and from then on they merge at rate 1, not at rate 1000.
* **A pair of neighbours has one coin.** In the ghost process each adjacent pair gets exactly one coin, at the moment when the first of the two is picked. So a real merger is the same as a coin that is known to be a success. The total effect of all possible real mergers is then at most the derivative of the ghost process in `s`, as in the formula of Margulis and Russo. If `s` is lowered at speed 1 while the real process runs, the two effects cancel.
* **Planarity makes the ghost process die.** A planar graph has mean degree at most 6, and it stays planar under mergers and deletions. So there are always many vertices with at most 12 neighbours to pick. With `s = 1/24` each pick deletes with probability at least 1/2, so every original cell is deleted after finitely many steps.
* **The time 1/24 is universal.** It does not depend on the partition. So one can start again from the new partition, as often as one likes.

## What is not answered

* Unbounded rates are not treated here. For which `f` the rate `r = f(L)` percolates is answered in `empires-percolate-iff-the-osgood-integral-is-finite`. That page also shows that for bounded rates empires grow at most exponentially.
* The mean area of the empire of a given point. We have no upper bound for it. The number of empires per unit area is at least `e^(-3ct)` times the initial one, by planarity.
* Rate 1 for every pair of neighbours in `Z^3`, from single cubes. In three dimensions the graph of adjacent regions can be any graph, and this proof says nothing. Bounded rates *can* give an infinite region there: for a suitable rule with rates 0 and 1 see `two-layers-let-bounded-merger-rates-percolate`, and for rate 1 with a start that is built for the purpose see `rate-one-can-percolate-at-once-in-space`. What would be enough for single cubes is said in `rate-one-percolates-with-long-random-edges` and in `rate-one-percolates-if-neighbours-rarely-touch`.

## Attempts

* **Peierls contours**, the argument of the paper (its section 3). Look at a circuit of length `2n` in the hexagonal lattice and at the empires that touch it from inside and outside. A merger of two empires on the same side keeps the circuit, a merger across it destroys it. The paper assumes that empires on the same side meet only if they are consecutive along the circuit. Then each merger destroys the circuit with probability 1/2, and the circuit survives all `2n` mergers with probability about `4^(-n)`. There are about `(2+√2)^n = 3.41^n` circuits, so the sum converges, but only just: it diverges as soon as the share of the destroying mergers is below 0.459 instead of 0.5. Empires on the same side also meet behind their neighbours, and each such meeting adds a merger that keeps the circuit. Planarity alone allows the share to fall to about 1/3. The paper names this assumption as the weak point. A. Kriebel looked at this argument before us (file `CONTOUR_GAP.md` in pull request 1106, 10 October 2026). Three hexagons in a row already give a circuit that touches one inner empire along two separate arcs. For the simplified chain of the paper an exact formula is given there, with the time doubled; this does not change whether the sum converges. The step that is named as missing is an estimate for the true process that is good enough for all circuits together.
* **Comparison with bond percolation on the graph of the current empires.** This bounds the process from above, but the bound can be useless: there are stationary planar graphs with finite degrees and critical probability 0 (join neighbouring points of coarser and coarser grids by more and more paths of length 2).
* **Moments.** For `f ≥ 0`, planarity gives `Σ_{A~B} min(f(A), f(B)) ≤ 3 Σ_A f(A)`. This controls mergers between large empires, but not a thin large empire that touches most of the plane. The ghost process was found as a potential that also controls this case.

## Computer checks

**The key inequality.** Lemma 2 of the proof (all possible mergers together cost at most the derivative in `s`) was evaluated for every graph with 2 to 5 vertices, up to repetitions, with clusters of size 1 at the start, `D = 2, 3, 4`, `s = 0.04, 0.1, 0.2, 0.25` and every `R` from 2 to 5. The value `V` was found by going through all policies, the derivative by a difference quotient with step `10^(-6)`. No violation was found in the 4896 cases. Where the derivative is above 0.001, the largest ratio of the two sides was 0.96, so there is little room to spare. Where it is at most 0.001, a violation below 0.001 would not have been reported. Other starting states and larger graphs were not tried.

**A simulation of `r = 1`** on the torus `(Z/nZ)^2`, started from single cells. The table shows the share of the largest empire, as a mean over 4 runs (2 runs for `n = 2000`).

| time | n = 81 | n = 250 | n = 500 | n = 1000 | n = 2000 |
|---|---|---|---|---|---|
| 1 | 0.072 | 0.011 | 0.0042 | 0.0012 | 0.0004 |
| 1.5 | 0.38 | 0.11 | 0.045 | 0.014 | 0.0050 |
| 2 | 0.57 | 0.37 | 0.27 | 0.14 | 0.054 |
| 2.5 | 0.72 | 0.55 | 0.46 | 0.45 | 0.47 |
| 3 | 0.76 | 0.68 | 0.80 | 0.58 | 0.60 |

* **Up to time 2** the share falls when the torus grows, as the theorem says. The value of 2010 for the start of percolation, about 0.15 empires per cell, belongs to a time shortly before 1 (0.167 per cell at time 0.75, and 0.093 at time 1). On the larger tori no large empire is seen at that time.
* **At times 2.5 and 3** the picture is open. At time 2.5 the share falls up to `n = 500` and then stays near 0.46; at time 3 there is no steady fall. The single runs differ by a factor of up to 3. These tori are too small to show the limit. The mean area of the empire of a given cell is about 130 at time 1, 2600 at time 1.5 and 64000 at time 2, for `n = 2000`. At the same speed it would be above one million at time 2.5, and the torus has only four million cells.
* The mean area grows by a factor of 4.3, 4.7, 4.6 and 5.3 in the four quarters between time 1 and time 2. This factor rises slowly. So the simulation alone would not exclude a start of percolation after time 2. That it never starts rests on the proof.

Programs and raw output: `experiments/merging-regions/check.py`, `experiments/merging-regions/torus.cpp`, `experiments/merging-regions/results.txt`.

## Status

Proof written on 2026-12-17. A second AI agent read it by hand from the assumption that it is false, and found no gap. No human expert has checked it, and the key inequality was tested by computer only on graphs with up to 5 vertices; the rest of the proof was not. For a statement of this weight further readers are welcome. We found no earlier answer for one clock per pair. A search by another agent on 17 December 2026 found no earlier criterion for merging regions of the plane. MathOverflow was searched briefly later on the same day, with the same result. One record on Zenodo that cites the paper of 2010 (21826018) could not be seen, because it is no longer available. We do not claim priority.

The simulations of 2010 were read as support for percolation at `r = 1`, with a giant empire when about 0.15 empires per cell are left. This does not contradict the theorem. The number of empires per cell falls exponentially in time, so a grid with 6561 cells is soon filled by a few empires, whether or not the infinite system percolates. The paper itself notes that for `r = 1` the large empires look less fractal than in bond percolation and that several of them live side by side for a longer time.
