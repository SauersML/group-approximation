---
rg: 2
id: clusters-relax-fast-exactly-below-condensation
kind: claim
title: "A reversible coagulation-fragmentation process on n particles relaxes in bounded time exactly when its density is below the condensation threshold; for single-particle exchanges the exact criterion is a one-line condition on one cluster"
---

**In plain words.** `n` particles are grouped into clusters. Any two clusters may merge, any cluster may break in two, and the rates depend only on the sizes. How long does the system need to forget where it started? For merging rates that stay between two constants the answer is a phase transition. If the particles are less dense than a critical value, computed from the rates by one power series, the relaxation time stays bounded however large `n` is. At the critical density and above it, where one giant cluster wants to form, the relaxation time tends to infinity.

**Asked by** David Aldous, [Mixing times for coagulation-fragmentation processes](https://www.stat.berkeley.edu/~aldous/Research/OP/coag_frag.html), on a public list of open problems (written there in August 2012, mentioned in conversation many years earlier). It is called there a "broad and vague" problem: bound the relaxation and mixing times of the reversible models by the parameters of the model.

**Status.** Proved in `clusters-relax-fast-exactly-below-condensation-proof`. The proof was written by an AI agent. A second AI agent read it line by line and found no gap. No human expert has read it, and there was no computer check. We found no earlier answer to the general question in thirteen web searches on 16 December 2026 and in a second search by another agent on 17 December (DataCite with Zenodo, GitHub, the closest papers). arXiv was searched by title and abstract the same day, and we found no earlier answer there; a second round with other words is still open. For `a_j = β` the fast side was known, see below.

## The model

Fix numbers `a_j > 0` for `j = 1, 2, ...` and a symmetric function `K(i,j) ≥ 0`. For each `n` take the Markov chain on the partitions of `n` with these rates.

* Each pair of clusters, of sizes `i` and `j`, merges at rate `K(i,j)/n`.
* Each cluster of size `i+j` breaks into sizes `i` and `j` at rate `K(i,j) a_i a_j / a_(i+j)`, and at half this rate if `i = j`.

It is reversible. With `m_j` the number of clusters of size `j`, its stationary law is proportional to the product of `(n a_j)^(m_j) / m_j!`. Every reversible process of this kind with positive rates has this form (Whittle, Kelly, Durrett-Granovsky-Gueron); the factor `n` says that there is one particle per unit of volume. Another density `ρ` is the same as replacing `K, a` by `ρK, a/ρ`.

Let `R` be the radius of convergence of `Σ a_j z^j`, and

`ρ_c = Σ j a_j R^j`, a number in `(0,∞]`, assuming `R > 0`.

If `ρ_c > 1`, let `z_*` be the solution of `Σ j a_j z^j = 1` in `(0,R)`; otherwise put `z_* = R`. In equilibrium there are about `n a_j z_*^j` clusters of size `j`. If `ρ_c < 1` they do not hold all the particles, and the rest is in very large clusters. This is condensation.

The relaxation time `τ_n` is 1 divided by the spectral gap.

## Statement

**1. Phase transition.** Let `0 < κ ≤ K(i,j) ≤ κ' < ∞` for all `i, j`, and let `a_(j+1)/a_j` converge to a finite limit. Then

`sup_n τ_n < ∞` if and only if `ρ_c > 1`.

**2. One cluster decides.** For `z > 0` put

`B(z) = sup_(k ≥ 2) (Σ_(j ≥ k) a_j z^j) · (Σ_(i < k) 1/(a_i z^i))`.

* (a) *Fast.* If `K(1,j) ≥ κ > 0` for all `j`, and `B(z_*)` is finite, then `sup_n τ_n < ∞`. No other assumption on `K` or `a` is needed; `K` may be unbounded.
* (b) *Slow.* If `K` is bounded and `ρ_c ≤ 1`, then `τ_n → ∞`. No regularity of `a` is needed.
* (c) *Exact criterion.* Suppose only single particles are exchanged: `K(i,j) = 0` unless `i = 1` or `j = 1`, and `κ ≤ K(1,j) ≤ κ'`. (This is the stochastic Becker-Döring model.) Then `sup_n τ_n < ∞` if and only if `B(z_*) < ∞`.

**3. Mixing time.** In the situation of 2(a), if also `a_j ≥ e^(-Cj)` for some `C`, the total variation mixing time from the worst start is at most `C' n`. This order cannot be improved in general: for `a_j = β q^j j^(-α)` with `α > 2`, `ρ_c = β ζ(α-1) > 1` and `0 < κ ≤ K ≤ κ'`, it is at least `c n`.

## What `B` means

Watch one cluster in a system that is in equilibrium. It gains single particles at rate `K(1,j) a_1 z_*` and loses them at rate `K(1,j-1) a_1 a_(j-1)/a_j`. This is a walk on the sizes. By the Hardy inequality of Muckenhoupt, `B(z_*)` is finite exactly if this walk has a spectral gap. So 2(c) says: the system of `n` particles relaxes in bounded time if and only if one cluster in a fixed equilibrium environment does. The same kind of number controls the linearised deterministic Becker-Döring equation in J. A. Cañizo and B. Lods, *Exponential convergence to equilibrium for subcritical solutions of the Becker-Döring equations* (arXiv:1211.5265).

A finite `B(z_*)` forces `ρ_c > 1`. Conversely, if `ρ_c > 1` and `a_(j+1)/a_j` converges, `B(z_*)` is finite. This gives item 1.

## Examples

* **Aldous's own example.** `K = 2`, `a_j = β`: every bond of a chain molecule breaks at rate `β`, every pair of molecules joins at rate `2/n`. Here `ρ_c = ∞`, so the relaxation time is bounded for every `β > 0`. This was known: `1/β` is Aldous's own bound, and Yitzchak Shmalo found the exact value, see `aldous-cluster-chain-relaxes-like-its-cluster-count`.
* **Weighted random transpositions.** `K(i,j) = ij`, `a_j = θ/j`: on permutations, a transposition that joins two cycles is used at rate `1/n`, one that cuts a cycle at rate `θ`. Again `ρ_c = ∞`, so 2(a) gives a bounded relaxation time for each fixed `θ > 0`. Here the exact spectrum is known through Jack polynomials (P. Diaconis and P. Hanlon, 1992; Y. Jiang, Ann. Appl. Probab. 2015), and the gap is `1 + θ - 1/n`. Shmalo records it in this form, also for merging rates between two constant multiples of `ij`. At `θ = 1/n` this is the usual random transposition walk.
* **A real threshold.** `K = 1`, `a_j = β j^(-α)` with `α > 2`: bounded relaxation time if and only if `β ζ(α-1) > 1`.

## Why it is true

**Fast side.** Single particles are the only medium through which clusters feel each other. If there are not too many single particles, compare with a cruder dynamics in which a whole cluster dissolves at once. The clusters are then almost independent; their only interaction is through the number of free particles, and it is a repulsion of rank one. A Bochner identity shows that such a repulsion does not lower the gap by more than a factor `1-C/n`. The Hardy inequality for one cluster passes from dissolving at once to losing one particle at a time. If there are too many single particles, then new clusters are born and grow so fast that within a bounded time they would have to contain more particles than there are. So this situation ends within a bounded time, from any start. Giant clusters need no separate treatment.

**Slow side.** Count the clusters larger than `x`. When the equilibrium sizes have a heavy tail, there are arbitrarily large `x` for which two clusters below `x` almost never join to one above `x`, compared with the number of clusters above `x`. This is exactly a theorem of S. Foss and D. Korshunov (*Lower limits and equivalences for convolution tails*, Ann. Probab. 35, 2007): for every heavy-tailed law, the lower limit of `P(X+X' > x)/P(X > x)` is 2. So this count changes very slowly.

## What was known before

* Aldous, in [notes linked from the problem](https://www.stat.berkeley.edu/~aldous/Research/OP/coag_frag_mix.pdf): the example `K = 2`, `a_j = β`, with `1/β` as upper bound.
* Yitzchak Shmalo, *Sharp relaxation, cutoff, and graph diffusion for a linear-polymer chain* ([GitHub](https://github.com/yspennstate/linear-polymer-relaxation), 12 October 2026; [Zenodo](https://doi.org/10.5281/zenodo.24150186)): the exact gap in this example, and by comparison a bounded relaxation time for `a_j = β` and every `K` between two positive constants. In *Relaxation and mixing of linear polymers beyond the count process* ([Zenodo](https://doi.org/10.5281/zenodo.25174672), 14 December 2026): the order of the gap when `K` is a power of `i+j` or the product `ij`, with the same stationary law.
* B. Granovsky and M. Erlihson, *On time dynamics of coagulation-fragmentation processes* (arXiv:0711.0503): the kernels `K(i,j) = a(i+j)+b` with one special choice of `a_j`, for which the number of clusters is itself a Markov chain. They state that the gap of the process equals the gap of this chain, and give bounds for it.
* C. Bernardin and F. L. Toninelli, *A one-dimensional coagulation-fragmentation process with a dynamical phase transition* (Stochastic Process. Appl. 122, 2012, arXiv:1107.3227): only neighbouring intervals merge; mixing time slow above a critical value and fast below it.
* E. Hingant and R. Yvinec (arXiv:1609.00697, 1807.11770): stochastic Becker-Döring, limits for large `n` and the phase transition of the stationary law. Sun (arXiv:2404.09287): condensation in the stationary law of the reversible models. We saw no relaxation times there.

## What is still open

1. **The value of the limit.** One expects `1/τ_n` to converge to the spectral gap of the linearised deterministic equation. The proof loses constants. In Aldous's example it is true, by Shmalo's theorem.
2. **How slow above the threshold?** For `a_j = β j^(-α)` the relaxation time should grow like a power of `n`. Which one?
3. **Unbounded merging rates above the threshold.** In 2(b), `K` is bounded. We expect that this cannot simply be dropped: for `K(i,j) = ij` and `a_j = s j^(j-2)/j!` the process adds and removes edges of a random forest, `ρ_c = s`, and the theory of random walks on matroids suggests a good gap for every `s > 0`.
4. **The mixing time between `log n` and `n`** in terms of the rates at which large clusters break.

## Attempts

* *Conditioning on the number of clusters.* Given their number, the clusters form a conditioned product measure, and merging followed by breaking is a collision process in the sense of Caputo. This looks workable when `log a_j` is concave. It breaks for heavy tails: given an untypically small number of clusters there is a giant one, and the conditional gap is no longer bounded below.
* *Coupling two copies that differ in one cut, as Aldous does.* The copies stay close only when `a_j` is nearly geometric. In general an extra cut changes the breaking rates of both pieces by more than the rate at which it heals.
* *A Lyapunov function that is linear in the cluster counts.* Fails when there is a large reservoir of medium clusters that feeds the surplus of single particles. The bounded exit time from every start replaces it.
