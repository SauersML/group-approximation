---
rg: 2
id: metropolis-relaxation-on-groups-is-entropy
kind: claim
title: "How slowly the Metropolis chain aimed at a killed random walk on a group relaxes is governed by the entropy of the walk; its relaxation time is o(1/p^2) exactly when all bounded harmonic functions are constant"
---

**Status.** Theorems 1 to 4 are ours: AI proof, AI review, 16 December 2026. No human expert has checked them. The results of Alec Kriebel, of Alper Ferudun and of Zixuan He, named below, are separate and came earlier.

**In plain words.** Let a random walker on a group stop with probability `p` at every step. The place where it stops has a law `π_p`. The Metropolis rule turns the same walk into a chain with the resting law `π_p`: a step to a less likely place is sometimes refused. How long does this chain need to forget its start? David Aldous asked whether anything can be said for all groups at once. The answer is the entropy of the walk, that is, how much information its position holds. Up to constants the time is at most `(1 + entropy after 1/p steps) / p`, and for walks whose entropy grows like a power of the time this is the true size. So the chain can see from inside whether the walk has a non-trivial boundary at infinity.

## The question, and the earlier answers

* **Asked by David Aldous**, [Metropolis on Cayley graphs](https://www.stat.berkeley.edu/~aldous/Research/OP/cayley.html), written in March 2009 and, as the page says, mentioned in conversation for years before. Let `τ(p)` be the relaxation time. The page asks what can be proved about `τ(p)` in this generality, for instance: (i) is `τ` decreasing in `p`? (ii) is `τ(p) <= C τ(∞)` with one constant for all groups? (iii) is there a decreasing bound in terms of `τ(∞)`, `p`, the number `n` of elements and well-known parameters of the graph? The symbol `τ(∞)` is not defined there. We read it as `τ(0)`, the walk itself.
* **The first answers we know are by Alec Kriebel**, *Metropolis relaxation: counterexamples and a decreasing upper bound*, 30 September 2026, [pull request 78](https://github.com/AlecKriebel/Math/pull/78) (not refereed; reviewed by AI, as its summary says). The exact value on the complete graph with `n` vertices is `τ(p) = (n-1)(1+(n-2)p)/(n-p)`. So `τ` can increase in `p`, and no single constant gives `τ(p) <= C τ(0)` for all groups. On every finite connected `d`-regular graph with `n` vertices there is the decreasing bound `τ(p) <= d(n-1)/p`. Kriebel does not call the question solved, because `τ(∞)` is not defined on the page. The proof of the bound subtracts the value at `e` and reads the differences of `π_p` as a flow out of `e`. Our proof of Theorem 1 starts in the same way; we found this start independently and later. What entropy adds is that the factor `n - 1` becomes at most a constant times `1 + log n`, and that the bound also holds on infinite groups.
* **More on (i) and (ii) is by Alper Ferudun**, *On Aldous's Question about the Metropolis Chain on Cayley Graphs: Non-Monotonicity of the Relaxation Time*, 9 October 2026, [doi:10.5281/zenodo.23264844](https://doi.org/10.5281/zenodo.23264844) (not refereed; made with AI, as the paper says). Both are false, (i) on every single group: on every finite Cayley graph `τ(p) > τ(0)` for small `p > 0`. Also `τ(p) -> d`, the degree, as `p -> 1`; `τ(p) >= 2 Var|X|`, where `|X|` is the distance from the start under `π_p`; and on expanders of bounded degree `sup_p τ(p) >= c (log n)^2`, while `τ(0)` stays bounded. The complete graph is a simple example, and the paper notes that it follows from older results. The paper leaves (iii) and the general question open.
* **A decreasing bound without `n` is by Zixuan He**, *A decreasing relaxation envelope for geometric-time Metropolis walks*, 7 December 2026, [doi:10.5281/zenodo.24914357](https://doi.org/10.5281/zenodo.24914357) (we read the abstract, which contains the proof): `τ(p) <= (d+1-p) / (1 - √(1-p))^2` for simple random walk on every finite connected `d`-regular graph. For small `p` this is about `4(d+1)/p^2`. It does not use `n` or `τ(0)`, and it does not stay bounded as `p -> 0`.
* We found no earlier text that connects this chain with entropy or with the Poisson boundary. A second search, by another agent on 16 and 17 December 2026, found none either. It covered the web, DataCite and arXiv's own search. GitHub was searched too, by issues, pull requests and texts. Zenodo's own search was used on 17 December 2026 and shows, for the Metropolis chain on Cayley graphs, only the two papers named above. One web search for theses found none. Books, MathSciNet and Google Scholar were not searched.

## Close relatives

* **J. Hermon, X. Huang, F. Pedrotti and J. Salez**, *Concentration of information on discrete groups*, 2024, [arXiv:2409.16869](https://arxiv.org/abs/2409.16869). For the walk `X_t` in continuous time with a conjugacy-invariant `μ` of finite support, their Corollary 3 says `Var f(X_t) <= 2t E[Γf(X_t)]`, with `Γf(x) = 1/2 Σ_z μ(z) (f(xz) - f(x))^2`. This is an inequality of the same kind as Theorem 1, without entropy, because such walks have non-negative curvature. The time is fixed and the energy is weighted with the law itself, not with the smaller of two neighbouring values. So neither result gives the other directly. They also study the variance of `-log` of the law of `X_t`. Our Theorem 2 uses the same function for `π_p`.
* **I. Benjamini, H. Duminil-Copin, G. Kozma and A. Yadin**, *Disorder, entropy and harmonic functions*, Ann. Probab. 43 (2015), [arXiv:1111.4853](https://arxiv.org/abs/1111.4853). Their Theorem 8 bounds the mean square of a distance between the laws of the walk from two neighbouring starts by `2 (H(n) - H(n-1))`, and they use it to control harmonic functions. Our proof also turns entropy into a bound on gradients, by another route.

## Setting

`G` is a countable group, finite or infinite. `μ` is a symmetric probability measure with finite support that generates `G`. `μ_*` is its smallest positive value away from the identity `e`; for simple random walk `μ_* = 1/d`. `X_k` is the walk from `e`, with law `μ^{*k}`, and

`π_p = Σ_(k>=0) p (1-p)^k μ^{*k}`, for `0 < p < 1`.

The Metropolis chain goes from `x` to `y != x` with probability `μ(x^{-1}y) min(1, π_p(y)/π_p(x))`. `τ(p)` is `1/(1 - λ_2)`, that is, the best constant in `Var(f) <= τ(p) E(f)` for its Dirichlet form `E`. It is the rate in `L^2(π_p)` for the worst function `f`, not a mixing time from a given starting point. For finite `G` the law `π_p` is the one in Aldous's question, the law of the walk at a geometric time; that page does not define the relaxation time, and we take the usual one. `H(k)` is the Shannon entropy of `X_k`, with natural logarithm. It never decreases in `k`. `h = lim H(k)/k` is the Avez entropy. By Avez, Derriennic, and Kaimanovich and Vershik, `h = 0` if and only if all bounded `μ`-harmonic functions are constant (the **Liouville property**; the Poisson boundary is trivial).

## Theorem 1 (upper bound, every group)

There is an absolute constant `C` (62 is enough for `p <= 1/2`) with

`τ(p) <= (C / μ_*) (1 + H(⌈1/p⌉)) / p`.

If `G` is finite with `n >= 2` elements, then for all `p` also

`τ(p) <= (C' / μ_*) τ(0) (log 2n)^2`, with an absolute constant `C'`.

The smaller of the two right sides is a bound as asked in (iii): it never increases in `p`. Since `H(k) <= log n` and `H(k) <= k H(1)`, one may replace `H(⌈1/p⌉)` by `log n`, or go back to the order `1/p^2`. The power 2 of the logarithm cannot be lowered, by Ferudun's expanders.

## Theorem 2 (lower bound)

Always `τ(p) >= Var(log π_p) / (q E log(π_p(e)/π_p))`, where `q = p/(1-p)` and both are taken under `π_p`. If `p <= 1/2`, `0 < δ <= 1` and

`H(⌈1/p⌉) >= 32 (2 log(1/p) + 3δ + 2 H(⌊δ/p⌋))`,

then `τ(p) >= δ H(⌈1/p⌉) / (128 p)`.

**So for infinite `G`: if `H(k)` lies between two constant multiples of `k^α`, `α > 0`, then `τ(p)` lies between two constant multiples of `p^(-1-α)` for small `p`.** The lamplighter group over the integers has `α = 1/2` and gives `p^(-3/2)`. Amir and Virág built groups for every `α` with `1/2 <= α < 1`, so all these powers occur.

## Theorem 3 (infinite groups: the boundary)

`h <= liminf p^2 τ(p) <= limsup p^2 τ(p) <= (4/μ_*) h`, as `p -> 0`.

**So `p^2 τ(p) -> 0` if and only if `(G, μ)` has the Liouville property.** Otherwise `τ(p)` has the exact order `1/p^2`.

## Theorem 4 (diameter is not the right parameter)

For the walk on a finite Cayley graph with diameter `D` and degree `d` it is known that `τ(0) <= C d D^2`. One may hope for the same bound for all `p`. It is false. On the lamplighter groups `Z_2 ≀ Z_n`, with the "switch, walk, switch" steps, `D` is of order `n` and `τ(0)` of order `n^2`, but `τ(1/n^2) >= c n^3`. So `τ(p)/τ(0)` is at least of the order of `log |G|` at this `p`, and entropy, not distance, is what counts.

## Remarks

* **The factor `1/μ_*`.** It cannot be dropped in Theorem 3. For simple random walk on the free group with a `d`-regular tree, `h = ((d-2)/d) log(d-1)`, but `p^2 τ(p) -> 4 (d-2)^2 / d`.
* **More than groups.** Theorem 1 holds for every symmetric Markov kernel `P`, if `H(k)` is the largest entropy of `P^k(x, ·)` over all `x`, and `τ(0) (log 2n)^2` then bounds the largest `τ(p)` over all starting points. The group is needed for the limit `h` and for Theorem 3.
* **Finite groups that look like `G`.** If the balls of finite Cayley graphs `G_n` converge to those of `G`, then `liminf τ_(G_n)(p) >= τ_G(p)` for each fixed `p`, because a nearly best test function on `G` can be taken with finite support. So Theorem 3 also speaks about large finite groups.

## Attempts, and what is left

* The bound `C d D^2` for all `p` was our first guess. Theorem 4 is the place where it broke.
* A first proof with `log(π_p(e) / min π_p)` in place of the entropy works on finite groups only, since this number is infinite on infinite groups.
* On groups of polynomial growth `H(k)` has order `log k`, so Theorem 1 gives only `log(1/p)/p`. The logarithm is not real: on infinite groups of polynomial growth `τ(p)` has the exact order `1/p`, see `metropolis-relaxes-diffusively-on-polynomial-growth`.
* We do not know whether `p^2 τ(p)` always converges, and to what. On free groups it does, see the first remark. The proof suggests a number computed on the Poisson boundary.

Proof: `metropolis-relaxation-on-groups-is-entropy-proof`.
