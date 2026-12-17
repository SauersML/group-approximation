---
rg: 2
id: empires-percolate-iff-the-osgood-integral-is-finite
kind: claim
title: "Merging empires in the plane with rate f(length of the common border), f nondecreasing: an infinite empire appears in finite time if and only if the integral of dx/(x f(x)) is finite"
---

**Status: open claim. A written proof exists; nobody but its author has read it.** The proof is in [`research/artifacts/drafts-1217/empires-percolate-iff-the-osgood-integral-is-finite-draft.md`](artifacts/drafts-1217/empires-percolate-iff-the-osgood-integral-is-finite-draft.md).

**In plain words.** The plane is divided into small countries, and neighbouring countries unite at random times. The longer their common border, the faster they unite. How fast must the rate grow with the border so that an infinite empire appears in finite time? The answer is a borderline just above the logarithm. If two countries with common border `L` unite at rate `log L`, or at a thousand times this rate, all empires stay finite for ever. At rate `(log L)^1.01` an infinite empire appears in finite time.

## The question

David Aldous, [*Empires and Percolation*](https://www.stat.berkeley.edu/~aldous/Research/OP/empires.html), and D. J. Aldous, J. R. Ong, W. Zhou, J. Phys. A 43 (2010) 025001, [arXiv:0911.0601](https://arxiv.org/abs/0911.0601): find conditions on the merger rates `r(A,B)` that are sufficient for percolation, and conditions that are sufficient for non-percolation. Known from the paper: `r ≥ cL` percolates, where `L` is the length of the common border; and there is no percolation if `Σ_j r(A,B_j) peri(B_j) ≤ C peri(A)` for all `A` with neighbours `B_j`. Bounded rates are settled in `bounded-merger-rates-never-make-an-infinite-empire`: they never percolate.

## Claim

Start with the unit squares of the square lattice. `L(A,B)` is the number of common sides and `|A|` the number of squares. Let `f: [1,∞) → (0,∞)` be nondecreasing and `I(f) = ∫_1^∞ dx/(x f(x))`.

* **(a)** If `I(f) = ∞` and `r(A,B) ≤ f(L(A,B))` for all adjacent `A, B`, then almost surely there is no infinite empire at any finite time. It is enough that `r(A,B) ≤ f(4 min(|A|,|B|))`.
* **(b)** If `I(f) < ∞` and `r(A,B) ≥ f(L(A,B))` for all adjacent `A, B`, then almost surely there is an infinite empire at some finite time.

* **(c)** *The larger empire.* If `r(A,B) ≤ C log(e + max(|A|,|B|))` on tori, with any constant `C`, then at a fixed time the diameter of the empire of 0 stays bounded in probability, uniformly in the size of the torus. The logarithm cannot be replaced by an arbitrary nondecreasing `h` with `I(h) = ∞`: there is such an `h` for which the rates `h(max(|A|,|B|))` give infinite empires at once.

The rates may depend on shapes, on the rest of the configuration and on the past. Nothing is assumed about `r` being monotone. On tori (a) and (b) hold as well, with bounds that do not depend on the size of the torus.

**Consequences.**

* `r = f(L)` percolates if and only if `I(f) < ∞`. The same holds for `r = f(min(|A|,|B|))`.
* `r = (log(e+L))^a` percolates if and only if `a > 1`. At `a = 1` a further factor `(log log)^b` decides in the same way, with `b > 1` needed.
* `r ≥ c L^ε` percolates for all `c, ε > 0`. So among the rates that are comparable with a power of the common border, or of the smaller area, the critical scaling exponent of the paper is 0, and the critical case itself (bounded rates) does not percolate.
* For bounded rates, empires grow at most exponentially: at time `t` a given point lies in an empire of diameter more than `e^(Ct)` only with small probability.

## Why it should be true

On the length scale `2^k` empires need a time of about `1/f(2^k)` to double their size. All scales are passed in finite time exactly if `Σ_k 1/f(2^k)` is finite, and this sum behaves like the integral `I(f)`. It is the condition of Osgood for the equation `M' = M f(M)` to blow up.

* **For (a)** one has to show that no empire gets far ahead of its time. We use the ghost process of the page on bounded rates, where every pair of neighbours has only one coin. In a time `s/f(M^2)` the ghosts at scale `M` change little: long chains of ghosts have a power-law tail with an exponent as large as we like, if `s` is small. A large empire makes every square bad through which it runs, so on larger scales it is exponentially unlikely.
* **For (b)** the danger is dust: small empires that survive and separate the large ones. We go from scale `ℓ` to `ℓ^2` in one step. If the dust is thin near an empire, then the empire has at least about `ℓ^(1/4)` common sides with other empires of diameter at least `ℓ`, and it unites with them at rate about `f(ℓ^(1/8))`. So after a time of order `log ℓ / f(ℓ^(1/8))` there is only one kind of empire left between `ℓ` and `ℓ^2`: those caught in places where the dust was thick, and these places are rare. The factor `log ℓ` costs nothing, because the scales `ℓ, ℓ^2, ℓ^4, ...` are so far apart: the sum over them is again comparable with `I(f)`.

## What is not answered

* Rates that grow with the **larger** of the two empires, `r = h(max(|A|,|B|))`. If `I(h) < ∞`, they percolate by (b). If `h ≤ C log`, they do not, by (c). In between, the answer depends on how regular `h` is. In the example with infinite empires at once (Proposition 9 of the draft) `h` jumps very steeply, and rare large empires swallow everything around them. We expect that `h = log · loglog` does not percolate, but have no written proof.
* Rates that are neither above a function with `I(f) < ∞` nor below one with `I(f) = ∞`. For example, a rate that is large for some lengths and tiny for others. Aldous, Ong and Zhou point out that larger rates need not percolate more easily, so for completely arbitrary rate functions no criterion in terms of size alone can be expected.
* Three dimensions.

## Attempts

* **From size `R` to `2R` in one step with the first form of the ghost argument** (counting citizens that survive). It gives finiteness, but no rate of growth that is the same on all scales. Counting instead the ghosts that touch a square, and following the lengths of their chains, gives such a rate.
* **An integral quantity for (b).** Let `w(a) = ∫_a^∞ dx/(x f(√x))`. The mean of `w(area of the empire of 0)` falls at each merger, and if large empires had enough contact with each other it would reach 0 in finite time. This breaks at thin layers of dust between large empires: they take almost no area, so no mean value sees them. The proof by scales deals with the dust by its probability.
* **Letting the exponent of the tail get worse at each step of (a).** With rates `f(M^2)` at scale `M` and no use of the rarity of large empires, one only gets that `r ≤ f(L)` does not percolate if `f(x)/log x` has lower limit 0.

## Computer checks

Only the tool of part (a) was checked, not the theorem. `experiments/merging-regions/check2.py` goes through all graphs with at most 4 vertices, all target sets, at most two locked vertices at the start, `D = 2, 3, 4` and `s = 0.04, 0.1, 0.2, 0.25` (`D` is the largest number of neighbours a picked vertex may have). No failures were found in

* the inequality of Lemma 2 (26964 cases, largest ratio of the two sides 0.96, tolerance 0.001),
* the statement that merging two locked vertices does not raise `V` (12924 cases),
* the bound of Proposition 3 against the exact mean of the real process at time `t = s`, with rate 1 for ordinary pairs and rate 10 for locked pairs (26964 cases).

## Status

Proof written on 17 December 2026 by the author of the page on bounded rates. It has not been read by anybody else. A search for earlier results on this criterion has not been made yet; we do not claim priority.
