---
rg: 2
id: chromatic-number-nearly-enough-in-two-families
kind: claim
title: "To tell all places at distance at most n apart, a painting with two colours needs at least log_2 of the chromatic number of the n-th power of the Cayley graph; slightly more is enough in hyperbolic groups, and in lamplighter groups with s bits per lamp and at most s lamps per place it is enough up to a factor 1 + 1/s"
---

**The question.** Paint the places of an infinite group `G` with two colours. `B(R)` is the ball of radius `R`, `β(R)` its number of places, and `R_c(n)` is the smallest radius `R` such that any two different places at distance at most `n` have different views of radius `R` in the painting `c`. Let `χ_n` be the chromatic number of the `n`-th power of the Cayley graph: the smallest number of colours such that any two different places at distance at most `n` have different colours.

If the views of radius `R` tell all such places apart, then the views themselves are such a colouring, with at most `2^{β(R)}` colours. So for every painting

`β(R_c(n)) ≥ log_2 χ_n`.

*Is slightly more than `log_2 χ_n` always enough?* We know two families of groups at opposite ends. In [hyperbolic groups](half-the-distance-suffices-in-hyperbolic-groups.md) about `log_2 β(n/2)` places are enough, and in [suitable lamplighter groups](some-lamplighters-need-nearly-the-whole-distance.md) nearly `log_2 β(n)` are needed. Up to a factor of about 2 the answer is always yes, because `β(n) ≤ C·β(⌊n/2⌋)² ≤ C·χ_n²` and slightly more than `log_2 β(n)` places are always enough. In the first family it is yes. In the second one it is yes up to a factor `1 + 1/s`, for each `n` with its own painting.

**Theorem A (hyperbolic groups).** Let `G` be an infinite hyperbolic group, or a product of finitely many hyperbolic groups of which at least one is infinite, with the union of generating sets of the factors. For every `0 < ε < 1` there is one painting `c` such that for all large `n`

`β(R_c(n) - 1) < (1-ε)^{-1} log_2 χ_n`.

Moreover `log_2 χ_n = log_2 β(⌊n/2⌋) + O(log n)`.

**Theorem B (lamplighter groups).** Let `q` be a prime power, `s = log_2 q` and `M ≥ 1`. At each place of the line there are `M` lamps with `q` settings each: `G = (F_q)^M ≀ Z`. The generators are one step to the left or right, and every change of a single lamp at the place where one is. Let `x` be the number with `0 < x < 1` and `x²(1+(q-1)x)^M = 1`. Then

`(Ms/(M+2))·n - O(1) ≤ log_2 χ_n ≤ log_2(1/x)·n + O(log n)`,

and for every `0 < ε < 1` and every large `n` there is a painting `c`, which may depend on `n`, with

`β(R_c(n) - 1) < (1-ε)^{-1} log_2(1/x)·n`.

If `s ≥ M`, then `log_2(1/x) ≤ (1+1/s)·Ms/(M+2)`. So in this case slightly more than `(1+1/s) log_2 χ_n` places in view are enough.

**One painting for all `n`.** The examples of lamplighter groups that need nearly `log_2 β(n)` places are those with `M` and `s ≥ M` large. There `log_2 χ_n` is at least `(M+1)s/((M+2)(1+s)) - o(1)` times `log_2 β(n)`, and this factor tends to 1. So the painting of [two-colours-tell-all-places-apart](two-colours-tell-all-places-apart.md), which is good for all `n` at once with slightly more than `log_2 β(n)` places, is also nearly best possible there. It misses `log_2 χ_n` by a factor of at most about `(1+1/s)(1+1/(M+1))`; Theorem B removes the second factor, but only for one `n` at a time.

**The usual lamplighter group** (`q = 2`, `M = 1`). Here `x² + x³ = 1`, so `1/x = 1.3247...` is the *plastic number*, the real root of `ψ³ = ψ + 1`, and

`0.4·n - log_2 n ≤ log_2 χ_n ≤ 0.4057·n + O(log n)`.

So here the question is open only by a factor of 1.0143, or 1.012 with a better bound for codes (section 5 of the proof). (Half of the logarithm of the growth, `log_2 β(⌊n/2⌋)`, is only `0.347·n`.)

**Why it is so.** In the lamplighter group the lamps of a street are the letters of a word, and two settings that must look different are two words that differ in few letters. So a good colouring is a family of error-correcting codes, for all streets at the same time. The lower bound of Theorem B only uses that all settings of a short street must look different; the one for the usual lamplighter group says that a code cannot be too good. The upper bound is a random linear code (Gilbert and Varshamov) that is also invariant under the steps: it is the image of `G` in a group `W ⋊ Z`, with a finite vector space `W`, in which nothing of length at most `n` becomes trivial. A random painting of this image, corrected by the local lemma, does the rest.

**What this does not say.**

- For `q = 2` and many lamps at each place the bounds of Theorem B are far apart: for `M = 64` their quotient is about 3.7. With the lower bound `log_2 χ_n ≥ log_2 β(⌊n/2⌋)` it is still about 1.66 (the growth rate is `1/y` with `y(1+y)^{64} = 1`). The exact value of `χ_n` is a problem about codes. That does not decide the question in either direction.
- In a free group the second method would need a quotient without short relations in which a ball of radius `n` has only `β(n/2)^{1+o(1)}` places. If the quotient is finite and hardly larger than this ball, its graph nearly attains the Moore bound for graphs with girth larger than `n`. The best known graphs have about `β(n/2)^{3/2}` vertices (Lubotzky, Phillips and Sarnak 1988; Margulis 1988; for suitable degrees). The painting of Theorem A, which is made sphere by sphere, does not need them.

**Open.** Is slightly more than `log_2 χ_n` enough in every infinite finitely generated group? Is there at least one painting of the usual lamplighter group that needs only `(0.4057+ε)·n` places for all large `n` at once?

**Earlier work.** Powers of trees are chordal, so for a free group with free generators and even `n` it is known that `χ_n = β(n/2)` exactly (see Agnarsson and Halldórsson, Discrete Math. 307 (2007)). For powers of the hypercube the connection with codes is classical (Ngo, Du and Graham, Inform. Process. Lett. 84 (2002)). Bou-Rabee and Cornulier (*Systolic growth of linear groups*, Proc. Amer. Math. Soc. 144 (2016), arXiv:1408.5837) study the smallest finite quotient in which the ball of radius `n` is injective, and show that it is at most exponential for linear groups; they find a small quotient field by counting, which is also the idea of our quotient. They do not look for the exact constant. The bounds of Gilbert and Varshamov and of Plotkin are standard; random linear codes that are invariant under a shift are the usual quasi-cyclic and convolutional codes. We found no earlier work on the chromatic numbers of the powers of Cayley graphs of lamplighter groups, and none on the question above (search of 2026-12-16; MathSciNet was not used).
