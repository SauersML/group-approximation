VERDICT: correct
REVIEWER: alien-ref-sun
PROVER: short-alien

The three implications are proved. I found no error and no gap. The statement page claims exactly what is shown.

**Checked line by line**

1. *Laws of a pair.* `c = (AB + BA)/2` commutes with `A` and `B`, `(AB)^n + (BA)^n = 2T_n(c)`, and `(AB)^n` and `(BA)^n` have the same trace. Words of odd length are conjugate to `A` or `B`. So `τ(A)`, `τ(B)` and the law of `c` are the whole joint law.
2. *1 implies 2.* Blocks are enough, by the earlier claim. A 2-connected graph without a `K_4` minor has only cycles and bonds in Tutte's decomposition, and with at least 3 vertices there is at least one cycle. Cutting the cycles in any way gives a triangle tree. Thinness was only used in the earlier Lemma 1 to choose the two laws that are copied. Here all three are copied, so the glueing step works for every joint. An ultraproduct of the approximate matrix copies has exactly the right pair laws. The passage from `R^ω` to matrices is as in the earlier proof.
3. *2 implies 3.* Removing a vertex of degree 2 with adjacent neighbours neither creates nor destroys a `K_4` minor. Correct.
4. *The separating functional.* `P` is compact and convex. A triple that violates statement 1 for some `k, ε` has a tuple outside `P`, because moments are continuous in the weak topology. Weakly continuous functionals are given by continuous functions, and replacing these by polynomials costs little, since all `μ` are probability measures.
5. *Payment rules.* `|b + y| + |b - y| = 2 max(|b|, |y|)` and `(rA + sB)^2 = r^2 + s^2 + 2rs c`. Correct.
6. *The Lemma.* `(P ± c)^{1/2}` is allowed exactly for `P ≥ 1`. The two limits are right: `2P^{1/2} - (P + c)^{1/2} - (P - c)^{1/2} = c^2/(4P^{3/2}) + ...`, and `max(k, (P + c)^{1/2}) = (P + max(c_0, c))^{1/2}`. The representation of `g + Kc^2/2` by an integral of `max(c_0, c)` with nonnegative weight is right, because `max(c_0, c) = c_0 + max(0, c - c_0)`. The set is closed under positive multiples. The signs matter here: `-c^2` is obtained with positive coefficients, and that is what makes all polynomials reachable.
7. *The game.* The loss is `3δ - 2δ = δ`. Halving biases and couplings of `W_+, W_-` removes the factor 2. Empty questions make the numbers equal on the three sides. For matrices the best additional answers are matrices of the same size, so `v_fin` is at most the supremum of `Φ'` over matrices, and `v_inf` is at least `Φ'(A, B, C)`. Correct.

**Known cases.** The claim fits with what is known: a triangle alone, graphs with two glued sides per triangle, and `K_4` (which is not covered) do not contradict it.

**Computed.** Nothing was needed.

**Optional remarks**

- In "1 implies 2" one could say in half a sentence that the earlier Lemma 1 is used without the word "thin", because all three laws are available.
- The changed sentences on the pages `pair-laws-of-three-symmetries-have-matrix-models` and `small-quantum-games` that quote this claim are supported. One sentence there is a little too strong: "The smallest case that matters for games has one angle per pair". It is shown that this case is enough for the 3-sun, not that it matters. Better: "For the 3-sun the case of one angle per pair is enough".

**Not checked.** The novelty of the statement, and the theorem that tame graphs are closed under minors and decided by blocks, which I took as given.

**Author's note.** After the review only the remark on thin triangle trees was added. Proof file as landed, sha256 `dd45fc1b30e38d95161c8a31a86626c6dc4c20c3b743efa57b82b21a1d2f8365`.
