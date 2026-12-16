# One half is an eigenvalue of a Cayley graph

The adjacency operator of a graph sends a function on the vertices to the function whose value at `v` is the sum over the neighbours of `v`. For a finite graph all eigenvalues of this operator are algebraic integers, so `1/2` is never one of them. Bordenave and Salez ask whether the same holds for infinite graphs in which all vertices look alike, in particular for Cayley graphs of finitely generated groups. The answer is no: some connected Cayley graph of a finitely generated group has the eigenvalue `1/2` on the square-summable functions, and its spectral measure has an atom at `1/2`.

**This is not about trees.** For unimodular random trees Salez proved that every atom of the average spectral measure is a totally real algebraic integer. For a Cayley graph the atoms are exactly the eigenvalues. For Cayley graphs that are not trees the statement can fail: `1/2` can be an eigenvalue.

**What the Lean covers.** The number `1/2` and one graph that has a cycle. It does not cover every totally real algebraic number, and it says nothing about trees.

## The question

Charles Bordenave, *Spectrum of random graphs* (lecture notes, 2016), https://www.math.univ-toulouse.fr/~bordenave/coursSRG.pdf, page 18, after Corollary 2.6 ("If ρ ∈ P(G∗) is sofic then all atoms of µρ are algebraic integers."):

> Even for Cayley graphs, it is an open problem to prove whether the statement of Corollary 2.6 holds for all ρ ∈ Puni(G∗). A negative answer would disprove the conjecture that all unimodular graphs are sofic.

Justin Salez, *Spectral atoms of unimodular random trees*, https://arxiv.org/abs/1609.09374v1, page 6, after the corollary that all atoms are totally real algebraic integers when the network is concentrated on trees (with the misprint "Caylay"):

> Whether the conclusion extends to all unimodular networks -- and, in particular, to Caylay graphs of finitely generated groups -- remains an open problem.

For limits of finite graphs the answer is yes (A. Thom, https://arxiv.org/abs/math/0701294, Theorem 1.1, for sofic groups; M. Abert, A. Thom and B. Virag, *Benjamini-Schramm convergence and spectral measure*, Corollary 5). On 16 December 2026 the web and arXiv were searched for eigenvalues or atoms of Cayley graphs and of unimodular networks that are not algebraic integers. No earlier answer was found. This is not a priority claim.

## The statement

[`CayleyGraphEigenvalueOneHalf/Challenge.lean`](CayleyGraphEigenvalueOneHalf/Challenge.lean) uses only Mathlib and four short definitions.

* `half_is_an_atom`: there are a group `Γ` and a finite symmetric generating set `S` without the identity, such that the Cayley graph `SimpleGraph.mulCayley S` is connected, joins `u` and `v` exactly when `u⁻¹ v` is in `S`, has a cycle, has the eigenvalue `1/2` on `ℓ²(Γ)`, and has a spectral measure at the identity with positive mass at `1/2`.
* `not_cayleyAtomsAreAlgebraicIntegers`: so it is false that all atoms of Cayley graphs of finitely generated groups are algebraic integers.

Differences from the printed question:

* Only the number `1/2`. The written proof on the page named below treats every totally real algebraic number.
* The authors speak of unimodular random rooted graphs. A Cayley graph with the identity as root is the case of a point mass. That this law is unimodular is standard and is not part of the statement.
* The spectral measure is defined by its resolvent, as in Salez's Section 1.2.

## The proof

The hard input is a theorem of OpenAI: for some finite field `K` of characteristic 2 and some group `G` there are `a`, `b` in `K[G]` with `a b = 1` and `b a ≠ 1`. Their Lean proof is part of this package.

1. From `K` to the field with two elements: `x y = 1` and `y x ≠ 1` in `F₂[H]` for a larger group `H`.
2. Attach a lamp with three states to every element of `H` and to two more places. In the group ring of this lamp group there are, up to integer factors, projections `P` and `f` with integer coefficients, where `P` has the larger trace, and elements `u`, `v` modulo 2 with `u v = P` and `f v = v`.
3. Lift `u`, `v` to integer coefficients as `U`, `V` and put `t = f V P`. Then `P - t* U* U t` vanishes modulo 2. Because the trace of `P` is larger, some nonzero `ξ` in `ℓ²` lies in the range of `P` and in the kernel of `t`. This is proved with the mean ergodic theorem and an identity between traces, without von Neumann dimension. So an element `N = N*` with integer coefficients has `N ξ = ξ / 2`.
4. A coefficient of `N` becomes that many generators. A character of a finite group of signs gives each generator the sign of its coefficient. Two more generators with opposite signs cancel, and they give a cycle of length four.
5. The spectral measure comes from the continuous functional calculus and the theorem of Riesz, Markov and Kakutani. An eigenvector that is not zero at the identity gives an atom.

## What is not ours

The result is a corollary of papers of OpenAI and others.

* The failure of `a b = 1 ⇒ b a = 1` in characteristic 2: OpenAI, *A Counterexample to Kaplansky's Direct-Finiteness Conjecture in Characteristic Two*, 23 September 2026, https://github.com/openai/math. The folder [`CayleyGraphEigenvalueOneHalf/ThirdParty/OpenAI`](CayleyGraphEigenvalueOneHalf/ThirdParty/OpenAI) holds the 121 Lean files that their theorem needs, at commit `d8a83e95f2784780115951f4e26343f0de305676`, under the Apache License 2.0. Every file says at its top what was changed: the comment itself, the module header, the import lines, and in a few files a line that Mathlib 4.37.0 needs. For other proofs of such failures see A. Jaikin-Zapirain, https://arxiv.org/abs/2611.08268, and N. Mghirbi and S. Douglas, https://arxiv.org/abs/2611.04599.
* The projection with the larger trace and its factorization modulo a prime: OpenAI, *A Counterexample to the Group-Ring Determinant Conjecture*, 23 September 2026, same repository. The form used here is shorter and works modulo 2 only.

The step from there to a Cayley graph is from the page `research/cayley-graphs-can-have-the-eigenvalue-one-half.md` of https://github.com/SauersML/group-approximation.

## Checking it

The package uses Lean and Mathlib 4.37.0. `comparator-cayley-graph-eigenvalue-one-half.json` names the two compared theorems. The workflow `Palomar package` builds the package and prints the axioms of both theorems (only `propext`, `Classical.choice` and `Quot.sound` are allowed). `CayleyGraphEigenvalueOneHalf/ModelTests.lean` tries the definitions on a graph with one vertex and on a graph with one edge and is not part of the statement.

## How it was made

Sauers directed the work. Claude (Anthropic) found the argument on the page and the shorter proof used here, and wrote the Lean files outside `ThirdParty` and this text. No human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
