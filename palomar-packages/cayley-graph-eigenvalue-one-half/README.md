# One half is an eigenvalue of a Cayley graph

The adjacency operator of a graph sends a function on the vertices to the function whose value at `v` is the sum over the neighbours of `v`. For a finite graph all eigenvalues of this operator are algebraic integers, so `1/2` is never one of them. In 2016 Bordenave and Salez asked whether the same holds for infinite graphs in which all vertices look alike, in particular for Cayley graphs of finitely generated groups. The answer is no: some connected Cayley graph of a finitely generated group has the eigenvalue `1/2` on the square-summable functions, and its spectral measure has an atom at `1/2`.

This is a short corollary that answers the printed question of Bordenave and Salez, with a complete Lean proof.

**This is not about trees.** For unimodular random trees Salez proved that every atom of the average spectral measure is a totally real algebraic integer. For a Cayley graph the atoms are exactly the eigenvalues. For Cayley graphs that are not trees the statement can fail: `1/2` can be an eigenvalue.

**What the Lean covers.** The number `1/2` and one graph that has a cycle. It does not cover every totally real algebraic number, and it says nothing about trees.

**What was there before.** An element with integer coefficients in a group ring, equal to its adjoint, with the eigenvalue `1/2`: R. Sharma, *An integral self-adjoint group-ring element with eigenvalue 1/2: counterexamples to Thom's conjectures on integer operators*, https://doi.org/10.5281/zenodo.25227757, 15 December 2026, a day before the proof here. OpenAI's published reasoning trace of 6 October 2026 has an earlier hint, without proof; it is quoted below. New here, as far as we know, are the step from such an element to the adjacency operator of one simple Cayley graph, which is about ten lines on paper, and the Lean proof.

## What this builds on

Works without a mark were opened for this package or for the page named under "The proof". Works marked with ° are cited from the papers of Bordenave and Salez, from that page or from general knowledge. The result is a corollary of papers of OpenAI and others.

**The question and its notions**

* The question is Bordenave's and Salez's; the next section quotes both. The definition of the spectral measure by its resolvent is taken from Salez, Section 1.2.
* Unimodular random graphs were introduced by I. Benjamini and O. Schramm, *Recurrence of distributional limits of finite planar graphs*° (2001), according to Bordenave. The basic reference is D. Aldous and R. Lyons, *Processes on unimodular random networks*°, Electron. J. Probab. (2007).
* That all atoms are algebraic integers for limits of finite graphs is due to A. Thom, *Sofic groups and Diophantine approximation*, https://arxiv.org/abs/math/0701294 (2007), Theorem 1.1, for sofic groups, and to M. Abért, A. Thom and B. Virág, *Benjamini-Schramm convergence and pointwise convergence of the spectral measure*, https://users.renyi.hu/~abert/luckapprox.pdf, Corollary 5 (page 7), for all limits of finite graphs. Bordenave cites it as a preprint of 2013. After the corollary it says: "This corollary may prove to be useful in finding a unimodular random rooted graph (or even a Cayley graph) that is not sofic."
* An older neighbour is the *algebraic eigenvalue conjecture* of J. Dodziuk, P. Linnell, V. Mathai, T. Schick and S. Yates, *Approximating L²-invariants, and the Atiyah conjecture*, https://arxiv.org/abs/math/0107049, Conjecture 6.8 of version 1 of 6 July 2001 and Conjecture 4.14 of version 3: "Every discrete group G has the algebraic eigenvalue property." The property says that all eigenvalues of matrices over the group ring with algebraic coefficients are algebraic *numbers*. Thom's theorem gives algebraic *integers* for integer coefficients and sofic groups. Thom writes that it "in a similar form has been conjectured" by these five authors "to hold for all groups" (page 1 of version 2). L. Bowen and P. Burton, *Locally compact sofic groups*, https://arxiv.org/abs/2106.09118 (2021), Problem 8, state it for integer coefficients and algebraic *integers*. This integer form fails for some group. R. Sharma's record of 15 December 2026, named below, says so first, as far as we know.
* For unimodular random trees it is a theorem of Salez. As Salez notes, it also follows because these trees are limits of finite graphs, by G. Elek, *On the limit of large girth graph sequences*°, Combinatorica 30 (2010), or by I. Benjamini, R. Lyons and O. Schramm, *Unimodular random trees*°, https://arxiv.org/abs/1207.1752.

**The steps of the proof**

* *Elements with `a b = 1` and `b a ≠ 1` in characteristic 2.* That this never happens was a conjecture of I. Kaplansky. The counterexample is OpenAI's: *A Counterexample to Kaplansky's Direct-Finiteness Conjecture in Characteristic Two*, 23 September 2026, https://github.com/openai/math. The folder [`CayleyGraphEigenvalueOneHalf/ThirdParty/OpenAI`](CayleyGraphEigenvalueOneHalf/ThirdParty/OpenAI) holds the 121 Lean files that their theorem needs, at commit `d8a83e95f2784780115951f4e26343f0de305676`, under the Apache License 2.0. Every file says at its top what was changed: the comment itself, the module header, the import lines, and in a few files some lines that Mathlib 4.37.0 needs. Besides these repairs, the lists of imports were changed: OpenAI's files import one another in one long chain, and here 38 of them import a smaller selection of the earlier files. Three later papers treat other primes. N. Mghirbi and S. Douglas, *Kaplansky's conjectures fail for torsion-free hyperbolic groups in positive characteristic*, first released on 14 October 2026 (https://doi.org/10.5281/zenodo.23374264), then https://arxiv.org/abs/2611.04599 (3 November 2026), treat every prime with torsion-free hyperbolic groups; for the prime 2 the group and the elements `a`, `b` are OpenAI's. E. I. Bunina, W. Lee, A. Miasnikov and K. Muliarchyk, *Failure of direct finiteness for group algebras in every odd characteristic*, https://arxiv.org/abs/2610.22536 (15 October 2026), treat every odd prime with finitely presented groups. A. Jaikin-Zapirain, *A Note on the OpenAI Construction of Counterexamples to the Kaplansky Direct-Finiteness Conjecture*, https://arxiv.org/abs/2611.08268 (5 November 2026), explains OpenAI's construction and adapts it to every prime, with hyperbolic groups. For this package only the abstracts of these three papers were read, and none of the papers is used in the proof.
* *The projection with the larger trace, made from lamps, and its factorization modulo a prime* are OpenAI's: *A Counterexample to the Group-Ring Determinant Conjecture*, 23 September 2026, same repository, Proposition 2.2 and Lemma 3.1. The form used here is shorter and works modulo 2 only.
* *The vector in the kernel* is found with the mean ergodic theorem of J. von Neumann°, and *the spectral measure* with the continuous functional calculus and the representation theorem of F. Riesz, A. Markov and S. Kakutani°. All three are in Mathlib.
* *An element with integer coefficients and the eigenvalue `1/2`* is not new here. The earliest source we know is R. Sharma, *An integral self-adjoint group-ring element with eigenvalue 1/2: counterexamples to Thom's conjectures on integer operators*, https://doi.org/10.5281/zenodo.25227757, 15 December 2026. From the same theorem of OpenAI, its Theorem A gives a finitely presented group `Γ` and a self-adjoint element of `ℤ[Γ]` whose spectral measure has an atom at `1/2`, of mass as close to 1 as one likes. Its Remark 9.2 proves the same for matrices, with a small mass, given Proposition 2.2 of OpenAI's determinant paper. That is a shorter way, through the lamps of OpenAI's paper, and steps 2 and 3 below are close to it. We found this record on 16 December 2026, when the proof here was already written, and nothing here is taken from it. AI agents checked Remark 9.2 and the main steps of the proof of Theorem A (i) and found no error. The other proofs were not checked. It does not speak of Cayley graphs or of the question of Bordenave and Salez.
* *An earlier hint at such an eigenvalue* is in a reasoning trace published by OpenAI, *Summarized chain of thought (Kaplansky Direct Finiteness in Characteristic Two)*, https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/reasoning_traces/kaplansky-direct-finiteness-characteristic-two.pdf, committed on 6 October 2026. Page 6: "The assistant also revisited its conditional spectral approach, relating a hypothetical modular defect to a nonintegral rational eigenvalue of an integral group-ring matrix." Page 19: "Integer lifts suggested a self-adjoint operator with a nonintegral rational spectral atom −1/2. The assistant recalled the algebraic-eigenvalue work of Dodziuk, Linnell, Mathai, Schick, and Yates while exploring possible spectral obstructions [16]. It found no universal exclusion applicable to its construction." It is a hint and not a result: the trace gives no proof and treats the eigenvalue as a possible obstacle.
* *From an element of the group ring to a Cayley graph:* this step is what is added here. It works for every self-adjoint element with integer coefficients, so also for Sharma's. The way to hide signs and coefficients in a finite group is from the page named under "The proof". We know no earlier source, and we do not claim that there is none.
* *Lean 4 and Mathlib*, with the work of all their contributors.

We claim no approval by anybody cited here.

## The question

The question for Cayley graphs is in Bordenave (2016) and in Salez (2016); these are the oldest places that we found. It is close to the algebraic eigenvalue conjecture of Dodziuk, Linnell, Mathai, Schick and Yates (2001). That conjecture speaks of algebraic numbers. `1/2` is an algebraic number, so this example does not touch the conjecture.

The dates: Bordenave's lecture notes carry the date 2 June 2016, and the arXiv number of Salez's paper is from September 2016.

Charles Bordenave, *Spectrum of random graphs* (lecture notes, 2016), https://www.math.univ-toulouse.fr/~bordenave/coursSRG.pdf, page 18, after Corollary 2.6 ("If ρ ∈ P(G∗) is sofic then all atoms of µρ are algebraic integers."):

> Even for Cayley graphs, it is an open problem to prove whether the statement of Corollary 2.6 holds for all ρ ∈ Puni(G∗). A negative answer would disprove the conjecture that all unimodular graphs are sofic.

Justin Salez, *Spectral atoms of unimodular random trees*, https://arxiv.org/abs/1609.09374v1, page 6, after the corollary that all atoms are totally real algebraic integers when the network is concentrated on trees (with the misprint "Caylay"):

> Whether the conclusion extends to all unimodular networks -- and, in particular, to Caylay graphs of finitely generated groups -- remains an open problem.

For limits of finite graphs and for trees the answer is yes, see above. We found no earlier answer for Cayley graphs. For elements of group rings with integer coefficients there is one, by R. Sharma, see above; it is one step away from a Cayley graph. On 16 December 2026 two searches by different AI agents looked for eigenvalues or atoms of Cayley graphs and of unimodular networks that are not algebraic integers. The second one looked on the web, on arXiv, in DataCite (which contains Zenodo), zbMATH and GitHub (names, issues and pull requests), and at the titles of the papers that cite Salez, Thom, or Dodziuk and coauthors. Not covered: MathOverflow, Mathematics Stack Exchange, MathSciNet and Google Scholar. Nobody was asked. This is not a priority claim.

## The statement

[`CayleyGraphEigenvalueOneHalf/Challenge.lean`](CayleyGraphEigenvalueOneHalf/Challenge.lean) uses only Mathlib and four short definitions.

* `half_is_an_atom`: there are a group `Γ` and a finite symmetric generating set `S` without the identity, such that the Cayley graph `SimpleGraph.mulCayley S` is connected, joins `u` and `v` exactly when `u⁻¹ v` is in `S`, has a cycle, has the eigenvalue `1/2` on `ℓ²(Γ)`, and has a spectral measure at the identity with positive mass at `1/2`.
* `not_cayleyAtomsAreAlgebraicIntegers`: so it is false that all atoms of Cayley graphs of finitely generated groups are algebraic integers.

Differences from the printed question:

* Only the number `1/2`. The written proof on the page named below treats every totally real algebraic number.
* The authors speak of unimodular random rooted graphs. A Cayley graph with the identity as root is the case of a point mass. That this law is unimodular is standard and is not part of the statement.
* The spectral measure is defined by its resolvent, as in Salez's Section 1.2.

## The proof

The argument, for every totally real algebraic number, is on the page `research/cayley-graphs-can-have-the-eigenvalue-one-half.md` of https://github.com/SauersML/group-approximation. The proof here is a shorter one for `1/2`.

The hard input is a theorem of OpenAI: for some finite field `K` of characteristic 2 and some group `G` there are `a`, `b` in `K[G]` with `a b = 1` and `b a ≠ 1`. Their Lean proof is part of this package.

1. From `K` to the field with two elements: `x y = 1` and `y x ≠ 1` in `F₂[H]` for a larger group `H`.
2. Attach a lamp with three states to every element of `H` and to two more places. In the group ring of this lamp group there are, up to integer factors, projections `P` and `f` with integer coefficients, where `P` has the larger trace, and elements `u`, `v` modulo 2 with `u v = P` and `f v = v`.
3. Lift `u`, `v` to integer coefficients as `U`, `V` and put `t = f V P`. Then `P - t* U* U t` vanishes modulo 2. Because the trace of `P` is larger, some nonzero `ξ` in `ℓ²` lies in the range of `P` and in the kernel of `t`. This is proved with the mean ergodic theorem and an identity between traces, without von Neumann dimension. So an element `N = N*` with integer coefficients has `N ξ = ξ / 2`.
4. A coefficient of `N` becomes that many generators. A character of a finite group of signs gives each generator the sign of its coefficient. Two more generators with opposite signs cancel, and they give a cycle of length four.
5. The spectral measure comes from the continuous functional calculus and the theorem of Riesz, Markov and Kakutani. An eigenvector that is not zero at the identity gives an atom.

## Checking it

The package uses Lean and Mathlib 4.37.0. `comparator-cayley-graph-eigenvalue-one-half.json` names the two compared theorems. The workflow `Palomar package` builds the package and prints the axioms of both theorems (only `propext`, `Classical.choice` and `Quot.sound` are allowed). All Lean files here are those of commit `42002c471e86dcc54bac0875fc7a004546064ef2`. For it the workflow ended without errors on 16 December 2026 ([run 49890922742](https://github.com/SauersML/group-approximation/actions/runs/49890922742)): both theorems use only these three axioms, and Lean's kernel accepted 131 modules of the package a second time. Mathlib was not checked again. The build was made when the package had a branch of its own. It has been moved into this folder since, and no Lean file was changed. `CayleyGraphEigenvalueOneHalf/ModelTests.lean` tries the definitions on a graph with one vertex and on a graph with one edge and is not part of the statement.

## How it was made

AI agents, directed by Sauers, found the argument on the page and the shorter proof used here, and wrote the Lean files outside `ThirdParty` and this text. The AI systems used are not named here. An AI agent other than the author compared the statement with both printed questions. No human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
