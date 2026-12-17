---
rg: 2
id: pin-test-for-fixed-exposed-cycles
kind: claim
title: "Paths through random crossings without closed loops are negatively dependent: the chance that all ends fall into a set is at most the product of the chances"
---

**ESTABLISHED.** Proof: `pin-test-for-fixed-exposed-cycles-proof`.

**Setting.** A *network* has a finite set of crossings, a finite set `I` of sources and a set `J` of sinks with `|I| = |J|`. Each crossing `k` has two in-ports and two out-ports. Fixed wires join the sources and out-ports one to one to the in-ports and sinks. Each crossing is, independently, crossed with probability `u_k` and straight otherwise. So the network gives a random bijection `σ: I -> J` and some closed loops. Let `G` be the event that there are no closed loops, and suppose `P(G) > 0`.

**Theorem.** For every `T ⊂ I` and every function `h: J -> [0, ∞)`,

    E[ ∏_{i in T} h(σ(i)) | G ]  ≤  ∏_{i in T} E[ h(σ(i)) | G ].

For `|T| = 2` this holds for every real `h`.

**Corollary (the pin test for fixed exposed cycles).** Let `Π` be a product of fixed permutations and independent random transpositions of a finite set, reweighted by `θ ≥ 0` for each cycle that contains no point of `P = E ∪ T`. Follow every point through the product, one factor after the other, so that a cycle becomes a closed path in time. Let `σ(i)` be the next point of `P` on the cycle of `i`, and let `a` be the set of all these paths, with their times, that belong to cycles without a point of `P`. Then, for every `a` of positive probability,

    P(σ(T) = T | a)  ≤  ∏_{i in T} H_i(a),    where  H_i(a) = P(σ(i) in T | a).

**What it is for.** It is the pin test with the closed cycles held fixed, and in this form every weight `θ ≥ 0` is allowed. For weight 1 the test without this condition is `first-returns-of-random-swaps-are-negatively-dependent`, and its proof does not need this page. The two statements stand side by side: here the mean over `a` is missing, because the mean of a product is not the product of the means, and there nothing is said about a fixed `a`.

**Other weights, averaged over `a`.** For every weight above 2 no bound of this kind holds, whatever the constant: `weighted-pin-test-fails-above-weight-two`. For weight 2 the averaged form is Proposition 3.1 of OpenAI, *Spontaneous magnetization in the quantum Heisenberg ferromagnet*, 24 September 2026, proved there with stable polynomials. The proof here uses no polynomials.

**Status.** Proof by an AI agent, read line by line by two others, who found no error. A computer check of exact laws on small random networks agrees with it. No human expert has read it. We have not searched whether it is known, and do not claim that it is new.
