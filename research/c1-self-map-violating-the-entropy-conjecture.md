---
rg: 2
id: c1-self-map-violating-the-entropy-conjecture
kind: claim
title: "Some once continuously differentiable self-map of a closed manifold has entropy zero but doubles a homology class (OpenAI)"
---
**ESTABLISHED (literature import)** by `c1-self-map-violating-entropy-conjecture-via-openai`. The theorem is due to
OpenAI, [*A C^1 Counterexample to the Entropy Conjecture*](https://github.com/openai/math/tree/main/preprints/A-C1-Counterexample-to-the-Entropy-Conjecture-September-25-2026), 25 September 2026.

**In plain words.** If a map of a closed manifold stretches the holes of the manifold, one expects that it also mixes points, that
is, has positive entropy. For smooth maps this is a theorem of Yomdin. For maps that can be differentiated only once, and that
need not be invertible, it is false.

**Statement.** There are a positive integer `q` and a `C^1` self-map `f` of the closed manifold `M = S^1 x (S^2)^(q+1)` with
topological entropy `0` whose action on the second real homology of `M` has the eigenvalue `2`. So `h_top(f) = 0 < log 2 <= log
rho(f_*)`, where `rho` is the spectral radius on all real homology.

**History, as told in the paper.** That `h_top(f) >= log rho(f_*)` for every `C^1` self-map is Shub's entropy conjecture in its general form. It is true for
`C^infinity` maps (Yomdin), for the action on first homology (Manning), for the degree (Misiurewicz and Przytycki) and for some
classes of `C^1` diffeomorphisms.

**What it gives us.** The growth of homology is no general lower bound for the entropy of `C^1` self-maps. No page here depends on
it yet.

**Not said.** The map is not invertible. The question for `C^1` diffeomorphisms is not answered by it.
