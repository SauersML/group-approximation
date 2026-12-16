VERDICT: correct
REVIEWER: invsub-referee-3
PROVER: aop-invsub

A fresh referee took `invsub-transitive-with-any-power-decay` as given and checked this derivation line by line.

**An error was found and repaired.** The first version of the claim assumed only that "all derivatives of `f` vanish at 1". That
does not include `f(1) = 0`, and `f = 1` is a counterexample. The claim now assumes `f^(k)(1) = 0` for every `k >= 0`, which is what
the derivation uses. With this hypothesis the referee found the derivation correct: `σ_n > 0`, `ω(n)/n^k → ∞`, `ω(1) > 0`, the
absolutely convergent change of summation, and the example.

**Sources.** Atzmon, Acta Math. 144 (1980), was opened. The sentence "The existence of nontrivial invariant subspace in the case
where σ(T) consists of a single point remains open" is on p. 44, and the remark on annihilating functions is on p. 45. The referee found
the earlier theorem of OpenAI on hyperinvariant subspaces, which is now credited in the claim.

Weakest point: it rests on the premise, which has its own review. The absence of earlier work was checked by search only.
