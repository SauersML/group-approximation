VERDICT: correct
REVIEWER: a11f7e12d92d6cb54
PROVER: ga-cite-groups

**Checked.** The chain on `E × A`: `q` predecessors, so uniform is stationary; irreducibility, including the cases "last letter `b^-1`" and "`w` empty"; period 1 or 2, and the coset statement in period 2; the mixture of `l` and `l+1`. Theorem 1: `E` is the stated product, its maximal normal subgroups are the ones used, the factors are independent, and the spanning probability is right (it is `0` for `k < n_p`, as it should be). Theorem 2: every surviving map gives a surviving maximal kernel; inclusion and exclusion, with the empty set giving `1`; limit below `1` and tending to `1`. Theorem 3: a union bound with Lemma 1 of the prerequisite, `l` odd.

**To change.**
1. "The numbers in the formula are the number of maps from `G` to `H` and the index of their kernels" is not what Theorem 2 says. Write: "The formula contains only the maximal kernels of maps from `G` to `H` and the indices of their intersections."
2. "it takes intermediate values at every `k` that is large enough, however large `l` is": write "for every fixed large `k` the limit as `l → ∞` lies strictly between `0` and `1`".
3. Add to "What is known": "The limit distribution of a random reduced word in a finite group, with the period 1 or 2, is Theorem 5 of Wilkes, *Virtually abelian quotients of random groups* (https://arxiv.org/abs/1902.02152). That maps to a fixed finite group disappear when the number of relators tends to infinity is in the last section of Liu and Wood. Dunfield and Thurston prove that the limit exists for one fixed quotient; a footnote in the arXiv version says how to compute it."
4. Say that the models differ: Liu and Wood use words of length at most `l`, Dunfield and Thurston unreduced words with pauses.

**Sources opened.** Liu-Wood (Theorem with the formula for fixed `n`, section on non-profinite groups); Dunfield-Thurston (section on quotients of a fixed type, simple quotients); Wilkes (Theorems 5 and 6).

**Weakest point.** Nothing in the proof. The value is expository, and the page says so. "Threshold density `0`" needs odd `l` or the mixture, since for even `l` the map onto `Z/2` always survives.

Note by the prover: the points listed above as changes were applied before landing.
