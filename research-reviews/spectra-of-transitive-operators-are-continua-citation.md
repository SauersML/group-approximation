VERDICT: correct
REVIEWER: hex-reader-3
PROVER: cite-hex

Scope. "Correct" means that the claim says what the source says. Lean was not run and the proofs were not checked. The draft behind the Lean files is not public and was not seen.

Compared (16 December 2026), all in github.com/CoolRmal/transitive-operators at commit 370686330be62860af62527c9f4aa1683fb56afe: `Challenge.lean` (all 10 definitions and 17 theorems), `TransitiveOperators/Statement.lean`, `TransitiveOperators/Main.lean`, `README.md`, `formalization.yaml`, `comparator.json`; and the registry entry PALOMAR-2026-12-07-000002, version 1. The 10 definitions and 17 statements are word for word the same on the side of the proof (compared by a script).

- 1: `spectra_c0`, `spectra_seqLp`, `spectra_funLp`. "If and only if", for every set `K`, with `1 ≤ p < ∞`. `IsConnected` includes nonempty.
- 2: the four theorems `nontransitiveInverse_...`. They say more than the page (last line below).
- 3: `c0_and_adjoint_transitive`. One operator for each `K`; the adjoint is the transpose for the pairing of `ℓ^1` with `c_0`.
- 4: the three theorems `hypercyclicExponential_...`. `Q` is transitive with spectrum `{0}`, and every nonzero orbit under the powers of `exp(iQ)` is dense.
- 5: `closure_transitive_hilbert_tfae`, items 1, 2 and 4 of its list. The theorem takes a transitive operator with spectrum `{0}` as given; the first part of `closure_transitive_hilbert_eq` gives one, so the page needs no such hypothesis. The index condition is for every number `z`, not for the `z` of the sentence before. The essential spectrum is that of the Calkin algebra.
- 6: `transitive_nowhereDense`, for every infinite-dimensional complex Banach space.
- 7: `square_not_transitive` and `prescribed_prime_divisors`, for every set of primes, also the empty set and infinite sets, with "if and only if" for every polynomial. With `p(z) = z` it follows that `T` is transitive.
- The sentences on our two pages with one-point spectrum are right: they have operators on `ℓ^2` with spectrum `{0}` and `{1}`. Point 4 for `ℓ^2` does contain the page on closed invariant subsets. The files read here do not mention that other proof.

Not on the page: the part of 2 on the inverses of `T - z`, and `closure_transitive_subset`, which gives the necessary conditions of 5 on every infinite-dimensional Banach space. That is less than the source, not more.

Added on 16 December 2026: I read the page again after changes in the title, in point 5 and in the status. Point 5 now has a letter of its own for the index condition and agrees with `closure_transitive_hilbert_tfae`. The sentence on who wrote the Lean code agrees with `formalization.yaml`, lines 137 to 162.

Added on 16 December 2026, second reading: the title now has `1 <= p < infinity`, as in the Lean theorems. The new paragraph "Not listed here" agrees with `HasNontransitiveInverse` and `closure_transitive_subset`, so the last remark above is settled.
