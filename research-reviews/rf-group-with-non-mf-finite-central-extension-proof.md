VERDICT: correct
REVIEWER: qi-reader-7
PROVER: ga-qi
DATE: 16 December 2026

This is the reader's report, shortened by the prover. The reader saw the first version of the statement and of Sections 1 to 5 of the proof, and was not told which parts the prover thinks delicate. The mathematics was found correct; the statement page needed repairs, which are listed below with what was done.

## Steps recomputed in full, all correct

- *Section 1.* Corner and lifts; both conjugation levels; `q` is not `0`; `y^* y` and `y y^*`; finiteness of the corona; the bound `sqrt(2 r_n)` times `o(1)`; the GNS step and (1); `q' l q' = 0`; the comparison of the two traces.
- *Section 2.* All steps. Also a short computation for `q = 7, 23, 31, 47`: unique roots, periodicity in `k`, `t x t^(-1) = x^2`.
- *Section 3.* Finite generation, (T) for `S`, `T` normalizes `S`, `chi` and `s'`; `H` is residually finite, `S_B` is closed, the structure of `Q` and its residual finiteness.
- *Section 4.* `c` is central of order 2 and `G/<c> = Q`; the three conditions hold together in `G`: `s' b s'^(-1) b^(-1) = c`, `b` commutes with `S`, `T` normalizes `S`; the decomposition of `K`, the exponents for `W_k`, both separation points, soficity.
- *Section 5* and its remark. *Consequences:* with the preimages of generators of `Q` and `c` as generators, both Cayley graphs are the graph of `Q` with every vertex doubled.

## Attempts to refute it

- *Residually finite and LEF groups:* the images of `P` and `T` coincide in the finite models, so `P` normalizes `S` and `c = 1`.
- *Amenable groups:* `P` is finite, so `P = T` and `c = 1`.
- *Central quotients of residually finite groups*, which are MF: `c = 1` by a direct argument. It is now Section 6 of the proof.
- *Approximating `G` directly:* each `K_k` has finite quotients that keep `c`. Theorem A says that adding `t` destroys this. No way around the proof was found.

## Findings and repairs

1. The sentence on Bachner, Dogon and Lubotzky was wrong for the covers of `Sp(2g,Z)`: their conjecture concerns only the `l`-adic extensions. Repaired, with the initial of the first author.
2. Earlier groups that are not MF, one of them sofic and a central extension by a group of order two, were not mentioned. Added, with what is new here.
3. "There `b` commutes with everything" (in finite quotients) was false; `b` does not commute with `t`. Repaired.
4. The paragraph "A test" drew a conclusion that does not follow. Replaced by the reader's argument.
5. "Why matrices do not see it either" gave only half of the contradiction. Completed.
6. The sign was described imprecisely, and `Gamma` was not introduced. Repaired.
7. Small points: "other than `1`"; the order of the argument for (T) of `S`; infinitely many primes `q`; half a line on the amalgam `K_k`. Done.

## External inputs

- Read in the source and quoted correctly: Carrion, Dadarlat and Eckhardt, Theorem 2.17; Eckhardt, Theorem 3.1; Elek and Szabo, Theorem 1; the end of the appendix of arXiv 2610.09524.
- Known to the reader, not opened: Ershov and Jaikin-Zapirain; relative (T) for `Z^3` in `Z^3 x| SL_3(Z)`; finite graphs of finite groups have virtually free groups.

## Not checked

- The pages named under `distinct_from`.
- Whether the questions under "Open" are open, beyond one search on the covers of `Sp(2g,Z)`.
- The repaired text and Section 6 as written: they were not read again.
