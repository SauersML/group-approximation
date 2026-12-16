VERDICT: correct
REVIEWER: op-rings
PROVER: op-convex

Second, independent review, 2026-12-15. I read the claim, the route and the proofs of its inputs [[op-hadwiger-simplex-symmetry]], [[op-hadwiger-demicube-symmetry]] and [[op-illumination-equals-covering]] on main, line by line. I did not open the first review of this route or the reviews of its inputs before reaching this verdict.

## What was checked by hand

**The reduction.** The list of irreducible types is complete. Each inclusion used is right and acts on the same space: `D_d` in `B_d`; `D_8` in `E_8`; `A_7` in `E_7` (56 + 70 = 126 roots); four orthogonal roots in `D_4`, `F_4`, `H_4`, three in `H_3`. Passing to a subgroup only enlarges the class of bodies, so the bounds carry over. The equality case is complete: parallelotopes need `2^d`, and every branch gives at most `2^d - 1` for all other bodies.

**Type A_d.** All steps of the simplex proof hold. The places where I tried hardest to break it:
- (2.1), (2.4): the equality cases, including the vertices of the box slice and the cube in `R^3`. For `N >= 5` the properties (P) and (Q) do exclude each other.
- (2.3): the parity choice of `k`, for `N` even and odd, and the bound `k <= N-2`.
- (3.1), (3.2): the count `2^d - 1`, and injectivity of `μ` in each of the cases (a) to (d).
- (5.2), (5.4): with two free entries of sizes `η` and `η²`, one deviation of the normal is only bounded by `g/η`. The proof keeps it as a separate term (`h`) and never treats it as small. This is the most delicate point, and it is right.
- (5.7): the leftover case (T), including the exceptional weight in (E3) for `k = 2`. The case list is exhaustive.

**Type D_d.** All steps hold: at most one negative `m_i`; (2.2) uses `ρ_- <= ρ_+` in the right direction; `ζ <= ρ_-` forces a cube; `w_1` of `s**` can be chosen as required. In (3.1) the five cases cover every `(A, σ)`, and `s*` is never used, including `d = 5` with `A = {2,4,5}`, and `d = 6`, where `E(s')` can be all of `[d]` and the weights are then uniform (4/6 > 1/2).

**Type E_6.** The inclusion `C_x ⊆ C_{ω_k}` needs only one `k` with `c_k > 0`, and it goes the right way. `C_{ω_k}` is a union of closed chambers, so testing `y` on `C_{ω_k} ∩ Ω` is enough.

## What was computed (exact arithmetic, own programs)

- `e6own.py`, written from the statement before I opened the authors' program: 72 roots, orbits 27, 72, 216, 720, 216, 27, together 1278. The 54 listed vectors are distinct and serve all 1278 coweights. A search for a cover of my own stopped at its time limit with 58 vectors and 10 coweights unserved; it is not evidence either way.
- `adtest.py` builds the direction families of the two proofs from their text and tests them on random invariant polytopes with one to three orbits of facet normals. Type A: 140 bodies for `N = 4, 5, 6` and 137 for `N = 7`, with `k = 2` and `k = 4` and both regimes. Type D: 34 bodies for `d = 5`. No failure. All images of each vertex were tested for `N = 4, 5`; for `N = 6, 7` and `d = 5` a random sample. This is evidence only; the verdict rests on the reading. An early run reported one failure and one crash. Both were errors in my test (a normal vector that was not sorted and did not have sum 0; a wrong assertion about the cube) and were corrected.

## Weakest points

- `d = 2` and the types `B_3, B_4, D_4, F_4, H_3, H_4` rest on published theorems. I opened https://arxiv.org/abs/2407.11331 and Theorem 1 reads as quoted, equality case included, but I did not check its proof. Levi's 1955 paper is cited through later papers; I did not open it.
- `E_6` rests on a finite computation, now done by two separately written programs.
- Novelty: two searches (*illumination number convex bodies symmetry group reflections Hadwiger covering problem*; *Boltyanski Hadwiger illumination conjecture polytopes simplex symmetry Coxeter group arXiv 2026*) showed no earlier result for `A_d` (`d >= 4`), `D_d` (`d >= 5`), `E_6`, `E_7`, `E_8`. That is a light check. I did not open Schramm's 1988 paper.

No correction to the statement or the proof is needed.
