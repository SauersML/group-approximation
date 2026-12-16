---
rg: 2
id: wreath-determinant-bound-forces-stable-finiteness
kind: claim
title: If F_p[H] is not stably finite and l is a prime other than p, then C_l wr H violates Lück's determinant conjecture (after OpenAI)
distinct_from:
  determinant-conjecture-counterexample-exists: that is the bare existence of a violation; this produces one on an explicit group from any failure of stable finiteness in characteristic p.
  stable-finiteness-failure-refutes-surjunctivity: that turns the same datum into a strict automaton over the same group; this turns it into an integral matrix with determinant below one over a wreath product.
  determinant-conjecture-holds-for-sofic-groups: that proves the bound for sofic groups; there F_p[H] is stably finite, so the hypothesis here is never met.
artifacts:
  - https://github.com/openai/math/tree/main/preprints/A-Counterexample-to-the-Group-Ring-Determinant-Conjecture-September-23-2026
---
**ESTABLISHED** by `wreath-determinant-bound-forces-stable-finiteness-proof`, which is a complete proof.

**Statement.** Let `p` and `l` be different primes, let `H` be a group and `d >= 1`, and suppose that `X, Y` in `M_d(F_p[H])` satisfy
`XY = I` and `YX != I`. Put `G = C_l wr H`, the semidirect product of the direct sum of copies of `C_l` indexed by `H`
with `H`. Then there is a square matrix `A` over `Z[G]`, of size `2d + 1`, that is invertible over `Q[G]` and satisfies

    0 < det_N(G)(A) = q^(-theta) < 1,    theta = (1/l) (1 - 1/l)^s,    q = p^k with k >= 1 and q = 1 mod l^(1+s).

Here `s + 1` is the number of group elements in the support of one chosen nonzero entry of `I - YX`.

**Contrapositive.** If `C_l wr H` satisfies the determinant conjecture for two different primes `l`, then `F_p[H]` is stably
finite for every prime `p`. A finite field `K` with `p^r` elements embeds in `M_r(F_p)`, so `M_n(K[H])` embeds unitally in
`M_(nr)(F_p[H])`. So the determinant conjecture for all groups implies Kaplansky's stable finiteness over every finite field.

**Credit.** The construction is OpenAI's, *A Counterexample to the Group-Ring Determinant Conjecture*, 23 September 2026.
Their Propositions 2.2 and 4.3, assembled in Section 5, give the case `p = 2`, `l = 3`, and their Theorem 1.1 is the
resulting counterexample. Three things differ here. The two primes are arbitrary, for which one coefficient has to be scaled
to `1`. The block shears are removed by multiplicativity of the determinant instead of a derivative along a path. The
contrapositive is stated.

**What this does not say.** `G` has elements of order `l`, so this gives no violation over a torsion-free group.
