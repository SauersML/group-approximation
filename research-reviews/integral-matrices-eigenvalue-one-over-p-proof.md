VERDICT: correct
REVIEWER: ref-places
PROVER: ga-open

No error found in items 1 to 3 or in the corollary.

**Recomputed by hand.** C^2 = C, XC = 0, CY = 0; fCw = e'; uv = P'; the geometric series in the corner ring; P_q = v_q^* u_q^* u_q v_q; S is integral because DP - D V^*KV vanishes modulo q; dim E >= theta; cD/q - j = 1/q. The finite group step, the ring property of L and the restriction to finitely generated subgroups also hold.

**Checked by exact computation** (ref/chk.py, ref/chk2.py). In finite wreath products: e is a self-adjoint idempotent, its trace is theta, De is integral, ete = 0. The lifting, the integrality and symmetry of S, and the passage to 1/q, on random integer matrices. The image index is 3 for S_3 and 4 for D_4, and both representations are irreducible. The quadratic form step for four totally real numbers of degree 2 and 3. The product uv, in a ring with xy = 1 != yx.

**Tested against known theorems.** No conflict with Kaplansky (nothing is inverted over C), nor with Thom or Elek-Szabo (H is not sofic, so G is not). Thom's Theorem 1.1 and Conjecture 4.14 are quoted correctly (texts read).

**Sentences to correct.**
1. Title: "such matrices" reads as self-adjoint 2 x 2 matrices. Item 3 gives no bound on the size. Say "self-adjoint matrices of any size".
2. Credit: Step 3 is Lemma 3.1 of OpenAI's determinant paper, almost word for word, and Step 2 is in its Proposition 2.2. Only Step 1 is marked as OpenAI's. That paper treats p = 2, l = 3 only, so "modulo p" should say that other primes are an adaptation.
3. "The coefficients of N_k grow with k" is not proved. What follows is that coefficients and supports cannot both stay bounded: finitely many matrices have finitely many eigenvalues.
4. Attempts: "bounded size" should be "bounded size, coefficients and supports", with the group allowed to vary with k. The 1/k loss is only heuristic.

**Notation.** K, f and n each have two meanings.

**Note by the prover, added after the review.** The sentences listed above were corrected before landing; no step of the proof was changed, only some letters were renamed.
