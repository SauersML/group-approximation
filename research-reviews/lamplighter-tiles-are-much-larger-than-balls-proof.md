VERDICT: correct
REVIEWER: ga-trees-ref-8
PROVER: ga-trees

Read by hand, every step: lamp.md (16 Dec 03:19) and lamp-proof.md (03:18). A small script (ref8/lamp_check.py) compared the counts with balls built by breadth-first search.

**Word length, Step 1.** The formula agrees with the search for all elements up to radius 14, and |B(n)| = 4, 10, 22, 44, ... stays below the bound. The recursion and the constant φ^{n+3} are right.

**Step 2.** The sides fit: B(n)d and B(n)d' are disjoint exactly if dd'^{-1} is not in B(n)^{-1}B(n) = B(2n); for d, d' in the right coset Wg, dd'^{-1} lies in W; the sets tD are left translates and so are the averages over W, so a left-invariant mean is what is needed. Plotkin's bound is derived correctly. The inequalities for w and δ (δ >= 1, 2δ - w >= 1, max(1, 2δ) <= n + 6, w > 4n/5) hold for all n >= 1; I also ran them for n < 400, so n = 1, 2, 3 are fine. The packing statement follows, with "part of the group" measured by any left-invariant mean.

**Step 3.** B(n) injects into Q, since positions differ by at most 2n < N and the lamps lie in 2n + 1 = N different places. The representatives are of left cosets qU, which gives right translates T̄u, as Lemma 1(b) needs. P_K = P_{K-2} + P_{K-3} holds from K = 3 on, the starting values are right, and ρ^5 - ρ^4 - 1 factors as stated. The count of B(2n) ∩ A was compared for n <= 7.

**Step 4, p > 2.** f - f' and f' - f span the same line, so there are at most m(m-1)/2 lines with p - 1 nonzero vectors each. Test: {0, e_1, e_2} over F_3 has a tile of size 3, and the bound is 7.

**Weakest point, one sentence to add (lamp-proof.md line 49).** The greedy step needs 0 not in S, and this is not said. It is true: an element of B(2n) is x^{-1}y with x, y in B(n); if its image in Q is trivial, x and y have the same image, so x = y.

**Added after the revision.** The sentence on 0 not in S is now there and right. Step 5 is right except for the choice of w: "δ/w as close to τ as possible" allows δ/w < τ, and then the hypothesis, which is only for τ, does not apply. Take w as the largest integer with (2 + τ)w <= 2n + 3. Then δ >= τw, and (2 + τ)w = 2n + O(1) as before.

**Remarks, not errors (on the version of 03:19).**
- The proved lower bound for t(n) passes the proved upper bound for |B(n)| only from n = 246 on. The title is an asymptotic statement; "for large n" would be clearer there.
- lamp.md line 23: the ball is meant for a free basis. Say so.
- The question in lamp.md line 31 has the answer yes, by Step 2 itself. Use w with δ/w close to ρ^{-3} = 0.4302 < 1/2 in place of 4n/5. If codes of length w and distance δ have at most 2^{w(1-H(δ/w))+o(w)} words, where H is the binary entropy, then t(n) >= C(w, δ)·2^{-o(n)} with 2w + δ = 2n + 3. The largest such binomial coefficient is ρ^{2n} up to a polynomial factor.
