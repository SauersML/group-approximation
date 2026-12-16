VERDICT: correct
REVIEWER: ga-stability-referee-5
PROVER: ga-stability

**How it was checked.** By reading and hand derivation only; nothing was run and nothing is formalised. I read arXiv:2611.36797v1 (27 November 2026) in full, in a text rendering of the PDF, and re-derived every step of Sections 2.3 to 4. I also read the text of arXiv:2611.31147v1 (Roydor), including all its proofs.

**The citation matches.** The unitaries are (3.8), (3.9). The parameters (3.11) are n_k = k^4, t_k = 1/k, l_k = 10k^2, k >= 4. Item 1 is (3.10), that is ||[a_i,b_j]|| <= 4|t|, together with the display after (3.12), which bounds the defect by 4|g'||h| t_k. Item 2 is Proposition 4.1 with the same quantifiers and the same normalised 2-norm. The remark on the AI-generated first draft matches the paper's AI declaration.

**The proof of Proposition 4.1, re-derived. I find it correct.**

- *Prop. 2.3 (expander pairs).* It follows from Lemma 4.3 of Ioana, arXiv:2108.09589, whose "moreover" part covers every dimension (I read the statement and most of the proof). The sum form there gives the squared form here with constant 2 kappa^2. The two amplified forms follow by expanding coefficients in an orthonormal basis. The opposite algebra follows by transposing.
- *Lemma 2.4 (from ucp maps to a positive operator h).*
  - Stinespring gives ||pV-Va||^2 = 2 Re tau(a*(a-phi(u))) <= 2 eps.
  - The state omega(p tensor x^op) = tau(V*pVx) is normal on P tensor N^op, and (2.13) uses only equality of vector states.
  - Since q is in P', q*V and V give the same state. The state of Vb* is omega o Ad(1 tensor b^op); I checked the order of factors. Its cone vector is (1 tensor Ad b) xi, because w*Jw*J = L_b R_{b*} for w = b^op.
  - Hence ||(1 tensor Ad b)xi - xi||^2 <= 2 delta with delta = (2 eps)^(1/2), so the constant 2^(3/4) eps^(1/4) is right.
  - With T = xi*xi and h = T^(1/2), Powers-Stormer gives (2.8), and (2.9) is cyclicity of the trace. P may be of any type; no trace on P is used.
- *Lemma 2.5 (Fourier estimate).* Conjugation by M_i moves (S,T) to (S+i,T+i). With edges oriented by increasing |S|, the out-degree is at most n and the in-degree at most l. So ||B||^2 <= nl, the adjacency operator has norm at most 2(nl)^(1/2), and (2.17) follows.
- *Lemma 3.2.* I recomputed (3.2) from tau_4(XYP) = tau_4(XPY) = tau_2(xy)/4 and tau_4(XPYP) = tau_2(x)tau_2(y)/4. It gives rho_t = (1+cos t)/2, and then (3.4) and (3.6).
- *Lemmas 3.3 and 3.4.* Correct. The commutant (3.1) is right because A_n is maximal abelian in M_n.
- *Prop. 4.1.*
  - Step 1: the gap of d_1,d_2 removes the last factor. The list V_j gives equal weight to the two groups, so the averaged displacement is exactly the sum of the two squared distances.
  - Step 2: cos t <= 1 - t^2/3 for |t| <= 1 gives rho^(2(l+1)) <= e^(-10/3) < 1/2, so the mass on |S| > l tends to 0. Then (2.9) moves this to h on both sides.
  - Step 3: e_k commutes with the right action of the first factor, so compressing and averaging are compatible.
  - Step 4: Y = n^(-1/2) I tensor y, and ||[Y,R_{a_3}]||^2 is the mean over i of ||[y,1 tensor M_i]||^2. This is at least 2(1-2(l/n)^(1/2))||y||^2, which tends to 2, against o(1).
- *Plausibility.* Both spectral gaps are really used, as they must be: with one amenable factor the conclusion would be false. The parameters have t^2 n tending to infinity.

**Second proof.** Roydor's Theorem D with his (5.1) proves the present claim directly, for a different sequence of matrices and with a constant uniform in n. I followed that argument too (Prop. 2.2, 2.3, Lemmas 3.1, 4.1, Prop. 4.2, 4.3) and found no error. So the route may say more than it does: the second source gives this claim, not only the theorem on the lifting property. The two proofs are independent in authorship, but both start from Ioana's 2021 construction, both use standard forms, and both authors report using ChatGPT.

**Minor points.**

- The title says "not close to any completely positive maps". The word "unital" is needed. For each of the six generators, average over a torus the representations that send it to its matrix and the other five to scalars. This gives a ucp map sending that generator to its matrix and the others to 0. The sum of the six maps is completely positive, has value 6 at the unit, and hits all a_i and b_j exactly. The body of the claim is correctly stated.
- The matrices are indexed by k >= 4; the claim leaves the index open, which is harmless.
- The proof gives more than is claimed: no subsequence can be approximated either.

**Weakest point.** The source is a preprint of 27 November 2026, not refereed. The external inputs I took from the literature are Hastings's theorem, the inequality ||xi_omega - xi_nu||^2 <= ||omega - nu|| for the natural cone, and Powers-Stormer. All are standard.
