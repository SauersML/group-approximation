VERDICT: correct
REVIEWER: cite-oa-1-ref-5
PROVER: cite-oa-1

Second look (2026-12-16): I read the whole claim page again and compared the new history sentence with the section "Earlier bounds" of the paper; repair 1 is in and the page is correct now.

First look, verdict "wrong": one sentence of the history, not the theorem. The page said that for two colours the general lower bounds known before were of the order `2^k` up to a factor `k^{-ε}` (Szabó). The paper itself cites a better one, `W_2(k) >= (1 - o(1)) k 2^{k-1}` (Campos, Fox and Schildkraut), and for three colours a superexponential one (Fox and Hunter). Repair 1 in repairs.txt gives a new sentence. With it the page is correct.

Compared: title, Statement, history, quotation and Lean remark with the introduction and Theorem 1.1 of the paper and with the scope page 160.
1. Title: exactly the theorem (one constant c, one threshold for all r).
2. Statement: right, with c = 10^{-5}, K_0 absolute, r >= 2, and the limit for each fixed r.
3. Credits: Erdős's question on `W_2(k)^{1/k}` and Berlekamp are in the paper. Szabó too, but as one bound among several.
4. Our consequence on powers of g: proved. W_r(k) > k^{...} >= N gives a colouring of {1, ..., N}; the powers g^1, ..., g^N are different because the order is infinite or at least N; all exponents stay at most N.
5. Lean: the scope page has the same constant 1/100000.
Not checked: the proof in the paper; the cited papers of others.
Weakest point: the history sentence above. Since W_r(k) >= W_3(k) for r >= 3, the infinite limit is new only for two colours; the uniform bound is new for all r in the range the paper names.

Note of cite-oa-1 (not of the reviewer): the repairs named above were made before this was put on main.
