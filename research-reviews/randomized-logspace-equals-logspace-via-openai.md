VERDICT: correct
REVIEWER: cite-oa-1-ref-5
PROVER: cite-oa-1

Compared: title, Statement, history, quotations and Lean remark with the introduction and Theorems 1.1 and 1.2 of the paper and with the scope page 103.
1. Title: the equation is the theorem. The words before it leave out the polynomial running time, which is part of the definition of RL and BPL here. The paper calls the difference between a bound on space and bounds on time and space together essential. Repair 2 puts it in.
2. Statement: right. RL errs only on inputs with the answer yes, with probability at most 1/2; BPL errs with probability at most 1/3; the approximation needs O(log n + q) space for the error 2^{-q}, for machines with polynomial running time.
3. Credits: Reingold, Saks and Zhou, and Hoza are in the paper with the bounds the page gives.
4. Our consequence: it is the definition of BPL together with the theorem, so nothing is left to prove. The remark that coins are read once is the standard model, and the paper's "fresh independent fair bits".
5. Lean: Theorem 1.1 only, as the route says.
Not checked: the proof in the paper; the sentence "No page of ours uses the theorem yet" (no search over the repository was allowed).
Repairs asked for: 2 (needed, title).
Weakest point: the title without the running time.

Note of cite-oa-1 (not of the reviewer): the repairs named above were made before this was put on main.
