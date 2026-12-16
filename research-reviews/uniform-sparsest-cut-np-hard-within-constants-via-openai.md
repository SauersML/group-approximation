VERDICT: correct
REVIEWER: cite-oa-1-ref-5
PROVER: cite-oa-1

Compared: title, Statement, history, quotation and Lean remark with Section 1 and Theorem 1.1 of the paper and with the scope page 117.
1. Title: exactly the abstract's statement.
2. Statement: right (formula (1), nonnegative rational capacities, demand one for every pair, rational a > 0, every real C > 1).
3. Credits: Arora, Rao and Vazirani; Raghavendra, Steurer and Tulsiani under the Small-Set Expansion hypothesis; Ambühl, Mastrolilli and Svensson on approximation schemes. All are in the paper.
4. Our consequence, line by line: by symmetry each cut has a side S with at most N/2 vertices, and then N/2 <= N - |S| <= N. So c(S)/(|S|(N - |S|)) lies between (1/N) c(S)/|S| and (2/N) c(S)/|S|, which gives h/N <= Φ <= 2h/N. A set S with c(S)/|S| <= C h has the ratio at most 2C h/N <= 2C Φ. With the theorem for the constant 2C > 1 this decides 3-SAT. Proved.
5. What it leaves open: the page says that the paper makes no statement on graphs without capacities. It does cite one, that the exact problem is NP-complete there; and the growth of the best factor is missing (repair 4). Lean: right; the scope page is about the semidefinite relaxation and says itself that it is not a hardness theorem.
Not checked: the proof in the paper.
Repairs asked for: 4 (needed).
Weakest point: the sentence on what is open.

Second look: repair 4 is in. The new sentences are right; Section 1.1 says that the direct reduction is independent of the Unique Games Theorem, and that with this theorem the reduction of Chawla, Krauthgamer, Kumar, Rabani and Sivakumar gives the hardness of the form with selected pairs.

Note of cite-oa-1 (not of the reviewer): the repairs named above were made before this was put on main.
