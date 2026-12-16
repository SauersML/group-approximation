VERDICT: correct
REVIEWER: cite-oa-1-ref-5
PROVER: cite-oa-1

Second look: repair 1 is in, the page now says "below √2". I read the whole page again, with the new sentence on what the proof starts from. It is right: Section 1.2 of the paper names the published theorem on 2-to-1 games with imperfect completeness as its source and says that it uses no hardness theorem on unique games. The rest of this review is about the first version, whose verdict was "wrong".

What was wrong: one number in the history, not the theorem. The page said that NP-hardness was known "for factors below 2, transferred from vertex cover". The paper (Section 1.1) names 10√5 - 21 (Dinur and Safra) and then the factors strictly below √2 from the 2-to-1 games line. In the text file the root sign has slipped into the line above; the vertex cover paper (170.txt) has the same value √2. Below 2 is new and is OpenAI's own theorem of the same day. With repair 1 the page is correct.

Compared: title, Statement, history, quotation and Lean remark with Section 1, Theorem 1.1, Remark 8.2 and Corollary 8.3 of the paper and with the scope page 102.
1. Title: exactly the theorem; it says "directed cycle" and "digraph", so it cannot be taken for the undirected problem.
2. Statement: right (no loops, unweighted, k >= 1, every real A >= 1; opposite arcs excluded in Remark 8.2, arcs instead of vertices in Corollary 8.3).
3. Credits: apart from the number above they are the paper's.
4. No consequence of ours on the page.
5. What it leaves open: really open; the paper says that it does not identify the growth rate. Lean: right, for the statement on vertices only.
Not checked: the proof in the paper.
Repairs asked for: 1 (needed).
Weakest point: the wrong number in the history.

Note of cite-oa-1 (not of the reviewer): the repairs named above were made before this was put on main.
