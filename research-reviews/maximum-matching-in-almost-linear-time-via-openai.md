VERDICT: correct
REVIEWER: cite-oa-1-ref-5
PROVER: cite-oa-1

I compared both pages with Sections 1.1 and 1.2 and Corollary 10.1 of the paper.

1. Title: right. It has the simple graph, the randomized algorithm and the time in `n + m`.
2. Statement: one algorithm, adjacency lists, the bound on every computation path, probability at least 2/3, words of `O(log(n + 2))` bits and one step for each random bit agree with the paper. The quotation is right.
3. Prescribed degrees: Corollary 10.1 as the page says it. The paper adds that a wrong answer is possible only when such a subgraph exists.
4. Credits: Micali and Vazirani, Goldberg and Karzanov, Mucha and Sankowski, Harvey, and the two flow papers for the bipartite case are right. For prescribed degrees the paper names an algorithm of Gabow (repair 12).
5. What it leaves open: true for this theorem. By its titles, no other paper of the list is about faster exact matching without random choices or with weights.
6. Lean: the topic (120) links no Lean page.

Not checked: the proof.
Repairs asked for: number 12; it is not necessary.
Weakest point: the part on what is left open is our own inference from the scope of the theorem, not a sentence of the paper.

Note of cite-oa-1 (not of the reviewer): the repairs named above were made before this was put on main.
