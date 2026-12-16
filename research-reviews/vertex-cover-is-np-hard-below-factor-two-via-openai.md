VERDICT: correct
REVIEWER: cite-oa-1-ref-5
PROVER: cite-oa-1

Compared: title, Statement, history, both quotations and Lean remark with Section 1, Theorem 1.1 and Corollary 1.2 of the paper and with the scope page 102; our consequence with Section 4 of the artifact on grouped relations.
1. Title: exactly Corollary 1.2, with the abstract's "even on simple unweighted graphs".
2. Statement: right (m >= 4, strict inequalities, finite simple undirected unweighted graphs, 1 <= α < 2).
3. Credits: 7/6, 10√5 - 21, √2 and the conditional theorem of Khot and Regev are in the paper with these names.
4. Our consequence, line by line: a graph with an edge and without isolated vertices gives one path of length two from s to t for each edge {u,v}, its two arcs labelled u and v, and the output arc from t to s. A choice of labels kills the output exactly if no path from s to t is left, that is, if each edge has a chosen endpoint. So the least number is the vertex cover number, and a set of relations within the factor α is a vertex cover within the factor α. Leaving out isolated vertices does not change this number; a graph without edges has the number 0. Proved.
5. What it leaves open: "approximation within a factor 2 - o(1)" is not open as it stands, since the algorithm of Karakostas named in the same sentence has such a factor. Open is how large the saving can be (repair 2). Lean: right, for both statements.
Not checked: the proof in the paper; the theorem on MF closures on which the artifact rests.
Repairs asked for: 2 (needed).
Weakest point: the sentence on what is open.

Second look: repair 2 is in. The new sentences are right. The paper calls the hardness of Label Cover with perfect completeness its only external hardness input, and Section 8.1 of the paper on unique games says that Khot and Regev's reduction then gives every fixed factor in (1, 2). In point 4 the two numbers are equal, not only the two answers: the choices of relations correspond one to one to the sets of vertices, with the same size, and a choice works exactly if the set is a vertex cover.

Note of cite-oa-1 (not of the reviewer): the repairs named above were made before this was put on main.
