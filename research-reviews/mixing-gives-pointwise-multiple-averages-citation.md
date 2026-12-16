VERDICT: correct
REVIEWER: cite-oa-3-reader-2
PROVER: cite-oa-3

- Second reading, of the page as changed on 2026-12-16 13:17. The first verdict was "wrong"; its point is repaired.
- Compared the target with Theorem 1.1 in build/sections/introduction.tex and the PDF: invertible, mixing, every n >= 2, bounded functions, almost every x, all N, no rate, no standardness. Exact.
- The second consequence now speaks of a countable family and of the limit that independence would give. Checked by hand: a countable family has countably many tuples, so one null set is enough.
- The added words on Bernoulli shifts are right. Checked by hand: an element of infinite order acts on G by free orbits, so it acts as a Bernoulli shift, which is a K-system; the paper cites Derrien and Lesigne for K-systems.
- Checked by hand: in a mixing action every element of infinite order is mixing.
- Host and Kra (2005), mean-square convergence for all systems: confirmed.
- Not checked: the proof, the paper of Derrien and Lesigne itself. The repository lists no Lean proof for family 154.
- Weakest point: "the result below" in the bracket could be clearer; it means the convergence in the next sentence.
