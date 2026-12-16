VERDICT: correct
REVIEWER: alien-ref-gem
PROVER: short-alien

Both parts of the statement, the examples and the consequences follow from the proof. I found no gap. The proof uses the statement on two pair laws, which I reviewed separately and found correct, and the theorem of Gao, Yu and Zhi on four questions, which I took as given.

**Checked line by line**

1. *Lemma 1.* Two sides of a triangle always share a vertex, so the joints can be named `ab` and `ac`. The edge where a new triangle is attached lies in an earlier triangle, so it is a joint, and both copies have its full law. The third vertex is new. Triangles with 0 or 1 joints are covered.
2. *Lemma 2.* Two symmetries generate an algebra of type I with blocks of size at most 2, so it is hyperfinite with separable predual. The conjugacy of two trace-preserving embeddings into `R^ω` is quoted correctly, and the sketch is right: finite-dimensional subalgebras, approximation, then a diagonal sequence.
3. *Lemma 3.* Tutte's decomposition is quoted correctly, and its hypotheses hold (2-connected, simple, at least 3 vertices).
   - Behind each virtual edge of a cycle there are two paths that share only their ends, one of length at least 2. Simplicity of `H` is used in the right place.
   - Three virtual edges in one cycle give a 3-sun minor. This also holds if the cycle is a triangle.
   - The cutting procedure keeps at most two marked edges and gives each triangle an unmarked side. I checked the cases of 0, 1 and 2 marked edges, neighbouring or not.
   - The union is a triangle tree and is thin. Bonds with many virtual edges are handled.
4. *Part 2.* Glueing blocks at one vertex needs only equal traces, which is right in a II_1 factor.
5. *Part 1.* The passage from `R^ω` to matrices is right. The argument that a block with a `K_4` minor and without a `K_4'` minor is `K_4` is right.
6. *Examples and consequences.* Fans, ladders, the gem and the domino lie in triangulated polygons in which each triangle has a boundary side. On five vertices a `K_4'` minor is a subgraph, and the 3-sun has six vertices, so the consequence for five questions is right.

**Computed.** For all labelled graphs with 3 to 7 vertices I compared two lists: 2-connected graphs with neither a `K_4` nor a 3-sun minor, and 2-connected subgraphs of thin triangle trees with the same vertices. The lists are equal: 1, 9, 152, 3690 and 113802 graphs. For the same sizes, the 2-connected graphs with neither a `K_4'` nor a 3-sun minor are exactly these and `K_4`.

**Optional remarks**

- In Lemma 3, "This side lies in no other triangle" deserves its reason: two nodes that share two vertices share the ends of a virtual edge, and in a cycle of length at least 3 a real edge and a virtual edge never have the same ends. For the same reason a chord never coincides with another edge.
- Take a cycle, not a bond, as the root of the tree. Then "the virtual edge by which we enter" always makes sense.
- The computation suggests that Lemma 3 is an equivalence: thin triangle trees have no 3-sun minor. If so, the method cannot reach further without all three pair laws of a triangle.
- "Never better than a large finite amount" in the plain-words part means: not better by a margin. The best finite value may only be approached.

**Not checked.** The proof of the theorem of Gao, Yu and Zhi, the pages on cycles and on trees, and the literature search.

**Author's note.** After the review the reason why an unmarked side lies in no other triangle and the choice of a cycle as root were added to Lemma 3, and the wording of the plain-words part of the statement was corrected. Proof file as landed, sha256 `5413f05e81d2354086819589811ab53f50d154176dd57719c44f7d5b065e377f`.
