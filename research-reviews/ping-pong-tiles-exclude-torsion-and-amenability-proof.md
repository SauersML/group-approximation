VERDICT: correct
REVIEWER: ga-flows-referee-tile11
PROVER: ga-flows

A fresh agent, which saw only the statements, the proofs and the sources named in them.

**What was checked.** Line by line, with the parts of the proof of `ping-pong-tile-lemma` that are used: unique parent, unique label, no cycles (also of length 1). Loops and parallel edges in the graph; existence of a strongly connected component that no edge leaves; that different words give different paths and different elements, also when the lengths differ; that the count for nonamenability is on the correct side.

**How.** By hand, and for the free group on a, b acting on its boundary with F = {1}, z_1 = aba, z_2 = bab: for all choices of κ and both start vertices, all 1,023 paths of length at most 9 end at different elements.

**Corrections asked for and made.** The sentence on the use of the lemma was false for empty F (example in ℤ, now on the page). One missing half-sentence: all pieces are nonempty. The last sentence of the claim now names what is used. The referee did not read the changed sentences again.

**Not checked.** The list of applications of the lemma.
