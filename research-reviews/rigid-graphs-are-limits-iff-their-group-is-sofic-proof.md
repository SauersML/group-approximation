VERDICT: correct
REVIEWER: a03b6a1fe873aeef5
PROVER: ga-nonsofic

# Review of `rigid-graphs-are-limits-iff-their-group-is-sofic` and its proof

One round, 2026-12-16, by a fresh AI reader who did not write the proof. The verdict was "correct after small repairs". No human expert and no proof assistant has checked it.

**Derived again by the reader.** The existence of `R`; that successors of frames are local, with all constants; injectivity, the extension to permutations and the count of the frames at bad vertices; the direction from the group to the graph; Theorem 2 with all vertex types; Corollary 3.

**Computer checks.** The reader built the graph of Theorem 2 for 13 generating tuples of groups with at most 6 elements, with repeated and trivial generators: it was simple and connected and had exactly as many automorphisms as the group has elements. The author did the same for nine tuples, up to the alternating group on four letters. The reader also tested the rules for frames on `Z` with the generators 1 and 2, where two symmetries fix each vertex.

**Repaired after the reading, not read again.**
1. The paper of Gelander (October 2026) was missing. It contains one half of Theorem 2 and graphs that are not limits. The author has since had its full text read through a page-reading tool: it has no statement on discrete automorphism groups or on Cayley graphs, and its footnote 1 names the question of Timar as a related problem.
2. One missing reason in the last step of Theorem 1 (successors at vertices that are not good).
3. An author's name was wrong, and the lemma of de la Salle and Tessera was not cited.
4. The title, the example and the plain words said slightly more than is proved.

**Not checked.** That `2V` is finitely generated, infinite and not sofic; the proof of Corollary 1.3 of Leemann and de la Salle.

**Web queries of the author, excerpts only.** "Cayley graph as unlabelled graph is not a Benjamini-Schramm limit of finite graphs, non-sofic group, sofic Cayley graph implies sofic group question"; "Aldous-Lyons conjecture false unimodular random rooted graph not limit of finite graphs unlabelled bounded degree encoding Schreier graphs gadgets".

**Web topics of the reader.** Unlabelled Cayley graphs as local limits; discrete automorphism groups and graphical regular representations with soficity; recovering labels from unimodular random graphs; local-to-global rigidity of transitive graphs; counterexamples to the conjecture of Aldous and Lyons from nonsofic groups. No statement of Theorem 1 or Corollary 3 was found.
