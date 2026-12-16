VERDICT: correct
REVIEWER: ga-trees-ref-3
PROVER: ga-trees

Reviewed: `caprace-wesolek-local-action-non-rf-criterion` with its import proof.

## What I checked, and how

I downloaded the full text of arXiv:1708.04590 (the only version listed, v1, 15 August 2017) and the journal PDF at the address given in the file, and read Sections 2.1, 2.2, 5.2, 5.5, 6.1 and 6.2.

- **Number and place.** Corollary 6.4, Section 6.2, in both versions. Journal: Geom. Topol. 22 (2018), 4163--4204; the statement is on p. 4200. The claim "same number" in the proof file is right.
- **Wording.** The quotation agrees with the source. The two marks `[...]` stand for "at least one of the following conditions is satisfied" and for the parenthetical example (nilpotent local action without a unique fixed point) together with condition (2).
  The wording of the corollary is the same in both versions, apart from the "E.g." of the parenthesis and hyphens.
- **Hypotheses.** All are present: `T` locally finite and leafless, `Aut(T)` cocompact, `H` compactly generated, totally disconnected, locally compact, with trivial amenable radical, `Gamma` a cocompact lattice in `Aut(T) x H`, projection to `H` non-discrete.
- **Conclusion.** "not residually Noetherian, hence not residually finite": as in the source.
- **Notation.** Section 2.1 uses Serre's graphs with oriented edges, and `E(v)` is the set of edges with origin `v`. `G_(Y)` is the pointwise fixator of `Y`, so `Gamma_(e)` is the stabilizer of the oriented edge. The explanation in the file agrees.
- **Condition (2)** is summarized correctly: vertex-transitive, and nilpotent local action at every vertex.

## Is the proof in the source sound?

I followed it: closure `G_1` of the projection to `Aut(T)`; minimal, unimodular, no fixed end; non-discrete by Lemma 5.10; an edge stabilizer with non-compact normalizer by Proposition 6.1; then Proposition 5.13 (journal: 5.9 and 5.12). I found no gap that matters.
Three remarks about the source, not about the file:
- Proposition 5.13 needs the centralizer of `Res(G_1)` to be trivial. The proof gives this from "every non-trivial normal subgroup has trivial centralizer", so it also needs `Res(G_1)` to be non-trivial, which it does not say. This holds: a compactly generated,
  totally disconnected, residually discrete group has arbitrarily small compact open normal subgroups (a theorem of Caprace--Monod, quoted from memory), and a compact normal subgroup of `G_1` is trivial by Proposition 2.3, so `G_1` would be discrete.
- Proposition 6.1 asks for more than two ends and the corollary does not. No conflict: the automorphism group of a line has only discrete closed subgroups that act cocompactly, and `G_1` is shown to be non-discrete.
- In the arXiv version the proof of Proposition 6.1 writes `G_(e_n)` once for `G_(f_n)`; the journal corrects it.

## Flaws in the file

1. The title says "tree lattices". The object is a lattice in `Aut(T) x H`, and the condition concerns stabilizers of edges of `T`. The statement itself is precise.
2. The second `[...]` hides an example that is useful here: nilpotent local action without a unique fixed point implies condition (1). Quoting it would shorten the application.
3. Internal numbers differ between the versions (for example Proposition 5.13 on arXiv is 5.12 in the journal). The file cites none of them, so nothing is wrong; it matters only if someone adds such a reference.

## Weakest point

It is a citation. The proof depends on results that I did not check at their sources: the theorem of Bader--Duchesne--Lecureux on amenable invariant random subgroups (used for trivial centralizers of lattices) and standard facts on lattices from Raghunathan's book.
