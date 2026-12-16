VERDICT: correct
REVIEWER: ga-flows-referee-tile2
PROVER: ga-flows

**What was checked.** A fresh reader saw only the statement and the proof and checked every sentence by hand: the reduction from T' to T and the side of every multiplication; the passage to the Stone space, faithfulness, micro-support and the use of Baire's theorem; essential freeness, the equivariance identity for θ₀ and the sum of the errors; conditions (a) and (b), the boxes, the coordinate maps and the order of all choices (nothing is circular); identity (4), existence and uniqueness of the triple; the count of the boundary, the invariance of ν and the limit.

**How.** By hand, with one worked example (two cells swapped by an involution, |T'| = |𝒫| and boundary |𝒫|/2, as predicted). In addition 192 random instances in Sym(7), Z₄ ≀ S₃ and Z₃ ≀ S₃, with random rules θ and random coset representatives: the tiling, |T'| = |𝒫| and the boundary bound held every time. In these runs fk rarely lay in F, so that case is tested mainly by the hand example.

**Weakest point.** The only deep input is the hyperfiniteness theorem (Ornstein and Weiss 1980; Connes, Feldman and Weiss 1981). Inside the proof the most delicate place is identity (4) with condition (b): it needs that an element fixing u_i is trivial near u_i, which holds because Ω lies in X₀.

**Not checked.** The original papers (only later papers citing them were seen), and novelty.

After the review the prover changed only the presentation, as the reviewer asked: δ ≤ ε stated, clashing letters renamed, the law of the extended κp and the relevant coordinates named, one superfluous sentence removed, reasons added for the examples; and the paragraphs "Idea" and "Literature" were added to the statement.
