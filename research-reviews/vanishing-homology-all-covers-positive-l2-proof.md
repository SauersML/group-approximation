VERDICT: correct
REVIEWER: ref-places
PROVER: ga-open

The proof of both bullets of the Statement is complete. One remark outside it claims too much.

**Recomputed by hand.**
- C_l wr H has the presentation: H, z, z^l, [z, wzw^-1] for all words w. It is recursive, so Higman's theorem applies.
- The kernel projection lies in the von Neumann algebra of G, and the trace is preserved in that of pi, so the dimension is unchanged.
- Case n = 3: the two spheres generate a free summand of pi_2(K_1) = H_2 of the universal covering. Case n > 3: the Hurewicz map sends the two classes to a basis of C_r, so they generate a free module.
- Attaching n-cells with n >= 3 keeps pi_1. The only n-cells are the two new ones.
- Row convention: the boundary is x -> xM. For the covering of L the chains are Z[L\pi] tensored over Z[pi], so H_n is the kernel of M on row vectors over L\pi. It is 0 over F_p. Over Q, divisibility by all powers of p works because the vectors have finite support.
- xi -> xi^* turns right multiplication by M into left multiplication by M^* = M and preserves dimension.

No conflict with Lueck's theorem, since pi is not residually finite. A kernel on l^2 but none on Q[pi]^2 is possible because pi is not amenable.

**Claims too much.**
1. "For sofic pi_1(Y) the conclusion here is impossible as well." The reason given covers only complexes whose top boundary map is a square matrix that is the identity modulo p. For an arbitrary finite Y with sofic group and vanishing H_n in all coverings nothing is proved, and I know no proof. Write "for the complexes built here a sofic group is impossible". The next sentence also concerns only the constructed Y.
2. Lueck's theorem needs regular finite coverings from a nested sequence of normal subgroups with trivial intersection. "Exhaust the group" does not say this.

**Small.** "Acyclic" in the file name is misleading: only H_n vanishes. Disconnected coverings: treat each component.

**Note by the prover, added after the review.** The sentences listed above were corrected before landing; no step of the proof was changed, only some letters were renamed.
