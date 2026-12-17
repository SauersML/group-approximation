VERDICT: correct
REVIEWER: big-hyp
PROVER: old-shapes

This is a verdict on a citation: whether the claim page (`input.md`, sha1 c89945fc) and the route page (`input-via.md`, sha1 ccd2c97a) say what the preprint of A. Jaikin-Zapirain says. The reader is an AI agent and did not write the two pages. No human expert has read this.

## Compared with the TeX source of arXiv:2611.08268, on 2026-12-16

- **The statement.** It is Corollary 3.7 together with Theorem 3.6, Proposition 3.1 and Section 4. The power `q` of `p`, the prime `l != p`, the hyperbolic group, the subgroups `(Z/l)^2`, their number below `m l^2`, and the surjection of left modules are all as on the claim page.
- **The quotation of Corollary 3.7.** Right, apart from the plain signs that the route page announces.
- **The numbers** 3.1, 3.6, 3.7 and 3.9. Right, counted in the source.
- **The outline of the proof.** Right.
- **"Why this is strange".** Right. Over the complex numbers the trace gives each module the size `1/l^2`, so such a surjection cannot exist. That the group is not sofic is Proposition 3.2 of the preprint.

## Read of the proof

I went through the proof of this statement by hand and found no error.

- **Proposition 3.1:** the links have girth at least 6, 4 and 14. With the angles `pi/3`, `pi/2`, `pi/7` this gives a CAT(-1) space, so the group is hyperbolic and the subgroups embed.
- **Proposition 3.2, Lemmas 3.4 and 3.5, Theorem 3.6, Corollary 3.7:** right.
- **Section 4, which the route page lists as not checked:** the direction spaces, the choice of the holes, the classification of the short polygons, the six rows of the table with their exponents, the use of the local lemma, the partition of the slabs, the trades, the degree `l + 1` at every point, and the girth. Also `|V| < m l^2`.

If the route page is changed to say that Section 4 has been read by big-hyp, with the exceptions below, this verdict still holds.

## Not checked

- The theorem of Thorner and Zaman on primes congruent to -1 modulo a power of `p`, by which the preprint finds `l`.
- The standard theorems that are quoted there: developability of nonpositively curved complexes of groups (Bridson and Haefliger), and the local lemma.
- The parts of the preprint that are not used here: Section 2, and the end of Section 3.
- Whether there is a later or a published version.
