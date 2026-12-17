# Second reading: hyperbolic groups embed undistortedly in finitely presented simple groups

*Second reading by an AI agent that had no part in the claim, 17 December 2026. No human expert has read the claim or this record. "First" and "priority" mean only that the searches listed here found no earlier answer.*

Claim: `hyperbolic-groups-undistortedly-embed-in-fp-simple-groups`. Date: 2026-12-17.

**Verdict.** Proof: yes, followed to the end. Priority: no earlier answer found.

## The question

M. C. B. Zaremsky, *A taste of twisted Brin–Thompson groups*, arXiv:2201.00711 (January 2022), asks in a
numbered question: "Do each of the following groups embed (quasi-isometrically?) into a finitely presented
simple group (even of type F_∞?)", and lists braid groups, mapping class groups, Out(F_n), CAT(0) groups and
hyperbolic groups. It adds: "To the best of our knowledge, this question is generally open". The first and the
latest arXiv version were both read.

The plain embedding for hyperbolic groups is a theorem of Belk, Bleak, Matucci and Zaremsky
(arXiv:2309.06224). The claim answers the quasi-isometric part for hyperbolic groups. The part in the last
bracket, a host of type F_∞, stays open.

## Steps that were followed

1. `G` is a retract of `G * Z`, so it is undistorted there, and `G * Z` is hyperbolic.
2. `G * Z` acts locally faithfully on its horofunction boundary. The cones are atoms, the edges of the free
   letter are bridges, and the Bass–Serre tree has trivial edge stabilizers. The elliptic case, the loxodromic
   case and the fact that disjoint atoms have disjoint shadows were gone through. A finite nontrivial `G` makes
   no trouble.
3. The label length on the topological full group is subadditive. It bounds word length there from below, so
   `G * Z` is undistorted in it.
4. `Γ`, the full group of `G * Z` on the boundary, is a full contracting rational similarity group, and it is
   finitely presented. The statement and the generating set were compared with the source.
5. `Γ` embeds in the twisted group `SV_Γ`, which is finitely presented and simple by the same source.
6. `Γ` is undistorted in `SV_Γ`. This is the quasi-retraction theorem of Belk and Zaremsky (arXiv:2001.04579),
   read at the source. The direct label argument on the claim's pages also holds.

## Not checked

- The inner proofs of arXiv:2309.06224. That paper was used as published; only its statements, definitions and
  hypotheses were compared.

## Search for earlier answers

- The sources of arXiv:2309.06224, arXiv:2503.21882 and arXiv:2201.00711 contain no statement about distortion
  of these embeddings.
- OpenAI's *Finite algebraic envelopes and the Boone–Higman conjecture* (23 September 2026,
  https://github.com/openai/math) proves the plain conjecture. Its full text has no statement about distortion
  or metrics.
- Quasi-isometric Higman embeddings, for example arXiv:2509.17841 and arXiv:math/9811107, go into finitely
  presented groups, not simple ones.
- Web searches on quasi-isometric and undistorted embeddings into finitely presented simple groups, on
  distortion in rational similarity groups and on metric forms of the Boone–Higman conjecture gave nothing else.
- First commit of this claim on the public main branch: 18 September 2026.

Links: https://arxiv.org/abs/2201.00711, https://arxiv.org/abs/2309.06224, https://arxiv.org/abs/2001.04579,
https://arxiv.org/abs/2306.16356, https://arxiv.org/abs/2503.21882
