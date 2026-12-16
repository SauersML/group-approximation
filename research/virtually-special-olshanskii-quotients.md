---
rg: 2
id: virtually-special-olshanskii-quotients
kind: claim
title: "Ol'shanskii's quotient theorem holds for virtually special hyperbolic groups, torsion allowed; any two non-elementary virtually special hyperbolic groups have a common one as quotient"
distinct_from:
  common-quotients-of-cubulated-hyperbolic-groups: "that claim is for torsion-free groups only; here torsion is allowed"
---

For a non-elementary subgroup `H` of a hyperbolic group `G` let `E_G(H)` be the largest finite subgroup of `G` that is normalised by `H`. A hyperbolic group is *virtually special* if a finite-index subgroup is the fundamental group of a compact special cube complex; equivalently (Agol; Bergeron–Wise) if it acts properly and cocompactly on a CAT(0) cube complex.

**Theorem.** (a) Let `G` be a non-elementary virtually special hyperbolic group, `k ≥ 1`, `H_1,...,H_k` non-elementary subgroups with `E_G(H_i) = {1}` for all `i`, and `Q ⊂ G` finite. Then there is an epimorphism `φ: G -> Ḡ` such that

1. `Ḡ` is a non-elementary virtually special hyperbolic group and `E_Ḡ(Ḡ) = {1}`;
2. `φ(H_i) = Ḡ` for all `i`;
3. `φ` is injective on `Q`, and `C_Ḡ(φ(a)) = φ(C_G(a))` for `a ∈ Q`;
4. the kernel of `φ` is torsion-free, and `φ` induces a bijection between the conjugacy classes of elements of finite order.

(b) Any finitely many non-elementary virtually special hyperbolic groups have a common non-elementary virtually special hyperbolic quotient.

**What this answers.** P.-E. Caprace, *Finite and infinite quotients of discrete and indiscrete groups*, arXiv:1709.05949, Problem 5.19: "(ii) Is it true that any two non-elementary virtually special hyperbolic groups have a common non-elementary virtually special quotient? (iii) More generally, is Olshanskii's Theorem 5.7 valid in the virtually special framework, i.e. can one find a quotient group `G̃` with the extra property of being virtually special if the initial
group `G` is assumed virtually special?" Both answers are yes. For the first question of part (i) see `virtually-special-groups-residually-finite-simple`.

**Earlier work.** Without the word "special" this is Ol'shanskii's theorem (1993, 2000), in the form of Minasyan (arXiv:math/0406126, Theorem 1). The tools are the cubical small cancellation theory of Wise in the form of Futer–Wise (arXiv:2106.04497) and Jankiewicz–Wise (arXiv:2111.03948). Futer and Wise ask (Problem 7.6) to generalise their theorem on random quotients to groups with torsion; they name as the main difficulty that cubical small cancellation theory was not described for groups with torsion, and suggest either to develop such a theory, or to use another filling theory to embed the relators in the universal cover of the quotient and then to apply their criterion there. The proof here is close to the second suggestion: Ol'shanskii's theory gives hyperbolicity and a torsion-free kernel, and the criterion is applied to the universal cover. Random quotients are not treated. Related: Arenas, *A cubical Rips construction* (arXiv:2202.01048), for compact special cube complexes;
Martin–Steenbock (arXiv:1409.3678) and Oregón-Reyes (arXiv:2003.12702), for `C'(1/6)` quotients of free products, with torsion. We found no earlier answer to the questions (search of 2026-12-16).
