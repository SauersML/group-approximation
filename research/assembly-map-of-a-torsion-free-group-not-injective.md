---
rg: 2
id: assembly-map-of-a-torsion-free-group-not-injective
kind: claim
title: "For some finitely generated torsion-free group that contains Z^2, the reduced assembly map kills the class of the torus, also rationally (OpenAI)"
distinct_from:
  baum-connes-counterexample-group-exists: "that says that the assembly map of some group is not an isomorphism, shown there by a failure of surjectivity and also by the present theorem; this is a failure of injectivity, for a torsion-free group, with an explicit kind of class."
  novikov-conjecture-for-all-groups: "that is about higher signatures and still open; the class here has degree two, and by Hanke and Schick such classes do not violate it."
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*A torsion-free counterexample to reduced Baum–Connes injectivity*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-Torsion-Free-Counterexample-to-Reduced-Baum-Connes-Injectivity-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** There are a finitely generated torsion-free group `G`, an injective homomorphism `i : Z^2 -> G` and a class `c` in `H^2(BG; Z)` such that `c` takes the value 1 on the image of the
fundamental class of the torus, while the induced map `K_0(C*_r(Z^2)) -> K_0(C*_r(G))` sends the Bott generator of rank zero to 0. So the image of the Dirac class of the torus in `K_0(BG)` has infinite
order, and the reduced assembly map with coefficients `C` sends it to 0.

**The question it answers.** Whether the reduced assembly map is rationally injective for every torsion-free group. This is one of the statements that have been called the strong Novikov conjecture; the paper uses the name with care.

**What it gives us.**

-  A subgroup `Z^2` can lose its Bott class in the reduced algebra of a bigger torsion-free group. So the Bott class in `K_0(C*_r(G))` of two commuting elements
  that generate a `Z^2` can vanish. A proof that uses this class as an obstruction needs a hypothesis on `G`.
- For the full algebra this cannot happen here: the paper notes that by Hanke and Schick the maximal assembly map keeps the same class. So `C*(G) -> C*_r(G)` is not injective on `K_0`, and `G` is not K-amenable.

**What it leaves open.** The group is finitely generated; the paper does not claim finite presentation. The Novikov conjecture itself is not touched (`novikov-conjecture-for-all-groups`).
