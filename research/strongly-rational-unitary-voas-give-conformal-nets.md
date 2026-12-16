---
rg: 2
id: strongly-rational-unitary-voas-give-conformal-nets
kind: claim
title: "Every simple unitary strongly rational vertex operator algebra gives a completely rational conformal net with the same representation theory (OpenAI)"
---
**ESTABLISHED (literature import)** by `strongly-rational-unitary-voas-conformal-nets-via-openai`. The theorem is due to
OpenAI, [*Strongly rational unitary vertex operator algebras and conformal nets*](https://github.com/openai/math/tree/main/preprints/Strongly-rational-unitary-vertex-operator-algebras-and-conformal-nets-September-25-2026), 25 September 2026.

**In plain words.** There are two languages for conformal field theory on a circle: algebra (vertex operator algebras) and
families of von Neumann algebras, one for each arc (conformal nets). For the well-behaved unitary theories the first now
translates completely into the second, including all representations and how they are multiplied and braided.

**Statement.** Let `V` be a simple unitary strongly rational vertex operator algebra over the complex numbers. (Strongly rational:
of CFT type, isomorphic to its contragredient, rational, and `C_2`-cofinite.) Then:
1. `V` has polynomial energy bounds and is strongly local in the sense of Carpi, Kawahigashi, Longo and Weiner, so the smeared
   fields generate an irreducible conformal net `A_V`;
2. `V` is completely unitary: every simple module is unitarizable, and the canonical invariant forms on the fusion products are
   positive definite;
3. every unitary module of finite length integrates to a representation of the net;
4. `A_V` is completely rational (split, strongly additive, finite `mu`-index);
5. the functor of Carpi, Weiner and Xu is a braided unitary tensor equivalence from the modules of `V` of finite length to the representations of
   `A_V` of finite index.

**History, as told in the paper.** Carpi, Kawahigashi, Longo and Weiner conjectured strong locality for every simple unitary
vertex operator algebra. Part 1 proves this for the strongly rational ones. For several
families all of this was known before by work of Gui and others, among them affine algebras at positive integral level and even lattice algebras,
and Gui's comparison of the two tensor structures is used in the proof.

**What it gives us.** No page here depends on it yet. It is a source of conformal nets with finitely many irreducible
representations: the fusion rules of `V` are found by algebra and hold for the net. This is about representations of the whole family
of von Neumann algebras, not of a single one.

**Not said.** Without the finiteness hypotheses strong locality is not settled here. It is not claimed that every completely
rational net comes from a vertex operator algebra.
