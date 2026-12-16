---
rg: 2
id: thomason-model-structure-in-every-dimension
kind: claim
title: "In every dimension strict higher categories carry a model structure that describes spaces, as Thomason found for ordinary categories (OpenAI)"
---
**ESTABLISHED (literature import)** by `thomason-model-structure-in-every-dimension-via-openai`. The theorem is due to
OpenAI, [*Thomason Model Structures in Every Strict Higher Dimension*](https://github.com/openai/math/tree/main/preprints/Thomason-Model-Structures-in-Every-Strict-Higher-Dimension-September-25-2026), 25 September 2026.

**In plain words.** A category (objects and arrows) has a shape: draw the arrows as edges and fill in triangles. Up to deformation all shapes arise in this way. Thomason showed that one can do homotopy
theory entirely inside the world of categories. The same is now proved if there are also arrows between arrows, and so on, up to any level.

**Statement.** Let `1 <= n <= infinity`. The small strict globular `n`-categories have a proper combinatorial model structure in which a functor is a weak equivalence if its
Street nerve is a weak equivalence of simplicial sets, and a fibration if the twice extended nerve `Ex^2 N_n` of it is a Kan fibration. The functors
`c_n Sd^2` and `Ex^2 N_n` are a Quillen equivalence with simplicial sets. This is the conjecture of Ara and Maltsiniotis.

**History, as told in the paper.** The case `n = 1` is due to Thomason (with a correction by Cisinski), the case `n = 2` to Ara and Maltsiniotis (after an
earlier proposal by Worytkiewicz, Hess, Parent and Tonks, which had gaps; for the comparison with spaces they use a theorem of Chiche), who also
reduced the general case to two conditions and proved one of them. For another kind of higher category, the `n`-fold categories, Fiore and Paoli had such a
model structure for every `n`. Gagna had shown that the Street nerve gives an equivalence with homotopy types after inverting the weak
equivalences. So it was known that strict `n`-categories describe all homotopy types; new, from dimension three on, is the model structure itself.

**What it gives us.** No page here depends on it yet. It does not contradict what `grothendieck-homotopy-hypothesis` says about strict infinity-groupoids: there all cells
have inverses, here they need not.
