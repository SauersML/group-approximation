---
rg: 2
id: independent-sets-in-three-colorable-graphs-are-hard
kind: claim
title: "In a graph that can be coloured with three colours it is NP-hard to find an independent set of any fixed positive density (OpenAI)"
---
**ESTABLISHED (literature import)** by `independent-sets-in-3-colorable-graphs-hard-via-openai`. The theorem is due to
OpenAI, [*Hardness of finding large independent sets in three-colorable graphs*](https://github.com/openai/math/tree/main/preprints/Hardness-of-finding-large-independent-sets-in-three-colorable-graphs-September-24-2026), 24 September 2026.

**In plain words.** Some members of a club do not get on with each other. If the club can be split into three groups with no quarrel inside a group, then a third of the members,
no two of them at odds, can be invited. But finding even a tiny fixed share of the members with no two at odds is as hard as any problem in NP, although one is
told that such a split exists.

**Statement.** For every fixed `d` with `0 < d < 1/3` there is a polynomial-time algorithm that turns a Boolean formula (3-CNF) into a graph such that
1. if the formula can be satisfied, the graph can be coloured with three colours;
2. if not, every independent set of the graph has fewer than `d` times the number of all vertices.

So for all fixed `3 <= k <= c` it is NP-hard to tell graphs with a `k`-colouring from graphs without a `c`-colouring.

**History, as told in the paper.** The consequence on colouring was known: it follows from the 4-to-1 games theorem with perfect completeness of Fei, Minzer and Wang, with earlier reductions of Guruswami and Sandeep
and of Krokhin, Oprsal, Wrochna and Zivny. Before that, five colours were the record for three-colourable graphs (Barto, Bulin, Krokhin and Oprsal), and four before (Khanna, Linial and
Safra). New is that the graph is three-colourable as a whole and has, in the other case, not even an independent set of small positive density.
If only almost all vertices can be coloured with three colours, hardness was known: Dinur, Khot, Perkins and Safra for independent sets of density `1/9`, and Hecht, Minzer and
Safra, with randomized reductions, for colourings with any fixed number of colours. The theorem itself, with the whole graph three-colourable, was known before only under hypotheses on games (Dinur, Mossel and Regev; Braverman, Khot,
Lifshitz and Minzer). With eight colours promised instead of three it is a theorem of Fei, Minzer and Wang.

**What it gives us.** No page here depends on it yet.

**Not said.** The number of colours is fixed. Algorithms that use a small power of the number of vertices as colours exist and are not touched.
