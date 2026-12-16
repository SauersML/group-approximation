---
rg: 2
id: switch-chain-mixes-in-polynomial-time
kind: claim
title: "Random switches of pairs of edges lead in polynomial time to a nearly uniform random graph with given degrees (OpenAI)"
---
**ESTABLISHED (literature import)** by `switch-chain-mixes-in-polynomial-time-via-openai`. The theorem is due to
OpenAI, [*Polynomial mixing of the switch chain for every graphical degree sequence*](https://github.com/openai/math/tree/main/preprints/Polynomial-Mixing-of-the-Switch-Chain-for-Every-Graphical-Degree-Sequence-September-25-2026), 25 September 2026.

**In plain words.** One wants a random network in which every member has a prescribed number of links, and all such networks are equally likely. A simple recipe: start with any one, take two links, exchange their ends unless this would double a link, and repeat. After enough steps the chances are nearly equal. This theorem says that the recipe works fast, for all prescribed numbers for which there is a network at all.

**Statement.** Let `n >= 4`, and let `d_1, ..., d_n` be the degrees of some simple graph on `n` labelled vertices. The chain on all simple graphs with these degrees stays where it is with probability `1/2`; otherwise it picks four vertices and an ordered pair of different perfect matchings on them, at random, and replaces the first matching by the second if this is possible. Then from
every start the distribution after `2 n^8` steps has distance at most `1/4` in total variation from the uniform distribution.

If there is more than one such graph, the spectral gap of the chain is at least `1/(24 n^2 B)`, where `B` is the number of four-element subsets of the vertices. There is also an algorithm that gives an exactly uniform graph in expected polynomial time.

**History, as told in the paper.** The conjecture goes back to Kannan, Tetali and Vempala, who treated regular bipartite graphs. It was known for regular graphs (Cooper, Dyer and Greenhill), under bounds on the degrees (Greenhill and Sfragara), for strongly stable degrees (Amanatidis and Kleer) and for all families of degrees that are stable in a certain sense (Erdos, Greenhill, Mezei, Miklos, Soltesz and Soukup). Fu, Qin and Wang proved the version for bipartite graphs; the new proof uses their method. Another algorithm, which gives nearly uniform graphs with given degrees in polynomial time, is in an earlier paper of OpenAI on perfect matchings (23 September 2026). The step from nearly uniform to exactly uniform follows Goebel, Liu, Manurangsi and Pappik.

**What it gives us.** No page here depends on it yet.

**Not said.** The version for directed graphs is not treated. The power `n^8` is not claimed to be the best.
