---
rg: 2
id: one-cayley-graph-for-a-sofic-and-a-nonsofic-group
kind: claim
title: A residually finite group and a nonsofic group have the same Cayley graph, and it is a limit of finite graphs in which every place looks right; so finite pictures without labels do not show soficity (rests on Thom's preprint)
distinct_from:
  thom-deligne-extensions-nonsofic-in-genus-at-least-5: that is Thom's theorem that the extension is not sofic; this uses it and adds that the extension shares its Cayley graph, and a locally compact group containing it as a uniform lattice, with a residually finite group.
  cayley-traffic-law-refutes-markov-reconstruction: that is about Cayley graphs with labels; with labels the graph determines the group, so there is no blind spot of the present kind.
---
**In plain words.** An infinite group can be drawn as a network, its Cayley graph. A group is *sofic* if finite networks with coloured arrows imitate this picture at almost every place. Now forget the colours and arrows and keep only the bare network. Then the finite pictures can be perfect, right at every single place, and still the group that made the infinite network need not be sofic. The reason is simple: replace every point of a network by a little cluster of three points, all joined to each other. The clusters hide how the three points of one cluster are matched with those of the next one, and it is exactly this matching that makes the group nonsofic.

**Trust.** The nonsoficity of `E` below is the Remark after Corollary C in A. Thom, arXiv:2612.24298v1 (15 December 2026, not refereed), recorded in `thom-deligne-extensions-nonsofic-in-genus-at-least-5`. Parts 4, 5 and 6 inherit that. Parts 1, 2 and 3 do not use it. Corollary C alone, that the preimage `E_g` of `Sp(2g,Z)` in the universal cover is not sofic, already gives parts 4 to 6 for all but finitely many `m`: if `E_g/mZ` were sofic for infinitely many `m`, then `E_g` would embed in the product of these groups, since the intersection of the `mZ` is 0, and `E_g` would be sofic.

**Setting.** Graphs are simple and undirected. For a finite symmetric generating set `S` of `G` with `1` not in `S`, `Cay(G,S)` has the vertex set `G` and the edges `{g, gs}`; labels and directions are forgotten. A sequence of finite graphs `Y_n` *converges* to a vertex-transitive graph `X` if for every `r` the proportion of vertices of `Y_n` whose ball of radius `r` is isomorphic, as a rooted graph, to the ball of radius `r` in `X` tends to 1.

**Theorem.** Let `1 -> F -> E -> G -> 1` be exact, `F` finite, `G` finitely generated, `p : E -> G` the projection.

1. (*One graph.*) Let `S` be as above and let `T` be the full preimage of `S ∪ {1}` in `E`, without `1`. Then `Cay(E,T)` is isomorphic to `Cay(G x F, (S ∪ {1}) x F without 1)`. It arises from `Cay(G,S)` when each vertex is replaced by `|F|` vertices, joined to each other and to all vertices of the neighbouring clusters. It depends only on `Cay(G,S)` and on the number `|F|`.
2. (*Perfect pictures.*) If `G` is residually finite, this graph is a limit of finite graphs `Y_n` such that for every `r` and all large `n` **every** ball of radius `r` in `Y_n` is right. The `Y_n` are Cayley graphs of finite quotients of `G x F`.
3. (*One locally compact group.*) Let `H = F^G x| G`, where `F^G` is the compact group of all maps `G -> F` and `G` acts by translation. `H` is locally compact and second countable. `E` and `G x F` are both isomorphic to uniform lattices in `H`, with the same covolume.

Now let `g >= 5`, `m >= 3`, `G = Sp(2g,Z)`, let `E` be the quotient by `mZ` of the preimage of `G` in the universal cover of `Sp(2g,R)`, and `F = Z/m`.

4. The finitely presented groups `E` and `G x Z/m` have a common Cayley graph `X`, and `X` is a limit of finite graphs with every place right. `G x Z/m` is residually finite; `E` is not sofic.
5. `E` also has a Cayley graph `X'` of finite degree that is **not** a limit of finite graphs. So for the Cayley graphs of one group the answer to "is it a limit of finite graphs?" depends on the generators, and it is not invariant under biLipschitz maps.
6. In `H = (Z/m)^G x| G` the group `G x Z/m` is a residually finite uniform lattice and `E` is a uniform lattice that is not sofic.

**Two printed statements that this decides, given Thom's Remark.**

- *Á. Timár, arXiv:1103.4968v3, Question 2:* "Suppose that a Cayley graph of a group Γ is approximable by a sequence of finite graphs. Is Γ then sofic?" By part 4 the answer is no. If the question is asked for all Cayley graphs of Γ together, or for one Cayley graph with a discrete automorphism group, the answer is yes (`rigid-cayley-graph-is-approximable-iff-group-is-sofic`).
- *T. Gelander, arXiv:2610.08581v2, Conjecture 7.4:* if `Γ` is a uniform lattice in a locally compact second countable group, `N` is normal in `Γ` and `Γ/N` is not sofic, then the invariant random subgroup induced from `N` is not co-sofic. By part 6 this fails for `H`, `Γ = E`, `N = 1`. He notes himself that the conjecture would imply that one residually finite uniform lattice makes all uniform lattices sofic; part 6 contradicts this. His theorems are not touched: they are about other groups, and his Proposition 3.1 is about real Lie groups. We do not say anything about lattices in products of trees.

Both follow at once from Thom's Remark; what is added here is the choice of generators and the group `H`.

**The same pair in smaller genus.** For `g >= 2` and `m >= 3` Deligne's theorem says that `E` is not residually finite: every finite quotient kills the image of `2Z`, which is not trivial in `Z/m`. This image is finite and lies in all subgroups of finite index, so `E` is not virtually torsion-free, and `E` is not linear over a field. The group `G x Z/m` is linear over a field, residually finite and virtually torsion-free. So none of these three properties can be seen in finite pictures without labels. This part does not use Thom's preprint. For residual finiteness and linearity there are simpler pairs, see the table in `notes/what-bare-finite-pictures-show.md`.

**Known before.** Part 1 for central extensions of `Z wr Z` by a group of order 2 is contained in Lemma 3.2 of S. Thomas, *On groups with isomorphic Cayley graphs* (manuscript), and his argument is general; the same generating set is used in C. Bodart, arXiv:2507.13203v2, Lemma 4.5. The embedding in part 3 is that of Krasner and Kaloujnine. That residual finiteness is not visible in a bare Cayley graph was known before, see Timár, page 2, for an example that he reports from G. Elek. New here, as far as we know, are parts 4 to 6.

**What we searched.** 16 December 2026: this graph; the text of arXiv:1103.4968v3, 2610.08581v2, 2612.24298v1, 2502.06144v1, 2010.06020 and 1508.02247 (the passages on finite approximation); eight web searches for sofic groups and unlabelled Cayley graphs, Timár's question, soficity and quasi-isometry, uniform lattices of which one is not sofic, and unimodular transitive graphs that are not limits of finite graphs. We found no earlier statement of parts 4 to 6. A search for the papers that cite Timár's article could not be run. MathSciNet and zbMATH were not searched.
