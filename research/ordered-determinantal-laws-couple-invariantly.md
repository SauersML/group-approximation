---
rg: 2
id: ordered-determinantal-laws-couple-invariantly
kind: claim
title: "Ordered invariant determinantal measures have an invariant monotone coupling, over every countable group and on every connected locally finite graph"
---

**ESTABLISHED** by `ordered-determinantal-laws-couple-invariantly-proof`.

**In plain words.** The wired spanning forest of an infinite network is "smaller" than the free one: each can be drawn at random so that the first lies inside the second. Can this be done in a way that treats all places alike? For networks that are limits of finite ones the answer was yes, because one can copy a drawing from the finite networks. Since 2026 we know
groups whose networks, with labelled links, are not such limits. The answer is still yes. The proof never looks for finite models. It moves from the small forest to the large one in many tiny steps; each step changes a few far apart spots, and at each spot only finitely many places change.

**Setting.** `W` is a countable set and `G` is a group acting on `W` such that the stabilizer of each point has only finite orbits on `W`. Examples: a countable group acting on itself, or on the edges of a Cayley graph; the full automorphism group of any connected locally finite graph, acting on vertices or on edges. The graph need not be unimodular, and there may be infinitely many orbits.
More generally signs are allowed: `s(g,w) = 1` or `-1` such that `pi(g) delta_w = s(g,w) delta_(gw)` is a representation on `l^2(W)`, where `delta_w` is the unit vector at `w`.

For an operator `Q` with `0 <= Q <= 1` on `l^2(W)` let `P^Q` be the determinantal measure on subsets of `W`: a random set `S` with `P(A subset S) = det(Q|_A)` for every finite `A`. If `Q` commutes with all `pi(g)`, then `P^Q` is `G`-invariant.

**Theorem.** Let `0 <= Q_1 <= Q_2 <= 1` commute with all `pi(g)`. Then there is a `G`-invariant probability measure on pairs `(A, B)` of subsets of `W` such that `A` has law `P^(Q_1)`, `B` has law `P^(Q_2)`, and `A` is contained in `B` almost surely.

**Corollary (spanning forests).** Let `X` be a connected locally finite infinite graph. The wired and the free uniform spanning forest of `X` have a coupling that is invariant under all automorphisms of `X` and in which the wired forest is contained in the free one. In particular this holds for every Cayley graph of every finitely generated group.

**What was known.** Russell Lyons and Andreas Thom, *Invariant coupling of determinantal measures on sofic groups*, arXiv:1402.0969, prove the theorem for sofic groups acting on themselves or on the edges of a Cayley graph (`G` is the group), and for sofic unimodular networks. They write that for vertex-transitive graphs they "are able to treat only the sofic ones (again), which, in particular, excludes all non-unimodular
transitive graphs". Before that L. Bowen (arXiv:math/0301291) had the spanning forests for residually amenable groups. P. Mester (arXiv:1011.2283) shows that some assumption on the measures is needed: there are invariant random subgraphs of a Cayley graph with a monotone coupling but without an invariant one.
OpenAI (*The free uniform spanning forest is a factor of IID*, September 2026, `free-uniform-spanning-forest-is-factor-of-iid`) shows that invariant determinantal measures on every countable group are factors of independent random variables. That gives invariant couplings, but not monotone ones. We found no earlier answer beyond the sofic case.

**Not claimed.** We do not know whether the monotone coupling can be chosen as a factor of independent random variables. Unimodular random networks are treated in `ordered-determinantal-laws-couple-on-random-networks`.
