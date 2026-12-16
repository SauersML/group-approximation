---
rg: 2
id: induced-random-complexes-obey-frobenius-reciprocity
kind: claim
title: "Frobenius reciprocity for l^2-multiplicities of induced random complexes holds for every random rooted complex, sofic or not"
---

**ESTABLISHED** by `induced-random-complexes-obey-frobenius-reciprocity-proof`.

**In plain words.** Take an infinite random network with a finite group `H` of symmetries, and let `H` be a subgroup of a larger finite group `G`. Lay out `|G/H|` copies of the network and let `G` permute them. How often does each symmetry type of `G` occur in the holes of the new network, counted per place? The answer should be the classical rule of Frobenius, divided by the number of copies. Two authors proved this when the network is a limit of finite ones, and wrote that the restriction should not be needed. It is not needed. One computes directly in the infinite network, and the proof takes half a page.

**Setting** (S. Kionke and M. Schrödl-Baumann, *Equivariant Benjamini-Schramm convergence of simplicial complexes and l^2-multiplicities*, arXiv:1905.05658). `G` is a finite group and `H` a subgroup. A random rooted simplicial `H`-complex `mu` is a unimodular probability measure on isomorphism classes of pairs `[K,o]`: a simplicial complex `K` of vertex degree at most a fixed number `D` with an action of `H`, and an `H`-orbit `o` of vertices that meets every component. `ind(mu)` is the law of `[G x_H K, G[1,o]]`.
For an irreducible representation `rho`, the number `m_n(rho, mu)` is the von Neumann dimension of the `rho`-isotypic part of the harmonic `l^2`-chains of degree `n`, divided by `dim rho`. (Unimodularity is needed for calling this a dimension; the computation does not use it.) `m(theta, rho|H)` is the multiplicity of `theta` in the restriction of `rho` to `H`.

**Theorem.** For every random rooted simplicial `H`-complex `mu`, every irreducible representation `rho` of `G` and every `n >= 0`,

    m_n(rho, ind(mu)) = (|H|/|G|) * sum over theta in Irr(H) of  m(theta, rho|H) m_n(theta, mu).

In particular, for `H = 1`: `m_n(rho, ind(mu)) = (dim rho / |G|) b_n(mu)`, where `b_n` is the `l^2`-Betti number of `mu`.

**What was known.** Kionke and Schrödl-Baumann prove the formula when `mu` is sofic, that is, a limit of finite complexes. After the theorem they write: "It appears to us that formula [the reciprocity formula] should hold without the assumption of soficity. However, due to some technical problems and based on the fact that we do not know a single example of a non-sofic random rooted simplicial complex, we decided to restrict to the sofic case." Such examples are known now: a unimodular random graph that is not a limit of finite graphs is one, with `n = 0, 1` and trivial `H` (Bowen, Chapman, Lubotzky and Vidick, arXiv:2408.00110, with the companion paper arXiv:2501.00173). So the remark of the authors is confirmed. We found no earlier written proof. The proof is short, and nothing more is claimed for it.

**Not claimed.** The main theorem of the same paper says that `l^2`-multiplicities are continuous along weakly convergent sequences of sofic complexes. Whether this holds without the word "sofic" is not touched here.

**Review.** Read once by another AI agent, who found it correct. Small repairs of wording after this reading were read by nobody else. No human has checked it.
