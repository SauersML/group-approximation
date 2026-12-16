---
rg: 2
id: self-similar-wreath-amalgams-are-fp
kind: claim
title: Gluing two wreath products of a contracting self-similar group C along C x C with the factors exchanged gives a finitely presented group, although C is never finitely presented
distinct_from:
  tree-amalgams-of-self-replicating-groups: that treats the amalgam for an arbitrary self-replicating group of tree automorphisms, with its normal subgroups; this has the family in which the self-similar group is perfect, not necessarily acting faithfully, with torsion-freeness and the compression pair.
  sofic-group-with-a-perfect-compression-pair: that has the compression pair for one amalgam; this has the construction in general, with finite presentation, torsion and simplicity.
  grigorchuk-hnn-extension-is-fp-amenable-non-ea: that is the classical example of the same effect for an HNN extension, where the stable letter applies the recursion; here the exchange of the two edge factors applies it.
---

**Data.** A group `Q` acts transitively on a finite set `X_+` with a point `*`. Put `X = X_+ - {*}` and `L = Stab_Q(*)`. `P` is a subgroup of `L` such that

- (D1) `P` and `Q` are finitely presented, `P` is perfect and nontrivial, and `P` is transitive on `X`;
- (D2) there are `a != b` in `X` and `r in P` with `r(b) = b` and `r(a) != a`;
- (D3) `Q` is the normal closure of `P` in `Q`.

The example with the smallest `Q` is `Q = Alt(6)`, `P = L = Alt(5)`: by (D2) `|X| >= 3`, so the perfect group `P` acts nontrivially on `X`; hence `|P| >= 60`, `|X| >= 5` and `|Q| >= 6 * 60`.

**Construction.** Let `P'` be a second copy of `P`, with `p' in P'` the copy of `p in P`, and `F = P * P'`. For a group `K` and `x in X`, `k^(x)` is the element of `K^X` that is `k` at `x` and `1` elsewhere. Let

    phi : F -> F wr_X P = F^X x| P,      phi(p) = p,      phi(p') = (p')^(a) p^(b).

Let `K_0 = 1`, `K_(n+1) = phi^-1(K_n^X)`, `K` the union of the `K_n`, and `C = F/K`. Then `phi` induces an isomorphism `psi : C -> C wr_X P`. Let `W = C wr_(X_+) Q`, and

    theta : C -> W,  theta(c) = psi(c) in C^X x| P <= W,        kappa : C -> W,  kappa(c) = c^(*).

The images commute and meet trivially. Let `N = W_1 *_(C x C) W_2` for two copies of `W`, where `(c,d)` goes to `theta(c) kappa(d)` in `W_1` and to `kappa(c) theta(d)` in `W_2`.

**Theorem.**

1. `psi` is an isomorphism, `C` is finitely generated and perfect, `P` embeds in `C`, and `C` is not finitely presented. If `Q` is finite, `W` is not finitely presented.
2. **`N` is finitely presented.** An explicit finite presentation is in the proof.
3. If `Q` is torsion-free, so are `C` and `N`. (An example: `torsion-free-fp-sofic-perfect-compression-pair`.)
4. `(N, C)`, with `C` the first factor of `C x C`, is a perfect compression pair in the sense of `sofic-group-with-a-perfect-compression-pair`.
5. For `Q = Alt(X_+)` and `P = Alt(X)`, `|X| >= 5`, the group `N` is infinite and simple, and acts faithfully on its Bass--Serre tree, which is regular of degree `|X| + 1`.

**Why it is finitely presented.** Give both vertex groups the free product `F` in place of `C`, so that they are finitely presented, and impose the identification of the edge groups on generators only. In one vertex group an element
`f` is a coordinate, in the other it is `phi(f)`, a product of coordinates of half the length. So a relation of `C` is pushed back and forth between the two vertex groups until it is trivial. All relations of `C` follow from the finitely many
gluing relations.

**A warning about a lemma.** "If `A *_E B` is finitely presented and `E` is finitely generated, then `A` and `B` are finitely presented" is false. It is true when `E` is finitely presented. Items 1 and 2 with `Q` finite are counterexamples. A small one: let `C_0` be the kernel of a map of `B = F_2 x F_2` onto `Z` that is nontrivial on both factors; it is finitely generated and
not finitely presented (Stallings, Bieri), and `(C_0 x Z/2) *_(C_0) B = < B, t | t^2, [t, c_i] >`, with `c_i` generating `C_0`, is finitely presented. For HNN extensions the failure is classical (`grigorchuk-hnn-extension-is-fp-amenable-non-ea`). A theorem of
Nekrashevych shows the same effect: the group `V_G` of a contracting group `G` is finitely presented (arXiv:1312.5654, Theorem 5.9; read from a search extract).
