---
rg: 2
id: big-groups-no-hyperlinear-maps-from-2v-proof
kind: route
title: 2V is countable, infinite and simple, and its tracial collapse excludes hyperlinearity
target: big-groups-no-hyperlinear-maps-from-2v
requires:
  - brin-2v-tracial-collapse
  - simple-nonhyperlinear-group-closes-big-groups
---

Brin's group `2V` is countably infinite (Lemma 2.1), finitely generated (Proposition 6.2) and simple (Theorem 1), by M. G. Brin, *Higher dimensional Thompson groups*, Geom. Dedicata 108 (2004), 163--192, https://arxiv.org/abs/math/0406046. It is finitely presented by M. G. Brin, *Presentations of higher dimensional Thompson groups*, https://arxiv.org/abs/math/0501082.

It is not hyperlinear. Suppose it were. Then there is an injective homomorphism `f` from `2V` to the unitary group of a tracial ultraproduct of matrix algebras `M_(d_i)`. Lift the images of the finitely many generators in the finite presentation of `brin-2v-tracial-collapse` to unitaries `U_s(i)`. For each of the finitely many relators `w` the normalized Hilbert--Schmidt distance of `w(U(i))` from the identity tends to 0 along the ultrafilter. By `brin-2v-tracial-collapse` the largest distance of a generator `U_s(i)` from the identity is at most a constant, independent of `i` and `d_i`, times the largest of these relator distances. So it tends to 0, and `f` is trivial. This contradicts injectivity. The same argument works for the other usual definitions: for a sequence of approximate homomorphisms in the normalized Hilbert--Schmidt norm use a limit along the sequence, and an ultrapower of the hyperfinite II_1 factor embeds in a tracial ultraproduct of matrix algebras.

Now apply `simple-nonhyperlinear-group-closes-big-groups` with `H = 2V`. QED
