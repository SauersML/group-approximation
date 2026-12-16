---
rg: 2
id: primitive-ideal-spaces-are-exactly-dini-spaces-proof
kind: route
title: "Problem LXXI together with the known fact that separable C*-algebras have Dini spaces"
target: primitive-ideal-spaces-are-exactly-dini-spaces
requires:
  - stw99-problem-lxxi-dini-primitive-spectra
---
- **1 ⇒ 2** is `stw99-problem-lxxi-dini-primitive-spectra`, part (1).
- **2 ⇒ 3** is clear.
- **3 ⇒ 1** was known. Harnisch and Kirchberg ([arXiv:2401.05917](https://arxiv.org/abs/2401.05917), page 2) recall that for separable `A` the primitive ideal space is a second countable, locally quasi-compact T0 space and the image of the Polish space of pure states of `A` under a continuous open map, and that it is therefore sober.

The last step in detail, after footnote 125 of [arXiv:2506.10902](https://arxiv.org/abs/2506.10902). Let `Y` be a nonempty closed subset of the primitive ideal space that is not a union of two smaller closed sets. Then every nonempty open subset of `Y` is dense in `Y`. The preimage of `Y` among the pure states is closed, so it is Polish, and it is mapped onto `Y` by a continuous open map; so `Y` is a Baire space. Take the intersection of the nonempty members of a countable base of `Y`. It is dense, so it has a point, and every such point has closure `Y`. By T0 there is just one.
