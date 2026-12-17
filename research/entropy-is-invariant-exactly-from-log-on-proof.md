---
rg: 2
id: entropy-is-invariant-exactly-from-log-on-proof
kind: route
title: "Below log all Bernoulli shifts and odometers satisfy the condition of the quantitative Dye theorem; from log on the theorem of Kerr and Li applies"
target: entropy-is-invariant-exactly-from-log-on
requires: [quantitative-dye-theorem]
---

**Proof.** *1 implies 2.* Let `log t = O(φ(t))`, and let the orbit equivalence be `φ`-integrable, also with a constant. Then `log(1 + |α|)` and `log(1 + |β|)` are integrable. So the cocycles have finite Shannon entropy, and by D. Kerr and H. Li the entropy is preserved (see arXiv:2201.06662, Theorem 3.16 and Remark 3.23).

*2 implies 3*, since odometers have entropy 0 and Bernoulli shifts do not.

*3 implies 1.* Suppose that 1 fails. Then `liminf φ(t)/log t = 0`, and also `liminf φ(t)/t = 0`. By Parts B and D of `quantitative-dye-theorem` all transformations in the list satisfy condition (φ). The same is true for the function `t -> φ(3t)`. So any two of them are `φ`-integrably orbit equivalent, without a constant, and 3 fails. ∎
