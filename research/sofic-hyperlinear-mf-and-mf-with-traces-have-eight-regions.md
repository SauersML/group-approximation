---
rg: 2
id: sofic-hyperlinear-mf-and-mf-with-traces-have-eight-regions
kind: claim
title: Among sofic, hyperlinear, MF and MF with traces only the obvious implications hold, and all eight remaining combinations occur for finitely presented groups
distinct_from:
  approximation-classes-have-only-known-inclusions: that asks for all inclusions among five classes at the weak MF convention, and four cases are open; this treats both MF conventions together with sofic and hyperlinear, asks for every combination and not only for inclusions, and is complete.
  mf-convention-sofic-separation-map: that compares each MF convention with soficity alone.
---

Consider four properties of countable groups: *sofic*, *hyperlinear*, *MF* (weak norm-corona sense, Carrión, Dadarlat and Eckhardt), and *MF with traces*
(operator-norm models whose normalized traces tend to `0` off the identity, see `fc-central-quotients-of-rf-groups-are-mf-with-traces`).

**Theorem.** The implications

- sofic => hyperlinear,
- MF with traces => hyperlinear, and MF with traces => MF

are the only ones, in the strongest sense: each of the eight combinations that they allow is realized by a finitely presented group.

| hyperlinear | MF | sofic | MF with traces | Group |
|---|---|---|---|---|
| yes | yes | yes | yes | `Z` |
| yes | yes | yes | no | `P`: the double of `<Z^3 x| SL_3(Z), t>` over `Z^3 x| SL_3(Z)`, where `t` doubles vectors |
| yes | yes | no | yes | `K`: the dyadic de Cornulier--Thom group |
| yes | yes | no | no | `K x P` |
| yes | no | yes | no | `E`: a finitely presented group with 41 relators |
| yes | no | no | no | `K x E` |
| no | yes | no | no | `D`: a double `G *_H G` of a Kun--Thom pair |
| no | no | no | no | `D x E` |

So *sofic* and *MF with traces* are independent of each other inside the class of hyperlinear MF groups.

**Trust.** The three rows with `K` use the nonsoficity of `K`, Theorem A of the unrefereed preprint arXiv:2612.02968 (Burton and Juschenko). The two rows with `D` use the 2026 preprints named in
`fp-surjunctive-mf-nonhyperlinear-group`. The two rows with `P` use Shulman's preprint arXiv:2603.13564 for the MF property; the finitely generated group `W_Z` of `sofic-weak-mf-group-that-is-not-mf-with-traces`
can replace `P` and does not need it, but then these two rows are only finitely generated.

DERIVATION
eight-regions-from-three-separations
