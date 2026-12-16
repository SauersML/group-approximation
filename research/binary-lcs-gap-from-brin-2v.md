---
rg: 2
id: binary-lcs-gap-from-brin-2v
kind: route
title: "Apply Paddock--Slofstra to Brin's group 2V"
target: binary-lcs-perfect-qc-strict-qa-gap-exists
requires: [brin-2v-is-fp-simple-with-trivial-tracial-models, lcs-tracial-ru-gap-equiv-nonhyperlinear]
---

`2V` is a finitely presented group that is not hyperlinear. By Paddock--Slofstra, Proposition 5.8 (`lcs-tracial-ru-gap-equiv-nonhyperlinear`), there is a finite binary linear system whose algebra has a tracial state and no unital `*`-homomorphism to `R^U`. Their Theorem 3.11, parts (3) and (4) (arXiv:2310.07901v2), turns this into a perfect
commuting-operator strategy and the absence of a perfect strategy in `C_qa`.

*Positive gap.* For a fixed question distribution with full support, `C_qa` is compact and the winning probability is a continuous function on it. Its maximum is less than `1`. All finite-dimensional strategies lie in `C_qa`, so they win with probability at most `1 - epsilon` for one `epsilon > 0`. QED

This is the argument of `binary-lcs-gap-from-liu-leavitt` with another group. It does not use `kazhdan-commutants-are-internal`.
