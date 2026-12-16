---
rg: 2
id: fixed-mf-radical-sigma2-completeness-via-universal-quotient
kind: route
title: Give one universal MF quotient a FIN-complete word problem
target: fixed-mf-radical-membership-is-sigma2-complete
requires:
  - fin-hard-mf-kernel-in-one-finite-presentation
  - universal-mf-quotient
  - mf-radical-membership-has-a-sigma2-upper-bound
  - mf-safe-finite-presentation-compiler
---

Take `U`, `N` and the computable words `w_e` from [[fin-hard-mf-kernel-in-one-finite-presentation]]:
`N` is contained in `Res_MF(U)`, the quotient `U/N` is MF, and `w_e` lies in `N`
exactly when `W_e` is finite.  Since `U/N` is MF, the radical is contained in
`N`.  Hence `Res_MF(U)=N`.

The expected way to obtain such a `U` is the exact-radical and compression
machinery: the recursive FIN switch identifies the desired stable kernel, and
[[mf-safe-finite-presentation-compiler]] is the model for keeping the visible
branch MF.  Compressing that kernel into one finite presentation has not been
done.

The computable FIN words land in `N` exactly on finite c.e. sets.  The universal quotient theorem turns this into
the word problem of `Q_MF(U)`, and the established uniform upper bound supplies
completeness.

