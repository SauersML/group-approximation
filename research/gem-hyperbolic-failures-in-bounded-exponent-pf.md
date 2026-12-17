---
rg: 2
id: gem-hyperbolic-failures-in-bounded-exponent-pf
kind: route
title: Take an exponent so divisible that dividing out all powers does not touch a large ball
target: gem-hyperbolic-failures-in-bounded-exponent
requires: [local-approximation-properties-are-marked-closed]
---

**Input.** S. V. Ivanov and A. Yu. Olshanskii, *Hyperbolic groups and their quotients of bounded exponents*, Trans. Amer. Math. Soc. 348 (1996), 2091--2138. For every hyperbolic group `H` that is not virtually cyclic there is `n` such that `H/H^n` is infinite, and the
intersection of the subgroups `H^k`, `k >= 1`, is trivial. (Taken from the abstract; the proof was not read.)

**Proof.**
- *`H` is not virtually cyclic.* A virtually cyclic group is residually finite. A finite part of its multiplication table therefore embeds in a finite group, which has `P`. As `P` is local, the group has `P`.
- *A radius.* Fix a finite generating set of `H`. By item 3 of `local-approximation-properties-are-marked-closed` there is `R` such that every marked group in which the words of length at most `R` satisfy the same equalities as in `H` fails `P`.
- *The exponent.* Let `M` be the finite set of nontrivial elements of `H` of length at most `2R`. By the input each `h in M` lies outside `H^(k_h)` for some `k_h`. Let `N` be the product of `n` and all `k_h`. If `k` divides `N`, then `g^N = (g^(N/k))^k`, so
  `H^N` lies in `H^k`. Hence `H^N` contains no element of `M`.
- *End.* Two words `u, v` of length at most `R` are equal in `H/H^N` exactly if `u^-1 v` lies in `H^N`. This element has length at most `2R`, so it happens only if `u = v` in `H`. So `H/H^N`, with the images of the generators, fails `P`. It is infinite, since it maps onto
  `H/H^n`. QED
