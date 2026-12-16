---
rg: 2
id: psl2-half-triple-cover-nine-condition-test
kind: claim
title: A central extension of PSL_2(Z[1/2]) by Z/3 with two generators and three relators is not residually finite; nine conditions on four permutations test whether it is hyperlinear, and if it is not, F_2 x F_2 has a nonsofic action
artifacts:
  - research/artifacts/nine-condition-test-2026-12-16.py
distinct_from:
  central-extension-commuting-permutation-test: that is the general test; this is the smallest instance known to us in which the extension is not residually finite, with an additional conclusion that is special to this group.
  sl2-half-triple-cover-mf-iff-twisted-iwahori-opnorm-matching: that is a matching problem for matrices in the operator norm, for the MF property of the same covers; this is a finite test in permutations, for hyperlinearity.
  sl2-half-central-extension-not-residually-amenable: that records that some finite cover is not residually finite, by citation; this decides which ones are, with a short proof.
  dv-s-arithmetic-hs-stable-nonhyperlinear-extension: that derives a nonhyperlinear cover from stability; this says what a nonhyperlinear cover would mean for F_2 x F_2.
---

Let

`E = < x, y | x^2 y x^2 = y x^2 y,  x y^2 x = y^2 x y^2 >`,  `c = (x^2 y)^3`,  `E_N = E / <c^N>`.

**Theorem 1.** `E` is the preimage of `SL_2(Z[1/2])` in the universal cover of `SL_2(R)`, where `x` and `y` are the lifts of `[[1,1/2],[0,1]]` and `[[1,0],[-1,1]]` along one-parameter subgroups. The element `c` is central of infinite order and lies over `-1`. So `E_1 = PSL_2(Z[1/2])`, `E_2 = SL_2(Z[1/2])`, and `E_N` is a central extension of `PSL_2(Z[1/2])` by `Z/N`.

**Theorem 2.** Every finite-dimensional unitary representation of `E` maps `c^2` to 1. So `E_N` is residually finite exactly for `N = 1` and `N = 2`.

**Theorem 3 (nine conditions).** Let `N >= 2`. `E_N` is hyperlinear if and only if for every `eps > 0` there are a nonempty finite set `V`, permutations `x, y, x', y'` of `V` such that `x` and `y` commute with `x'` and `y'`, and a function `h: V -> Z/N`, such that each of the following holds for all `v` in `V` except at most `eps |V|`:

1. `h(x x' v) = h(v)`,
2. `h(y y' v) = h(v)`,
3. `h(x^2 y x^2 v) = h(y x^2 y v)`,
4. `h(x y^2 x v) = h(y^2 x y^2 v)`,
5. `h((x^2 y)^3 v) = h(v) + 1`.

`E_N` is left-right sofic, as defined in `central-extension-left-right-sofic-iff-char-splits`, if and only if there are such `V, x, y, x', y', h` in which the four commutation rules also need to hold only up to `eps |V|` points. In both cases these are nine conditions.

**Theorem 4.** If `E_N` is not hyperlinear for some `N`, then `F_2 x F_2` has a nonsofic action. So for `N = 3` one of the following holds: the nine conditions have approximate solutions in commuting pairs, or `F_2 x F_2` has a nonsofic action. In particular, if `SL_2(Z[1/2])` is flexibly Hilbert-Schmidt stable (this is what Dogon and Vigdorovich call stable), then `F_2 x F_2` has a nonsofic action.

**What a solution looks like for `N = 2`.** Let `p` be an odd prime and `V = SL_2(F_p)`. Let `x, y` act by left multiplication by their matrices modulo `p`, and `x', y'` by right multiplication by the inverses. Choose `T` with `F_p` without 0 the disjoint union of `T` and `-T`, and let `h(v) = 1` if the trace of `v` is in `T`, and 0 otherwise. All conditions hold exactly except the last one, which fails only for matrices of trace 0. Their proportion is `1/(p-1)` or `1/(p+1)`. So `h` is the sign of the trace. For `N = 3` one looks for a similar function with three values on a finite set, although the centre of `E_3` acts trivially in every action of `E_3` on a finite set.

**The same test for `Sp(2g,Z)`, `g >= 2`.** Let `R` be the root system of type `C_g`, with `2g^2` roots, and let `x_r`, `r` in `R`, be the elementary root matrices in `Sp(2g,Z)`. The preimage `D_g` of `Sp(2g,Z)` in the universal cover of `Sp(2g,R)` is Deligne's extension. The test for `D_g/NZ` has the permutations `x_r`, `x'_r`, a function `h: V -> Z/N`, and the conditions

- `x_r x'_s = x'_s x_r` for all `r, s`: `4g^4` conditions;
- `h(x_r x'_r v) = h(v)`: `2g^2` conditions;
- for all pairs `{r, s}` with `s` different from `r` and `-r`, `h` is invariant under the word of the commutator relation `[x_r, x_s] = ` (product of `x_t^(n_t)`, `t = ir + js`, `i, j >= 1`), with the integers `n_t` read off from the matrices: `2g^2(g^2-1)` conditions;
- `h((x_r x_(-r)^(-1) x_r)^4 v) = h(v) + 1` for one long root `r`, where `x_(-r)` is the transpose of `x_r`, and the generator of `Z` is chosen with the right sign: 1 condition.

These are `6g^4 + 1` conditions: 97 for `g = 2`, and 24,577 for `g = 8`. For `g = 8`, given a result that Thom reports, https://arxiv.org/abs/2612.24298, p. 11, and that we have not seen (A. Dogon, in preparation), `D_8` is not hyperlinear. Then for all large `N` there are no approximate solutions in commuting tuples. We do not know whether there are almost commuting ones.

**What is open.** Whether `E_3` is hyperlinear, or left-right sofic (`psl2-half-triple-cover-has-commuting-models`).

**Credit.** Dogon and Vigdorovich, https://arxiv.org/abs/2506.20843, propose the finite covers of `SL_2(Z[1/2])` as candidates for groups that are not hyperlinear. That they are not all residually finite is due to Deligne and Raghunathan. The amalgam is Serre's. The presentation of `E_2` is due to Nyberg-Brodda, https://arxiv.org/abs/2401.08146, Theorem 2.1, with `(x^2 y^2)^4` in place of `(x^2 y)^6`; we add that without the last relator one gets the preimage in the universal cover. The group `PSL_2(Z[1/2])` and `F_2 x F_2` are measure equivalent as lattices in one group. We found no earlier statement of the nine conditions or of Theorem 4 in a limited search.
