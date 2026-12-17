---
rg: 2
id: cold-ising-in-dimension-3-mixes-fast-uniformly-proof
kind: route
title: "Small boxes behave as at temperature zero; in larger ones β is at most 4 log L, and the low-temperature proof needs L to be large only in this sense"
target: cold-ising-in-dimension-3-mixes-fast-uniformly
requires:
  - cold-ising-plus-boundary-mixes-fast-in-dimension-3
  - sos-surfaces-without-a-floor-mix-in-polynomial-time
---

**[I]** is `cold-ising-plus-boundary-mixes-fast-in-dimension-3-proof` and **[S]** is `sos-surfaces-without-a-floor-mix-in-polynomial-time-proof`. As in [I], a configuration has the weight `exp(-β·number of unequal pairs of neighbours)`; this changes `β` by a factor 2 only. `c` is an absolute constant that may change.

## 1. Small boxes: `L ≤ e^(β/4)`

**Temperature zero.** Let a site that is updated take the sign of the majority of its neighbours, and either sign with probability 1/2 in case of a tie. This dynamics is monotone. Let `T_d` be the largest expected time, over all starts in `{1..L}^d` with plus outside, until all spins are plus. All plus is absorbing.

*`T_1 ≤ L^2`.* By monotonicity start from all minus. The minus set stays an interval. Its length decreases by 1 at rate 1, and increases by 1 at rate at most 1, never beyond `L`. The expected time to reach 0 is at most `L(L+1)/2`.

*`T_d ≤ L T_(d-1)` for `d = 2, 3`.* Look at the first layer. Its outer neighbours are plus. In the worst case its inner neighbours are minus. These two cancel, and the layer performs the dynamics in dimension `d-1` with plus outside. So it is all plus after an expected time of at most `T_(d-1)`. Then it stays so, because each of its sites has at least `2d-1` plus neighbours. Now it serves as the outside for the next layer. (If a layer fills earlier, this only helps, by monotonicity.)

Hence `T_3 ≤ L^4`.

**Low temperature.** Use one uniform variable `U` for each update, for all starts at once: the spin becomes plus if `U` is less than the conditional probability of plus. This probability is 1/2 for a tie, at least `1-e^(-2β)` for a majority of plus, and at most `e^(-2β)` for a majority of minus. So the result differs from that at temperature zero only if `U < e^(-2β)` or `U > 1-e^(-2β)`. Up to the time `8L^4` the expected number of such updates is at most `16 L^7 e^(-2β) ≤ 16 e^(-β/4) ≤ 1/8` for `β ≥ β_0`. If there are none, all starts follow the dynamics at temperature zero, and with probability at least 7/8 the one from all minus, and so every one, is all plus at the time `8L^4`. Therefore all starts have met with probability at least 3/4, and

`t_mix ≤ 8L^4` for `L ≤ e^(β/4)`.

## 2. Larger boxes: `L ≥ e^(β/4)`

We show that the proof in [I] gives `t_mix ≤ L^(cβ)` for all `β ≥ β_0` and `L ≥ e^(β/4)`. There "`L` is large, depending on `β`" now means `L ≥ e^(β/4)`; since `β ≥ β_0`, `L` is also larger than any absolute constant we need. We go through the places where the dependence on `β` was used.

**(a) Densities between stages.** In [I], section 1, they are at most `e^(2β) ≤ L^8` in stage 3 and `1+e^(6β) ≤ L^25` in stage 4, instead of `L`. In stages 1 and 2 the bounds `L^(εC_4)` and 2 do not need `L` to be large. By Lemma 1 of [S], a stage with `WPI(L^(cβ), L^(-A))` adds at most `L^(25-A/2)` to the distance, up to a term that is as small as we like. With `A = 100` the `cL^3` stages add at most `L^(-21)`, which suffices in [I], section 1. So Proposition 1 of [I] is needed with the error `L^(-100)` instead of `L^(-60)`. For this take the error `L^(-130)` in (8) of [I]. This is a matter of choosing `C_1` larger in [S], section 6, and then `C_3`, `C_4` and `β_0`; the number 4 in `L ≥ e^(β/4)` is fixed before all of them. All other errors in [I] are of the form `L^(c-β/c)` or `L^(c-C_i/c)`, where `c` does not depend on `C_i` except through `εC_i`.

**(b) Single flips.** The bound `(f(σ)-f(σ^v))^2 ≤ e^(cβ)Var_v f` and the additive constants in the exponents of [I], sections 2 and 3, give factors `e^(cβ) ≤ L^(4c)`. They multiply the Dirichlet form, where a factor `L^(cβ)` is allowed, or are contained in `e^(cβM)` with `M ≤ cC_3 log L`, which is compared there with `L^(-C_4β/3)`.

**(c) The end point of the word.** In [S], section 4, the local limit theorem is used with a constant `c_β`, and then "`L` large" removes it. We need an absolute constant. Let `T' ≤ 2L`, `|Y'| ≤ 1`, `T'+Y'` even, and let the letters be independent with `p_+ = p_- = 1/2-ε`, `Σ_a p_a e^(c_8β|a|) ≤ ε` and `Σ_a p_a s_a = 0`, and with `t_a+s_a` even for every letter.

**Lemma.** The probability that some partial sum of `(t,s)` equals `(T',Y')` is at least `c(T')^(-1/2)`, with an absolute `c > 0`, for all `β ≥ β_0`.

*Proof.* The time `T'` lies strictly inside a letter with probability at most `Σ_a p_a t_a`, the sum over defects, so at most `ε`. Otherwise `T'` is the end of a letter. At most `T'` letters begin before the time `T'`, and their number is a stopping time. By assumption the displacements of the defects have mean 0. So by Wald's identities the defects among these letters have a total duration with mean at most `εT'`, and a total displacement `D` with `E D^2 ≤ εT'`. Hence, with probability at least 1/2, `T'` is the end of a letter, at least `T'/2` letters before it are signs, and `|D| ≤ (T')^(1/2)`. Given the places and kinds of the defects, the signs are independent and fair. They must add up to `Y'-D`. The parity is right, because `t_a+s_a` is even for every letter. A sum of `n ≥ T'/2` fair signs takes a given value of the right parity, of size at most `2n^(1/2)+3` and at most `n`, with probability at least `cn^(-1/2)`. For `T' ≥ 8` the value `Y'-D` is at most `n`, since `(T')^(1/2)+1 ≤ T'/2`. For `T' < 8` take the words without defects. QED

Both assumptions hold here. Every edge of the path changes `t` and `s` by `±1`, so `t_a+s_a` is even. In dimension 3 the mean of `s_a` is 0 by symmetry: the reflection `(x,y) -> (-y,-x)` keeps `t` and changes the sign of `s`; together with a reflection of the height and a change of sign it preserves the weights in the plane. For surfaces this is said in [S].

So conditioning on the end point costs at most a factor `L`, as in [S].

**(d) Everything else.** The numbers `ε` depend on `β` alone and are small for `β ≥ β_0`. The constants `r_0`, `N_0`, `c_7`, `c_8` are absolute. The other places where `L` has to be large compare powers of `log L` with powers of `L`, or `C_3 log L` with absolute constants.

Hence `t_mix ≤ L^(cβ)` for `L ≥ e^(β/4)`. There `β ≤ 4 log L`, so `t_mix ≤ exp(4c (log L)^2)`. Together with section 1 this proves the theorem. QED

## Remark

**What we checked.** Written by an AI agent on 2026-12-17. A second AI agent, who had not written it and had read [I] and [S] before, checked it by hand. Before looking at the list in section 2 they made their own list of the places in [I] and [S] where `L` is taken large depending on `β`; the two agree, apart from one place in [S] that [I] does not use. They found the proof correct after small changes, which have been made. No human expert has read it.
