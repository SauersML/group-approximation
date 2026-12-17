---
rg: 2
id: untwisting-a-central-extension-costs-its-distortion
kind: claim
title: "Over a free action of a virtually nilpotent group a central extension whose centre has distortion exponent D > 1 can be untwisted in L^p for all p < 1/D and not for p = 1/D"
distinct_from:
  growth-is-the-price-of-moving-everything-to-infinity: "That is about functions and the growth of the group; this is about central extensions and the distortion of the central element. For Z^2 and the Heisenberg group as its extension both give the exponent 1/2."
---

**Setting.** Let `E` be a finitely generated group, `e` a central element of infinite order, and `Γ = E/<e>`. Let `Γ` act on a standard probability space `(X, μ)` and preserve `μ`; then `E` acts too, and `e` acts trivially. An *untwisting* of `E` over this action is a family of measurable functions `B(g, .): X -> R`, one for each `g` in `E`, with

```text
B(gg', x) = B(g, g'x) + B(g', x)     and     B(e, x) = 1     for almost all x.
```

If `X` is one point, this is a homomorphism from `E` to `R` that does not vanish on `e`; up to a finite index it splits the extension. Over a larger space there are more possibilities: the pair of the projection to `Γ` and of `B` treats `E` like the direct product of `Γ` and the line. The question is how large `B` must be.

Let `|g|` be the length of `g` in `E` for a finite generating set. The central element is *distorted with exponent `D`* if `|e^k|` lies between two multiples of `|k|^(1/D)` for `k ≠ 0`. If `Γ` is virtually nilpotent, so is `E`, and then such a `D` always exists and is a whole number. This follows from the length formula of D. Osin (*Subgroup distortions in nilpotent groups*, 2001, Theorem 4.3), which we know from its use in the first paper listed below (Propositions 4.1 and 4.2).

**Theorem.**

1. **The lower bound, for all groups and all actions.** Let `B` be an untwisting. If a word in the generators represents `e^m`, `m >= 1`, and contains the generator `s` or its inverse `n_s` times, then

   ```text
   m  <=  sum over s of  n_s ∫ min(|B(s, x)|, m) dμ(x).
   ```

   So if `D > 1` and `|e^m| <= C m^(1/D)` for infinitely many `m`, then `B(s, .)` is not in `L^(1/D)` for some generator `s`.
2. **The upper bound.** Let `Γ` be virtually nilpotent, let the action be free, and let `|e^k| >= c |k|^(1/D)` for all `k`, with `c > 0`. Then there is an untwisting `B` with whole numbers as values such that `B(g, .)` is in `L^p` for all `g` in `E` and all `p < 1/D`.

So for virtually nilpotent `Γ` and distortion exponent `D > 1` the critical exponent is exactly `1/D`, for every free action. If `D = 1`, there is an untwisting by constants, that is, a homomorphism from `E` to `R` with the value 1 at `e`. So for virtually nilpotent `Γ` this covers all central extensions by the integers.

**Examples.**

- `Γ = Z^2`, and `E` the Heisenberg group. A commutator of two words of length `n` is `e^(n^2)`, so `D = 2`, and the critical exponent is 1/2. This is another form of the question of B. Tsirelson (2007) that is answered in `growth-is-the-price-of-moving-everything-to-infinity`.
- `Γ` the Heisenberg group, and `E` the group of dimension 4 in which `e` is a commutator of a commutator. Then `D = 3`, and the critical exponent is 1/3. This is used in `moving-lines-to-infinity-sees-more-than-growth`.
- In the same way every number 1/2, 1/3, 1/4, ... is the critical exponent for some pair: take groups in which `e` is a commutator of `D` generators, one inside the other.

**How to use it.** Part 1 needs nothing but short words for large powers of `e`. It holds for every group `Γ`, amenable or not. If somebody constructs a measurable splitting of a central extension, or a random object with invariant law from which one can be read off, part 1 says how heavy its tail must be.

**What was known.**

- K. Das and R. Tessera, https://arxiv.org/abs/1405.2667 (2014), Proposition 1.4: if `<e>` lies in the commutator subgroup of `E`, then every cocycle of `E` with values in `L^p(X)`, `1 <= p < ∞`, grows more slowly than `|e^m|` along the powers of `e`. This contains part 1 for `p = 1` in that case. The exponents below 1 are not there. For `1/D < p <= 1` part 1 is one line: the integral of `|B(g, .)|^p` is subadditive in `g`, so `m^p` is at most a constant times `|e^m|`. Only the end point `p = 1/D` needs the truncation at `m`. For the sums of one transformation the law at the end point is old: if `f` is in `L^p`, `0 < p < 1`, then `f + f(T.) + ... + f(T^(n-1).)` is `o(n^(1/p))` almost surely (J. Aaronson, Israel J. Math. 38 (1981), 182-188; a short proof is in A. Karlsson and N. Monod, https://arxiv.org/abs/0803.1856). A word for `e^m` uses several generators, so part 1 is not contained in it. They also show that the extension of a surface group and the direct product have a coupling in `L^p` for all `p < 1` and none in `L^1`.
- T. Delabie, C. Llosa Isenrich and R. Tessera, https://arxiv.org/abs/2505.17865 (2025; read in part), after T. Delabie, J. Koivisto, F. Le Maître and R. Tessera, https://arxiv.org/abs/2002.00719. They find for which `p <= 1` two groups of polynomial growth are `L^p` measure equivalent: if the growth degrees `n < m` are different, exactly for `p < n/m` (their Theorem 1.8). The upper bound here is close to their work. In the proof of their Lemma 4.4 they lift along nested tiles, as we do in part 2, and bound the error in the last central direction by a constant times `2^(sk)` at scale `2^k`, where `s` is the nilpotency class. For one action of a torsion-free nilpotent group and a centre of the largest distortion, part 2 can be read off from this.
- The numbers are not the same. If `Γ` has growth degree `r`, then `E` has `r + D` and the product of `Γ` with the integers has `r + 1`. So by their theorem these two groups are `L^p` measure equivalent exactly for `p < (r+1)/(r+D)`, and for `D > 1` this is more than `1/D`. For the Heisenberg group and `Z^3` their number is 3/4 and ours is 1/2, and this is no contradiction: they allow every coupling of the two groups, also one that mixes the centre with the other directions, while an untwisting must be the identity on `Z^2` and send the centre to the centre. So 3/4 says how close the two groups are, and 1/2 says how close the two extensions of `Z^2` are.
- In their Section 9 they use central extensions in another way, to show that some groups are not `L^p` measure equivalent for large `p > 1`.

What we add is part 1 below `p = 1`, for all groups and all actions, and with it the exact threshold for one given extension; and part 2 for every free action and every `D`. An AI agent looked for both on 2026-12-16, in web searches and in the papers named here, and found neither. MathSciNet, zbMATH, Google Scholar and MathOverflow were not searched. This is not a claim of priority.

**What stays open.** What is the critical exponent for amenable groups `Γ` of larger growth that do not have finite Assouad-Nagata dimension? With this condition, for example for solvable groups in which `|e^k|` grows like `log |k|`, the answer is in `extensions-split-just-short-of-a-first-moment`: there `B` is in no `L^p`, `p > 0`, over every free action there is a `B` with `log(1 + |B|)^p` integrable for all `p < 1`, and `log(1 + |B|)` never is. For classes of higher degree the distortion is replaced by the filling function, see `large-fillings-force-heavy-tails` and `size-duality-decides-the-critical-exponent`.

**Status.** Proved in `untwisting-a-central-extension-costs-its-distortion-proof`. Two AI readers, independently of each other, redid both parts and the examples by hand and found no gap. The remark on `D = 1` was read by one of them. No human expert has read it.
