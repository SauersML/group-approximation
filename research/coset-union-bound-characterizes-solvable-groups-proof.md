---
rg: 2
id: coset-union-bound-characterizes-solvable-groups-proof
kind: route
title: One prime at a time the union bound passes through extensions, and Thompson's coprime triples break it by one element
target: coset-union-bound-characterizes-solvable-groups
requires: []
---
**Notation.** If `L` is a common multiple of the elements of `A` and `n` is uniform in `Z/L`, then `dens(A) = P(a | n for some a in A)`.

**Lemma (splitting).** Let `(h_i, l_i)`, `i in I`, be finitely many pairs of positive integers, and let `n, s, t` be independent and uniform in `Z/L`, where `L` is a common multiple of all `h_il_i`. Then

`P(∃i: h_i | s and l_i | t) >= P(∃i: h_il_i | n) = dens({h_il_i})`.

*Proof.* By the Chinese remainder theorem the components of `n`, `s`, `t` at the different primes dividing `L` are independent. Let `v` be the valuation at the prime `q`, and `a_i = v(h_i)`, `b_i = v(l_i)`. For every prime `q` the pair `i` may be tested in the *joined* way, `v(n) >= a_i + b_i`, or in the *split* way, `v(s) >= a_i` and `v(t) >= b_i`. Start with all primes joined and change them to split one at a time; we show that the probability that some `i` passes all tests never drops. Fix the components at all primes other than the current `q`, and let `I'` be the set of `i` that pass all tests there. If `I'` is empty, nothing changes. Otherwise let `k in I'` minimise `a_i + b_i` over `I'`. The joined test at `q` succeeds for some `i in I'` with probability `q^{-(a_k+b_k)}`, and the split test succeeds for `i = k` alone with probability `q^{-a_k}q^{-b_k}`, the same number. ∎

**Part 1.** Let `X_i = g_iH_i`, `i in I`, be cosets in `G`. Put `h_i = [G : H_iN]`, `l_i = [N : H_i ∩ N]`, so `[G:H_i] = h_il_i`. The image `Y_i` of `X_i` in `G/N` is a left coset of `H_iN/N`, which has index `h_i`. Let `x = gN` be a point of `G/N`. If `x in Y_i`, choose `y in X_i ∩ gN`; then `X_i = yH_i`, `gN = yN` and `X_i ∩ gN = y(H_i ∩ N)`, so `g^{-1}(X_i ∩ gN) = (g^{-1}y)(H_i ∩ N)` is a left coset of `H_i ∩ N` in `N`, of index `l_i`. If `x` is not in `Y_i`, then `X_i ∩ gN` is empty. Let `L` be a common multiple of all `h_il_i`. The union bound in `N` gives, with `t` uniform in `Z/L`,

`μ(∪X_i) >= E_x dens({l_i : x in Y_i}) = E_x P_t(∃i: x in Y_i and l_i | t) = E_t μ(∪_{i: l_i | t} Y_i)`.

The union bound in `G/N`, for each fixed `t`, and then the lemma give

`E_t μ(∪_{i: l_i | t} Y_i) >= E_t dens({h_i : l_i | t}) = P(∃i: h_i | s and l_i | t) >= dens({h_il_i})`. ∎

**Part 2, solvable groups have the union bound.** A group of prime order `p` has it: a family that contains the whole group has union of measure `1`; otherwise all indices are `p`, and a nonempty family covers at least `1/p = dens({p})`. The trivial group has it. A finite solvable group has a composition series with factors of prime order, so part 1 and induction apply.

**Part 2, nonsolvable groups do not.** Let `G` be finite and not solvable. By a theorem of J. G. Thompson (*Nonsolvable finite groups all of whose local subgroups are solvable*, Bull. Amer. Math. Soc. 74 (1968), 383–437, Corollary 3; quoted in https://arxiv.org/abs/1109.4913) there are nontrivial `x, y, z in G` with pairwise coprime orders `a, b, c` and `xyz = 1`. Consider the cosets

`A = ⟨x⟩`, `B = x⟨y⟩`, `C = ⟨z⟩`.

The subgroups `⟨x⟩`, `⟨y⟩`, `⟨z⟩` have pairwise coprime orders, so two of these cosets meet in at most one point. In fact `x in A ∩ B`; `1 in A ∩ C`; and `xy = z^{-1} in B ∩ C`. The three points `x`, `1`, `z^{-1}` are distinct: `x != 1`, `z != 1`, and `x = z^{-1}` would give `y = 1`. So no point lies in all three cosets, and `|A ∪ B ∪ C| = a + b + c - 3`.

On the other side let `m = |G|`. The indices are `m/a`, `m/b`, `m/c`. Among the residues `0 <= n < m` exactly `a` are divisible by `m/a`, and so on. Since `a`, `b` are coprime, `lcm(m/a, m/b) = m`, so only `n = 0` is divisible by two of the indices, and it is divisible by all three. Hence `m · dens({m/a, m/b, m/c}) = a + b + c - 2`. The union bound fails, by exactly one element. ∎
