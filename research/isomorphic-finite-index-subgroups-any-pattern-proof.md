---
rg: 2
id: isomorphic-finite-index-subgroups-any-pattern-proof
kind: route
title: "Realise a multiple HNN extension of Q as the outer automorphism group of a simple group; then isomorphism of preimages is conjugacy in the HNN extension, and Britton's lemma turns conjugacy into chains of the prescribed isomorphisms"
target: isomorphic-finite-index-subgroups-any-pattern
requires: []
---

Notation: `c_r` is the inner automorphism `x -> r x r^(-1)`. For an automorphism `u` of `R` one has `u c_r u^(-1) = c_(u(r))`.

## Theorem 4

**Step 1: a larger group in which linked means conjugate.** For each `phi: A -> B` in `Phi` take a letter `t_phi`, and let `O` be the multiple HNN extension

    O = < Q, t_phi (phi in Phi) | t_phi a t_phi^(-1) = phi(a) for a in A >.

`Q` is a subgroup of `O`, and `O` is countable.

*Claim.* Two subgroups `P`, `P'` of `Q` are conjugate in `O` exactly if they are linked.

If `P` lies in `A`, then `t_phi P t_phi^(-1) = phi(P)`; so each step is a conjugation in `O`, and linked subgroups are conjugate. Conversely let `o P o^(-1) = P'` with `o` in `O`. Write `o = q_0 t_1^(e_1) q_1 ... t_k^(e_k) q_k` as a reduced word, where each `t_i` is one of the letters, `e_i = 1` or `-1`, and the `q_i` are in `Q`. We use induction on `k`. For `k = 0` the subgroups are conjugate in `Q`. Let `k >= 1` and `P_1 = q_k P q_k^(-1)`. For each `x` in `P_1` the word

    q_0 t_1^(e_1) q_1 ... q_(k-1) t_k^(e_k) x t_k^(-e_k) q_(k-1)^(-1) ... t_1^(-e_1) q_0^(-1)

represents an element of `P'`, hence of `Q`. It contains letters `t`, so by Britton's lemma it contains a pinch. The parts to the left and to the right of `x` are reduced. So the pinch is `t_k^(e_k) x t_k^(-e_k)`. If `t_k` belongs to `phi: A -> B`, this means that `x` lies in `A` if `e_k = 1`, and in `B` if `e_k = -1`. This holds for all `x` in `P_1`. So `P_2 = t_k^(e_k) P_1 t_k^(-e_k)` is `phi(P_1)` or `phi^(-1)(P_1)`, and `P`, `P_1`, `P_2` are linked. With `o' = q_0 t_1^(e_1) ... q_(k-1)`, which is reduced and has `k - 1` letters, `o' P_2 o'^(-1) = P'`. By induction `P_2` and `P'` are linked.

**Step 2: the simple group.** By Minasyan's Theorem 1.5, applied to the countable group `O` and the free group of rank 2 (which is hyperbolic, non-elementary and torsion-free, as the theorem requires), there is a torsion-free group `R` with two generators, with exactly two conjugacy classes, and with `Out(R)` isomorphic to `O`. We identify `Out(R)` with `O`.

- `R` is simple: a normal subgroup with a nontrivial element contains all nontrivial elements.
- `R` is infinite, because it is torsion-free and nontrivial.
- The centre of `R` is trivial: a nontrivial central element would be conjugate only to itself, and `R` would have two elements.
- `R` has no proper subgroup of finite index: such a subgroup would contain a normal subgroup of finite index, which is 1 or `R`, and 1 has infinite index.

So `r -> c_r` identifies `R` with the group `Inn(R)` of inner automorphisms. Let `p: Aut(R) -> O` be the quotient map, `G = p^(-1)(Q)`, and `pi: G -> Q` the restriction of `p`. The kernel is `Inn(R)`, which is `R`.

*Part 1.* Let `H` be a subgroup of finite index in `G`. Then `H` meets `R` in a subgroup of finite index in `R`, which is `R`. So `R` lies in `H`, and `H = pi^(-1)(pi(H))`. This gives the bijection; indices are kept. Two generators of `R` and one preimage for each generator of `Q` generate `G`. If `Q` is torsion-free, then an element of finite order in `G` lies in `R`, so it is trivial.

**Step 3: isomorphic means conjugate** (Lemma 5.3 of Karshon, Lubotzky, McReynolds, Reid and Shusterman, with proof). Let `U`, `V` be subgroups of `Aut(R)` that contain `Inn(R)`, and `f: U -> V` an isomorphism. Then `V = b U b^(-1)` for some `b` in `Aut(R)`.

An automorphism `u` that commutes with all `c_r` satisfies `c_(u(r)) = c_r` for all `r`, so `u = 1`. Let `M` be a nontrivial normal subgroup of `U`. If `M` and `Inn(R)` met only in 1, they would commute, because both are normal in `U`, and `M` would be trivial. So they meet in a nontrivial normal subgroup of the simple group `Inn(R)`, and `M` contains `Inn(R)`. Thus `Inn(R)` is the smallest nontrivial normal subgroup of `U`, and in the same way of `V`. So `f` maps `Inn(R)` onto `Inn(R)`, and there is `b` in `Aut(R)` with `f(c_r) = c_(b(r))` for all `r`. For `u` in `U` and `r` in `R`

    c_(b(u(r))) = f(c_(u(r))) = f(u c_r u^(-1)) = f(u) c_(b(r)) f(u)^(-1) = c_(f(u)(b(r))).

So `b u = f(u) b`, that is `f(u) = b u b^(-1)`.

*Part 2.* Let `P`, `P'` be subgroups of `Q`. If `pi^(-1)(P)` and `pi^(-1)(P')` are isomorphic, they are conjugate in `Aut(R)` by step 3. Their images `P` and `P'` are then conjugate in `O`, hence linked by step 1. If `P` and `P'` are linked, they are conjugate in `O` by step 1. Then their full preimages under `p` are conjugate in `Aut(R)`, hence isomorphic. This proves Theorem 4.

## Theorem 1

**The law is necessary.** Let `G` have exactly one subgroup `H_n` of each index `n`. Then `H_n` is normal, because its conjugates have the same index. The group `G/H_n` has order `n` and at most one subgroup of each order. So for each `d` it has at most one cyclic subgroup of order `d`, hence at most `phi(d)` elements of order `d` (Euler's function). Since the sum of `phi(d)` over the divisors `d` of `n` is `n`, there is an element of order `n`, and `G/H_n` is cyclic.

Let `k, m >= 1`. The cyclic group `G/H_(km)` has a subgroup of index `m`. Its preimage in `G` has index `m`, so it is `H_m`. So `H_(km)` lies in `H_m`, with index `k`. It is the only subgroup of index `k` in `H_m`, because every such subgroup has index `km` in `G`. If `f: H_m -> H_n` is an isomorphism, it maps the only subgroup of index `k` in `H_m` onto the only one in `H_n`. So `H_(km)` and `H_(kn)` are isomorphic.

**The law is sufficient.** Let `~` be a congruence. Apply Theorem 4 to `Q = Z` and the set `Phi` of all isomorphisms `mZ -> nZ`, `mx -> nx`, with `m ~ n`. By part 1 of Theorem 4 the group `G` has exactly one subgroup `H_n = pi^(-1)(nZ)` of each index `n`, and it is torsion-free with three generators. By part 2 we have to show that `aZ` and `bZ` are linked exactly if `a ~ b`. If `a ~ b`, one step is enough. Conversely consider one step from `aZ`. Conjugation in `Z` changes nothing. A map `mx -> nx` can be applied if `aZ` lies in `mZ`, that is `a = km`, and it gives `knZ`; and `km ~ kn`, because `~` is a congruence. The inverse of such a map is again in `Phi`. So `~` is kept in each step.

**The table.** Rows 1 to 5: if `m` and `n` end in the same digit, so do `km` and `kn`. The number of prime factors of `km` is the sum of those of `k` and `m`. If `m, n >= 2`, then `km, kn >= 2`. In the fifth row, multiplying by `k = 2^a 3^b d` adds `a + b` to both sums and multiplies both numbers `c` by `d`. This rule is the smallest one with `2 ~ 3`: from `m = 2 k` one gets to `3 k`, so each number `2^i 3^j c` is equivalent to `2^(i+j) c`. The last row is not a congruence, because `4 ~ 6` is missing.

## Theorem 2

*`rho(G)` is a group.* It contains 1 and with each fraction its inverse. Let `H`, `K` be isomorphic by `f: H -> K`, and `H'`, `K'` by `f': H' -> K'`, all of finite index. Let `L = K` intersected with `H'`, `L_1 = f^(-1)(L)` and `L_2 = f'(L)`. Then `L_1` and `L_2` are isomorphic and

    [G:L_1] = [G:H] [K:L],     [G:L_2] = [G:K'] [H':L],     [G:K] [K:L] = [G:L] = [G:H'] [H':L].

So `[G:L_1]/[G:L_2] = [G:H]/[G:K] * [G:H']/[G:K']`.

*Every group occurs.* Let `Gamma` be a subgroup of the positive rational numbers. Let `m ~ n` if `m/n` lies in `Gamma`. This is an equivalence relation and a congruence. For the group `G` of Theorem 1 the set `rho(G)` consists of all `m/n` with `m ~ n`, and this is `Gamma`.

## Theorem 3

If `H` is a subgroup of index `m` isomorphic to `G` and `n` is in `S(G)`, then `H` has a subgroup of index `n` isomorphic to `H`. It has index `mn` in `G`. So `S(G)` is closed under multiplication.

**Part 1.** Let `M` contain 1 and be closed under multiplication, and let the numbers `s` in `T` generate `M`, all at least 2. (For `M = {1}` the set `T` is empty, `Q` is trivial and `G = R`.) Let `Q` be the direct sum of copies `Z e_s` of `Z`, one for each `s` in `T`, and let `Phi` consist of the maps `theta_s: Q -> theta_s(Q)` which multiply `e_s` by `s` and fix the other `e_t`. Take the group `G` of Theorem 4. A finite-index subgroup of `G` is isomorphic to `G` exactly if it is `pi^(-1)(P)` for a subgroup `P` of finite index linked to `Q`. We show that the subgroups linked to `Q` are exactly the groups

    P(a) = direct sum of the s^(a_s) Z e_s,   with integers a_s >= 0, almost all of them 0.

`Q` is `P(0)`. Conjugation changes nothing. Applying `theta_s` adds 1 to `a_s`. Applying its inverse is allowed only if `P(a)` lies in `theta_s(Q)`, that is if `a_s >= 1`, and it subtracts 1. So all linked subgroups have this form, and all of these occur. The index of `P(a)` is the product of the `s^(a_s)`, and these products are exactly the elements of `M`. If `T` has `k` elements, `Q` has `k` generators and `G` has `k + 2`.

**Part 2.** Let `G` be as in Theorem 1 with the congruence `~`. Then `S(G)` is the set of all `n ~ 1`. If `m` and `mn` are in it, then `m ~ 1` gives `mn ~ n`, so `n ~ mn ~ 1`. Conversely let `M` contain 1, be closed under multiplication, and contain `n` whenever it contains `m` and `mn`. Let `a ~ b` if `xa = yb` for some `x`, `y` in `M`. This is reflexive and symmetric, and it is kept if `a` and `b` are multiplied by the same number. It is transitive: `xa = yb` and `zb = wc` give `(zx) a = (yw) c`. If `n` is in `M`, then `1 n = n 1` gives `n ~ 1`. If `n ~ 1`, then `xn = y` with `x`, `y` in `M`, so `n` is in `M`. By Theorem 1 there is a group `G` with this pattern, and `S(G) = M`.

## The remarks on Question 1.8

*Below.* Let `R(G)` be the intersection of all finite-index subgroups of `G`, and let `H` have finite index in `G`. Then `R(H) = R(G)`: finite-index subgroups of `H` have finite index in `G`, and every finite-index subgroup of `G` meets `H` in a finite-index subgroup of `H`. An isomorphism `f: H -> K` between finite-index subgroups maps `R(H)` onto `R(K)`. So it induces an isomorphism from `H/R(G)` onto `K/R(G)`, and these have the same indices in `G/R(G)` as `H` and `K` have in `G`.

*Above.* For the group built for Theorem 1 the kernel `R` of `pi` lies in all finite-index subgroups, and `Z` is residually finite. So `R = R(G)` and `G/R(G)` is `Z`.

*No self-copies.* In the group built for the rule "same number of prime factors", let `H_n` be a finite-index subgroup. Its proper finite-index subgroups are the `H_(kn)` with `k >= 2`, and `kn` has more prime factors than `n`. So none of them is isomorphic to `H_n`. But 2 and 3 have one prime factor each.
