---
rg: 2
id: rokhlin-maximality-passes-to-amalgams-proof
kind: route
title: "A failure of maximality is a finite object; Rokhlin entropy over the vertices minus entropy over the edges goes down when a partition is refined, and is h for every connected set of coins"
target: rokhlin-maximality-passes-to-amalgams
requires: []
---

`H` is Shannon entropy. `(gx)(k) = x(g^-1 k)`, `l` is the partition of `L^G` by `x(1)`, so `gl` is the partition by `x(g)`. For a partition `a` and a finite `S` in `G` let `a_S` be the join of the `sa`, `s` in `S`. If `a` depends on the coins in `F`, then `ga` depends on those in `gF`.

## Facts used

`D` is an infinite countable group that acts ergodically. For `D`-invariant sigma-algebras `C`, `B` let `R(C|B)` be the infimum of `H(q|B)` over the countable partitions `q` with `σ_D(q) v B = C v B`.

**(F1)** `R(L^D) = min(h, s(D))` for finite `h` (B. Seward, [arXiv:1501.03367](https://arxiv.org/abs/1501.03367), Theorem 1.10).

**(F2)** `R(C v E|B) <= R(E|B) + R(C|E v B)`, if `C v E v B` has no atoms; `B` may be trivial. *Proof.* The same paper, Theorem 2.4 with `r = 1`, says: let an ergodic action on a space without atoms be given, `F` an invariant sigma-algebra and `q` a partition with `H(q|F) < H(p)` for a probability vector `p`. Then there is a partition `α` with distribution `p` and `q` in `σ_D(α) v F`. Let the right side be finite and `t > 0`. Take `q_1` with `σ_D(q_1) v B = E v B` and `H(q_1|B) < R(E|B) + t`. Apply the theorem to the factor `C v E v B` and `F = E v B`: there is `α` with `H(α) < R(C|E v B) + t` that generates `C v E v B` together with `F`. Then `q_1 v α` generates it together with `B`, and `H(q_1 v α|B) <= H(q_1|B) + H(α)`. (Corollary 2.5 there is the same statement for partitions that generate at least `C`, in place of exactly `C v B`, and has the same proof.)

**(F3)** If `D` is amenable and acts freely on `B`, then `R(C|B)` is the relative Kolmogorov-Sinai entropy of `C v B` over `B` (A. Alpeev and B. Seward, [arXiv:1705.09707](https://arxiv.org/abs/1705.09707), Corollary 7.1).

## 1. Bargains

**Definition.** A *bargain* over `G`: a finite `L`, finite sets `F`, `W` in `G` and a finite partition `a` that depends on the coins in `F`, with `H(a) + H(l | a_W) < H(l)`.

**Lemma 1.** *`G` is Rokhlin-maximal if and only if there is no bargain over `G`.* (For uniform coins see also `bernoulli-rokhlin-deficit-has-a-finitary-witness`.)

*Proof.* Let `G` be finite. `|G| h = H(l_G) <= H(a_G) + sum over g of H(gl | a_G) <= |G| (H(a) + H(l | a_W))`. So there is no bargain. Let `G` be infinite. With a bargain, (F2) gives `R(L^G) <= H(a) + H(l | all translates of a) < h`, so `s(G) < oo` by (F1). Now let `s(G) < oo`, and take `L` with `h > s(G)`. There are `t > 0` and a generating partition `b` with `H(b) < h - 3t`. Choose a finite `W` with `H(l | b_W) < t`, and then a finite `a` that depends on finitely many coins with `H(a | b) + H(b | a) < t/|W|`; we may take `W` not empty. Then `H(a) + H(l | a_W) < H(b) + t + 2t < h`. QED

A bargain uses only finitely many products `wf`, and which of them are equal. **So:** *if every finite piece of the multiplication table of `G` occurs in some Rokhlin-maximal group, then `G` is Rokhlin-maximal* (`rokhlin-maximality-closed-under-local-embeddings`). *In particular this holds for subgroups and increasing unions.*

## 2. Counting

**Lemma 2.** *Suppose that for every finite `B` in `G` with `1` in `B` and every `t > 0` there are a Rokhlin-maximal group `N`, a set `Z` with a free left action of `N` with finitely many orbits, and maps `z -> z.b` of `Z`, for `b` in `B`, that commute with `N`, such that for all `z` outside at most `t |N\Z|` orbits: `z.1 = z`, the points `z.b` are different, and `(z.b).b' = z.(bb')` if `b`, `b'`, `bb'` are in `B`. Then `G` is Rokhlin-maximal.*

*Proof.* Let `L, F, W, a` be a bargain over `G` with gap `d = h - H(a) - H(l | a_W) > 0`. Let `B` contain `1`, `F`, `W` and `WF`. Put an `L`-coin on every point of `Z`. For `N` this is the Bernoulli shift with base `L^V`, where `V` is a set of representatives of the orbits. Let `a_z` be the function `a` of the coins at the points `z.f`, `f` in `F`, if these are different, and constant otherwise. If `z` is good, then `(z.w).f = z.(wf)`. So the coin at `z` and the `a_(z.w)`, `w` in `W`, have together the same distribution as `l` and the `wa` over `G`. Let `b` be the join of the `a_v`, `v` in `V`. Then `H(b) <= |V| H(a)`, and all `a_(z.w)` with `z` in `V` lie in finitely many `N`-translates of `b`. So for a finite `W'` in `N`

    H(b) + H(l_V | b_(W')) <= |V| (H(a) + H(l | a_W) + t h) = |V| (h - d + t h),

and this is less than `|V| h` if `t < d/h`. This is a bargain over `N`. QED

*Uses.* `N = 1`: this is the definition of a sofic group. So sofic groups are Rokhlin-maximal. *`N` co-amenable in `G`*, that is, `G` acts on `N\G` from the right with Foelner sets: let `Z` be the preimage in `G` of a Foelner set, `z.b = zb` if this is in `Z`, and `z.b = z` otherwise. This contains extensions with amenable quotient (`rokhlin-maximality-ascends-co-amenable-subgroups`). *`G x S` with `S` sofic:* take `N = G` and `Z = G x V` with a finite model `V` of `S`.

## 3. Amalgams

Let `G = G_1 *_A G_2`, where `G_1`, `G_2` are Rokhlin-maximal and `A` is amenable; `A` may be finite. Let `G` act on `L^G x U^G`, `U = [0,1]` with Lebesgue measure, and let `S` be the sigma-algebra of the second factor. Every infinite subgroup of `G` acts ergodically, and every subgroup acts freely on `U^G`. For a subgroup `D` and a finite partition `c` let `c^D` be the sigma-algebra generated by `S` and all `gc`, `g` in `D`. Put

    r_D(c) = R(c^D | S) for the group D, if D is infinite;    r_D(c) = H(c_D | S)/|D|, if D is finite.

**Step 1.** `r_D(c) <= H(c | S)`, and `r_D(c)` depends only on `c^D`. This is clear.

**Step 2.** `r_D(c v d) <= r_D(c) + H(d | c)`. For infinite `D` this is (F2), for finite `D` the chain rule.

**Step 3.** For the amenable group `A` let `r_A(d | c)` be the relative Kolmogorov-Sinai entropy of `(c v d)^A` over `c^A`; it is the limit of `H(d_T | c^A)/|T|` over Foelner sets `T` of `A`, and for finite `A` it is `H(d_A | c^A)/|A|`. *Then `r_A(c v d) >= r_A(c) + r_A(d | c)`.* By (F3) `r_A(c)` is the limit of `H(c_T | S)/|T|`, and `H((c v d)_T | S) = H(c_T | S) + H(d_T | c_T v S) >= H(c_T | S) + H(d_T | c^A)`. Divide by `|T|`. (There is even equality; see A. H. Dooley and G. Zhang, [arXiv:1106.0150](https://arxiv.org/abs/1106.0150), Theorem 3.4.)

**Step 4.** *If `A` is contained in `D`, then `r_D(c v d) <= r_D(c) + r_A(d | c)`. In particular `r_D(d) <= r_A(d)`.* Let `D` be infinite and `t > 0`. By (F2) it is enough to find `q` in `(c v d)^A` that generates `(c v d)^A` under `A` together with `c^A`, with `H(q | c^A) <= r_A(d | c) + t`. For infinite `A` this is (F3). For finite `A` let `E` in `S` be a fundamental domain of `A`, and let `q` be `d_A` on `E` and constant outside `E`. The information of `d_A` given `c^A` is an `A`-invariant function, so `H(q | c^A) = H(d_A | c^A)/|A|`. If `D` is finite, `d_D` is the join of the `g d_A` over the cosets `gA` in `D`, and `H(g d_A | c^D) <= H(d_A | c^A)`.

**Step 5.** *If `D` is Rokhlin-maximal and `C` in `G` is finite, then `r_D(l_C) = n h`, where `n` is the number of cosets `Dg` that meet `C`.* We may assume that `C` has one element in each of these cosets, because this does not change `(l_C)^D`. So `<=` follows from Step 1. For finite `D`, `H(l_(DC)) = n |D| h`. Let `D` be infinite, and suppose that `q` in `(l_C)^D` generates `(l_C)^D` under `D` together with `S`, and `H(q | S) < nh - 6t` with `t > 0`. If we unite small atoms, `H(q | S)` does not grow; so we may take `q` finite, with `H(l_C | q_W v S) < t` for a finite `W` in `D`. Now replace `q` by a partition that depends on finitely many coins in `DC` and finitely many of the numbers in `U^G`, and `S` by a finite partition `m_K`, where `m` is a finite partition of `U` by the coordinate at 1 and `K` in `G` is finite, so fine that the new `q` depends on the coins in `DC` and on `m_K` only. This can be done such that

    H(q | m_K) + H(l_C | q_W v m_K) < nh.

Let `K'` have one element in every coset `Dg` that meets `K`. The partition `l_C v m_(K')` generates a Bernoulli shift of `D` with base entropy `nh + |K'| H(m)`, and `q` belongs to it. By (F2), used twice, its Rokhlin entropy is at most `|K'| H(m) + H(q | m_K) + H(l_C | q_W v m_K)`, which is less. By (F1) `s(D) < oo`, a contradiction.

**The tree.** The vertices are the cosets `G_1 g` and `G_2 g`, the edges the cosets `Ag`; `Ag` joins `G_1 g` and `G_2 g`. This is the Bass-Serre tree. Call a finite `E` in `G` *connected* if the edges `Ag`, `g` in `E`, form a connected graph. Every finite set lies in a finite connected one that contains 1. A connected `E` with 1 in `E` can be written as a list `g_0 = 1, g_1, ...` such that each `g_i` is in `G_1 g_j` or `G_2 g_j` for some `j < i`.

**The quantity.** `f(c) = r_1(c) + r_2(c) - r_A(c)`, with `r_i` for `G_i`.

- (i) `f(c) <= H(c)`: `r_1(c) <= r_A(c)` by Step 4, and `r_2(c) <= H(c)` by Step 1.
- (ii) `f(c v d) <= f(c) + H(d | c)`: Step 2 for `r_1`, Steps 3 and 4 for `r_2 - r_A`.
- (iii) *If `d` is coarser than `c` and `g` is in `G_1` or `G_2`, then `f(c v gd) <= f(c)`.* Let `g` be in `G_1`. Then `r_1` does not change, by Step 1, and `r_2 - r_A` does not grow, by Steps 3 and 4.
- (iv) *If `E` is finite and connected, then `f(l_E) = h`.* By Step 5 it is `h` times the number of vertices minus the number of edges of a finite tree. `A` is Rokhlin-maximal, since it is sofic.
- (v) *If `d` is coarser than `c`, `E` is finite and connected and contains 1, then `f(c v d_E) <= f(c)`.* Apply (iii) along the list of `E`.

**The inequality of the claim.** Let `c` depend on the coins in a finite set `F`. Choose `E` finite and connected with `1` and `F` in `E`. Then `c v l_E = l_E`. So by (iv), (v) and (ii)

    h = f(c v l v l_E) <= f(c v l) <= f(c) + H(l | c).

**Proof of the theorem.** Let `L, F, W, a` be a bargain over `G`. Choose `E` finite and connected with 1 and `W` in `E`. By (v) and (i) `f(a_E) <= f(a) <= H(a)`. By the inequality for `c = a_E`, `h <= f(a_E) + H(l | a_E) <= H(a) + H(l | a_W) < h`, a contradiction. By Lemma 1 `G` is Rokhlin-maximal. QED

**Proof of the corollary.** Let `G` be an HNN extension of a Rokhlin-maximal group over an amenable subgroup. The kernel of the homomorphism to `Z` that sends the stable letter to 1 and the base group to 0 is an increasing union of iterated amalgams over amenable groups. So it is Rokhlin-maximal by the theorem and Section 1, and `G` by Section 2. Finite graphs of groups follow by induction, infinite ones by Section 1. Products with sofic groups are in Section 2. QED
