---
rg: 2
id: gem-five-imitations-are-one-sentence
kind: claim
title: Sofic, hyperlinear, MF, linear sofic and weakly sofic groups are all subgroups of a quotient of a product of compact groups, and this is the weakest property of this kind
distinct_from:
  glebsky-weak-soficity-is-metric-free: "That records the same sentence for finite groups, where it is Glebsky's characterization of weak soficity. This is the version for compact groups, which also contains the unitary matrices, with a proof that uses no equations."
  gem-fixed-price-in-every-compact-group: "That asks for words with a fixed price. This says which property of a group the absence of such words is."
  gem-any-dust-gives-an-average-model: "That is the sharper form for unitary matrices alone, with an ideal in place of a normal subgroup."
---
**Status.** Complete proof below, not yet read by a second reader. For finite groups the equivalence of (b) and weak soficity is due to Glebsky (Rev. Mat. Iberoam. 39 (2023), Lemma 1.2, with J. Algebra 477 (2017)). We claim no novelty.

**In words.** Put finite worlds side by side, as many as you like. Call some moves of this big world *negligible*: what you get from negligible moves by doing one after the other, by undoing, or by looking from another place is negligible. The question behind all five properties is: does the group fit in,
if negligible differences do not count?

## Statement

For a countable group `G` the following are equivalent.

- (a) There are compact groups `K_n` with bi-invariant metrics `d_n` and maps `f_n: G -> K_n` with `d_n(f_n(g) f_n(h), f_n(gh)) -> 0` for all `g, h`, and `d_n(f_n(g), 1)` does not tend to `0` for `g != 1`.
- (b) `G` is a subgroup of `P/N`, where `P` is a product of compact groups and `N` is a normal subgroup of `P`, closed or not.
- (c) *No fixed price.* If `r_1, ..., r_m` are words that are `1` in `G`, `w` is a word that is not `1` in `G`, and `k` is a number, then in some compact group `K`, for some choice of the letters in `K`, `w` is not a product of at most `k` conjugates of the `r_i` and their inverses.

**Five lines.** Each of the five properties gives (a) or (b):
- *sofic:* `K_n` = shuffles of `N_n` cards with the share of cards that differ;
- *hyperlinear:* `K_n = U(d_n)` with the average size of the entries;
- *MF:* `K_n = U(d_n)` with the operator norm;
- *weakly sofic:* `K_n` finite, any bi-invariant metric;
- *linear sofic:* over a finite field, `K_n = GL_(d_n)` with the rank divided by `d_n`, a finite group. Over any other field: only finitely many matrices matter at a time. Their entries, the inverses of their determinants and the inverse of one nonzero minor for each rank that must stay large generate a ring `R`. For a maximal
  ideal `M` of `R` the field `R/M` is finite. Going to `R/M` makes no rank larger and keeps the chosen minors nonzero.

So a group without (b), or, what is the same, with a word `w != 1` that has a fixed price, has none of the five properties. And nothing weaker is of any use for a proof that treats all compact groups and all rulers alike: (a) is itself the property "some ruler works".

## Proof

**(a) => (b).** Let `P` be the product of the `K_n`, and `N` the set of all sequences `(k_n)` with `d_n(k_n, 1) -> 0`. By bi-invariance `N` is a normal subgroup. The map `g -> (f_n(g)) N` is a homomorphism, and it is injective.

**(b) => (c).** Choose elements of `P` that represent the images of the letters. Then all `r_i` have values in `N`, and `w` does not. A product of conjugates of the `r_i^(+-1)` in `P` is in `N`. So `w` is not such a product, for any `k`. And `P` is a compact group. Take `K = P`.

**(c) => (a).** Let `g_1, g_2, ...` be the elements of `G` other than `1`. Take countably many letters whose images generate `G`, and choose a word `v_g` for every `g` in `G`. Let `R_1 < R_2 < ...` be finite sets of words whose union is the set of all words that are `1` in `G`. Fix `k` and `j <= k`. By (c) there are a compact group `K` and
values of the letters such that the value of `v_(g_j)` is not in the set `B_k`, where `B_m` is the set of products of at most `m` conjugates of values of `r^(+-1)`, `r` in `R_k`.
- `K` may be taken metrizable. The closed normal subgroups `L` for which `K/L` is metrizable have intersection `1` and are closed under finite intersections, and `B_k` is compact. So for one of them the value of `v_(g_j)` stays outside `B_k` in `K/L`.
- Let `d` be a bi-invariant metric on `K`, `q > 0` the distance of that value from `B_k`, and `C > k/q`. Let `L(x)` be the smallest of the numbers `m + C d(x, B_m)`, `m = 0, 1, 2, ...`, with `B_0 = {1}`. Then `L` is continuous, `L(x) = 0` only for `x = 1`, `L(x^-1) = L(y x y^-1) = L(x)`, and `L(xy) <= L(x) + L(y)`, because
  `B_m B_l` is contained in `B_(m+l)`. For `r` in `R_k` we have `L(r) <= 1`. For the value of `v_(g_j)` all these numbers are at least `k`.
- So `l_(k,j) = min(1, L/k)` gives a bi-invariant metric on a compact group `K_(k,j)`, in which all `r` in `R_k` have length at most `1/k` and `v_(g_j)` has length `1`.

Let `K_k` be the product of the `K_(k,j)`, `j <= k`, with the largest of the `k` lengths, and let `f_k(g)` be the value of `v_g` in it. For `g, h` in `G` the word `v_(gh)^-1 v_g v_h` lies in `R_k` for large `k`. So `f_k` is multiplicative up to `1/k` on this pair, and `f_k(g_j)` has length `1` for all `k >= j`. QED

## What this answers, and what it does not

- *Is there one weak property behind all five?* Yes, (b), and it takes one line for each.
- *Is there one natural group that visibly does not have it?* That is `gem-one-group-defeats-all-imitation`, which is open. A better definition cannot help here: by the theorem every property that follows from (a) and fails for some `G` gives a group with a fixed price.
- *With matrices only, the answer is complete:* replace `N` by an ideal, as in `gem-any-dust-gives-an-average-model`. Then the hotel with eleven moves loses its element `c`, and Brin's group `2V` loses everything (`brin-2v-trivial-maps-to-matrix-ideal-quotients`).
- *Linear soficity stands apart.* It implies weak soficity, and we use no implication between it and the average ruler. One property for "sofic, hyperlinear, MF and linear sofic" that fails for some group would produce a group that is not linear sofic over `C`. Such groups are known in this graph only
  through a manuscript of December 2026, see `some-group-is-linear-sofic-over-no-field`.
