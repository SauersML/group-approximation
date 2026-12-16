---
rg: 2
id: every-countable-group-is-a-product-of-two-sets-proof
kind: route
title: "Subgroups, quotients, and a greedy construction where square roots are few"
target: every-countable-group-is-a-product-of-two-sets
requires: []
---
This is the proof of B. G. Di Siena ([note on Problem 20.73](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/10/20.73.pdf)), in our words.

We say that `G = AB` is *exact* if every element of `G` is `ab` with `a ∈ A`, `b ∈ B` in exactly one way. A group is *good* if it has an exact factorization with two infinite factors.

**Lemma 1.** *(a) If a subgroup `H` of `G` is good, then `G` is good. (b) If a quotient of `G` is good, then `G` is good. (c) If `G` has an infinite subgroup of infinite index, then `G` is good.*

*Proof.* (a) Let `H = XY` be exact and let `T` contain one element of every coset `tH`. Then `G = (TX)Y` is exact.

(b) Let `π : G → Q` be onto and `Q = XY` exact. Let `A` contain one preimage of every element of `X`, and let `B = π^-1(Y)`. For `g ∈ G` write `π(g) = xy`, and let `a ∈ A` be the preimage of `x`. Then `a^-1 g ∈ B`. If `ab = a'b'`, then `π(a) = π(a')`, so `a = a'` and `b = b'`.

(c) `G = TH` is exact, with `T` as in (a). ∎

**Lemma 2.** *Countably infinite abelian groups are good.*

*Proof.* In `Z` every number is in exactly one way a finite sum of terms `ε_i 3^i` with `ε_i ∈ {-1, 0, 1}`. Let `X` be the set of the sums with `i` even and `Y` the set of the sums with `i` odd. Then `Z = X + Y` is exact. An infinite finitely generated abelian group maps onto `Z`, so it is good by Lemma 1(b).

Let `G` be abelian, countable and not finitely generated. Then `G` is the union of finitely generated subgroups `0 = H_0 < H_1 < H_2 < ...`. Let `T_i ⊆ H_i` contain one element of every coset of `H_(i-1)` in `H_i`, with `0 ∈ T_i`. Every `g ∈ G` is in exactly one way a finite sum of elements `t_i ∈ T_i`: for `g ∈ H_n` the element `t_n` is the one with `g - t_n ∈ H_(n-1)`, and so on; for `i > n` we have `t_i = 0`. Take the sums with `i` even and the sums with `i` odd. Both sets are infinite, as every `T_i` has at least two elements. ∎

**Lemma 3.** *Let `G` be countably infinite, and suppose that every `h ≠ 1` in `G` has only finitely many square roots. Then `G` is good.*

*Proof.* Let `A` and `B` be finite nonempty sets such that the products `ab` are pairwise different, and let `g ∈ G` with `g ∉ AB`. We look for `a ∈ G` such that `A ∪ {a}` and `B ∪ {a^-1 g}` still have pairwise different products, and such that both sets have grown. Put `b = a^-1 g`. The new products are `ab_0`, `a_0 b` and `ab = g`, with `a_0 ∈ A` and `b_0 ∈ B`. We require the following.

1. `a ∉ A` and `b ∉ B`. Then `g = ab` is different from all `a_0 b` and all `ab_0`. By assumption it is not in `AB`.
2. `ab_0 ∉ AB` and `a_0 b ∉ AB` for all `a_0 ∈ A`, `b_0 ∈ B`.
3. `ab_0 ≠ a_0 b` for all `a_0 ∈ A`, `b_0 ∈ B`.

The first two conditions exclude finitely many `a`. If `ab_0 = a_0 b = a_0 a^-1 g`, then `a a_0^-1 a b_0 = g`, so

`(a a_0^-1)² = g b_0^-1 a_0^-1`.

The right side is not 1, because `g ≠ a_0 b_0`. So by assumption the third condition also excludes only finitely many `a`. As `G` is infinite, a suitable `a` exists.

Now enumerate `G`, start with `A = B = {1}`, and in every step apply this to the first element `g` of the enumeration that is not yet a product. The unions of the sets `A` and of the sets `B` are infinite, and their product is exact. ∎

**Lemma 4.** *An infinite group `G` has an infinite abelian subgroup, or it has an infinite quotient in which all conjugacy classes except `{1}` are infinite.*

*Proof.* Let `D` be the subgroup of all elements with finite conjugacy class, that is, with a centralizer of finite index.

Let `D` be infinite. If `K` is a finite abelian subgroup of `D`, then its centralizer in `D` has finite index in `D`, so it contains an element outside `K`. Together with `K` it generates an abelian subgroup. Going on in this way, one obtains an infinite abelian subgroup, at some step or as a union.

Let `D` be finite. Then `G/D` is infinite. If `xD` has a finite conjugacy class in `G/D`, then the conjugacy class of `x` lies in finitely many cosets of `D`, so it is finite and `x ∈ D`. ∎

**Proof of the theorem.** If `G` has an infinite abelian subgroup, we can choose it countable, and `G` is good by Lemma 2 and Lemma 1(a). Otherwise let `Q` be the quotient in Lemma 4. By Lemma 1(b) it is enough that `Q` is good. If some `x ≠ 1` in `Q` has an infinite centralizer, then this centralizer has infinite index, and `Q` is good by Lemma 1(c). If all these centralizers are finite, then every `x ≠ 1` has only finitely many square roots, since they commute with `x`. So `Q` is good by Lemma 3. ∎
