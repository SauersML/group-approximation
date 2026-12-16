# Small steps about imitation

[Chapter 1](book/01-what-imitation-means.md) of the book says what it means to imitate a group, and later chapters use three small facts about it. Here they are, with proofs: one can take one number for all elements; subgroups and products of groups that can be imitated can be imitated; and so can limits. Nothing on this page is claimed to be new. It answers Exercises 1.4 and 1.6 of the book, so try these first if you like.

![Two ways to enlarge a finite system. Left: a permutation acts on rows of j points; a row stays only if each of its points stays. Right: several systems side by side, the i-th with a share of about 1/2^i of the whole](small-steps-about-imitation.svg)

## The words

We use Definition 1.1 of the book. A family of groups `K` with distances `d` is given; multiplication by an element, from the left or from the right, does not change a distance. A countable group `G` *can be imitated* if each `g` other than 1 in `G` has a number `D_g > 0` such that for every finite set `F` in `G` and every `eps > 0` there are a `K` in the family and a map `f` from `G` to `K` with

    d(f(gh), f(g) f(h)) <= eps      for g, h in F,           d(f(g), 1) >= D_g      for g in F other than 1.

The number `D_g` must not depend on `F` or `eps`. We speak of these families:

- *sofic:* permutations of `n` points; the distance is the share of the points that go to different places;
- *hyperlinear:* unitary `n x n` matrices, with `|m|^2 = tau(m* m)`, where `tau` is the average of the diagonal entries; the distance is `|u - v|`;
- *MF:* unitary matrices again; the distance is the largest factor by which `u - v` stretches a vector;
- *linear sofic* over a field: invertible `n x n` matrices; the distance is the rank of `u - v`, divided by `n`;
- *weakly sofic:* all finite groups, with any distance as above.

## 1. One number for all

**Lemma 1.** For sofic groups one can take `D_g = 1/2` for all `g`, or any other number below 1. For hyperlinear, MF and weakly sofic groups one can take `D_g = 1` for all `g`.

*Proof.* Let `F` and `eps` be given, and let `D` be the smallest of the numbers `D_g` with `g` in `F` other than 1. We take a very good imitation and enlarge it. Each time the change is a homomorphism, so it is enough to see what it does with distances.

*Sofic.* Let a permutation `u` of `n` points act on all rows `(p_1, ..., p_j)` of `j` points, in each place separately. A row stays if each of its points stays. So if `u` moves at least the share `D` of the points, it fixes at most the share `(1 - D)^j` of the rows, and this is as small as we like for large `j`. If `u` and `v` differ on a share `e` of the points, they differ on at most a share `j e` of the rows. So first choose `j`, and then an imitation with errors at most `eps/j`.

*Hyperlinear.* For matrices `x` and `y` of size `n` and `m` let `x ⊗ y` be the matrix of size `nm` that one gets if one puts the block `x_(ij) y` in the place of each entry `x_(ij)` of `x`. Then `(x ⊗ y)(x' ⊗ y') = xx' ⊗ yy'`, so this respects products; if `x` and `y` are unitary, so is `x ⊗ y`; and `tau(x ⊗ y) = tau(x) tau(y)`. For the distances of unitary matrices this gives `|x ⊗ y - x' ⊗ y'| <= |x - x'| + |y - y'|`: change first `x` and then `y`. And `|w - 1|^2 = 2 - 2 Re tau(w)` for unitary `w`. Let `|u - 1| >= D`, so `Re tau(u) <= 1 - D^2/2`. First put `u` and the matrix 1 of the same size side by side, as two blocks of one matrix `v`. Then

    |tau(v)|^2 = |1 + tau(u)|^2 / 4 = (1 + 2 Re tau(u) + |tau(u)|^2) / 4 <= 1 - D^2/4.

Now let `w = v ⊗ v ⊗ ... ⊗ v` with `j` factors. Then `|tau(w)| = |tau(v)|^j`, and for large `j` this is at most 1/2. So `|w - 1|^2 >= 1`. The errors grow at most by the factor `j`. (Why the block 1? The matrix `u = -1` is far from 1, but `u ⊗ u = 1`.)

*MF.* If `u - 1` stretches some vector by at least `D`, then `u` has an eigenvalue `z = e^(it)` with `|z - 1| >= D`, `|t| <= π`, since `u` has an orthonormal basis of eigenvectors. Let `j` be the first number with `j |t| >= π/3`. Then `j |t| <= π`, so `|z^j - 1| >= 1`. As `|t| >= |z - 1| >= D`, we have `j <= J` for a number `J` that depends only on `D`. And `z^j` is an eigenvalue of `u ⊗ ... ⊗ u` with `j` factors. So put the matrices `u`, `u ⊗ u`, and so on up to `J` factors side by side, as blocks of one matrix. It is at distance at least 1 from 1. And errors grow at most by the factor `J`, since the estimate for the distance of `x ⊗ y` and `x' ⊗ y'` also holds for the largest stretching factor: that of `x ⊗ y` is the product of those of `x` and `y`.

*Weakly sofic.* Take an imitation with errors at most `eps D`, and divide all distances in `K` by `D`. QED

For linear sofic groups a statement of this kind needs more work. We leave it out.

## 2. Subgroups and products

**A subgroup of a group that can be imitated can be imitated.** Use the same maps, only for its elements.

**Theorem 2.** Let `G_1, G_2, ...` be finitely or infinitely many groups that can be imitated by one of the five families. Then every countable subgroup `G` of their product can be imitated by the same family.

*Proof.* An element of `G` is a list `g = (g_1, g_2, ...)`. For `g` other than 1 let `i(g)` be the first `i` with `g_i` not 1. Let `F` and `eps` be given, and let `r` be the largest of the `i(g)`, `g` in `F` other than 1. (If there is no such `g`, nothing is to be shown.) For each `i <= r` take a good imitation `f_i` of `G_i` for the `i`-th entries of the elements of `F`. We put these `r` systems *side by side, with shares*. Let the shares be `q_i = 1/2^i` for `i < r`, and let the last one be what is left, `q_r = 1/2^(r-1)`.

- For permutations: take `m_i` copies of the `i`-th set of points, such that all copies of it together are the share `q_i` of all points. This is possible: if the `i`-th set has `n_i` points, take `2^r n_1 n_2 ... n_r` points in all. Let `f(g)` act on each copy of the `i`-th set as `f_i(g_i)`. The distance of `f(g)` and `f(h)` is the sum of all `q_i d_i`, where `d_i` is the distance of `f_i(g_i)` and `f_i(h_i)`.
- For matrices do the same with blocks. In the linear sofic case the distance is again the sum of all `q_i d_i`. In the hyperlinear case its square is the sum of all `q_i d_i^2`. In the MF case it is the largest `d_i`.
- For finite groups take the product of the `r` groups, and as distance the largest `d_i`.

In all five cases the new distance is at most the largest `d_i`, and at least `q_i d_i` for each `i`. So products are right up to `eps`, and for `g` in `F` other than 1, with `i = i(g)`, the distance of `f(g)` from 1 is at least `D_(g_i) / 2^i`. This number does not depend on `F`. QED

(If there are more than countably many factors, choose for each `g` in `G` other than 1 one entry that is not 1. These are countably many entries, and they are enough to tell the elements of `G` apart.)

## 3. Limits

Let `X` be a countable set of letters, and let `L_1, L_2, ...` and `L` be groups that are generated by images of these letters. We say that `L_k` *converges* to `L` if each single word is, for all large `k`, equal to 1 in `L_k` exactly if it is equal to 1 in `L`.

**Lemma 3.** Every sequence of such groups has a part that converges. *Proof.* There are countably many words `w_1, w_2, ...` For infinitely many `k` the answer to "is `w_1 = 1` in `L_k`?" is the same. Among these, for infinitely many the answer for `w_2` is the same too, and so on. Take `k_1` from the first of these sets, a larger `k_2` from the second, and so on. Then for each word the answer in `L_(k_1), L_(k_2), ...` is constant from some place on. The words for which it is "yes" in the end form a normal subgroup of the free group with the letters `X`. The quotient is the limit. QED

**Theorem 4.** If `L_k` converges to `L` and all `L_k` are sofic, then `L` is sofic. The same holds for hyperlinear, for MF and for weakly sofic groups.

*Proof.* Choose for each `g` in `L` a word that stands for it, and let `s_k(g)` be the element of `L_k` for which the same word stands. Let `F` in `L` and `eps` be given. The words for `g`, `h` and `gh` give a word that is 1 in `L`. So for large `k`

    s_k(gh) = s_k(g) s_k(h)      for g, h in F,           s_k(g) is not 1      for g in F other than 1.

These are finitely many conditions. Take such a `k`, and a map `f` for the group `L_k`, for `eps` and for the finite set of all `s_k(g)`, `g` in `F`. The map that sends `g` to `f(s_k(g))` does what we want: products in `F` are right up to `eps`, and for `g` in `F` other than 1 the distance from 1 is at least the number in Lemma 1. *Here we need that this number is the same for all elements and all groups.* The `k` depends on `F`, and otherwise the distances could go to 0 as `F` grows. QED

**Increasing unions.** If `G` is the union of sofic subgroups `G_1`, `G_2`, ..., each contained in the next one, then `G` is sofic, and the same holds for the other three kinds. A finite set `F` lies in one `G_k`; use an imitation of `G_k`, and send all elements outside `G_k` to 1. Again `k` depends on `F`, and so one needs the common number of Lemma 1.

**Imitation without errors.** All of Sections 2 and 3 is also true, with nearly the same proofs, if one asks for more: for each finite set `F` a map to a finite group that is one-to-one on `F` and respects all products inside `F`. No distance is needed then. (In Theorem 2 take finitely many entries that tell the elements of `F` apart.)

So a finite reason exists whenever imitation of one of these kinds fails, except perhaps for linear sofic groups, for which we have not shown Lemma 1: see Theorems [5.1](book/05-how-far-from-imitable.md) and [7.2](book/07-laws-of-finiteness.md) of the book, which use what is proved here.

## Where it comes from

For sofic groups much of this is in a paper of G. Elek and E. Szabó, [arXiv:math/0305352](https://arxiv.org/abs/math/0305352) on subgroups, products and unions. The rows of points and the block 1 before the tensor power are well-known tricks. We write this from memory and have not looked up who was first.

## Who has checked this

An AI agent that played a student read the page line by line, with all constants. This reader found the proofs correct, one name wrong and some reasons missing (what `x ⊗ y` is, why one number for all is needed for unions, and smaller ones). They are added, and nobody has reread them. No human expert has checked the page.
