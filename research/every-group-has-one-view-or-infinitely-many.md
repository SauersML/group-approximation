---
rg: 2
id: every-group-has-one-view-or-infinitely-many
kind: claim
title: Every infinite, finitely generated group has one view from far away or infinitely many, and nothing in between; and if a group of exponential growth has only one view, then for each n every long enough shortest path has as many different pieces of length n as the ball of radius n has elements, on the exponential scale
distinct_from:
  one-view-from-far-away-or-infinitely-many: that decides between one and infinitely many for groups of matrices, hyperbolic groups and solvable groups; this excludes the numbers between one and infinity for every group, but does not decide.
---
**Setting.** `G` is an infinite, finitely generated group. For a finite generating set `S` let `|g|_S` be the word length. Two finite generating sets `S`, `T` *give the same view* if `|g|_S/|g|_T` converges as `g` leaves every finite subset of `G`. The classes of this equivalence relation are the *views* of `G`. Let

`d(S,T) = log limsup |g|_S/|g|_T + log limsup |g|_T/|g|_S`, for `g` leaving every finite set.

This is finite, not negative, and satisfies the triangle inequality. It is 0 if and only if `S` and `T` give the same view, so it is a distance between views. If `G` has exponential growth, let `h_S = lim (1/r) log |B_S(r)|`, where `B_S(r)` is the ball of radius `r`.

**Statement.**

1. *(One or infinitely many.)* The number of views of `G` is one or countably infinite.
2. *(No gaps.)* If `S` and `T` give different views, then for every number `x` between `0` and `d(S,T)` and every `eps > 0` there is a finite generating set `U` with `|d(S,U) - x| < eps`.
3. *(Products.)* If `G` is the direct product of two infinite groups, it has infinitely many views. So there are infinite, finitely generated groups with infinitely many views in which every element has finite order.
4. *(Poor paths give a new view.)* Let `G` have exponential growth, `S = S^(-1)`, `K >= 1`, let `n >= 1` be a whole number, and let `W_1, W_2, ...` be words in `S` whose lengths `L_i` go to infinity, such that the element spelled by `W_i` has word length at least `L_i/K`. Let `A` be the set of all elements spelled by the pieces of `n` consecutive letters of these words. If `2|A| + |S| + 1 < e^(h_S n/K)`, then `S` and `S u A` give different views, and so `G` has infinitely many.
5. *(With one view every long path is rich.)* Let `G` have exponential growth and only one view, `S = S^(-1)` and `n >= 1`. A word in `S` is *shortest* if no shorter word spells the same element. For a word `W` let `A_n(W)` be the set of elements spelled by its pieces of `n` consecutive letters. Then all but finitely many shortest words `W` satisfy `2|A_n(W)| + |S| + 1 >= e^(h_S n)`.

**What it says.** Two different rulers can always be mixed: count every step of the first list as 1 and every step of the second as `s`, and let `s` slide. The mixture then changes continuously from one to the other. Every mixture can be copied, as well as we like, by an honest list of generators. So as soon as there are two views, there is a whole road of mixtures between them, with views as close as we like to every point of it.

Parts 4 and 5 say what a group of exponential growth with a single view would have to look like. Take any list `S = S^(-1)` and any length `n`. The pieces of length `n` of every shortest path that is long enough, depending on `n`, must spell at least `(e^(h_S n) - |S| - 1)/2` different elements. The whole ball of radius `n` has about `e^(h_S n)` elements, up to factors that grow more slowly than every exponential. So on this scale every long shortest path would be as rich as the group itself. An element `w` whose powers move away at a steady speed gives the poorest paths: the words `w^i` have at most as many different pieces as `w` has letters. This is part 2 of `one-view-from-far-away-or-infinitely-many`.

**What it does not say.** We do not know whether a group without two ends can have only one view. For groups whose growth is not exponential, parts 4 and 5 say nothing.

**Known before.** Checked 16 December 2026 (web searches; the papers named here were read in part). The space of word metrics of a group, with a distance of this kind, goes back to Gromov (*Asymptotic invariants of infinite groups*, 1993), as reported by Le Donne, Pallier and Xie ([arXiv:2208.06510](https://arxiv.org/abs/2208.06510), Section 1.2). They note that all geometric metrics of a group with two ends agree up to scale and bounded error; they show that the word metrics of the lamplighter groups do not all agree in this sense, and ask whether all geometric metrics agree for certain solvable locally compact groups. For left-invariant Riemannian metrics on two classes of solvable Lie groups they prove it. For non-elementary hyperbolic groups the space of all such metrics up to scale and bounded error is unbounded and contractible, and word metrics come close to every point (Oregon-Reyes, [arXiv:2204.12545](https://arxiv.org/abs/2204.12545), Theorem 1.3 and Section 5). That large balls copy a roughly geodesic metric is stated for all groups by Cantrell and Reyes ([arXiv:2410.01965](https://arxiv.org/abs/2410.01965), Lemma 2.5); the step "Copies" in the proof is this argument for mixtures. We found no statement on the number of views for all groups.
