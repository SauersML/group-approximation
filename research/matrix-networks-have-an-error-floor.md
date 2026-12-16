---
rg: 2
id: matrix-networks-have-an-error-floor
kind: claim
root: true
title: "There are an explicit group and an explicit list of at most 1000 of its elements whose products no matrix network of any width gets right within 1/100, if the weights obey the cube bound"
distinct_from:
  non-hyperlinear-group: "That is the existence of a group without matrix models, with no numbers. This asks for one group, one short list and one number, for a class of functions that networks compute."
artifacts:
  - notes/new-branches/tables-that-matrices-cannot-learn.md
---

**OPEN.** Main question of the programme "what can a network learn about a group that no matrices can imitate?".

**In plain words.** Can we write down an infinite group and a short list of its elements for which every network of the kind that learns finite groups, however wide, gets at least one product wrong by more than 1%?

**What an answer makes possible.** One could train such networks and see a limit that no extra width repairs, and know its size in advance.

**The networks.** Let `W` be a finite list of elements of a group `G` that contains 1. A *matrix network of width d* assigns to every `x` in `W` three complex `d x d` matrices `A_x`, `B_x`, `C_x`. Its answer to the question "is `xyz = 1`?" is the number `tr(A_x B_y C_z)`, where `tr` is the trace divided by `d`. The right answer is 1 if `xyz = 1` and 0 if not. The *error* is the largest distance between the two over all `x, y, z` in `W`.

**The cube bound:** `tr(|M|^3) <= 1` for every matrix `M` that is used.

**Exact statement.** There are an explicit group `G` and an explicit list `W` of at most 1000 elements, one of them 1, such that every matrix network that satisfies the cube bound has error at least 1/100, for every width `d`.

The numbers 1000 and 1/100 fix what "short" and "wrong" mean here. They come from no theory.

**Why these networks.** For a finite group the regular representation gives error 0 with `d` the order of the group, and it satisfies the cube bound. Networks trained on finite groups were found to build representations and to use traces of products of such matrices: Chughtai, Chan and Nanda, https://arxiv.org/abs/2302.03025; Morwani and coauthors, https://arxiv.org/abs/2311.07568.

**Why a bound on the weights, and why the cube.** Without a bound, a wide network can store any finite table. The same happens if only `tr(|M|^2) <= 1` is required: put all weight into a block that takes up the share `t` of the width. There the entries may be larger by the factor `t^(-1/2)`, and the answer grows by the factor `t^(-3/2) t = t^(-1/2)`. So for small `t` every table on `W` can be stored. The same works for every exponent below 3. With the cube the two factors cancel, so 3 is exactly the border (`matrix-scores-fit-a-group-iff-hyperlinear`, part 3).

**Known.** Groups without matrix models exist (`non-hyperlinear-group`), and for some of them the obstruction lies in explicit words (`lamp-rooms-group-has-no-matrix-imitation`). If all matrices are unitary, an error floor at every width for some finite list is close to the definition of "not hyperlinear". The same is true for all networks with the cube bound: a countable group has a finite list with an error floor if and only if it is not hyperlinear (`matrix-scores-fit-a-group-iff-hyperlinear`). So lists with a floor exist. In Brin's group 2V we know a short explicit list without a number (134 elements, `list-of-134-elements-has-an-error-floor`; the proof passes to a limit and gives no number as it stands), and a number, `10^(-9)`, for a finite list whose length we cannot bound (`brin-2v-has-an-absolute-error-floor`). What is open is a short list with a number. For finite groups and matrices of a fixed small size, an explicit floor holds for the average of any number of such networks (`quasirandom-groups-need-large-matrix-blocks`).

**Sub-questions.** How much weight does a network need if it has to be exactly right? `memorising-price-tends-to-infinity-for-some-group`, `memorising-price-grows-like-a-power-for-some-group`.

**Who can use it.** People who study what networks represent inside: this would be a task where the usual solution is impossible at every width, with a known error.
