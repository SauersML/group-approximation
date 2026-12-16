# Many places at once: one of them is calm

This page is for a student who knows perpendicular projections, adjoints and norms of operators, and the theorem of Pythagoras. Nothing on it is claimed to be new. It explains one small argument that several of our pages use.

![Left: the space in four parts, by calm or restless at place 1 and at place 2. The shift x has no part where both are calm; the two parts where exactly one place is restless are perpendicular. Middle: they are the legs of a right triangle. Right: with N places there are N legs, and the shortest is at most d divided by the root of N](one-of-many-places-is-calm.svg)

**In one sentence.** If a move acts at `N` separate places at once and shifts a vector by only `d`, then at one of the places alone it shifts a suitable vector, made from the first one, by at most `d / sqrt(N)`. If the first vector is almost fixed at each single place, the new one is near it.

## Two places

Let `U` and `V` be two linear operators on a real or complex space with an inner product. They keep lengths, `UV = VU`, and some power of each of them is 1. Think of `U` as a move at place 1 and of `V` as the same move at place 2. Then `UV` moves both places at once.

Call a vector *calm at place 1* if `U` fixes it. If `U^k = 1`, then

    e = (1 + U + U^2 + ... + U^(k-1)) / k

is the perpendicular projection onto these vectors, and `eU = e`. Indeed `Ue = e` gives `e^2 = e`, and `e` is its own adjoint, because `U* = U^(-1) = U^(k-1)` only permutes the terms. Let `f` be the same for `V`. As `U` and `V` commute, `e`, `f`, `U`, `V` all commute.

Now take any vector `v`. Let `x = UVv - v` be the shift by both moves together, and `d = |x|`. Make `v` calm at place 2: `v_1 = f v`. Make it calm at place 1: `v_2 = e v`. Then

    U v_1 - v_1 = f (1 - e) x,        V v_2 - v_2 = e (1 - f) x.

*Proof.* On vectors that are calm at place 2, `UV` is the same as `U`. So `f x = UV f v - f v = U v_1 - v_1`. Since `eU = e`, this vector has `e`-part 0, so `1 - e` does not change it. The second formula is the same with the places exchanged.

**The point:** the two right sides are perpendicular, since `f (1 - e)` and `e (1 - f)` are projections whose product is 0. They are two perpendicular pieces of the same vector `x`. (Call the vectors perpendicular to the calm ones *restless*. The part of `x` that is calm at both places is `ef x = 0`, since `ef UV = ef`.) By Pythagoras

    |U v_1 - v_1|^2 + |V v_2 - v_2|^2  <=  d^2.

So one of the two is at most `d / sqrt(2)`.

## N places

**Lemma 1.** Let `U_1, ..., U_N` be commuting operators as above, `B = U_1 U_2 ... U_N`, and let `e_i` be the projection onto the vectors that are calm at place `i`. Let `P_i` be the product of all `e_j` with `j != i`: it calms all places but the `i`-th. Then for each vector `v`

    sum over i of |U_i P_i v - P_i v|^2  <=  |B v - v|^2.

So for at least one place `i` the vector `v_i = P_i v` satisfies `|U_i v_i - v_i| <= |B v - v| / sqrt(N)`.

*Proof.* As before, `B P_i = U_i P_i`, so `U_i P_i v - P_i v = P_i (1 - e_i) (B v - v)`. For `i != j` the projection `P_j (1 - e_j)` contains the factor `e_i`, so its product with `P_i (1 - e_i)` is 0. Add the squares with Pythagoras. QED

**Why must one calm the other places first?** Look at `N` lamps, each on or off, and give each of the `2^N` patterns a number. That is a vector `v`. Let `U_i` change the sign of all numbers that belong to patterns with lamp `i` off. Then `B` changes the sign if the number of dark lamps is odd. Let `N >= 2`, and let `v` be 1 at each pattern with exactly two dark lamps and 0 elsewhere. Then `Bv = v`, but every single `U_i` moves `v`. The projection `P_i` removes these patterns: it keeps the patterns in which all lamps are on, except perhaps lamp `i`.

**The root cannot be improved** for the vectors `P_i v`. Let the numbers be 1 for "all on", `a > 0` for each pattern with exactly one dark lamp, and 0 for the others. Then `|U_i P_i v - P_i v| = 2a` for each `i`, and `|B v - v| = 2a sqrt(N)`.

**How near is `v_i` to `v`?** If each single `U_j` shifts `v` by at most `D`, and `U_j^k = 1` for all `j`, then `e_j` shifts it by at most `kD/2`, and `P_i` by at most `N k D / 2`. This may be much larger than the gain. But the factor depends only on `N` and `k`, not on `v`. Without such a bound `v_i` may be 0, and 0 is always calm.

**Why not simply `e_i v`?** For one letter, `e_i v` is even completely calm at place `i`. The gain of `P_i` is that it uses nothing at place `i`, so it commutes with all letters there. Lemma 2 needs this.

## Several letters: one vector for all

Mostly there is not one move but a finite list `S` of `m` letters. For each letter `s` and each place `i` there is an operator `s_i` as above. Operators at different places commute; at the same place they need not. Let `B_s = s_1 s_2 ... s_N`. Lemma 1 gives a good vector for each letter, `P_(i,s) v`. We want one vector for all letters. Averaging does it.

**Lemma 2.** Suppose that each `s_i` shifts `v` by at most `D`, and let `p` be a natural number. Then there are a place `i` and a vector `v_i` with

    sum over s of |s_i v_i - v_i|^2  <=  (2/N) · sum over s of |B_s v - v|^2  +  m^2 D^2 / p,

and `|v_i - v| <= p N k D / 2`, if the `k`-th power of each `s_i` is 1.

*Proof.* Let `Q_i` be the average of the `m` projections `P_(i,s)`, and `v_i = Q_i^p v`. All of `P_(i,s)` and `Q_i` commute with all letters at place `i`.

*A high power of the average almost lies in each of the projections.* We have `0 <= Q_i <= 1`, and `1 - P_(i,s) <= m (1 - Q_i)`, because `1 - Q_i` is the average of the `1 - P_(i,s)`. So for each vector `w`

    |(1 - P_(i,s)) Q_i^p w|^2  <=  m <(1 - Q_i) Q_i^(2p) w, w>  <=  m |w|^2 / (2p),

with the following reason. Put `a_n = <(1 - Q_i) Q_i^n w, w>`. Then `a_n - a_(n+1) = <(1 - Q_i)^2 Q_i^n w, w> >= 0`, and `a_0 + ... + a_(2p-1) = |w|^2 - <Q_i^(2p) w, w> <= |w|^2`. The numbers `a_n` do not grow, so `2p a_(2p) <= |w|^2`.

So `(1 - P_(i,s)) Q_i^p` has norm at most `sqrt(m/(2p))`, and so has its adjoint `Q_i^p (1 - P_(i,s))`.

Now put `y = s_i v - v`. Then `s_i v_i - v_i = Q_i^p y = Q_i^p P_(i,s) y + Q_i^p (1 - P_(i,s)) y`, so

    |s_i v_i - v_i|  <=  |P_(i,s) y| + sqrt(m/(2p)) D.

Here `P_(i,s) y = s_i P_(i,s) v - P_(i,s) v` is the vector of Lemma 1. Square with `(a+b)^2 <= 2a^2 + 2b^2` and add over all `s` and `i`. By Lemma 1 the sum is at most `2 · (sum over s of |B_s v - v|^2) + N m · m D^2 / p`. One of the `N` places has at most the `N`-th part. For the distance, each `P_(i,s)` shifts `v` by at most `N k D / 2`, so `Q_i` does, and `Q_i^p` by at most `p` times as much. QED

## What it is good for

Let a group be generated by a finite list `S` of letters of finite order, and let it act by operators that keep lengths. Call `E(v)`, with `E(v)^2 = sum over s of |s v - v|^2`, the *restlessness* of `v`. Suppose that the letters can be copied to `N` separate places, and that all `N` copies of a letter together are a word of at most `c` letters. Then `|B_s v - v| <= c E(v)`. Each single copy is also some word, so the `D` of Lemma 2 is at most `L E(v)` with a constant `L`. **So copying pays if `c` is smaller than about `sqrt(N)`:** if `N >= 16 m c^2` and `p >= 8 m^2 L^2`, Lemma 2 gives a place `i` and a vector `v_i` whose restlessness at place `i` is at most `E(v)/2`. Its distance from `v` is at most `C E(v)`, where `C` does not depend on `v`.

If place `i` looks like the whole, one can start again inside it, and so on. The distances halve each time. So one gets a vector that is as calm as one likes at a place deep inside, and still within `2C E(v)` of `v`. Two uses:

1. **A group that is not amenable.** The page [contracting-group-that-is-not-amenable](../research/contracting-group-that-is-not-amenable.md) treats a group of symmetries of a tree. There all copies at the marked places of the first generation together cost at most 9 letters (that page calls them generators), for `N > 81` places. One generation may not be enough for the condition above. But `l` generations at once cost at most `9^l` letters for `N^l` places, and `N^l >= 16 m 81^l` for large `l`, as `81 < N`. One goes down the tree, from place to place, and the vectors converge. In the space `l^2(G)` the limit must be 0, and it is near the first vector. So no vector of length 1 was almost fixed, and [this means](runs-away.md) that `G` is not amenable.
2. **Groups without matrix models.** In [cheap-symmetric-copies-kill-matrix-models](../research/cheap-symmetric-copies-kill-matrix-models.md) the vectors are lists of matrices. A variant of Lemma 2, with small errors, makes such a list calmer by any wanted factor; the new list stays near the old one moved by a fixed group element. This is one step of the proof that certain groups are not hyperlinear. The sharper version, with one copying map below `sqrt(N)`, is [one-mirrored-cheap-copy-excludes-matrix-models](../research/one-mirrored-cheap-copy-excludes-matrix-models.md).

## Who has checked this

One AI agent besides the author read the page against both sources. The reader found both lemmas, their proofs and the constants correct, and asked for reasons, a better example and a more exact description of the uses. These repairs are made, and nobody has reread them. A small program tested both lemmas on random examples with three places and two letters. No human expert has checked the page. We have not found this argument in a textbook, but we made only one short search; its parts are in every course.
