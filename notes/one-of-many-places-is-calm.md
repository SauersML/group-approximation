# Many places at once: one of them is calm

This page is for a student who knows perpendicular projections, adjoints and norms of operators, and the theorem of Pythagoras; for the theorem at the end also generators and homomorphisms of groups. It explains one small argument that several of our pages use. At the end stands a theorem: let a group copy itself cheaply to many places. Then for each point of each action on such a space, infinitely many elements of the group move this point only a little. So the group is not amenable. The first half is not claimed to be new; for the theorem see "Where it comes from".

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

## Several letters, and maps that need not fix 0

From now on the moves may also shift the point 0. An *affine map* of a space `H` with an inner product is a map `x -> Tx + b`, where `T` is linear; `T` is its *linear part*. It is an *affine isometry* if `T` keeps lengths and has an inverse.

**Averages.** Let `A` be a finite group of affine isometries. For a point `x` let `Mx` be the average of all points `ax`, `a` in `A`. Affine maps respect averages. So:

- each element of `A` fixes the point `Mx`, since it only permutes the points `ax`;
- if an affine map commutes with all elements of `A`, it commutes with `M`;
- `M` is affine, and its linear part `P` is the average of the linear parts of the elements of `A`. As before, `P` is the perpendicular projection onto the vectors that all these linear parts fix. So `|Mx - My| = |P(x - y)| <= |x - y|`.

Mostly there is not one move but a list of `m` letters. We want one point that is good for all of them.

**Lemma 2.** For each of `m` letters `s` and each of `N` places `i` let `s_i` be an affine isometry of finite order. Those at different places commute, also for different letters; at the same place they need not. Let `B_s = s_1 s_2 ... s_N`, and let `A_s` be the group generated by `s_1, ..., s_N`; it is finite. Let `v` be a point with

    |B_s v - v| <= d    and    |a v - v| <= D        for all letters s and all a in A_s.

Then there is a place `i`, and for each `p = 0, 1, 2, ...` there is a point `v_i` with `|v_i - v| <= p D` and

    |s_i v_i - v_i|  <=  d sqrt(m/N) + D sqrt(m/(2p+1))        for all letters s.

*Proof.* Let `M_(i,s)` be the average over the group generated by all `s_j` with `j != i`, and `P_(i,s)` its linear part. It calms all places but the `i`-th for the letter `s`. It commutes with all letters at place `i`.

*What the projections see.* Fix `s` and put `x = B_s v - v`. All `s_j` with `j != i` fix the point `M_(i,s) v`, so `B_s` moves it in the same way as `s_i` does. As `B_s` and `s_i` commute with `M_(i,s)`, we get

    P_(i,s) x  =  M_(i,s) B_s v - M_(i,s) v  =  M_(i,s) s_i v - M_(i,s) v  =  P_(i,s) (s_i v - v).

*These vectors are perpendicular for different places.* Let `i != j`. The projections `P_(i,s)` and `P_(j,s)` commute, so their product is the projection onto the vectors that the linear parts of both groups fix, that is, of all of `A_s`. So it is the linear part `P` of the average `M` over `A_s`. And `Px = M B_s v - M v = 0`, since `B_s` only permutes the elements of `A_s`. So `<P_(i,s) x, P_(j,s) x> = <Px, x> = 0`. Also the rest, `x` minus the sum of all `P_(i,s) x`, is perpendicular to each `P_(j,s) x`, since `<x, P_(j,s) x> = |P_(j,s) x|^2`. So by Pythagoras the sum of all `|P_(i,s) x|^2` over the places `i` is at most `|x|^2 <= d^2`. Add over the `m` letters. The total is at most `m d^2`, so at one place `i` the sum over the letters is at most `m d^2 / N`. We keep this place. Then

    |P_(i,s) (s_i v - v)|  <=  d sqrt(m/N)        for all letters s.        (1)

*One average for all letters.* Let `M_i` be the average of the `m` maps `M_(i,s)`, and `Q` its linear part, the average of the projections `P_(i,s)`. Put `v_i = M_i^p v`. As `M_i` commutes with all letters at place `i`,

    s_i v_i - v_i  =  M_i^p s_i v - M_i^p v  =  Q^p (s_i v - v).

*A high power of `Q` nearly kills what one of the projections kills.* We claim that for all vectors `w` and all letters `s`

    |Q^p (1 - P_(i,s)) w|  <=  sqrt(m/(2p+1)) |w|.        (2)

The adjoint of `Q^p (1 - P_(i,s))` is `(1 - P_(i,s)) Q^p`. So it is enough to show the bound for this operator. For each vector `z` the number `|(1 - P_(i,s)) z|^2 = <(1 - P_(i,s)) z, z>` is one of `m` terms that are not negative and have the sum `m <(1 - Q) z, z>`. With `z = Q^p w` this gives

    |(1 - P_(i,s)) Q^p w|^2  <=  m a_(2p),        where a_n = <(1 - Q) Q^n w, w>.

The numbers `a_n` do not grow: `a_n - a_(n+1) = <(1 - Q)^2 Q^n w, w>`. For `n = 2k` this is `|y|^2` with `y = (1 - Q) Q^k w`, and for `n = 2k + 1` it is `<Qy, y>`. Both are at least 0. And `a_0 + a_1 + ... + a_(2p) = |w|^2 - <Q^(2p+1) w, w> <= |w|^2`. So `(2p + 1) a_(2p) <= |w|^2`. This proves (2).

*The end.* Split `s_i v - v` into its parts under `P_(i,s)` and `1 - P_(i,s)`. By (1), and as `Q^p` makes no vector longer, the first part contributes at most `d sqrt(m/N)`. By (2) the second contributes at most `sqrt(m/(2p+1)) |s_i v - v|`, and `|s_i v - v| <= D`. For the distance: `M_i v` is an average of points `av` with `|av - v| <= D`, so `|M_i v - v| <= D`. As `M_i` moves no two points apart, each further step is at most `D` too. QED

## Going down: a theorem

**Theorem.** Let `G` be a group that is not abelian, generated by finitely many elements `s` of finite order, the *letters*. Suppose that `G` contains `N` commuting copies of itself: for each of `N` places `y` there is an injective homomorphism `g -> g_y` from `G` to `G`, and `g_y` commutes with `h_z` if `y != z`. Suppose that for each letter `s` the product of all its copies `s_y` is a product of at most `c` letters and inverses of letters, where `c >= 1` and

    c^2 < N.

Then there is a number `K` with the following property. Whenever `G` acts by affine isometries on a space with an inner product, and `v` is a point, infinitely many `g` in `G` satisfy

    |g v - v|  <=  K · max over the letters s of |s v - v|.

Nothing is assumed about the action, and `K` is the same for all of them.

*Proof.* Let `m` be the number of letters, and `E(v)` the largest `|sv - v|`. A product of `n` letters and inverses moves `v` by at most `n E(v)`.

*Step 1: many places.* The map `Delta(g)`, the product of all copies `g_y`, is a homomorphism, since the copies commute. For a word `u = y_1 y_2 ... y_l` of places let `g_u` be the copy at `y_1` of the copy at `y_2` ... of the copy at `y_l` of `g`. These are `N^l` copies of `G`, and copies at different words commute: look at the first position where the words differ. The product of all `g_u` is `Delta(Delta(...(g)))`, with `l` times `Delta`. If `g` is a letter, this is a product of at most `c^l` letters and inverses. As `c^2 < N`, we can fix a length `l >= 1` with `16 m c^(2l) <= N^l`.

*Step 2: one of them is calmer.* We use Lemma 2 for the `N^l` places `u` and the maps `s_u`. In it `d = c^l E(v)` is allowed, so the first term is at most `c^l E(v) sqrt(m/N^l) <= E(v)/4`. Inside `G` the elements `s_u` of one letter `s` commute and have finite order, so they generate a finite group. These `m` finite groups depend only on `G`, its letters and its copies. For some `L` each of their elements is a product of at most `L` letters and inverses. The groups `A_s` of Lemma 2 are their images. So `D = L E(v)` is allowed. Fix `p` with `2p + 1 >= 16 m L^2`. Then the second term is at most `E(v)/4`, too. With `C = pL` this says:

> For each action of `G` by affine isometries and each point `v` there are a word `u` of length `l` and a point `v'` with `|v' - v| <= C E(v)` and `|s_u v' - v'| <= E(v)/2` for all letters `s`.

The numbers `l`, `L`, `p` and `C` depend on `G`, its letters and its copies, but not on the action.

*Step 3: again and again.* Let an action and a point `v` be given, and `E = E(v)`. Begin with `f_0(g) = g` and `v_0 = v`. Suppose that we have an injective homomorphism `f_k` from `G` to `G` and a point `v_k` that all `f_k(s)` move by at most `E/2^k`. Let `g` act as `f_k(g)`, and use Step 2 for this action and the point `v_k`. It gives a word `u` and a new point `v_(k+1)`. Put `f_(k+1)(g) = f_k(g_u)`. Then all `f_(k+1)(s)` move `v_(k+1)` by at most `E/2^(k+1)`, and `|v_(k+1) - v_k| <= C E / 2^k`.

So all points `v_k` stay within `2C E` of `v`. The elements `f_k(s)` hardly move `v_k`, so they move `v` itself only a little:

    |f_k(s) v - v|  <=  |f_k(s) v_k - v_k| + 2 |v_k - v|  <=  (1 + 4C) E.

This is the claim with `K = 1 + 4C`, if the `f_k(s)` are infinitely many elements.

*Step 4: they are infinitely many.* Suppose not. Then only finitely many lists of values `f_k(s)`, `s` a letter, are possible. So there are `k < n` with `f_k(s) = f_n(s)` for all letters `s`, so `f_k = f_n`. By construction `f_n(g) = f_k(h(g)_y)` for one place `y`, the first one of the word chosen after `f_k`, and a homomorphism `h` from `G` to `G`. As `f_k` is injective, `g = h(g)_y` for all `g`. So the copy at `y` is all of `G`. As `N >= 2`, there is another place `z`. The copy at `z` commutes with the copy at `y`, that is, with all of `G`. So it is abelian. But it is isomorphic to `G`, a contradiction. QED

The points `v_k` need not converge to a point of the space, and we do not need it.

## Three consequences

Let `G` and `K` be as in the theorem.

**1. No set has a small edge.** For each finite set `F` in `G`, not empty, there is a letter `s` with

    |sF △ F|  >=  (2/K^2) |F|.

So `G` is not amenable (see [Small edges](small-edges.md)). *Proof.* Let `G` act on the functions on `G` with finite sum of squares by `(gf)(x) = f(g^(-1)x)`, and let `v` be 1 on `F` and 0 elsewhere. Then `|gv - v|^2 = |gF △ F|`. This is `2|F|` if `gF` and `F` have no common point, and they have one only if `g = ab^(-1)` with `a`, `b` in `F`. These are finitely many `g`. So the theorem gives a `g` with `2|F| = |gF △ F| <= K^2 · max |sF △ F|`. QED

**2. No proper action.** An action by affine isometries on a Hilbert space is *proper* if for each point `v` and each `r` only finitely many `g` satisfy `|gv - v| <= r`. By the theorem `G` has no such action. In other words, `G` does not have the *Haagerup property*.

**3. A gap.** Let `G` act on a Hilbert space by linear maps that keep lengths, such that for all vectors `v`, `w` the numbers `<gv, w>` tend to 0: for each `eps > 0` only finitely many `g` satisfy `|<gv, w>| > eps`. Then `|v| <= K · max |sv - v|` for each vector `v`. *Proof.* For all `g` but finitely many the real part of `<gv, v>` is at most `|v|^2/2`. Then `|gv - v|^2 = 2|v|^2 - 2 Re <gv, v> >= |v|^2`. By the theorem one of these `g` moves `v` by at most `K · max |sv - v|`. QED

## In Lean

The AI agent tt-gen has written the theorem and most of its consequences in Lean.

- [CalmCopies.lean](../GroupApproximation/Contracting/CalmCopies.lean), `calm_copy`: this is Step 2 of the proof. It is Lemma 2 with the numbers that this step needs, not with all constants.
- [SpectralGap.lean](../GroupApproximation/Contracting/SpectralGap.lean): the assumptions are the structure `SelfCopies`. `exists_infinite_point` is the theorem, for real spaces; each complex space is also a real one. `not_isAmenable` and `not_hasHaagerupProperty` say that `G` is not amenable and does not have the Haagerup property. `spectral_gap` is consequence 3 for complex spaces, with some number `d > 0` in the place of `1/K`.
- [Gap.lean](../GroupApproximation/Contracting/Gap.lean), `exists_contracting_with_gap`: there is a contracting group with all these properties. It has 82 places.

The bound `(2/K^2) |F|` of consequence 1 is not in Lean.

## Where it is used

- **A group of symmetries of a tree.** The page [contracting-group-that-is-not-amenable](../research/contracting-group-that-is-not-amenable.md) treats a group generated by finitely many elements of finite order. This group is not abelian. It contains commuting copies of itself at `N >= 82` marked places, and all copies of a letter together are a product of at most 9 letters. As `81 < 82`, the theorem applies.
- **Groups without matrix models.** In [cheap-symmetric-copies-kill-matrix-models](../research/cheap-symmetric-copies-kill-matrix-models.md) the vectors are lists of matrices. A variant of Lemma 2, with small errors, makes such a list calmer by any wanted factor; the new list stays near the old one moved by a fixed group element. This is one step of the proof that certain groups are not hyperlinear. The sharper version, with one copying map below `sqrt(N)`, is [one-mirrored-cheap-copy-excludes-matrix-models](../research/one-mirrored-cheap-copy-excludes-matrix-models.md).

## Where it comes from

The averages, the projections and the theorem of Pythagoras are in every course. Consequence 2, for finitely generated groups with finite abelianization, was proved before in this repository, in [proper-actions-make-every-copying-expensive](../research/proper-actions-make-every-copying-expensive.md), by the same idea of averaging again and again; that page also treats other spaces than Hilbert spaces. Consequences 1 and 3 were proved for the group of symmetries of a tree on the page named above. The theorem in this form, one statement for every action, and the short end of its proof without a limit point are due to the AI agent tt-gen of this project. In a few short searches we found no earlier statement of the theorem; we saw excerpts only.

## Who has checked this

An AI agent besides the author read the first version of this page, with Lemma 1 and an older form of Lemma 2, and found both correct. Lemma 2 for affine maps, the theorem and its consequences came later. The author checked the argument of tt-gen by hand, and a second fresh AI agent read this half line by line. It found the theorem, all proofs and all constants correct, and asked for some missing reasons and clearer words. These repairs are made, and nobody has reread them. A small program tested both lemmas on random examples with three places and two letters. tt-gen reports that the Lean files use only the three usual axioms (`propext`, `Classical.choice`, `Quot.sound`), and that the AI agent lean-reader found the statements right. The files were built without errors on GitHub (run 49782804705, a shared builder, commit ea19edd47, with the same three files as on main). A second check has been made since then: tt-gen reports that a fresh build at commit 924ccce39, with a check of the compiled files by `leanchecker`, passed for `spectral_gap`, `not_hasHaagerupProperty` and `exists_contracting_with_gap`, with the three usual axioms each. Two limits: the compiled files of Mathlib were not checked again, and `leanchecker` uses Lean's own kernel, so it is not an independent program. The author of this page compared the statements with the page. No human expert has checked the page.
