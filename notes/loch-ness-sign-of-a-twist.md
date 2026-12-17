# The sign of a twist

This is the argument in words behind `GroupApproximation/LochNess/SignedCircle.lean` (`exists_signs`) and `AllFinite.lean`.
Lean follows the second half of section 3, which needs no orientation of the plane.

**Setting.** `S` is an oriented surface, `p` a point of it, `F` the group of the universal covering of `S - p`,
acting on the plane. `W` is the set of images of one simple closed curve `c` under the homeomorphisms of `S`
that fix `p` and preserve the orientation; any two different elements of `W` cross. For `w` in `W` take a line
over `w` and a generator `x` of its stabilizer. The line has the ends `x^-` and `x^+`, and the direction from
`x^-` to `x^+` gives it a left and a right side. For `u` in `W` a *lift of `u` across `x`* is a line over `u`
that crosses the line of `x`. It has one end on the left of `x` and one on the right.

**1. Definition.** Take coordinates on the two arcs between `x^-` and `x^+` on the circle at infinity, `A` on the
left and `B` on the right, in which `x` acts as `t -> t + 1` on both. (In the frame `x(z) = K z` with `K > 1` they
are `log |z| / log K`.) For lifts `U`, `V` of `u`, `v` across `x` let

    a = A(V) - A(U),   b = B(V) - B(U),   s = b - a = (B - A)(V) - (B - A)(U).

The line `x^i U` crosses `V` if and only if `i` lies strictly between `a` and `b`. So the twist number `N` of `u`
and `v` at `w`, the number of these `i`, differs from `|s|` by at most 1. The **sign** is the sign of `s`. In the
annulus `plane / <x>` the images of `U` and `V` run from the left end to the right end, and `s` says how far, and
in which direction along the core, the second is turned against the first.

**2. Choices.**
(a) For `x^-1` in place of `x` left and right change places and the direction is reversed. So the new `A` is `-B`,
the new `B` is `-A`, and `B - A` is unchanged.
(b) Let `U`, `U'` be two lifts of the same `u` across `x`. Since `u` is simple, no `x^i U` crosses `U'`, so no
integer lies strictly between the two numbers, and `|s| <= 1` for this pair. So another choice of lifts changes
`s` by at most 2. So the sign is well defined for `N >= 3`, since then `|s| > 2`. For `N = 1` and `N = 2` it can
depend on the lifts.
(c) For fixed lifts `s` is exactly additive, `s(U,V) + s(V,Z) = s(U,Z)`, and `s(V,U) = -s(U,V)`.
(d) The coordinates are not unique: one can change `A` and `B` by homeomorphisms of the line that commute with
`t -> t + 1`. This changes `a` and `b` by less than 1 each, so `s` by less than 2. For fixed lifts with `N >= 1` the
sign stays the same, because the equivalence in section 3 describes it without coordinates.

**3. Homeomorphisms keep the sign.** Let `h` fix `p` and preserve the orientation, let `k` be a lift of `h` to the
plane and `f(g) = k g k^-1`. *Claim: if `N >= 1`, then `f(x)`, `k(U)`, `k(V)` give the same sign as `x`, `U`,
`V`.* Take `i` strictly between `a` and `b`, and let `e` be the end of `x^i U` on the left of `x`. Its coordinate
is `A(U) + i`, and this is larger than `A(V)` if and only if `i > a`, that is, `a < i < b`. So

    s > 0   if and only if   e and x^+ lie on the same side of V.

A homeomorphism of the plane keeps the relation "same side of `V`" and the crossings. So it is enough that `k`
carries the left side of `x` to the left side of `f(x)`. This holds because `k` preserves the orientation and
carries the direction of `x` to that of `f(x)`. (`k` of the line of `x` need not be geodesic. But it is a line
with the stabilizer `<f(x)>`, and it has the same two sides near the two ends of the annulus `plane / <f(x)>`. Only
the ends of lines over elements of `W` are used, that is, fixed points of elements `g`; `k` carries those of `g` to
those of `f(g)`. An extension of `k` to the whole circle at infinity is not needed.)

*The same without an orientation of the plane; this is the way for Lean.* Here `c` cuts off a compact piece that
contains `p`, and the other side is not compact. Let `r` be the loop around `p`.
(i) Every homomorphism `F -> Z` has the same value on `c`, suitably directed, and on `r`, because `c` and `r` bound
the compact piece without a disc around `p`. Some homomorphism `X` has `X(r) = 2`: `S` is not compact, so the class
of `r` generates a direct summand of `H_1(S - p)`.
(ii) `f(r)` is conjugate to `r`, not to `r^-1`, because `h` keeps winding numbers around `p`. So `X(f(c)) =
X(f(r)) = X(r) = X(c)`, by (i) for the homomorphism `X f`. Hence `f(c)` is never conjugate to `c^-1`: every
element of `W` has a direction, and `f` keeps it.
(iii) `h` carries the compact side of a curve to the compact side.
So we may define: `x` has the direction of (ii), and "left" is the compact side. By (ii) and (iii) `f` keeps both.
The orientation of `S` is used at `p` only.

**4. What it is for.** `W` with the twist numbers is a projection system. After the usual change by a bounded
amount the distances `d_w(x,y)` satisfy: for three elements `x, y, z` all `w`, up to a bounded number of levels,
are of one of three kinds, "w sees y and z alike", "w sees x and z alike", "w sees x and y alike". The elements
`x`, `y`, `z` themselves count among the exceptions. "Alike" means
that all distances at `w` are equal, so the twist number between the two is at most a constant `T`. Choose a set
`L` of levels, all larger than `T` plus a constant, and elements `g_l` of an arbitrary group `G`. For `w` with
`d_w(x,y) = l` in `L` put

    val_w(x,y) = g_l   if the sign of (w; x, y) is +,      g_l^-1   if it is -.

By 2 and 3: `val` is invariant; `val_w(y,x) = val_w(x,y)^-1`; and `val_w(x,y) = val_w(x,z)` if `w` sees `y` and
`z` alike, since `s` changes by less than its size. Let `word(x,y)` be the product of all `val_w(x,y)`, in the
order of the `w` on the way from `x` to `y`. If no exceptional level is in `L`, the way from `x` to `y` is `P`
followed by `Q`, where `P` sees `y, z` alike and `Q` sees `x, z` alike. (No `q` of `Q` comes before a `p` of `P`.
Otherwise `q` sees `p` and `y` alike, so `d_q(p,z) = d_q(y,z)` is large. Then `p` sees `q` and `z` alike, and
`d_p(x,y) = d_p(z,y)` is small, a contradiction.) The way from `y` to `z` is `Q` backwards
followed by `R`, and the way from `x` to `z` is `P` followed by `R`. The values on `Q` backwards are the inverses.
So `word(x,y) word(y,z) = word(x,z)` in every group `G`. Without signs the same proof needs `g_l^2 = 1`.

A product of twists that passes exactly one `w` of level `l` in `L` has the word `g_l` or `g_l^-1`. The sign need
not be known: levels of different generators are different, so we choose `g_l` afterwards such that the word is the
wanted element. The limit over infinitely many disjoint sets `L` is then a homomorphism onto `G`, for every finite
group `G`, as in the case of involutions.
