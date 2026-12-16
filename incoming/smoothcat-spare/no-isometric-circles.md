# M5, `GoodLinksHaveNoCircles`: the proof for isometric circles (ga-tarski, 16 December 2026)

By hand; read by one other AI agent (ga-l2), no gap found. It proves the statement in `MetricParts.lean` as it stands. It uses no CAT(1), no link condition, no induction on the dimension, and none of M2, M3, M4.
The girth is used only in step 6.

Notation. `x` in `Sph L G` is a vector, `x_a` its coordinates, `supp x` the set of `a` with `x_a != 0`; it is a face. `<x,y> = gramForm G x y`. `P_a(x) = <x, e_a>`.
"Cell" means: in a common face. `l` is the length of the circle `c`, `0 < l <= 2 pi`.

## 0. The class

Let `Good L G` say:
- `IsGoodLink L`, `G` symmetric, `7 <= egirth Γ`;
- `{inr u}` a face: `G u u = 1`. `{a, inr u}` a face, `a != inr u`: `G a u = 0`;
- `{inl w}` a face: `3/4 <= G w w`;
- `w != w'` and `{inl w, inl w'}` a face: `G w w = G w' w' = 1`, `G w w' = 1/2`, `Γ.Adj w w'`.

`linkGram 0` is in the class. So it is enough to show: (a) the class passes to `linkCx L a`, `linkMatrix G a`; (b) `Good` implies `IsGram`; (c) `Good` excludes circles.

*Helper.* A set of pairwise adjacent vertices with at least one element in `W` is a face. (Its part in `V` lies in `nbrs u`, so it is a face by `simplex`; then `join`.)

*(a) at `inr u0`.* `G a u0 = 0` for all `a` in the link, so the matrix does not change there. A set `q` without `u0` is a face of the link exactly if it is a face of `L` and
all its elements are adjacent to `u0` (helper). So `nbrs` in the link is `nbrs u ∩ nbrs u0`, and all conditions restrict. For `join` apply `join` of `L` to `s` and `t + u0`.

*(a) at `inl w0`.* Matrix: `G u w0 = 0` for `u` in `W`, so only entries between two vertices of `V` change. The link has no edges in `V`, because `{w, w', w0}` has three elements in `V` (`graph`).
A vertex `w` of the link has `G w w = 1`, `G w w0 = 1/2`, so the new entry is `1 - 1/4 = 3/4`. Here `3/4 <= G w w` is needed instead of `= 1`.
- `simplex`: `s + w0` lies in `nbrs u`. `chain`: `w, w0` in `nbrs u`, and `nbrs u ⊆ nbrs u'`, so `{w, w0, u'}` is a face. `join`: `join` of `L` for `s + w0` and `t`.
- `no_square`: `{a, b}` is a face of `L`. If `a` or `b` is in `W`, use the helper for `{a, b, w0}`. If both are in `V`, then `{a, b, w0} ⊆ nbrs u` is a face, so `a = b` by `graph`.

*(b)* On a face `<x,x>` is the sum of `x_u^2` over `W` and of `G w w x_w^2` for one vertex of `V`, or `x_w^2 + x_w x_w' + x_w'^2` for two. So for every `a`

    (0.1)  <x,x> >= (3/4) x_a^2 .

All entries of `G` on a face are `>= 0`. So `<x,y> >= 0` for points in one cell, and `<x,y> >= x_u y_u` for `u` in `W`.

*Spherical triangle inequality.* For three unit vectors supported in one face `arccos<x,z> <= arccos<x,y> + arccos<y,z>`. (Cauchy-Schwarz for the components orthogonal to `y`.)

*Coordinates.* For `x, y` in one cell, `t = arccos<x,y>`: `(3/4)(x_a - y_a)^2 <= <x-y,x-y> = 2 - 2 cos t <= t^2`, so

    (0.2)  |x_a - y_a| <= 2 arccos<x,y> .

## 1. Stars

**Lemma 1.** Let `0 < r <= pi`, and suppose: every `x` in one cell with `z` and with `arccos<z,x> < r` has `supp z ⊆ supp x`. Then every `x` with `d(z,x) < r` lies in one cell with `z`, and `d(z,x) = arccos<z,x>`.

*Proof.* Take a chain `z = x_0, ..., x_n = x` of length `b < r`. By induction on `i`: `x_i` is in one cell with `z`, `arccos<z,x_i>` is at most the length of the first `i` pieces, so it is `< r`, so
`supp z ⊆ supp x_i`. The face that contains `x_i` and `x_(i+1)` then contains `supp z`. Use the triangle inequality in this face. So `arccos<z,x> <= b` for every `b > d(z,x)`. The other inequality is `le`. []

(The chains of `IsCutChainMetric` grow at the front. Do the induction for the distance from the last point `z`, with chains from `x` to `z`.)

**Two uses.** (i) Every `z`, with `r = min(pi, z_a / 2 over a in supp z)`, by (0.2). So near `z` all points have `supp z ⊆ supp x`, and `x_a` is continuous for `d`.
(ii) `z = e_w` with `w` in `V`, `G w w = 1`, `r = pi/3`: if `<e_w,x> > 1/2` then `x_w > 0`, since otherwise `<e_w,x>` is `x_w'/2 <= 1/2` or `0`.

## 2. The equation along the circle

**Lemma 2.** Let `z = c(t)` and `z_a > 0`. For all small `s > 0`: `P_a(c(t+s)) + P_a(c(t-s)) = 2 cos s P_a(c(t))`.

*Proof.* Let `x = c(t-s)`, `y = c(t+s)`, `s` so small that Lemma 1 (i) applies and `2 s <= l/2`. For real `h` near 0 let `z_h = (z + h e_a) / |z + h e_a|`. It has the support of `z`, so it lies in one cell with `x`, and in one with `y`. So

    S(h) = arccos<x,z_h> + arccos<z_h,y> >= d(x,z_h) + d(z_h,y) >= d(x,y) = 2 s = S(0).

So `S'(0) = 0`. With `<x,z_h> = (cos s + h P_a(x)) / sqrt(1 + 2 h P_a(z) + h^2 G a a)` one gets `S'(0) = -(P_a(x) + P_a(y) - 2 cos s P_a(z)) / sin s`. []

For `u` in `W` let `f_u(t) = c(t)_u`. It is continuous, `>= 0`, and has period `l`. Where it is positive, `P_u(c(t)) = f_u(t)`, also at nearby times. So

    (2.1)  if f_u(t) > 0, then f_u(t+s) + f_u(t-s) = 2 cos s f_u(t) for small s.

## 3. Two lemmas about real functions

**Lemma 3.** A continuous periodic `f > 0` cannot satisfy (2.1) at every `t`. (Take a minimum: the left side is `>= 2 f(t)`.)

**Lemma 4.** Let `f` be continuous on `[a,b]`, `f(a) = f(b) = 0`, `f > 0` between, with (2.1) there. Then `b - a >= pi`.

*Proof.* Otherwise choose `k > 1` with `k (b-a) < pi`, and `g(t) = cos(k (t - (a+b)/2)) > 0` on `[a,b]`. Then `g(t+s) + g(t-s) = 2 cos(k s) g(t)`. Let `M > 0` be the maximum of `f/g`, reached at `t` in `(a,b)`. Then
`2 cos s f(t) = f(t+s) + f(t-s) <= 2 M cos(k s) g(t) = 2 cos(k s) f(t)`. But `cos(k s) < cos s` for small `s > 0`. []

So, if `f_u` is not 0, it has a zero (Lemma 3), and each maximal interval `(a,b)` with `f_u > 0` has length at least `pi`, and at most `l`.

Let `A` be the set of `u` in `W` with `f_u` not identically 0.

## 4. `A` is not empty, and its elements are pairwise adjacent

By `chain` choose `u` in `A` with `nbrs u ⊆ nbrs a` for all `a` in `A`. By `simplex` and `join`, `A ∪ nbrs u` is a face `s`. If `f_u(t) > 0`, then `supp c(t) ⊆ s`: its part in `W` lies in `A`, its part in `V` in `nbrs u`.
Take `(a,b)` as above, `b - a >= pi`. Choose `t` with `t` and `t + pi/2` in `(a,b)`. As `l >= pi`, `d(c(t), c(t + pi/2)) = pi/2`. But both points are in the cell `s`, and their product is at least
`f_u(t) f_u(t + pi/2) > 0`, so their distance is less than `pi/2`. Contradiction.

## 5. `A` contains `u, u'` with `{u, u'}` not a face

No point has both coordinates positive. Let `(a,b)` be a maximal interval for `f_u`. `f_u'` is 0 on `[a,b]`, so a maximal interval `(a',b')` for `f_u'` can be chosen in `[b, a+l]`. Both have length at least `pi`, and `l <= 2 pi`.
So `l = 2 pi`, `b = a' = a + pi`, `b' = a + 2 pi`. Let `p = c(a)`, `q = c(a + pi)`. So `d(p,q) = pi`.
Close to `p` there are points with `f_u > 0` and points with `f_u' > 0`, and by Lemma 1 (i) their supports contain `supp p`. So each element of `supp p` is adjacent to `u` and to `u'`. The same holds for `q`.
By `no_square` the elements of `supp p ∪ supp q` are pairwise adjacent. Those in `V` lie in `nbrs u`. By `simplex` and `join` the union is a face. So `<p,q> >= 0` and `d(p,q) <= pi/2`. Contradiction.

## 6. `A` is empty

All `supp c(t)` lie in `V`, so they have one or two elements. For `t'` near `t`, `supp c(t) ⊆ supp c(t')`; so a support with two elements stays the same near `t`.

*There is a time `t0` at which `c(t0)` is a vertex.* Otherwise the support is locally constant, so it is one edge `{w,w'}` for all times. Then `P_w(c(t)) = c(t)_w + c(t)_w'/2 > 0` satisfies the equation of Lemma 2 at all times. This contradicts Lemma 3.

*After a vertex.* Let `c(t0) = e_w` (up to the factor that makes the length 1). For small `s > 0` the point `c(t0+s)` is another one with `w` in its support. So `w` has an edge in `V`, and `G w w = 1`. Let `m = min(pi/3, l/2)`.
For `0 < s < m`, by Lemma 1 (ii), `c(t0+s)` has `w` in its support and `arccos<e_w, c(t0+s)> = s`. So its support is `{w, w_s}`, it does not change with `s` (the interval is connected), and with `w_s = w1` the point is

    (6.1)  c(t0+s) = (sin(pi/3 - s) e_w + sin(s) e_w1) / sin(pi/3).

By continuity this holds for `s = m` too. The same holds backwards, with an edge `{w, w2}`.

*`l < 2 pi/3` is impossible.* Then `m = l/2 < pi/3`, and `c(t0 + l/2) = c(t0 - l/2)` has two elements in its support. So `w1 = w2`, so `c(t0 + l/4) = c(t0 - l/4)`. But their distance is `l/2`.

*`l >= 2 pi/3`.* By (6.1) `c(t0 + pi/3) = e_w1`. By induction `c(t0 + k pi/3) = e_(w_k)`, with `w_k, w_(k+1)` adjacent in `Γ`, and at times between two of these the point is no vertex. As `c(t0+l)` is a vertex, `l = n pi/3` with
`2 <= n <= 6`, and `w_n = w_0`. As `c` is injective on `[t0, t0+l)`, `w_0, ..., w_(n-1)` are different. If `n = 2`, then by (6.1) `c(t0 + pi/6) = c(t0 + pi/2)`, contradiction.
If `3 <= n <= 6`, they form a cycle of length `n < 7` in `Γ`. Contradiction. []

## Files and size

- `CircleReal`: Lemmas 3 and 4. No definitions of ours. About 120 lines.
- `CircleClass`: section 0. About 350 lines.
- `CircleStar`: Lemmas 1 and 2. About 250 lines.
- `CircleLinks`: sections 4 to 6 and the final statement. About 400 lines.

These are guesses. Lemma 1 and the triangle inequality hold for every `IsGram`, with a constant in place of 2 in (0.2). Whoever writes M2 or M3 needs the same lemma, so it should be written once.
