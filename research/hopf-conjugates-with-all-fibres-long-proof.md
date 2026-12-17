---
rg: 2
id: hopf-conjugates-with-all-fibres-long-proof
kind: route
title: "Wind the fibres around a disc, squeeze the disc, unwind it while it is small, let it grow again; put such boxes at different heights over a covering of the base"
target: hopf-conjugates-with-all-fibres-long
requires: []
---

`p: S^3 -> B` is the Hopf fibration, and `dl = p*(w)`, where `w` is the round area form of total area 1 on the sphere `B`.

## The box

Let `D` be a round disc in `B` of area `a`, with coordinates `(m, theta)`, `m` the area inside the circle through the point. Then `w = dm d(theta)/(2 pi)`, and over `D` there is a coordinate `z` on the fibres (mod 1) with `l = dz + (m/2 pi) d theta`. Fix `0 < m_0 < m_1 < m_2 < a`, a whole number `N >= 1` and `0 < h < 1`. Let `v(m)` be smooth with `v = N` for `m <= m_1`, `v = 0` for `m >= m_2`, and `0 <= v <= N`. Let `s` be a radial diffeomorphism of `D` that is the identity near the edge and maps `{m <= m_2}` into `{m < h/(8N)}`; write `s(m)` for the new area.

For `z` in `[c, c+h]` define diffeomorphisms `f_z` of `D`. Each of the following steps takes one quarter of the interval, with a smooth step function that is constant near the ends of the quarter and has slope at most `8/h`:

1. turn the circle `m` by the angle `2 pi v(m) x`, with `x` from 0 to 1;
2. move radially from the identity to `s`;
3. at the place `s(m)`, turn back from the angle `2 pi v(m)` to 0;
4. move radially from `s` back to the identity.

All `f_z` have compact support in `D`, and `f_z = id` for `z` near `c` and near `c+h`. So `g(u,z) = (f_z(u), z)` in the box, `g = id` outside, is a diffeomorphism of `S^3`. Along `X = g_*Z` we have `dz(X) = 1` in the box, so `l(X) = 1 + (m/2 pi) theta'`, where `m` is the present place. This gives

- in step 1, `l(X) >= 1`; in steps 2 and 4, `l(X) = 1`;
- in step 3, `l(X) >= 1 - v(m) s(m) (8/h) > 0`, since `s(m) < h/(8N)` where `v(m) != 0`.

The orbit that enters at `(m, theta)` leaves at the same point. It has `l`-length `h + v(m)(m - s(m))` in the box. For `m_0 <= m <= m_1` this is at least `h + N m_0 - h/8 >= N m_0`.

## The covering

Take round discs of one small radius `r` whose centres form an `r/8`-separated `r/8`-net, with `m_0`, `m_1` the areas at the radii `r/4` and `3r/4`. Each point `u` has a centre at a distance between `3r/8` and `5r/8`: take the centre nearest to a point at distance `r/2` from `u`. So the rings `m_0 <= m <= m_1` cover `B`. Each disc meets at most `k` others, with an absolute constant `k`.

On the intersection of two of the discs, which is connected, their `z`-coordinates differ by a function whose oscillation is at most a constant times `r^2`, because both forms `(m/2 pi) d theta` have size at most a constant times `r`. Take `r` so small that this is below `1/(10k)`, and `h = 1/(10k)`. Choose the heights `c_j` one after the other. Each earlier neighbour forbids an arc of length at most `2h + 1/(10k) = 3/(10k)`, all together at most `3/10` of the circle. So the boxes can be made disjoint.

Put the device with `N >= K/m_0` into each of them. An orbit of `X` leaves each box over the point at which it entered. So every orbit gains at least `N m_0 >= K` in one box, and `l(X) > 0` everywhere. QED
