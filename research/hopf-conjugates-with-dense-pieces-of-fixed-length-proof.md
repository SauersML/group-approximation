---
rg: 2
id: hopf-conjugates-with-dense-pieces-of-fixed-length-proof
kind: route
title: "Let every orbit make many turns in fixed solid tori, and move the sphere once so that one full turn passes close to every point"
target: hopf-conjugates-with-dense-pieces-of-fixed-length
requires: []
---

This uses the discs and the disjoint boxes from `hopf-conjugates-with-all-fibres-long-proof`. They do not depend on `N`.

## The fields before the last move

Change the device of that proof as follows. The function `v = v_N` is `N` on the ring `m_0 <= m <= m_1`, and 0 for `m <= m_0/2` and for `m >= m_2`. Step 1 turns by `2 pi v_N`. Step 2 squeezes `{m <= m_2}` radially into a disc so small that `N` turns in it have length at most 1. Step 3 turns back there, and step 4 undoes the squeezing. The sign of `l(X)` plays no role now. This gives a diffeomorphism `g_N` and a field `g_N*Z`.

Let `V_j` be the part of box `j` that belongs to step 1, over the ring `m_0/2 <= m <= m_2`. It is an annulus times an interval, so a solid torus, with an angle `theta`. It does not depend on `N`.

## The move

Choose an `e/2`-net `x_1, ..., x_q` in `S^3` and disjoint closed intervals `I_1, ..., I_q` of angles. For each `i` the pieces `{theta in I_i}` of all the `V_j` are balls. Join them by thin tubes to one closed ball `W_i`, so that the `W_i` are disjoint. Any two families of `q` disjoint closed balls in `S^3` are isotopic, so some diffeomorphism `H` of `S^3` carries each `W_i` into the ball of radius `e/4` around `x_i`. `H` does not depend on `N`.

An orbit piece that makes a full turn in some `V_j` meets every `W_i`. So its image under `H` comes within `e/4` of every `x_i`, and it is `e`-dense.

## The length T

Take the flow along `H_*(g_N*Z)` with unit speed, and `N >= 2`. An orbit leaves each box over the point at which it entered. In one passage of the fibre direction, everything outside the steps 1 has a length bounded by a constant that does not depend on `N`: outside the boxes nothing moves in the base, in steps 2 and 4 the motion is radial, and in step 3 the turns have total length at most 1. A stretch of a step 1 without a full turn has at most about the length of one circumference. The number of boxes is fixed.

The rings `m_0 <= m <= m_1` cover the base. So in each passage every orbit runs through a box in which it makes `N` turns. A piece without any full turn contains less than one turn of each such stretch, so it is shorter than about one passage without these turns. This is a constant `T_0` that does not depend on `N`. `H` changes lengths at most by a bounded factor that does not depend on `N`. This gives `T`.

Every closed orbit makes `N` turns in a ring `m >= m_0`, so its length is at least a constant times `N`. QED
