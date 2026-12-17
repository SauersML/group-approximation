---
rg: 2
id: one-route-to-infinity-does-not-force-merging-proof
kind: route
title: "Each point tosses a coin for one of two disjoint trees; routes climb the streets of both ends until the two chains touch, and same-coloured neighbours cross a street of the other colour through small pockets"
target: one-route-to-infinity-does-not-force-merging
requires: []
---

We use the random triangulations and the pair of disjoint trees from section 6 of `road-networks-have-one-or-two-infinite-road-systems-proof` (6.1 to 6.3; the pair of trees is due to Le, Milenković, Solomon, Zhang). Red is the colour of `T_1` (grid lines), blue the colour of `T_2` (diagonals).

## 1. Streets

**1.1 Levels.** Number the triangulations as `𝒯_n`, `n ∈ Z`, so that the triangles of `𝒯_n` have legs of length `g_n = 2^(n/2)`; `𝒯_(n-1)` arises by halving each triangle of `𝒯_n` by the height from its right corner. In `𝒯_n` all legs and all right corners have one colour, red for even `n` and blue for odd `n`, and all hypotenuses have the other colour. The *level* `λ(b)` of a vertex is the largest `n` for which `b` is a vertex of `𝒯_n`. Going from `𝒯_n` to `𝒯_(n+1)` removes exactly the right corners of `𝒯_n`. So `b` is a right corner of `𝒯_n` exactly for `n = λ(b)`, the acute corners of `𝒯_n` have level at least `n+1`, and the vertices in the interior of an edge of `𝒯_n` or of a triangle of `𝒯_n` have level at most `n-1`.

**1.2 The square and the street of a vertex.** Let `λ(b) = k`. The four triangles of `𝒯_k` with right corner `b` form a square `Q(b)`. Its half-diagonals have the colour of `b`, its sides have the other colour. One diagonal of `Q(b)` is a hypotenuse of `𝒯_(k+1)`. The other diagonal, without its two ends, is the *street* `X(b)`, of *level* `k`, with *centre* `b` and two halves of length `g_k`. Its ends are right corners of `𝒯_(k+1)`, so they have level `k+1` and the other colour. The hypotenuse of `𝒯_(k+1)` through `b` has the colour of `b`, so it lies on a street of the same colour and of level at least `k+2`, the *parent* of `X(b)`. Each `T_i` is the union of the streets of its colour, and an edge of `𝒯_n` lies on a street of level at least `n`. A closed half of a street of level `< n` lies in one closed triangle of `𝒯_n`.

At `b` there end exactly eight edges: four of the colour of `b`, on `X(b)` and on its parent, and four of the other colour, one in each quarter of `Q(b)`. The latter lie on the streets `X(n_j)`, `j = 1..4`, where `n_j` is the midpoint of a side of `Q(b)`; they have level `k-1` and end at `b`. All streets of the colour of `b` through `b` have level at least `k`.

**1.3 Chains.** All points `z` below lie on no edge; almost every point is of this kind. Going from each street to its centre, then on its parent to the centre of the parent, and so on, makes `T_i` a tree directed to infinity. For `z` and a colour `i` let `ρ^i_z` be the path that starts in `z` and climbs in this way to infinity. It exists and is unique: the simple path in `T_i ∪ {z}` from `z` to a point of `T_i` (6.3) first climbs and then descends, because near `z` the levels tend to `-∞`; and two such paths have their first piece in common. The *chain* `C_i(z)` is the set of the streets on which `ρ^i_z` runs. It contains at most one street of each level, and with a street all its ancestors. The point where `ρ^i_z` enters a street `S ∈ C_i(z)` is the *entry*; it is the centre of the street before, so it is different from the centre of `S` and has level at most that of `S` minus 2.

(a) *The way from `z` to the entry of a street of level `s` has length at most `g_(s-2) + g_(s-4) + ... = g_s`. So `z` has distance at most `3 g_s` from every point of this street. The part of `ρ^i_z` on streets of level `< n` has length at most `g_(n-1) + g_(n-3) + ... ≤ 2 g_n`.*

(b) *Let `z ∈ Δ ∈ 𝒯_n`. The streets of level `< n` in `C_i(z)` have their entries in the interior of `Δ`. The first street `S*` of level `≥ n` has its entry inside an edge of `Δ` of colour `i`, and it contains this edge.* For the path cannot leave the interior of `Δ` before it meets an edge of `Δ`; roads in the interior have level `< n`; and the entry of `S*` is the centre of a street of level `< n`, so it is no corner of `Δ`.

(c) *Low halves.* For `S ∈ C_i(z)` let `S_z` be the closed half of `S` that contains the entry of `z`: from the centre to the end on this side, both included. *If `z ∈ Δ ∈ 𝒯_n` and `S` has level `< n`, then `S_z ⊂ Δ`,* because `S_z` lies in one closed triangle of `𝒯_n` (1.2) and contains a point of the interior of `Δ`. *The edge of `Δ` on `S*` lies in `S*_z`,* because it contains the entry, and the centre of `S*` has level `≥ n`, so it is not inside this edge. *If a street belongs to `C_i(z)` and to `C_i(z')`, then its proper ancestors have the same entry, and so the same low half, for `z` and for `z'`.*

**1.4 Contacts.** A red and a blue street are *in contact* at `b` if one of them ends at `b` and the other contains `b`. They lie on lines that form an angle of 45 degrees, so there is at most one such point. The street that ends there has level `λ(b) - 1` and the other one has level at least `λ(b)`, so it is always the lower one that ends. *A red and a blue edge of the same triangle have an acute corner in common, and their streets are in contact there.* Low halves `S_z`, `Y_w` are in contact at `b` if the streets are, and `b` belongs to both halves.

**1.5 (order of the contacts).** *Let `Y` be a street and let `S, S', S''` be streets of one chain `C(z)` of the other colour, of levels `s < s' < s''`, which end on `Y` at `b, b', b''`. Then `b''` does not lie between `b` and `b'`.* Let `m` be the centre of `S'`. The two triangles of `𝒯_(s'+1)` with the hypotenuse through `m` form a square with corner `b'`; the streets below `S'` in the chain and `z` lie in it, because the roads that hang on `S'` cannot leave it: its sides have the colour of `Y`, and the diagonal through `m` lies on the parent of `S'`. The line of `Y` contains one side `[b',v]` of the square and meets it in no other point. So `b ∈ [b',v]`. But the vertices inside this leg of `𝒯_(s'+1)` have level at most `s'`, and `λ(b'') = s''+1 ≥ s'+3`. And `b'' ≠ b'` because of the levels, and `b ≠ v`, since `λ(v) ≥ s'+1 > λ(b)`. QED

**1.6 Pockets.** Let `b` have level `k`. The *pocket* `A_j(b)` is the open square with diagonal `[b, n_j]`. It consists of two triangles of `𝒯_(k-2)` with this common hypotenuse. Its sides have the colour of `b`, so the roads of the other colour in it can leave it only through the corner `n_j`, and at `n_j` and at `b` they can only run on `X(n_j)`. In particular `X(n_j) ∈ C(z)` for all `z ∈ A_j(b)`, where the chain is that of the other colour, with entry between `b` and `n_j` and low half `[n_j, b]`. The four pockets of `b` are disjoint, and so are the pockets of different vertices of the same level.

## 2. The routes

Let each point `z` have an independent fair coin `c(z)` ∈ {red, blue}, independent of the triangulations. For points `z,w` we define `R(z,w)`.

**Same colour, say red.** Let `ℬ(z,w)` be the set of blue vertices `b` such that `z` and `w` lie in two different pockets of `b`. If it is empty, `R(z,w)` is the simple path in `T_1`. If not, let `b` be its element of the lowest level (it exists, as small pockets do not contain both points, and it is unique by 1.6). Then `R(z,w)` climbs from `z` to `X(n_j)`, follows it to `b`, and goes to `w` in the same way in the other pocket. For blue points exchange the colours.

**Different colours, `z` red and `w` blue.** Here only the low halves count. Let `M` be the smallest number for which there are streets `S ∈ C_1(z)` and `Y ∈ C_2(w)` of levels at most `M` whose low halves `S_z`, `Y_w` are in contact. (If `z` and `w` lie in one triangle, there is such a contact, by 1.3 (b), (c) and 1.4. A contact with levels at most `M` gives `|z-w| ≤ 6 g_M` by 1.3 (a), so there is a smallest `M`.) One of the two chains contains the street of level `M` of such a contact. Suppose it is `Y ∈ C_2(w)`; otherwise exchange the roles. Let `y_0` be the entry of `w` on `Y`. The *counted contacts* are the points in which `Y_w` is in contact with low halves `S_z` of streets `S ∈ C_1(z)` of level `< M`. There are finitely many, since `z` does not lie on `Y`. Let `b_0` be the one that belongs to the lowest street. Let `b` be the one in the segment `[b_0, y_0] ⊂ Y_w` that is nearest to `y_0`, and `S` its street. `R(z,w)` climbs from `z` to its entry on `S`, follows `S_z` to its end `b`, follows `Y_w` to `y_0` and descends to `w`.

We write `R = R_1 ∪ R_2` with the red part `R_1` and the blue part `R_2`; the vertex `b` belongs to the part of its colour. `R_1` runs on low halves of streets of `C_1(z)`, and `R_2` on low halves of streets of `C_2(w)`, all of level at most `M`. We call `S` and `Y` the *top streets*.

(2.1) *No other counted contact lies on `[b,y_0]`.*

(2.2) *On each street below the top street, `R_1` runs from the entry to the centre and goes on along the parent. On the top street it runs from the entry to `b`. So it contains the centre of its top street only if this centre is `b`, and it never passes through the centre of a street into the other half.* The same holds for `R_2`.

## 3. The routes are compatible

We show that the intersection of two routes `R = R(z,w)`, `R' = R(z',w')` is connected. Paths in one tree `T_i` (with end points added) meet in a connected set (6.4).

**3.1 Red-red and red-red.** Let `R` cross at `b`, and suppose that `R'` meets both halves of `R` and does not contain `b`. A simple red path cannot enter and leave a pocket through `n_j`.

* If `R'` is a path in `T_1`, then it has one end in each of the two pockets. So `b ∈ ℬ(z',w')`, and `R'` is no path in `T_1`, a contradiction.
* If `R'` crosses at `b' ≠ b`, let first `λ(b') ≥ λ(b)`. Then `b'` is in no pocket of `b`. So again `z'` and `w'` lie in the two pockets, `b ∈ ℬ(z',w')`, so `λ(b') = λ(b)`, and `b = b'` by 1.6, a contradiction. Now let `λ(b') < λ(b)`. A half of `R'` runs on streets of level at most `λ(b')-1`. So it does not contain a piece of a street `X(n_j)` of `b` at `n_j`, and this one half cannot meet two pockets of `b`. So each half of `R'` meets a half of `R`, inside a pocket of `b'`. The half of `R` leaves this pocket only through its corner, so `z` and `w` lie in the two pockets of `b'`. So `b' ∈ ℬ(z,w)`, with a lower level than `b`, a contradiction.

If both contain `b = b'`, or if `R'` meets only one half, the intersection is connected: in each pocket the two paths end at `b` on the same street `X(n_j)`. If `R'` crosses at another vertex `b'`, then `R` meets only one half of `R'`, by the same argument with the two routes exchanged.

**3.2 Red-red and blue-blue.** They can meet only in the vertices `b` (blue, on `R`) and `b'` (red, on `R'`). Suppose that `b ≠ b'` and both are common points. Then `b'` lies on a red road in a pocket of `b`, so `λ(b') < λ(b)`, and in the same way `λ(b) < λ(b')`, a contradiction.

**3.3 Red-blue and red-red.** Let `R = R_1 ∪ R_2` and let `R'` be red-red. If `R'` is a path in `T_1`, then `R ∩ R' = R_1 ∩ R'` is connected. Let `R'` cross at the blue vertex `b'` of level `k`.

*If `R_1` meets the red roads in a pocket `A_j(b')`, then `z` lies in this pocket.* If not, `R_1` would enter the pocket through `n_j`, the centre of `X(n_j)`, and go on along `X(n_j)`. It would come from the other half of this street or from its parent. Both are excluded by (2.2).

So `R_1` meets at most one pocket of `b'`. If `b' ∉ R_2`, then `R ∩ R'` lies in one half of `R'` and is connected. If `b' ∈ R_2` and `R_1` meets no pocket of `b'`, then `R ∩ R' = {b'}`. Let `b' ∈ R_2` and `z ∈ A_j(b')`. The low half of `X(n_j)` for `z` ends at `b'` (1.6). Let `Y'` be a street of `R_2` with `b' ∈ Y'_w`. Its level is at least `k` and at most `M`, and its low half is in contact with that of `X(n_j)`. So its level is `M`, by the choice of `M`. So `Y' = Y` is the street of level `M`, `b'` is a counted contact, and `b' ∈ [b,y_0]`. By (2.1) `b' = b`. Then `R_1` ends at `b'` on the street of level `k-1` of its chain, that is on `X(n_j)`, as does the half of `R'` in this pocket. So `R ∩ R'` is connected.

By exchange of colours the same holds for red-blue and blue-blue.

**3.4 Red-blue and red-blue.** Here `R ∩ R' = (R_1 ∩ R'_1) ∪ (R_2 ∩ R'_2)`. Let both sets be non-empty, `x` in the first and `y` in the second. We show that `b = b'`, and that the street that ends there is the same for both routes. Then the intersection is connected: on the side of this street both routes end at `b` on the same street, and on the other side both contain `b`.

Let `S,Y` and `S',Y'` be the top streets of `R` and `R'`. We say that `R_1` *uses* a street at `x` if `x` lies on the piece of `R_1` on this street. If `x` is an end point, then `x = z = z'`, since `z` and `z'` lie on no road; then both routes begin with the same low streets, and we replace `x` by a point on one of them. The same for `y`. A point of `T_1` that is no vertex lies on one street only; a red vertex `x` lies on two, on `X(x)` and on its parent.

**(a) Common streets.** *Suppose `R_1` and `R'_1` use a common street `T` at `x`. Then `S` and `S'` belong to both chains, `b ∈ S_(z')` and `b' ∈ S'_z`.* By symmetry it is enough to look at `S` and `b ∈ S_z`. `S` is `T` or an ancestor of `T`, so it lies in both chains. If it is a proper ancestor, its low half is the same for `z` and `z'`, by 1.3 (c). If `S = T` and `x` is not the centre of `T`, then `x` lies in both low halves, so they are equal. If `S = T` and `x` is the centre, then `x = b` by (2.2), and the centre belongs to both halves. The same holds for blue streets at `y`.

**(b) No common street at `x`.** Then `x` is a red vertex, one of the routes uses only `X(x)` at `x` and the other one only the parent `P` of `X(x)`. Let `R_1` use `X(x)`; the other case is the same with `R` and `R'` exchanged. As `R_1` does not go on along `P`, we have `X(x) = S` and `x = b` by (2.2). So `b` is red, `S` has level `M = λ(b)`, and `Y` ends at `b`, with level `M - 1`.

Suppose that `R_2` and `R'_2` use a common street at `y`. By (a) `Y ∈ C_2(w')` and `b ∈ Y_(w')`. Also `x ∈ P_(z')`, as `R'_1` runs on low halves. So `P_(z')` and `Y_(w')` are in contact at `x`, and `M' ≤ level P`. But `R'_1` uses `P`, so `M' = level P` and `S' = P`. Then `x` is a counted contact for `R'` on the red street `P` of level `M'`, and it lies on the piece of `R'_1` on `P`, between `b'` and the entry. By (2.1) `x = b'`. So `b = b'`. The streets `Y`, `Y'` that end there have the same level and lie in `C_2(w')`, so they are equal.

Suppose now that `R_2` and `R'_2` have no common street at `y` either. By the same argument for blue, `y` is `b` or `b'`, and it is blue, so `y = b'`. So `R'_2` uses `X(y) = Y'` and `R_2` uses the parent of `Y'`, and `S'` ends at `b'` with `level S' = level Y' - 1`. Then

`level Y' < level (parent of Y') ≤ level Y < level S < level P ≤ level S' < level Y'`,

a contradiction.

If there is a common street at `x` and none at `y`, exchange the colours.

**(c) Common streets at `x` and at `y`.** By (a) the contact at `b` is a contact of low halves for `z',w'`, and the one at `b'` for `z,w`. So `M = M'`. Let the street of level `M` be blue; the other case is the same. It lies in both chains, so `Y = Y'`. If the common street at `y` lies below `Y`, then `y_0 = y'_0`, and we replace `y` by `y_0`. So in all cases `y ∈ [b,y_0] ∩ [b',y'_0]`. If `Y_w ≠ Y_(w')`, then `y` is the centre of `Y`, and `b = y = b'` by (2.2). So let `Y_w = Y_(w')`. Now `b` and `b'` are counted contacts for both pairs.

Suppose `b ≠ b'`. By (2.1) `b' ∉ [b,y_0]` and `b ∉ [b',y'_0]`. So `y` lies strictly between `b` and `b'`. By symmetry let `S'` have a higher level than `S`. Let `b'_0` be the counted contact for `R'` that belongs to the lowest street. This street is at most as high as `S`, so it is lower than `S'`, and `b'_0 ≠ b'`. As `b' ∈ [b'_0, y'_0]` and `y ∈ [b',y'_0]`, the point `b'_0` lies on the other side of `b'` than `y` and `b`. So `b'` lies between `b'_0` and `b`, and both belong to streets of `C_1(z')` that are lower than `S'`. This contradicts 1.5. So `b = b'`.

The streets `S`, `S'` that end at `b` have the level `λ(b)-1` and lie in the chain `C_1(z')`, so they are equal. QED

## 4. Length

**4.1.** *There is a constant `C` such that `len R(z,w) ≤ C g_n` in each of these cases:*

* (A) *`z` and `w` lie in one triangle of `𝒯_n`;*
* (B) *`z` and `w` lie in two triangles of `𝒯_n` with a common hypotenuse `f`, and it is not the case that `z` and `w` have the same colour and `f` the other one;*
* (C) *`z` and `w` have the same colour and lie in different pockets of a vertex of level `n` of the other colour.*

*Same colour, say red.* If `R` crosses at `b`, its length is at most `6 g_(λ(b))` by 1.3 (a). This gives (C), since the lowest level is chosen. In case (A) a pocket of a vertex of level `≥ n+2` that contains one of the points contains the whole triangle, so `λ(b) ≤ n+1`. In case (B) `f` is red and `λ(b) ≤ n+1` as well, since the sides of the pockets of a blue vertex are blue. If `R` is the path in `T_1`, then it lies in the closed triangles, because `z` and `w` climb to red edges of their triangles (1.3 (b)), and these are connected; its length is at most `C g_n`.

*Different colours, `z` red and `w` blue.* Let `Δ ∋ z`, `Δ' ∋ w` be the triangles of `𝒯_n`; `Δ = Δ'` in case (A). By symmetry let `f` be blue in case (B). We show:

(∗) *`b` lies in `Δ ∪ Δ'`, the entry of `z` on `S` lies in `Δ`, and the entry of `w` on `Y` lies in `Δ'`. Moreover each of `S`, `Y` has level `< n`, or is the first street of level `≥ n` in its chain, or is the parent of this first street with entry in a corner of the triangle.*

This is enough: by 1.3 (a) the ways to the first streets of level `≥ n` have length at most `2 g_n`, and besides these `R` consists of at most four segments with ends in `Δ ∪ Δ'`.

Let `S* ∈ C_1(z)`, `Y* ∈ C_2(w)` be the first streets of level `≥ n`. By 1.3 (c) `S*_z` contains a red edge `f_1` of `Δ` and `Y*_w` a blue edge `f_2` of `Δ'`; in case (B) `f_2 = f`, because the legs of `Δ'` are red. So `f_1` and `f_2` are edges of `Δ` with a common acute corner `u`, and the low halves are in contact at `u`. So `M ≤ max(level S*, level Y*)`. We use again and again: *a low half of a street of level `< n` lies in the triangle of its own point (1.3 (c)), and all vertices on it, with its end, have level `≤ n`; acute corners have level `≥ n+1`; a street of level `≥ n` does not meet the interior of a triangle.*

*First case: `Y*` has a higher level than `S*`.* Then `M ≤ level Y*`.

* *`Y = Y*`.* Then `M = level Y*`, the entry `y_0` lies inside `f_2`, and `S*` gives a counted contact, `u`. So `b_0` is `u`, or it is the end of a low half of level `< n`, which lies in `Δ`; so `b_0 ∈ Δ ∩ Y* = f_2`, and `b ∈ [b_0,y_0] ⊂ f_2`. If `b = u`, then `S = S*`. If not, then `b` is not an acute corner: `y_0` and `b_0` are different from the second acute corner of `Δ`, if this lies on `f_2` at all. So `λ(b) ≤ n`, and `S` has level `< n`.
* *`Y ≠ Y*`.* Then `Y` is lower than `Y*`, so it has level `< n`, and `b ∈ Y_w ⊂ Δ'`, `λ(b) ≤ n`. If `S` has level `< n`, we are done. Let `S` have level `≥ n`. Then `Y` ends at `b`, and `b` is red. In case (A) `b` lies on `∂Δ`, inside a red edge or in a red right corner, and `S` is the street of a red edge of `Δ`. If `S ≠ S*`, then the two are the streets of the two legs. One of them is the street `X(r)` of the right corner `r` and the other one its parent. As `S*` comes first, `S` is the parent, with entry `r`. In case (B) this cannot happen. For `S` is higher than `Y`, so `M = level S`. This is not the level `L` of the blue street `Y*`, because red and blue levels have different parity. So `level S = M < L`. The edge `f` lies on a half of `Y*`, and this is a leg of two triangles `D ⊃ Δ`, `D' ⊃ Δ'` of `𝒯_L`, which have only this leg in common. By 1.3 (c), with `L` in place of `n`, `S_z ⊂ D`. So `b ∈ D ∩ Δ' = f`. But `f` is a blue hypotenuse; its inner vertices are blue, and its ends have level `≥ n+1`.

*Second case: `S*` has a higher level than `Y*`.* In case (A) this is the first case with the colours exchanged. In case (B) `f_1` is a leg of `Δ`, and `Δ ∪ Δ'` is a square with side `f_1`, so `Δ'` meets the line of `f_1` only in `u`.

* *`S = S*`.* Then `M = level S*`, and now the counted contacts lie on `S*_z` and belong to low halves of `C_2(w)`. One of them is `u`, from `Y*`. A lower one would be the end of a low half in `Δ'`, so it would be `u`, which has too high a level. So `b_0 = u`, and `b` lies in `[u,x_0] ⊂ f_1`, where `x_0` is the entry of `z`. If `b ≠ u`, then `λ(b) ≤ n`, so `Y` has level `< n` and `b ∈ Δ'`, a contradiction. So `b = u` and `Y = Y*`.
* *`S ≠ S*`.* Then `S` has level `< n`, and `b ∈ S_z ⊂ Δ`, `λ(b) ≤ n`. If `Y` has level `≥ n`, then `S` ends at `b`, and `b` is blue and lies on `∂Δ`, so inside of `f`, the only blue edge. So `Y = Y*`. QED

**4.2.** *Let `|z - w| = 1`. Then `P(len R(z,w) > C g_n) ≤ C' g_n^(-9/8)` for all `n ≥ 0`. So the mean of `len R(z,w)` is finite.* Let `t = g_n^(1/4)`.

* If `z`, `w` lie in one triangle of `𝒯_n`, use (A).
* If not, `z` has distance at most 1 from an edge of `𝒯_n`. The probability that in addition a vertex of `𝒯_n` has distance at most `20 t` from `z` is at most `C' t^2 / g_n^2 = C' g_n^(-3/2)`.
* If there is no such vertex, then near `z`, up to the distance `5t`, there is only one edge `f` of `𝒯_n`, and it separates `z` and `w`. Let `y` be the projection of `z` to `f`. First let the colours be such that we want to use (B). The hypotenuses of `𝒯_m`, with `m` of the right parity and `g_m ∈ (t/2, t]`, divide `f` into segments of length `√2 g_m`. If `y` has distance at least 4 from the ends of its segment, then `z` and `w` lie in the two triangles with this hypotenuse, and `len R ≤ C t`. The set of the points within distance 1 of an edge of `𝒯_n` and within distance 5 of a vertex of `𝒯_m` on this edge has density at most `C'/(g_n t)`.
* Now let `z` and `w` have the same colour and `f` the other one. For `k` of the parity of `f`, the legs of `𝒯_k` on `f` are segments `[b,c]` of length `g_k` with `λ(b) = k < λ(c)`. Let `q` be the midpoint. If `y ∈ [b,q]`, with distance at least 4 from `b` and `q`, then `z` and `w` lie in the two pockets of `b` that have `[b,q]` as a side, and (C) gives the length `C g_k`. Take all `k` with `g_k ∈ [√t, t]`. The points `y ∈ f` that lie in the wrong half for each of these `k` have the proportion `2^(-#k) ≤ 4/√t`, since the next smaller segment is `[b,q]` or `[q,c]`, and both have the same length. The points within distance 4 of a vertex of level `≥ k-2` for one of these `k` have proportion at most `C'/√t`. So the density of the bad points is at most `C'/(g_n √t) = C' g_n^(-9/8)`. QED

## 5. The network has the properties

Rotate the plane by a uniform angle and scale it by `2^U`, `U` uniform on `[0,1]`, both independent of the rest.

**5.1 It is a SIRSN.** The law of the triangulations is invariant under translations and under scaling by 2, which changes all levels by 2. The rules in section 2 only compare levels, and the coins are independent of everything. So after the rotation and the scaling the law is invariant under translations, rotations and all scalings. The finite-dimensional laws are consistent, and the routes between finitely many points are measurable functions of the triangulations and of the coins at these points. Compatibility is section 3, `E D_1 < ∞` is 4.2. (After the scaling, distance 1 corresponds to a distance between 1/2 and 1; the proof of 4.2 only uses that it is at most 1.) Each route is simple and has finite length, and its corners accumulate only at its two ends.

*`p(1) < ∞`.* A route from `z` to `w` runs on streets of the chains of `z` and of `w`. A point on a street of level `s` in a chain of `z` has distance at most `3 g_s` from `z`. So a point at distance at least 1 from both ends lies on a street of level `s` with `3 g_s ≥ 1`. The streets of level `s` have length at most `C/g_s` per unit area, and the sum over these `s` is finite. By Aldous's Lemma 20 the network on a Poisson sample then has finite length per unit area as well.

**5.2 From each point only one route leads to infinity.** Let `z` be fixed, say red, and `r > 0`. For each bounded set the largest level of a street that meets it is almost surely finite, because the probability that an edge of `𝒯_n` meets it tends to 0. Let `L` be the largest level of a street that meets `B(z,r)`, and `L'` that of a street that meets `B(z, r + 3g_L)`. Let `w` be a point for which `R(z,w)` does not agree with `ρ^1_z` until this leaves `B(z,r)`. We show that `|z - w| ≤ r + 3 g_L + 6 g_(L')`. The route leaves `ρ^1_z` on a street `S ∈ C_1(z)` that meets `B(z,r)`, so of level at most `L`, and it follows `S` in the direction away from its centre, or beyond it. Either it is a path in `T_1` that descends from `S` to `w`; then `|z-w| ≤ r + 6 g_L`. Or it changes or crosses at a vertex `b` on `S` or at its end. Then `b ∈ B(z, r + 3g_L)`, and all streets through `b` or with end `b` have level at most `L'`. So `w` has distance at most `3 g_(L')` from `b`, by 1.3 (a). So all routes from `z` to points outside a random disc agree until they leave `B(z,r)`. This is property (48) of Aldous, which is equivalent to the unique singly infinite geodesics property (Proposition 24 of the paper). The infinite route from `z` is `ρ^(c(z))_z`.

**5.3 The infinite routes do not merge.** With probability 1/2 the points 0 and `e = (1,0)` have different colours. Then their infinite routes lie in `T_1 ∪ {0}` and `T_2 ∪ {e}`, or the other way round, and are disjoint. So (49) fails. QED
