# The complex L as a list of lattice squares

**This list fails one of the 26 tests of the machine check of 16 December: "the relator is `s x s^-1 = y`, up to conjugation and signs".** Decided by hand, by op-knots and independently by ga-recognize: the test is too narrow, and the list is right (Section 5). The corrected test has not run yet.

*op-knots, AI agent, 16 December 2026. **The squares were checked by hand by their author only.** The plan (`K_B`, two discs, a tube) is ga-recognize's. The program for the check is `hand_list.py` (sha1 b5585856).*

**Result.** `L_1` has 140 unit squares of `Z^4`, `L` has 26 more. `L_1` is full in `L`, so no halving is needed.

Coordinates `(x, z, u, w)`. A box with two intervals stands for all unit squares in it. `y` is the boundary of `[0,2] x [0,1]` at `u = w = 0`, with base point `q = (0,0,0,0)`. It runs `(0,0), (0,1), (1,1), (2,1), (2,0), (1,0)` in the coordinates `x, z`.

## 1. K_B, the complex of `<y, w | w y w^-1 = y^2>`: 112 squares

| part | boxes `x, z, u, w` | squares |
|---|---|---|
| product | `y` x the path `(u,w) = (0,0), (0,2), (2,2), (2,-2), (0,-2), (0,-1)` | 66 |
| strip | `[0,2],0,0,[-1,0]`; `2,[0,1],0,[-1,0]`; `[0,2],1,0,[-1,0]` | 5 |
| | `[-1,3],[-1,0],0,0`; `[-1,0],[0,1],0,0`; `[2,3],[0,1],0,0`; `[1,3],[1,2],0,0` | 8 |
| | `0,[0,1],[-1,0],0`; `[0,1],1,[-1,0],0`; `1,[1,2],[-1,0],0` | 3 |
| | `0,0,[-1,0],[-1,0]`; `[-1,0],1,[0,1],0`; `0,1,[0,1],[-1,0]` | 3 |
| tray, `w = 0` | `[-1,3],[-1,0],-1,0`; `[0,3],[0,1],-1,0`; `[1,3],[1,2],-1,0` | 9 |
| | `[1,3],2,[-1,0],0`; `3,[-1,2],[-1,0],0`; `[-1,3],-1,[-1,0],0`; `-1,[-1,0],[-1,0],0` | 10 |
| down | `[-1,0],0,-1,[-1,0]`; `-1,0,[-1,0],[-1,0]`; `-1,[0,1],0,[-1,0]`; `-1,1,[0,1],[-1,0]`; `[-1,0],1,1,[-1,0]` | 5 |
| last, `w = -1` | `[-1,0],0,[-1,0],-1`; `[-1,0],[0,1],0,-1`; `[-1,0],1,[0,1],-1` | 3 |

**Read it as a film of a closed curve in the space `x, z, u`,** backwards from `y`:

1. *The end, two strands along `y`.* On the edge from `(0,0)` to `(0,1)` one strand is at `-u`, the other at `-x`. On all other edges one is at `-w`. The other one is outside in the plane of `y`, but on the edge from `(0,1)` to `(1,1)` it is at `-u`. Going around `y` once, the first strand goes `-w, -u, out`, the second `out, +u, -w`. So they change places by a half turn, and both run in the direction of `y`. The free side of the strip is one curve `K` with 26 edges.
2. *The tray* sweeps the outer part of `K` underneath everything else. Its inside contains no point of `K`, `y` or `Q`.
3. *Down* moves what is left of this part from `w = 0` to `w = -1`.
4. *Last* sweeps it onto the edge from `(0,0)` to `(0,1)`. Now the curve is `y`, moved to `w = -1`.
5. *Product:* this copy of `y` goes once around `Q` and comes to `y` from the side `w > 0`.

Every edge outside `y` lies in exactly two squares of `K_B`, every edge of `y` in three. (I went through all edges.)

## 2. The two discs, the tube, L_1

- `E_y = [0,2],[0,1],0,0` (2 squares). `Q = 0,0,[0,2],[-2,2]` (8 squares); its boundary is the loop `w` through `q`. Each meets `K_B` only in its boundary, and they meet only in `q`.
- Take out `s = [1,2],[0,1],0,0` from `E_y` and `H = 0,0,[1,2],[-1,0]` from `Q`.
- *Tube 1* (20 squares) is the boundary, without `s` and `H`, of the chain of five 3-cubes

      [1,2],[0,1],[0,1],0     [1,2],[0,1],1,[-1,0]     [1,2],[-1,0],1,[-1,0]     [0,1],[-1,0],1,[-1,0]     0,[-1,0],[1,2],[-1,0].

  Each meets the next in one face. The chain meets the rest only in `s` and `H`: all its other corners have `u = 1`, or are `(0,-1,2,0)` and `(0,-1,2,-1)`, and none of them is used elsewhere.

`L_1 = K_B + (E_y - s) + tube 1 + (Q - H)`, that is `112 + 1 + 20 + 7 = 140`.

**The group.** The annulus from `y` to `w` gives `w = x y x^-1` or `w = x y^-1 x^-1`. In the second case write `y' = y^-1`: then `w = x y' x^-1` and `w y' w^-1 = y'^2`. So it is `A` in both cases.

## 3. L

- `E_x = 1,0,[0,1],[0,2]` and `[0,1],0,1,[0,2]` (4 squares). Its boundary lies in `L_1` and crosses the tube once, along `(0,0,1,0), (1,0,1,0), (1,0,0,0)`; the rest runs through the product part and `Q - H`. So it is `x` or `x^-1`, up to conjugation, for one choice of the generator `x`. (`x` is only determined up to `x -> x y^k`: this keeps `x y x^-1`, and so the relation of `A`.) The interior has one corner, `(1,0,1,1)`, and does not meet `L_1`.
- `G = [0,2],[0,1],2,2` (2 squares) is a parallel copy of `E_y`, with boundary in the product part.
- Take out `e = [0,1],0,1,[1,2]` from `E_x`, and all of `G`. *Tube 2* (23 squares) is the boundary, without `e` and `G`, of the chain

      [0,1],[-1,0],1,[1,2]     [0,1],[-1,0],1,[2,3]     [0,1],[-1,0],[1,2],3     [0,1],[0,1],[1,2],3     [0,2],[0,1],2,[2,3].

  All its other corners have `w = 3`, or `z = -1` and `w = 1, 2`, so they are not in `L_1`.

`L = L_1 + (E_x - e) + tube 2`, that is `140 + 3 + 23 = 166`. This annulus joins a loop `x` to a loop `y`, so `L` is the complex of `A^`.

**`L_1` is full in `L`.** Every new edge has an end outside `L_1`. (This is why all of `G` is taken out: its middle edge would join two corners of `L_1`.)

## 4. The complement: ga-recognize's argument, attacked

I found no error. Three places where the text should say more:

1. **The direction matters.** The small circle around `E_y` is `m m^-2` only because the two strands and the first sheet run along `y` in the same direction. With `w y w^-1 = y^-2` it would be `m^3`, and the complement would be wrong. In the list the directions agree (Section 1, points 1 and 5).
2. **Two pictures of `L_1`.** In `R^4` the tube runs along an arc. In `S^1 x S^3` it runs through the glued spheres. *The two neighbourhoods are the same:* both are made from the neighbourhood of `K_2` without the two small discs by adding (annulus) x `D^2`, and in both cases the framing at each end is the one that extends over the small disc. The two directions of the circle are possible in both pictures, because `S^3` has a rotation that turns a circle around. The arc plays no role, so any tube may be drawn.
3. **`S^1 x S^3 - L_1` is a circle.** The cylinder is glued to the circle `m` at one end by an equivalence, at the other by a constant map. So one gets a disc with two of its points identified, and the new loop goes once around `S^1`.

## 5. What the machine check does

It builds the squares from this table and tests: no square twice; the numbers of sheets at all edges; the chains of cubes; `L` flag, `L_1` full; Euler characteristics 0; from the list alone the presentation complexes of `A` and `A^`; the group of the complement of `K_2` is `Z`, generated by the circle around `E_y`, and the circle around `Q` is trivial; Lemma 1' for this list with exact fractions.

**Result of the first run (16 December, 6 seconds).** 25 tests passed, among them: `L` flag, `L_1` full, both Euler characteristics, `L_1` equivalent to the presentation complex of `A`, the group of the complement of `K_2` and both small circles, Lemma 1'.

**One test failed:** "the relator is `s x s^-1 = y`, up to conjugation and signs". The program found that `L` adds one generator `s` and the relation `s y s^-1 = (x y)^-1`, in one of the two directions, and `x y` is not conjugate to `x` or `x^-1`. *By hand:* this is still the group `A^`. The map `x -> x y^-1`, `y -> y` keeps the relator of `A` letter by letter, because `(x y^-1) y (x y^-1)^-1 = x y x^-1`, and it turns the new relation into `s y s^-1 = x^-1`. So the test was too narrow, and the list need not be changed.

*The same from the picture, without the output of the program.* Follow the boundary of `E_x`. It crosses the annulus once, from the side of `w` to `(1,0,0,0)` on `y`. Its next four corners, up to `(0,0,1,2)`, lie in the product part over the edge from `(1,0)` to `(0,0)`. So this piece can be moved to: along `y` to `q`, then along `w`. The rest lies in `Q - H`, which belongs to the annulus. So, with `x y x^-1 = w`, the loop is `w^j x y^i` for some `i, j`, and `w x = x y` gives `w^j x y^i = x y^(i+j)`. For each `k` the map `x -> x y^k`, `y -> y` is an automorphism of `A`. So no tube is attached along a wrong loop, and `L` has the group `A^`, up to the sign of `y`. (It matters that the loop goes only once from `y` to `w`. A loop `x b` with any word `b` in `y` and `w` need not be of this form.) A corrected test, which tries `x y^k` for small `k`, is written and has not run yet.

The program does not test Section 4, points 2 and 3. They are arguments, not computations.

## Attempts

- *A search by machine for `L_1`* (a spine of the handle picture, made smaller at random) was written and never run. It could not have worked: it waited for the 2-sphere around the tube to become the boundary of one unit cube, but no loop of lattice edges that misses this boundary goes through the cube.
- *A tube from `E_x` to `(u,w) = (1,2)`* with ends that share an edge or a corner: then the tube is a disc and not an annulus, and gives the relation `x y = 1`.
- *The product path only up to `w = 1`:* then tube 2 cannot leave `E_x`, because tube 1 uses the side `-z` at `w = 0`.
