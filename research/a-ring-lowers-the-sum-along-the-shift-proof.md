---
rg: 2
id: a-ring-lowers-the-sum-along-the-shift-proof
kind: route
title: "Proof: raising the left height first is cheaper; in each plane two paths are compared with the lowest paths allowed, and these add up exactly"
target: a-ring-lowers-the-sum-along-the-shift
requires: []
artifacts: []
---

*18 December 2026, by an AI agent, by hand. Tested step by step by a program. Two other AI agents, who had no part in it, read it line by line, with the drawing and the remarks: correct. The repairs of wording they asked for are in. What is said on maps outside of the order, at the end of Step 3, came later and was found by another AI agent. The first of the two readers has checked it by hand, too, and two programs tested it. No person has checked it. Except in Remark 2 only whole numbers occur: no smoothing, no areas, no derivatives.*

*From the convention outside of the order:* for all whole numbers
(1) `g(a,b,c) >= b` if `a >= b`; `g(a,b,c) <= b` if `c <= b`; `|g(a,b,c) - b| <= R`.
*If one or more of `a, b, c` are raised by 1, then `g(a,b,c)` rises by 0 or 1,* since raising all three raises it by exactly 1.

## Step 1. Left first is cheaper

For a profile `p` and a finite set `S` of places let `p+S` be `p` with the heights in `S` raised by 1, and `W(p;S)` the weight of this step. For two sets write `L < M` if every place of `L` is left of every place of `M`.

**(F)** *If `L < M`, then* `W(p;L) + W(p+L;M)  <=  W(p; L∪M)  <=  W(p;M) + W(p+M;L)`. *And `W(p;∅) = 0`.*

*Without later rings.* If `j` is not in `M`, all three are equal: either `j` doesn't rise, or `j` is in `L`; then `i` isn't in `M`, as `i < j`. So let `j` be in `M`. If `i` isn't in `L`, all three are equal again. If `i` is in `L`, they are, with `d = p_j - p_i`: the integral of `φ` from `d-1` to `d`; `φ(d)`; the integral from `d` to `d+1`. As `φ` is nondecreasing, they are in this order.

*One more ring before all others.* Let (F) hold for `W`, and let a ring at `k` with a rule `g` come first. The step from `p` to `p+S` becomes a step that raises the places of `S` other than `k`, and `k` itself or not. So the weight with this ring is `W'(p;S) = W(p';S')`, `p'` the profile after the ring. If `L∪M` doesn't raise `k`, then neither does any of the single steps, and (F) for `W` with `L\{k}` and `M\{k}` is what is needed. If it does, exactly one of the two steps of each side raises `k`. *If `L` is the one,* then `L` contains one of the places `k-1, k, k+1`; so `M` has only places `>= k`, and `L∪{k} < M\{k}`. *If `M` is the one,* then `M` contains one of them; so `L` has only places `<= k`, and `L\{k} < M∪{k}`. In both cases (F) for `W` can be used. ∎

(Here one needs that only neighbours are seen. If `L` could raise `k` from the place `k-2`, then `k-1` could be in `M`.)

**Paths in a plane.** Fix all heights but those at `r` and `r+1`; call these `u` and `v`. A *path* goes in steps "`u` up by 1", "`v` up by 1" or both at once, right, up, or diagonal. Its weight `W(P)` is the sum of its steps.

**(P)** *Let `P` and `P'` have the same ends, let `P'` have steps right and up only, and let no point of `P'` lie above or left of `P`. Then `W(P') <= W(P)`.*
*Proof.* Replace each diagonal step of `P` by right, then up; then corners "up, right" by "right, up", one after the other, until `P'` is reached. (As long as `P` isn't `P'`, it leaves `P'` upwards and comes back to the right, so it has such a corner off `P'`.) By (F) no replacement raises the weight. ∎

## Step 2. What is left of the sum

`Stage r` is the part of a shift in which the place `r` goes up. Let `y_k = g(h_(k-1), h_k, h_(k+1))`. A step far from `i`, `j` and the later rings has weight 0, and a ring at a far place doesn't change any weight. So all sums below are finite.

* *Stages `r <= k-2`:* in `I_k` and in `D_k` the place `k` has the height `y_k`, and all else is equal, too. They cancel. (Here only neighbours may be seen: the place `k-2` may move without being felt at `k`.)
* *Stages `r >= k+2` of `I_k`:* the place `k` has the height `g(h_k + l, h_(k+1) + l, h_(k+2) + l) = y_(k+1) + l`. In the stages `r >= k+2` of `D_(k+1)` it has the same height, and all else is equal. They cancel in the sum over `k`.
* Let `k` go from `K_1` to `K_2`, both far out. Then of the stages `r >= k+1` of all `D_k` only those of `D_(K_1)` are left over. There the ring isn't felt, so this is the sum of all stages of the shift of `h` without a ring. Give its stage `k+1` to the ring at `k`. (The stages `r >= K_2+2` of `I_(K_2)` are left over, too. They have weight 0.)

So the sum over `k` of `I_k - D_k` is the sum over `k` of

`I_k(k-1) + I_k(k) + I_k(k+1) - D_k(k-1) - D_k(k) - (stage k+1 without a ring)`.    (2)

*Now by planes.* Fix `r`; the places left of `r` are shifted, those right of `r+1` are not. Write `a, b, c = h_r, h_(r+1), h_(r+2)` and `y = g(a,b,c)`. In the plane of `r`, `r+1` lie, from the ring at `r+1`:

* `I(r)`: the path `C_1` of all points `(u, g(u,b,c))`, `u` from `a` to `b+l`. It starts at `(a,y)` and ends at `(b+l, g_*)`, `g_* = g(b+l,b,c) >= b` by (1);
* `I(r+1)`: straight up from `(b+l,g_*)` to `(b+l,z)`, `z = g(b+l,c+l,c) <= c+l`;
* `-D(r) - D(r+1)`: minus the path `N` with the corners `(a,y)`, `(y+l,y)`, `(y+l,c+l)`;

and from the ring at `r`:

* `I(r+1)`: the path `C_2` of all points `(g(a+l,b+l,v), v)`, `v` from `b` to `c+l`. It starts at `(u_0,b)`, `u_0 = g(a+l,b+l,b) <= b+l`, and ends at `(y+l,c+l)`;
* minus the stage `r+1` without a ring: straight up from `(b+l,b)` to `(b+l,c+l)`.

*One piece changes planes.* Let `X_k` be the weight of raising the place `k` from `g(h_k+l, h_(k+1)+l, h_(k+1))` to `h_(k+1)+l`, while the places before `k` are shifted and those after it are not. Add `X_(r+1) - X_r` in the plane of `r`; in the sum over `r` this is 0. In this plane `X_(r+1)` goes from `(b+l,z)` straight up to `(b+l,c+l)`, and `X_r` goes from `(u_0,b)` right to `(b+l,b)`. The pieces on the line `u = b+l` now cancel, but for the one from `b` to `g_*`. **So the plane of `r` contributes**

`E_r = W(C_1) + W(C_2) - W(N) - W(V) - W(H)`,    (3)

`V` straight up from `(b+l,b)` to `(b+l,g_*)`, `H` straight to the right from `(u_0,b)` to `(b+l,b)`.

**A drawing** for the rule "the average of the three heights, rounded down, but at most 3 away from `b`", with `a = 0`, `b = 5`, `c = 8`, `l = R = 3`. To the right goes `u`, upwards `v`. Then `y = 4`, `g_* = 6`, `u_0 = 6`, `y+l = 7`, `b+l = 8`, `c+l = 11`. Left: `C_1` (1) and `C_2` (2). Right: the lowest paths that are allowed for them. A point on both paths is marked `*`.

```
         the two curves                the two lowest paths
 c+l  11 .  .  .  .  .  .  .  2  .     .  .  .  .  .  .  .  2  .
      10 .  .  .  .  .  .  .  2  .     .  .  .  .  .  .  .  2  .
       9 .  .  .  .  .  .  2  .  .     .  .  .  .  .  .  .  2  .
       8 .  .  .  .  .  .  2  .  .     .  .  .  .  .  .  .  2  .
       7 .  .  .  .  .  .  2  .  .     .  .  .  .  .  .  .  2  .
 g_*   6 .  .  .  .  .  1--*--1--1     .  .  .  .  .  .  .  2  1
   b   5 .  .  1--1--1  .  2  .  .     .  .  .  .  .  .  2--*--1
   y   4 1--1  .  .  .  .  .  .  .     1--1--1--1--1--1--1--1  .
         0  1  2  3  4  5  6  7  8     0  1  2  3  4  5  6  7  8
```

What is subtracted in (3) is: `N`, right along `v = 4` to 7 and up to 11; `V`, up from `(8,5)` to `(8,6)`; `H`, right from `(6,5)` to `(8,5)`. These are the pieces of the two paths on the right.

## Step 3. Two comparisons

**`E_r >= 0`.** As `|y-b| <= R <= l`, we have `b <= y+l` and `y <= b+l`. Also `y <= c`, `a <= y`, and `u_0 <= y+l`, since `g` keeps order.

*First case, `y <= b`.*
* `C_1` against `(a,y), (y+l,y), (y+l,b), (b+l,b), (b+l,g_*)`. This is allowed in (P): for `u >= b` we have `g(u,b,c) >= b` by (1), so where `C_1` is below the height `b`, `u < b <= y+l`.
* `C_2` against `(u_0,b), (y+l,b), (y+l,c+l)`, the lowest path there is.

*Second case, `y >= b`.*
* `C_1` against `(a,y), (b+l,y), (b+l,g_*)`, the lowest path there is.
* `C_2` against `(u_0,b), (b+l,b), (b+l,y), (y+l,y), (y+l,c+l)`. This is allowed: where `C_2` is at a height `v <= y`, we have `v <= b+l`, so `u = g(a+l,b+l,v) <= b+l` by (1).

*In both cases the two lowest paths consist of exactly the same pieces as `N`, `V` and `H` together:*

| | first case, `y <= b` | second case, `y >= b` |
|---|---|---|
| `N`, right at the height `y` | `a` to `y+l` (path for `C_1`) | `a` to `b+l` (for `C_1`), `b+l` to `y+l` (for `C_2`) |
| `N`, up at `u = y+l` | `y` to `b` (for `C_1`), `b` to `c+l` (for `C_2`) | `y` to `c+l` (for `C_2`) |
| `V`, up at `u = b+l` | `b` to `g_*` (for `C_1`) | `b` to `y` (for `C_2`), `y` to `g_*` (for `C_1`) |
| `H`, right at the height `b` | `u_0` to `y+l` (for `C_2`), `y+l` to `b+l` (for `C_1`) | `u_0` to `b+l` (for `C_2`) |

Every piece occurs once, and none is left over. So by (P) `W(C_1) + W(C_2) >= W(N) + W(V) + W(H)`. ∎

`l >= R` is used once in each case: `b <= y+l` in the first, `y <= b+l` in the second. So what is needed is only `l >= 0`, and that the ring moves no height of `h` itself by more than `l`.

*Outside of the order* less than (1) is used, too. In the order all stays as asked. For all other `a, b, c` a map only has to be nondecreasing and to commute with constants, with `g(a,b,c) >= b` if `a >= b` and `c >= b`, and `g(a,b,c) <= b` if `a <= b` and `c <= b`. So maps like `min(b+J, c)` and `max(b-J, a)` may be taken by their formulas, though the first one gives less than `b` for `c < b <= a`.

## Five remarks

**1. Half-lines.** *If all heights up to a place `m` are raised by 1, then after any rings all heights up to some place are raised by 1, and no others. So `Q_j - Q_i` doesn't rise.* For one ring at `k`: if `k-1, k, k+1` are all raised, `k` is raised after the ring; if none of them is, it isn't. Otherwise the border lies next to `k`, and the raised places form such a half-line whether `k` is raised or not. By adding such steps and constants: `Q_j - Q_i` doesn't increase if something nonincreasing in the place is added to `h`. This is (2) in the proof of `neighbour-rules-have-diffusive-distances`. Besides this and the Lemma, Step 3 there needs only the paragraph "Later rings" of its Step 0. So that proof needs whole heights only.

**2. Real heights.** *The Lemma also holds for real heights, real `R` and `l` with `l >= R >= 0`, and a continuous `φ`, if the maps `g` have the same properties for real numbers and commute with real constants. The weight of a way is then the integral of `φ(Q_j - Q_i) dQ_j` along it.*
*Proof.* Let `n` be a whole number. Round `h` down and `R` and `l` up to multiples of `1/n`, and replace every map `g` by `g` rounded down to a multiple of `1/n`. On the multiples of `1/n` the new maps have all properties that are asked (also the weaker ones at the end of Step 3), with the new `R`, and the new `l` is still at least the new `R`. So the Lemma holds for them: measure heights in units of `1/n`. Now let `n -> ∞`. By order and constants no map `g` enlarges the largest difference between two profiles, and rounding adds at most `1/n` at each ring. So the finitely many heights that matter converge uniformly along the way. They only rise along it, and `φ` is continuous. So the integrals converge, and the inequality stays. ∎

**3. For Lean.** Step 1 says that a property of weights, (F), is kept if a ring comes first. Steps 2 and 3 use three things about `W`: (F); that far steps weigh nothing; and that a change of far heights doesn't change a weight. (The last one is used for the sum `D_k` that is left over far on the left: there one height is `y_k + l` instead of `h_k + l`.) In Step 3 only paths in one plane occur, and only (P). For rules that raise by 0 or 1 this is the road of `KExclusion/Numbers`.

**4. The same as an area.** `C_1`, then `V` and `H` backwards, then `C_2`, then `N` backwards is one closed loop. It runs clockwise round every point or not at all, and by Step 1 a small clockwise loop has a sum `>= 0`. The first proof was of this kind, with derivatives and Green's formula.

**5. If every step is weighed at its start.** *Let `φ` be constant from each whole number `d` up to, but not including, `d+1`. Then `l >= R-1` with `l >= 0` is enough.* In the example on the claim page, with `φ(x)` the whole part of `max(x,0)`, the sum is then `-(R-l)(R-l-1)/2`; so nothing less is enough.
*Proof.* Now the weight is `φ(d)` whether `Q_i` rises or not. So the second `<=` in (F) is an equality, also with later rings: a diagonal step weighs as much as up, then right. In Step 3 only two cases are new. *`b = y+l+1`, first case:* at `u = b` the path `C_1` is at least at the height `b`, so at `u = b-1 = y+l` at least at `b-1`. If it is at `b-1` there, its next step is diagonal, to `(b,b)`. *`y = b+l+1`, second case:* at `v = b+l` the path `C_2` has `u <= b+l`, so at `v = y` it has `u <= b+l+1`. If it has `u = b+l+1` there, it came by a diagonal step from `(b+l,b+l)`. *In both cases* go up, then right, instead of this one diagonal step. The weight stays the same, and now the comparison in Step 3 is allowed. ∎
(Found by the AI agent that writes the lemma in Lean. A program tried 1500 random cases with `R = l+1`: the sum was never negative.)
