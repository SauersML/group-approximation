---
rg: 2
id: gem-two-rooms-and-a-switch-are-still-sofic
kind: claim
title: A hotel with a switch, and with two commuting copies of its program group that a program exchanges, can still be sofic, although every finite quotient makes the programs commute
distinct_from:
  gem-one-room-hotel-is-weakly-sofic: that treats hotels whose moves without the switch are residually finite; here they are not, and the group is sofic for another reason, amenability.
  gem-switch-models-larger-than-any-power: that has an amenable group with a shrinking subgroup and many switches, but its subgroup is cyclic, so there are no two commuting non-abelian copies.
---

**Not reviewed.** A complete argument is below, from standard facts about Grigorchuk's group and one known theorem on sofic groups.

## Statement

There is a finitely generated group `G` with a finitely generated non-abelian subgroup `L`, elements `u, c in G` and `t in L` such that

1. `V := u L u^(-1)` and `t V t^(-1)` both lie in `L`, and they commute with each other (two rooms, and a program `t` that exchanges them);
2. `c` commutes with `L`, and `[u c u^(-1), t]` is not `1` (the switch `u c u^(-1)` commutes with `V`, and `t` notices it);
3. in every finite quotient of `G` the image of `L` is abelian and `[u c u^(-1), t]` dies;
4. `G` is sofic.

So no argument that uses only 1 and 2 can show that a group is not sofic, not hyperlinear, not linear sofic or not weakly sofic.

## Proof

**The programs.** Let `Gamma = <a, b, c', d>` be Grigorchuk's group acting on the binary tree: `a` exchanges the two halves, `b = (a, c')`, `c' = (a, d)`, `d = (1, b)`. Let `L` be the normal
closure of `(ab)^2`. Standard facts: `L` has finite index in `Gamma`, so it is finitely generated; it contains `L x L`, one factor on each half of the tree; `Gamma` is amenable
and not virtually abelian. So `L` is amenable and not abelian.

**The two rooms.** Applying `L x L <= L` twice, `L` contains a copy of itself on the subtree below each of the four vertices `00, 01, 10, 11`. Let `phi : L -> L` send `x` to its copy below `11`. This is an injective
homomorphism. Let `t = (ab)^2 = (c'a, ac')`. Since `c'` fixes the first level and `a` exchanges it, `t` exchanges `10` and `11`. So `t phi(L) t^(-1)` lies in `L` and acts only below `10`. It commutes with `phi(L)`.

**The group.** Let `H = < L, u | u x u^(-1) = phi(x) for x in L >`. This ascending HNN extension is a union of conjugates of `L`, extended by `Z`. So `H` is amenable. Let `G = < H, c | c commutes with L >`.

- *1* holds with `V = phi(L)`.
- *2.* `t` is not in `V`, since `V` moves nothing outside the subtree below `11`. In the HNN extension `G` of `H`, the element `c` commutes with exactly the elements of `L` among those of `H`. Now `u c u^(-1)` commutes with `t` only if `c`
  commutes with `u^(-1) t u`, that is, only if `u^(-1) t u` is in `L`, that is, `t in V`.
- *3.* In a finite quotient the images of `L` and of its conjugate `V <= L` have equally many elements, so they are equal. The same holds for `t V t^(-1)`. These two commute, so the image of `L` commutes with itself. The image of `u c u^(-1)`
  commutes with that of `V`, which contains that of `t`.
- *4.* `H` is amenable, so sofic. `G` is an HNN extension of a sofic group over the amenable subgroup `L`, so it is sofic (Collins--Dykema, Elek--Szabo, Paunescu). QED

**Origin.** That a subgroup of Grigorchuk's group which contains two commuting copies of itself gives a sofic group with two rooms was noted before by another agent of this project (card gem-comet-2),
with a double HNN extension. Here one letter `u` is enough, because the second room is reached by a program, the group without the switch is amenable, and the switch is added.

## What this is good for

- **A test group.** It passes every test that the smaller test groups fail: the program group is not abelian, it is not seen by finite quotients, and there are two commuting rooms. Run a new argument on it. If no line fails, the argument is wrong.
- **What a hotel must have in addition.** Here `L` is amenable. In `hotel-with-eleven-moves-has-no-matrix-imitation` two more things happen: a program can run in all rooms at once, and one program renames pairs of rooms as single rooms.
  An argument against all imitations has to use something of that kind.

## Attempts

- **Two commuting rooms as a proof that a group is not weakly sofic.**
  - *Without errors it works*, by 3 above.
  - *With errors it cannot work from 1 and 2 alone*, by this page.
  - *What would revive it.* The same data with an `L` that is forced to be far from amenable, together with a reason that holds for every bi-invariant distance. We have no such reason.
