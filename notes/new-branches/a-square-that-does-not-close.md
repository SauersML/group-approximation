# A square that does not close

Walk `k` steps to the right, `k` up, `k` to the left, `k` down. On squared paper you are back where you began.

Now take squared paper on which the rules are broken at finitely many places. Perhaps a point is missing, or an arrow leads to a wrong neighbour. Far away from these places everything looks as it should. Can finitely many repairs always turn it into true paper?

![The same walk in three worlds](a-square-that-does-not-close.svg)

**Left:** true paper. The walk closes.

**Middle:** below the bad place the two halves were glued with a shift. Near each other point nobody notices. But the walk around the bad place ends `s` steps away from its start, however large the square is. No repair of finitely many places can change that, since the walk never comes near them.

**Right:** two sheets of paper, cut open below the bad place and glued crosswise, like two floors joined by a ramp. After one round you are on the other floor, and only after two rounds you are back.

## Two data decide everything

Yves Cornulier proved this for the squared paper, that is for two moves that commute: if the paper hangs together at infinity and looks like true paper far out, then the number `m` of rounds and the shift `s` at the end say exactly which one it is. It can be repaired exactly if `m = 1` and `s = 0`. In three dimensions and more there is always a repair. So two dimensions are special: there one can walk around a point, but one cannot slip past it.

## What if the moves do not commute?

In the Heisenberg group, right and then forward is not the same as forward and then right. The two ways end one step apart, one above the other. This group looks three-dimensional, so one might expect that everything can be repaired. If different elements of the group lead to different points, this is so. But the group can also act on a plane: up is a step up, right is a step to the right, and forward shifts each column up by its number. There the walk around a square can fail to close again, with any number of rounds and any vertical shift.

> For every group in which the order of the moves matters only in finitely many layers (a finitely generated nilpotent group), each world that hangs together at infinity is, up to finitely many repairs, a true world, or one half of a true world cut in two, or a world of the new kind, in which the walk around a square does not close. Halves occur exactly in codimension one, and the new kind exactly in codimension two: where the group has two dimensions more than the part of it that keeps a point fixed. There the number of rounds and the shift say everything. (The shift is an element of a certain group, for the squared paper a pair of numbers.)

*The idea.* Such a group has a move `z` that commutes with all the others. Follow `z` up, far away from the bad places: there you see a true action. Follow it down: there you see a true action too. So a world with finitely many mistakes is two true worlds, one above and one below, glued along the lines of `z`. In codimension three or more the two worlds must match everywhere, since one can walk around the bad place in every way. In codimension two there is a left side and a right side, and the glue may differ on the two sides. That difference is `m` and `s`.

A consequence: with finitely many mistakes a world with such a group never has more room than the group itself, up to constants. This answers a question in Cornulier's paper for all groups of polynomial growth. For Grigorchuk's group, which is larger, it is false.

## Who could use it

Whoever looks for hidden mistakes in a large regular structure, where each single place looks right: walk around a big square and see whether you come back. In a crystal this is how one finds a dislocation; the gap at the end of the walk is called the Burgers vector.

## Open

What about groups without a move that commutes with all others, for example squared paper with an additional move that stretches it in one direction and squeezes it in another? Worlds of the new kind are known there. A list is not.

**Exact statements:** [near-actions-of-nilpotent-groups](../../research/near-actions-of-nilpotent-groups.md), with a [proof](../../research/near-actions-of-nilpotent-groups-proof.md) and a small [program](../../research/artifacts/near-actions-of-the-heisenberg-group.py). For Grigorchuk's group: [near-actions-can-grow-faster-than-the-group](../../research/near-actions-can-grow-faster-than-the-group.md).

**What was known.** The question, the squared paper, all commuting moves, and some examples for further groups, also for the Heisenberg group: Y. Cornulier, *Near actions* ([arXiv:1901.05065v1](https://arxiv.org/abs/1901.05065v1)), Theorems 1.13 to 1.15 and Section 5.F.

**Status.** Proved in this project in December 2026 and read by one AI referee. No human expert has checked it.
