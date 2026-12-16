# House rules: properties of infinite groups, told as rules of a hotel

*Written 2026-12-16. Names in code style are pages under `research/`.*

![Twelve small drawings, one for each rule](house-rules.svg)

## The hotel of a group

Let `G` be a countable group. Its hotel has one room for every element of `G`. The *instruction* `g` says: everybody in room `x` goes to room `gx`. Two instructions, one after the other, are again an instruction, and this is the multiplication of `G`: first `h`, then `g`, is the instruction `gh`. Each such equation is a *rule*. The rules on a list are those with `g` and `h` on the list.

Many properties of `G` say that a much simpler hotel can take the place of this one, or that this one can be arranged in a certain way. Each has a sentence, and for each sentence the order of the words "for every" and "there is" matters. So here is each sentence with its exact meaning.
`F` is always a finite list of elements of `G`, and `r > 0` a small number. `F` and `r` are given first; then the hotel, or the block, may be chosen.

## Finite hotels that imitate the infinite one

In all these rules there is a map `p` that turns each instruction `g` into an instruction `p(g)` for the finite hotel `V`, a finite non-empty set.

| property | the rule in one sentence | exactly |
|---|---|---|
| **residually finite** | For any two guests there is a finite hotel in which all rules of `G` hold without exception, and these two still have different rooms. | for `g != h` there is a homomorphism `p` from `G` to a finite group with `p(g) != p(h)` |
| **LEF** | For every list there is a finite hotel in which *every* guest finds the rules on the list correct, and no instruction `!= 1` on the list leaves anybody in place. | for every `F` there are `V` and `p : G -> Sym(V)` with `p(g) p(h) = p(gh)` for `g, h` in `F`, and `p(g) v != v` for all `v`, if `1 != g` in `F` |
| **sofic** | The same for *almost every* guest. | for every `F` and `r` there are `V` and `p : G -> Sym(V)` such that `p(g) p(h) v != p(gh) v` for a share of at most `r` of the `v`, if `g, h` in `F`, and `p(g) v = v` for a share of at most `r`, if `1 != g` in `F` |
| **needles** (new) | Each guest also has a compass needle. *Every* guest finds the right room, and the needle is wrong by very little; every instruction `!= 1` on the list moves somebody, or turns a needle by a clear angle. | for every `F` and `r` there are `V` and `p : G -> T wr Sym(V)` such that for `g, h` in `F`, `p(g) p(h)` and `p(gh)` send every guest to the same room and their turns differ by at most `r`; and for `1 != g` in `F` some guest changes the room or is turned by `z` with `abs(z - 1) >= 1` |
| **MF** | A guest is a wave that is spread over the rooms. *No* wave, not even the most unlucky one, sees an error larger than `r`, and every instruction `!= 1` on the list clearly changes some wave. | for every `F` and `r` there are `n` and `p : G -> U(n)` with `norm(p(g) p(h) - p(gh)) <= r` for `g, h` in `F` and `norm(p(g) - 1) >= 1` for `1 != g` in `F` (operator norm) |
| **hyperlinear** | The same waves, but the errors are small only *on average over the rooms*, and on average an instruction `!= 1` on the list turns a guest by a right angle. | for every `F` and `r` there are `n` and `p : G -> U(n)` with `norm_2(p(g) p(h) - p(gh)) <= r` for `g, h` in `F` and `abs(tr p(g)) <= r` for `1 != g` in `F` (normalized Hilbert-Schmidt norm and trace) |

So most of this is one small table.

| | right for every guest | right for almost every guest |
|---|---|---|
| guests in rooms | LEF | sofic |
| guests in rooms, with needles | **needles** | not studied here |
| guests are waves | MF | hyperlinear |

**One difference between the two columns.** With needles, and for MF groups, an instruction `!= 1` has to change only *some* guest or wave. For sofic groups it has to move *almost every* guest, and for hyperlinear groups it has to turn the guests by a right angle *on average*. For LEF groups "some" and "every" give the same groups. So only in the first row is it clear that the left property implies the right one. Whether every MF group is hyperlinear is an open question, as far as we know.

**What about "all rules, for almost every guest"?** If almost every guest finds *all* rules right, this gives nothing new. If all rules hold for the guest `v`, they hold for `p(k) v` too: `p(g) p(h) p(k) v = p(g) p(hk) v = p(ghk) v = p(gh) p(k) v`. So these guests have a finite hotel of their own without exceptions, and this is residual finiteness again. If instead *each* rule is right for almost every guest, the exceptions may change with the rule. That is a different question.

**What about "the rules on the list" against "all rules"?** For finitely presented groups LEF and residually finite are the same, because one can put the defining relations on the list. In general they are different.

## Blocks and plans in the infinite hotel itself

| property | the rule in one sentence | exactly |
|---|---|---|
| **locally finite** | For every list there is a finite block of rooms that *nobody* leaves. | for every `F` there is a finite non-empty `B` in `G` with `gB = B` for `g` in `F` |
| **amenable** | For every list there is a finite block of rooms that *almost nobody* leaves. | for every `F` and `r` there is a finite non-empty `B` in `G` such that `gB` has at most `r` times `abs(B)` elements outside `B`, for `g` in `F` |
| **exact** | Every guest draws lots for a room at most a fixed number of steps away, the same number for all guests, and guests who are neighbours have nearly the same chances. *Every guest may have a private way to draw lots.* | for every `F` and `r` there are a finite set `E` in `G` and probability measures `m_x` on `Ex`, for `x` in `G`, such that the sum of `abs(m_(gx)(y) - m_x(y))` over all `y` is at most `r`, for `g` in `F` and all `x` |
| **Haagerup** | One can put up walls with a toll. The walls look the same from every room; between any two rooms the toll is finite; and for no sum of money can one reach more than finitely many rooms. | there is a measure space of walls (a wall cuts `G` into two parts), such that the measure `w(x, y)` of the walls between `x` and `y` is finite, `w(gx, gy) = w(x, y)`, and `w(1, g) <= n` for finitely many `g` only, for every `n` |
| **left-orderable** | The rooms can be put in a line so that no instruction lets anybody overtake another guest. | there is a linear order on `G` with: `x < y` implies `gx < gy` |
| **has a hotel with guests** | A non-abelian group `A` of guests lives in one room, and one instruction moves the room on, again and again, so that different rooms never disturb each other. (Here a room is a copy of `A`, not an element of `G`.) | there are a non-abelian subgroup `A` and `t` in `G` such that `A` commutes with `t^k A t^-k` for all `k >= 1`; see [hotels and what they exclude](hotels-and-what-they-exclude.md) |

**Two pairs.** *Nobody leaves* and *almost nobody leaves* are locally finite and amenable. They are related like LEF and sofic. And in the rule for exact groups, amenable groups are those for which *all guests can draw lots in the same way*: there is one probability measure `m` on `E` with `m_x(kx) = m(k)`.

## Which rule gives which

    residually finite  =>  LEF  =>  needles  =>  MF
                           LEF  =>  sofic    =>  hyperlinear
    locally finite     =>  LEF, amenable
    amenable           =>  sofic, MF, exact, Haagerup

That amenable groups are MF is a deep theorem (Tikuisis, White and Winter). The other arrows are short.

## A new rule: needles

The table had an empty place between LEF and MF. The rule with needles lies there, and it is really different from both (`hotels-with-needles-lie-between-lef-and-mf`).

- *A group that has it and is not LEF.* Abels' solvable group of 4 by 4 matrices over `Z[1/p]`, divided by a central infinite cyclic group. The centre becomes a group in which every element can be divided by `p` again and again. No finite hotel can show it exactly. But needles can: they turn by the angle `1/p^k` of a full circle, almost. These are the models with which Carrión, Dadarlat and Eckhardt showed that the group is MF.
- *A group that is MF and does not have it.* Houghton's group `H_3`: three corridors without end, and every instruction only shifts each corridor, except for finitely many guests.
- *Why.* The rooms are exact, so for longer and longer lists they give, in the limit, a homomorphism from `G` onto a LEF group. What is lost lies in the needles, and needles commute. So a group with this rule is LEF up to an abelian normal subgroup. `H_3` has no abelian normal subgroup except 1.
- *A neighbour.* Thom studied approximation by finite groups in which the commutator of two small elements is much smaller still. Every group with the needle rule is of this kind. `H_3` is not: such a group is LEF up to a normal subgroup in which 1 is the only finitely generated perfect subgroup (`perfect-groups-block-commutator-contractive-models`). So an amenable group need not be of this kind. Thom had written that this was not known.
- *The small error is needed.* If the needles have to be exact too, the rule is LEF again.

## Open questions

1. Is a group with the needle rule always sofic, or at least hyperlinear? Quotients of residually finite groups by central subgroups are known to be hyperlinear (Thom; see Remark 2.19 of arXiv:1210.4050).
2. Which groups with an abelian normal subgroup `N` and LEF quotient `G/N` have the needle rule? For `G = E/M` with `E` residually finite and `M` central in `E` the answer is yes.
3. Take the rule for hyperlinear groups, but allow only moves with needles in place of all of `U(n)`. Is this the same as sofic, the same as hyperlinear, or strictly between them?

## What is known, and what we did not check

All properties here are well known, except the needle rule and the hotels with guests, which are from these pages. The sentences are only translations. For LEF see Vershik and Gordon; for sofic groups Gromov and Weiss; for the finite conditions on sofic and hyperlinear groups Elek and Szabó, and Pestov's survey; for MF groups Carrión, Dadarlat and Eckhardt (arXiv:1210.4050); for exact groups Higson and Roe, Guentner and Kaminker, and Ozawa; for walls Cherix, Martin and Valette (2004). We searched for the needle rule only for a short
time and did not find it. Exact approximation by groups that are abelian by finite is the same as LEF; it is the small error that makes the difference.
