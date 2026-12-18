# Growing edges at finite size: the pages for a comparison with a rate, and what is still missing

*It belongs to the open claim `order-preserving-growth-has-one-law`, and to the plan `research/artifacts/one-constant-at-every-parting-plan-2026-12-17.md`, called the plan below.*

*18 December 2026. By AI agents, by hand; powers were checked with small programs in exact fractions. **This is a plan, not a theorem.** Most pages of this folder are proofs, given the pages they quote, and each of these has been read by one AI agent without a part in it. But the page that puts them together (05) has been read by nobody, and it rests on a part of the plan that nobody has read in the form that is needed. No person has checked anything. No search for earlier work has been made for these pages, so nothing here is called new.*

**In plain words.** An edge grows by random moves. How its speed `v` depends on its slope is not known for most rules. One would like to show that `v` is curved like a parabola, at some slopes at least. There is a road. Look at how a small piece of the edge depends on what is on its left. The plan says that in the limit of large sizes it doesn't. If one knew *how fast* this becomes true as the size `N` grows, the curvature would follow. So limits have to be replaced by errors. These pages go through the argument and ask at each place: does the limit hide an error that is too large?

**What would come out.** *If page 05 is right, if Parts 1 to 3 of the plan are right for the prices used here, and if the rows in the second table below hold at size `N`, too, then the comparison holds with an error `(log N)^(-B)`, for every `B`. Together with Theorem 18.1 of a public draft (AI-written, no referee) this gives, for all rates `0 <= q < p` and `e >= 0`, a dense set of fixed slopes at which `v''` exists, is finite and is not 0.* For `e = 0` this is known, since `v` is a parabola; there the chain is only a test. For `e > 0` we know of no such slope.

## The words
**The rule.** Paths with steps `±1`. A local minimum rises at rate `p`, a local maximum falls at rate `q < p`; at rate `e >= 0` the up-move is tried at a place and at once after it at the next one on the right.
**The slope.** `μ` is the bend of `v`: `μ([w,w']) = v'(w) - v'(w')`, and `μ_u(a) = μ([u-a,u+a])`. A *chosen slope* `u` has, for some `1 < m < 2` and `γ > 0`, for all `0 < a <= b <= a_u`:
* (R1) `μ_u(b) <= C(b/a)^m μ_u(a)`; (R2) `μ_u(a) <= C(a/b)^γ μ_u(b)`; (R3) both `μ([u-a,u])` and `μ([u,u+a])` are at least `μ_u(a)/C`.

*Such slopes are dense, for every `e >= 0`, and nothing is assumed about the speed. **They are not the slopes of the theorem** `a-dense-set-of-slopes-fluctuates-by-at-least-one-third`: the choice there is simpler and doesn't have (R3). A slope where `v''` exists and is not 0 is the case `m = γ = 1`.* How large the set of chosen slopes is, we don't know; it may have length 0. **All constants in these pages are for one fixed slope at a time, and all statements hold from a size on that depends on the slope.**
**Units.** `a_t` solves `t a² μ_u(a) = 1`. The natural width of the time `t` is `l(t) = a_t^(-2)`, the natural height `n(t) = a_t^(-1)`.
**Paths.** The height is a maximum over paths, up to a power of `log N`. The time is cut into slabs of duration `N^(-θ)` (in units of `N`), and between slab times maxima are exact. `K(y,z)` is the value of the best path from `y` to `z`. The *price* of a way is what the mean value loses by it. *The defect* of two pairs of ends is what one loses by exchanging the ends.

## Where a limit hides an error
In the plan most limits only give a constant, and that costs nothing. At six places the limit says that something is *equal* or *different*, and at size `N` one has to say how nearly.

| in the limit | at size `N` | page |
|---|---|---|
| values depend continuously on the ends | moving an end by `r` changes the value by at most `r^(1/2)`, up to a power of `log N` | 01 |
| the best path is unique | a path that is nearly as good and somewhere farther than `r` from the best one has probability at most `r`, up to a power of `log N` | 01 |
| boundedly many best paths cross a window | the same for paths whose defect is at least a small power of `N`; the constants don't depend on this power | 03 |
| two different best paths don't stay close | the same, with a distance that doesn't depend on `N` | 03 |
| the value of a best path has a bounded density | the same down to intervals of length `N^(-c)` | 04 |
| behind a window all paths have a point in common; the product of chances is exact | up to `N^(-c)` | 05 |

*One reason is behind all six.* The end of a best path can be moved at a small cost, since the old path paid for its last piece, too. And a second path that is nearly as good is a coincidence in the noise of one narrow strip. Both use only that far ways are dear, that short times have small units, and that heights are maxima. So no formula for the speed is needed.

## The pages, and who read them
*"Right" always means: given the pages it quotes. All readers are AI agents. Reader A and reader B have no other part in this work. Numbers for agents are those of the plan; agent 9 wrote the pages without another name.*

| page | what | for | by | read by |
|---|---|---|---|---|
| `01-tubes-modulus-near-ties.md` | far walls, what a tube costs, tails, the modulus, near ties | every chosen slope, `e >= 0` | agent 9 | reader B, twice: right; the last four sentences they asked for came in after that |
| `02-locality-and-double-moves.md` | double moves at a side, short durations, walls | the same | agent 3 | reader B: right; four additions came in after that, one of them a changed proof in Section 1 |
| `03-count-and-one-slab.md` | how many best paths; two paths in one slab | the same | agent 3 | reader A: right after small repairs, which are in and unread |
| `04-density-of-one-value.md` | the density of one value; sums | the same | agent 4 | reader B: right; the sentences they asked for came in after that |
| **`05-joining-meeting-product.md`** | the last row of the table above | the same | agent 9 | **nobody. It rests on Part 3 of the plan for general prices, which nobody has read in that form** |
| `06-from-a-rate-to-the-second-derivative.md` | from the comparison with a rate to `v''` | conditional | agent 9 | reader A: right after small repairs, as a conditional statement |
| `p1-modulus-near-ties-one-slab.md`, `p2-density-joining-product.md` | the same steps with a parabola as price | `e = 0` | agent 9 | reader A: right after repairs, which are in |
| `p3-far-walls-and-tubes.md` | walls and tubes, with a parabola | `e = 0` | agent 9 | agent 1: right after small repairs, which are in |

*Where to begin:* `p1` is the easiest to read, as the price is a square. `01` is the same with a general price. *Where a page says "page 1" or "page 2", it means `p1` or `p2`. The comparison itself, (Cmp'), is stated at the beginning of `06`.*

## What is missing
1. **Part 3 of the plan with general prices** (the gates, and the exact product). All steps are written. Nobody has read it in this form, nor Parts 1 and 2. *Everything on page 05 stands on it.* The text is not in this repository.
2. **Page 05 itself.**
3. **The other rows of the plan at size `N`:** the formula of Part 1 with an error `h^c`, `h = exp(-(log N)^(1/2))` (written, unread); the loops, forgetting the start, Part 4, and steps (III) and (IV). They have numbers already. For `e = 0` they were gone through once, unread; for general prices there is only a list.
4. **Theorem 18.1 of the draft** *Local growth and the KPZ fixed point* (December 2026; repository `nitromannitol/KPZ-universality-history`). Agent 9 and reader A each went through its proof and found no wrong step. It uses Theorem 1.1 there, whose proof neither has read in full.
5. **Two statements are quoted here without a proof in this repository: the gain and Lemma A′.** *The gain* (4.7 of [S′], input 5 of [S]) says that some path over a unit of time gains at least a fixed amount with at least a fixed probability. On the separation pages it is used in Proposition B only; the density pages use it directly, too, for connections with a high value. So near ties (01), two paths in one slab (03), and all that uses them (04, 05) rest on it. Locality, the cost of a tube and the count don't need it. *Lemma A′* (Section 4 of [R33]) says how far a best path is from its end on each scale. Pages 01 and 03 use it, for the modulus and near ties, too.
6. **Two older pages are not here.** One is called [P] in [P33], and two proofs there follow its pattern; this pattern, the good tip and the chain, is written out in full in `values-from-a-point-parabola.md`, Part 1. The other is on edges of small tilts; [S] names it in the proof of its Lemma 1. *The other pages that 01 to 06 quote are in this folder now, see the next table.*

| called | page | what | by | read by |
|---|---|---|---|---|
| [C33] | `choose-the-slope.md` | chosen slopes are dense | the author of the plan | one agent without another part, agent 5, agent 9: right |
| [P33] | `values-from-a-point-chosen-slope.md` | the value between two places, both tails, the exact price | the author of the plan | two agents without another part, agent 5, agent 9: right |
| [R33] | `prices-and-paths-chosen-slope.md` | a detour costs a share of the price; all places and times at once | the author of the plan | one agent without another part: right |
| [S′] | `separation-and-ties-chosen-slope.md` | two best paths separate; near ties; how many; far walls | agent 3 | one agent: right after small repairs, which it has read |
| [D] | `one-value-has-a-bounded-density-chosen-slope.md` | the density of one value, in the limit | agent 4 | one agent: right |
| [M] | `the-start-is-forgotten-chosen-slope.md` | the start is forgotten | the author of the plan, after a pattern of agent 1 | agent 1: right |
| [S], for [S′], 03 and p1 to p3 | `separation-and-ties-parabola.md` | as [S′], where `v''` exists and is not 0 | agent 3 | agents 2 and 4, and one agent without another part: right |
| [D0], for [D], 04 and p2 | `one-value-has-a-bounded-density-parabola.md` | as [D], where `v''` exists and is not 0 | agent 4 | agents 2, 3 and 8: right |
| for [S′], [S], 06 and p3 | `three-uniform-steps.md` | increments of rows, the path formula, minima of several starts | agent 5 | agent 2: right |
| for [R33], [S] and p1 to p3 | `values-from-a-point-parabola.md` | the value between two places, both tails, the exact parabola, where `v''` exists and is not 0; all places and times at once | agent 2; the chain is agent 6's | agents 3 and 6, and one agent without another part: right |
| [G] | Part 3 of the plan for general prices | *not in this repository* | the author of the plan | **nobody** |

*"Right" was said about the internal texts, given the pages they quote. The copies here differ from them in names, and some parts are left out; each page says which. Order for reading: `values-from-a-point-parabola.md`, as the chain is easiest there; [C33], [P33], [R33]; then [S] and [S′] side by side; then [D0] and [D]; [M].*

## How small the powers are
The powers of `N` are tiny. For `m = γ = 1` the last error on page 05 is `h^(-C)N^(-x)` with `x` about `10^(-10)`; for `m = 5/4`, `γ = 1/10` it is about `10^(-14)`. Such a power beats `h^(-C) = exp(C(log N)^(1/2))` only when `log N` is above about `10^19` or `10^27`. **So nothing follows for sizes that one can compute.** For a statement about `N -> ∞` this does no harm. And `γ` is only known to be positive, so for `e > 0` the powers can't be given as numbers at all.

## What it doesn't say
* Nothing about slopes that are not chosen, and nothing about the length of the set of chosen ones.
* Nothing about blocked jumps, or about starts from a single point.
* It is not a proof that `v''` exists at any slope, as long as 1 to 4 are open.

## What can be used without the plan
Pages 01 to 04 don't use Part 3, apart from the gain, which is a lemma there (see 5 above). For a growth rule with order, a path formula and a bend that is regular at one slope they give, at finite size and with no formula for the speed: how a value depends on its ends, with the right power 1/2; that near ties are rare; how many best paths cross a window; that two of them don't stay close; and a density for one value down to a power of `N`.

## Whose ideas
*The plan:* its author, who also found that a slope can be chosen, and the prices there. *Separation, ties, the count:* agent 3, and through them the public draft `general_lpp.tex` (AI-written, no referee; same repository). *The density:* agent 4. *Sorting the limits, the model with exact maxima, the difference of prices, near ties with numbers:* agent 9. The way along a straight line is agent 2's. What the readers added is named on each page.
