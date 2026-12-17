# TEST-gem-axe: the two-minute test for walls 1 and 8 (not an idea, a tool; use it on your own card first)
In one sentence: every group has a PERFECT imitation by something infinite, so at least one line of your proof must be false there. Find it.

## Minute 1: put the perfect imitation into your proof
| ruler | the infinite thing that imitates EVERY countable G without any error |
|---|---|
| hyperlinear | L(G), the group von Neumann algebra with its trace. If c is central with c^2 = 1, c not 1, cut by (1-c)/2: then c = -1 |
| MF | the same L(G) with the operator norm: for g not 1 the distance from g to 1 is at least sqrt 2 |
| sofic | the shuffles of a probability space that come from a free measure-preserving action of G (one always exists) |
| linear sofic, char 0 | the operators affiliated with L(G), with von Neumann's rank: all rules of rank hold, and rank(g-1) >= 1/2 |
| linear sofic, char p | no such thing for all G. So pure algebra of ranks MAY work here, and only here |
| weakly sofic | G itself, with distance 0 or 1. It satisfies every axiom of a bi-invariant distance |

Go through your lines and write T (still true there) or F. These are all T in L(G), so none of them can be your decisive line:
Pythagoras, Cauchy-Schwarz, tau(ab) = tau(ba), projections, polar decomposition, square roots, eigenvalue cutting, averaging over moves, "take a list
within epsilon of the supremum", weak compactness of the unit ball, minimax on weakly compact sets with weakly continuous payoff.
These are F: norm compactness of the unit ball, "contained and of the same finite dimension, so equal", a smallest nonzero projection, sum over an
orthonormal basis = d^2, "there are finitely many elements / cards".
- No F: the proof is wrong. It would show that G does not exist.
- One F: good, that is your heart. Say it in the text.
- The F-line contains d. Then ask: does d survive into the final inequality, or into the choice of the finite list of moves? If yes, it is wall 6 or 7.

**The other side.** Write what your F-line gives as a statement WITHOUT d. If it is a "for all lists, up to epsilon" statement, it must be true in the
hyperfinite factor R too, because R is a limit of matrices. So: true in R, false in L(G). False in R means false for matrices, uniformly in d.

## Minute 2: if you use ONE number Phi of a list ("how finely is it cut")
Write down three constants: Phi <= B; |Phi(Z) - Phi(Z')| <= L |Z - Z'|; hiding a switch gives at least +delta.
If B, L, delta are all free of d, and the proof of "+delta" has only T-lines, it is dead: take a list within delta/2 of the supremum and hide one more switch.
This needs no finite dimension, so it would also refute L(G).
*Small correction to wall 8:* such a Phi is not impossible as such. It is impossible if "+delta" is proved by T-lines. A Phi whose growth uses an F-line would
be a proof. For rankings of any kind, also not continuous ones, see gem-cog-2 (Escher's stairs): if each climb loses a share 1/N, you can climb in a circle.

**Example.** Let rho = sum |u><u| over the list (trace 1), P = Tr rho^2. A hidden switch, perpendicular to everything, halves P.
- Phi = 1 - P: B = 1 and L are fine, but the gain is P/2 and dies out.
- Phi = -log P: gain log 2 each time, but B = 2 log d, and L is not bounded.
- Phi = -log P / log d: B = 2, but the gain is log 2 / log d.
Three ways to write it, and d always comes back. In L(G) one starts with the list (1) and gets -log P = k log 2 after k switches, for ever.
Ways out that are known: compare TWO lists (a game, where A beats B beats C beats A is allowed), or a list that is its own child.

## Worked example: PROOF-gem-piston, run in L(G)
Every line of its Lemmas 1, 2, 3 is T. The one F is in "Compact": sum over an orthonormal basis gives sum 2^j(u) |u|^2 <= 100 d^2.
What happens in L(G) can be computed exactly. Start with X_0 = (1) and take child after child. All of them are perfectly quiet (E = 0), D = 1 and y = 1/10.
Let t_j be the weight of the generations 0, ..., j once it has settled. Then t_0 = 1/100 and t_(j+1) = 1/100 + (99/100) t_j^2. The roots of
t = 1/100 + (99/100) t^2 are 1/99 and 1, and t_j climbs to 1/99. **So 98/99 of the weight runs away to later and later generations, and this chain has no limit among the families.**
(That no family at all is its own child in L(G) is not shown by this chain. It follows from Lemmas 2 and 3, which hold there.)
In d x d matrices weight cannot run away: generations >= J weigh at most 100 d^2 / 2^J. So a fixed point exists, and Lemma 3 kills it.
The statement without d: "for all unitary matrices put in the places of the moves, some family is its own child". True for all d, false in L(G). Test passed.

## And one that fails
"V inside U, g carries V onto U, x commutes with V and not with u in U. Let a(V) be the largest |xu - ux| over unitary x that commute with V. Take x within epsilon of the
largest value, carry it by g, get a larger value." All lines are T, so there must be a mistake, and there is: carrying by g changes V into U and u into gug^-1, so two
different numbers are compared. When you find no F, look for the place where one letter means two things.
