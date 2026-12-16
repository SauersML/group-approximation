# When can infinitely many people decide fairly?

*Four questions about votes and teams in an endless town. The first has the same answer in every town. In the other three the town matters, and it is always the same property of the town that counts. Each part retells another page, which has the proof. The proofs were written and checked by AI agents, and no human expert has checked them. What was known before is said at the end.*

**The short answer.** A yes-or-no vote can be fair and still nearly always have a result, in every endless town. But a fair rule that never lets a minority win and has no needless ties exists only in towns where one can take averages. On an endless street one can. In a town built like a tree one cannot, and there strange things happen.

## Two towns

The first town is a **street** without ends, with one person in each house. The second town is a **tree**: from every house four roads lead on, to the right, to the left, up and down, and no two ways ever meet again.

One can shift the whole town, like a rigid body, so that every road keeps its direction and any chosen house comes to the place of any other. These shifts are what we mean by "everybody moves". On the street everybody then moves equally far. In the tree this is not so. The shift "up" carries the house in the middle to the house above it, and all others go along: who lives on the branch to the right lands on the branch to the right of the upper house, which can be far from home. (In mathematics such a town is an infinite *group*. We only speak of towns whose houses can be numbered 1, 2, 3, and so on.)

The towns differ in one point. Cut a long piece out of the street: it has only two ends, however long it is. So the average over a long piece of street hardly changes if the piece is moved by a few houses. Cut a large piece out of the tree: most of its houses are at the edge, and the edge spoils every average.

A *fair average* gives every group of people a number between 0 and 1, its part of the town. The whole town gets 1, the parts of two separate groups add up, and nothing changes when everybody moves. Towns with fair averages are called *amenable*. The street is amenable, an endless chessboard too, and the tree is not.

## 1. Yes or no?

**The question.** Everybody says yes or no. We want a rule that treats yes and no alike, that never turns against yes because more people say yes, and that does not change its answer when everybody moves. A rule may also give no answer. That is a tie. How often can such a rule answer?

**What stands in the way.** On the street, let every second house say yes. If everybody moves by one house, yes and no change places. So a fair rule cannot answer. Such votes must be ties, in every town: those in which some shift carries all yes-voters into places of no-voters, and some shift all no-voters into places of yes-voters.

**The answer.** Nothing else stands in the way. In every endless town there are fair rules for which only these votes are ties. We call them *best* rules. If everybody tosses a coin, a best rule has an answer with probability 1.

There is a price. We know that best rules exist, but no usual recipe, with counting, averages and limits, gives one. Every fair rule given by such a recipe is silent, with probability 1, when everybody tosses a fair coin.

Proof: [A fair vote for infinitely many voters](../research/fair-votes-on-infinite-groups.md).

## 2. Is the majority safe?

**What is a minority, if there are infinitely many people?** Take a finite list of shifts. The same shift may stand in it more than once. Everybody looks at the places to which these shifts would carry them, and counts how many of these places say yes. If there is a list for which *everybody*, wherever they live, counts less than half, then yes is a minority. If there are lists for which everybody counts less than one in a hundred, less than one in a thousand, and so on, it is a *vanishing* minority.

**The street.** There is a best rule under which a minority never wins. (There are bad best rules, too, but one can choose a good one.)

**The tree.** Here every best rule lets a vanishing minority win in some vote.

![The same yes-voters in the tree: hardly anybody, or almost everybody](../research/artifacts/fair-votes/few_or_all.svg)

*A is the set of yes-voters, b is the shift up, and a with the small −1 is the shift to the left.*

The yes-voters live on the branch to the right. Shift them upwards again and again, and the branches never overlap. So take the hundred shifts "up", "up up", and so on: wherever you live, at most one of them carries you to a yes-voter. That is one in a hundred, and with longer lists it is as little as you like. So the yes-voters are a vanishing minority.

But one shift to the left spreads them over everything except the branch to the left. Then all no-voters stand on this one branch, and one branch is a vanishing minority, as we have just seen. A shift of the whole town does not change who is a minority. So the no-voters are a vanishing minority as well!

This vote is still a tie. But one can change the votes of some people, infinitely many but very thinly spread, so that it is no longer a tie and both sides are still vanishing minorities. Now a best rule must answer, and whoever wins is a vanishing minority.

The same happens in every endless town without fair averages, and in no other. The part of the votes that a best rule can guarantee to every winner is one half or nothing. If you insist that no minority ever wins, there are fair rules for that in every town, but without fair averages they have more ties than necessary.

Proof: the same page.

## 3. Three options

**The question.** Now everybody ranks three options a, b, c. We compare them two by two, with a fair yes-or-no rule. Does this give a ranking?

![One step along the street turns a into b, b into c, c into a](../research/artifacts/fair-votes/street.svg)

**The old trouble.** It can happen that a beats b, b beats c, and c beats a. This is Condorcet's circle, known since 1785. In the picture two thirds of the houses prefer a to b, two thirds b to c, and two thirds c to a.

**No escape by rarity.** Perhaps circles are so rare that they do not matter? No. Take a fair rule that nearly always has an answer (with probability 1 when everybody tosses a coin), in any endless town, and let everybody choose one of the six rankings with a die. Then the probability of a circle is not 0. It is not 1 either, and it is no other number: this probability does not exist. The votes with a circle are mixed so finely with the others that the laws of chance do not settle any number for them.

**Escape by large majorities.** On the street one can ask for more than two thirds. Then there are no circles, and an option wins against another whenever its opponents are fewer than one third (counted as in part 2). With n options, one n-th takes the place of one third, and no better number is possible. In the tree this fails completely: no fair rule lets every side win whose opponents are a vanishing minority. Again the towns with fair averages are exactly those where the escape works.

Proof: [Three options for infinitely many voters](../research/three-options-for-infinitely-many-voters.md) and [Arrow's theorem for almost every profile](../research/arrow-for-almost-every-profile.md).

## 4. Can every team be too small?

**The question.** Divide the people into n teams, everybody in exactly one. Can every team be smaller than one n-th?

This sounds impossible, and in a finite town it is. In an endless town we must say how we count. For each team choose a finite list of shifts, this time all different. Everybody looks at the places to which these shifts would carry them, and counts the members of this team. The team is smaller than one n-th if everybody, wherever they live, counts less than one n-th. The *size* of a team is the smallest part that one can reach in this way, or come as close to as one likes, by choosing the list well.

**The street.** Impossible. The sizes of the teams always add up to at least one whole.

**The tree.** Possible with two teams, blue and orange.

![Two teams in the tree, each hardly ever seen](../research/artifacts/rare-colours/two_rare_colours.svg)

Blue are all people whose way from the middle house begins to the right or to the left. Orange are all others. Take the shifts "up", "up up", "up up up" and so on, as many as you like. (These are shifts of the whole town, not walks from your own door.) Wherever you live, at most one of them carries you to a blue place. In the left picture the rings show four such places of one person: each shift "up" carries one ring to the next, from the lowest to the highest, and only one ring is on blue. For orange use the shifts "right", "right right" and so on. So both teams are as small as you like.

**All towns.** In every endless town without fair averages one can find a number n and n teams, all smaller than one n-th. With another n they can even be a hundred times smaller than one n-th. In towns with fair averages one never can.

As far as we can see, this answers one part of a question of I. V. Protasov, printed in 2013. It is not yet tested how much of the answer was already in print. Proof: [Every colour rarer than its share](../research/every-colour-rarer-than-its-share.md).

## What the answers have in common

| | towns with fair averages | all other endless towns |
|---|---|---|
| votes on which a best rule gives no answer | only the unavoidable ties | the same |
| what a best rule can guarantee to a winner | one half | nothing |
| opponents that can safely be outvoted, n options, no circles | fewer than one n-th | not even a vanishing minority |
| sizes of all teams, added up | at least one whole | as little as you like, with enough teams |

In the last three rows there is nothing in between: one half or nothing, one n-th or nothing, at least one whole or as little as you like.

The reason lies in a theorem about towns without fair averages. Their shifts can be made to act on a certain space so strongly that any finite cloud of points can be squeezed together nearly into one point, and this point can be brought close to any place. Where everything can be squeezed like this, there is no fair way to measure size.

## What was known, and what is open

Towns with and without fair averages were found by John von Neumann in 1929, when he looked for the reason of the Banach–Tarski paradox. The squeezing is due to H. Furstenberg. The unavoidable ties of part 1 were found by T. Banakh and V. Gavrylkiv. Large majorities against circles are an old idea for finitely many voters. That one group of voters and its opponents can both be vanishing minorities, in every town without fair averages, is a theorem of M. Kennedy, S. Raum and G. Salomon, and the vote in the first picture is their example. The two small teams in the tree are an example of T. Banakh, and that the sizes add up to at least one whole in towns with fair averages was known from S. Solecki and T. Banakh. For the other statements we found no earlier source, but we have seen most of the literature only in excerpts.

Open, for example:

- In every endless town without fair averages, can one divide the people once and for all into finitely many teams, each of them as small as you like, as in the tree?
- Which rules for three options never run in a circle and have as few ties as possible?

If you want more puzzles of this kind: [Things only infinity can do](things-only-infinity-can-do.md).
