# Chapter 7. Laws of finiteness

*The question of this chapter: which laws do all finite systems obey, although some infinite ones break them?*

The marks **[published]**, **[preprint]**, **[written here]**, **[Lean]** and **[guess]** are explained in the [preface](README.md). Sections 7.3 and 7.4 use Hilbert spaces and algebras with a trace (Section 4.2). More for experts is on the programme pages [Laws of finiteness](../new-branches/laws-of-finiteness.md) and [How many yes/no questions does infinity need?](../new-branches/small-quantum-games.md)

## 7.1 The hotel

Every guest of a hotel moves to another room, and no two guests take the same one. If the hotel is finite, no room is left over. If it is infinite, there can be one: the guest in room $n$ moves to room $n + 1$, and room 0 is free.

So "no room is left over" is a law of finite systems, like a law of physics. A group whose moves break such a law has no finite imitation, just as a machine that breaks the law of energy cannot be built. In this chapter we collect these laws and ask what they have in common. (Before you start: [seven puzzles](../things-only-infinity-can-do.md) that no finite world can solve and an infinite one can, each on half a page. In one of them the houses of an endless street [share their bread](../bread-on-a-street.md) so that each gets exactly $1/\sqrt2$ of a loaf.)

**A puzzle that loses its law.** The fifteen puzzle has 15 numbered tiles and one hole, and a tile next to the hole can slide into it. When the hole is back at its place, half of all orders are impossible **[published]**. This is a law of every finite chessboard, however large. Now take an infinite chessboard with a tile on every square and no hole. Can anything move? Yes, as in the hotel: in an infinite row every tile moves one step outwards. No tile is the first to move, for of two tiles the one farther out moves first. So a hole comes in from infinity. It can walk around and leave again, and many holes may do this. The rules are that every square is used only finitely often and every tile moves only finitely often. *Then every order whatsoever can be reached* **[written here]** ([page](../../research/op-infinite-sliding-puzzles-reach-what-ends-allow.md), [pictures and more boards](../sliding-puzzles/README.md)). For if two holes change places, nobody sees it, and the law is gone.

One single hole is enough for this, if it may make infinitely many moves **[written here]** ([page](../../research/op-one-hole-is-enough-on-the-infinite-chessboard.md)). It comes in from infinity, puts one square ring after the other in order, and goes away for ever. The old law still says that two tiles may be left in the wrong order. The hole pushes this mistake farther and farther out, until it is nowhere.

![One hole puts one square ring after the other in order](pictures/onehole.svg)

(The picture with the heart is a simulation on a window of 23 × 23 squares. Only the colours are put in order there. The theorem puts every single tile in its place. The moves are counted from the first picture on. There is also a [page to play with](../sliding-puzzles/onehole.html): download it and open it in a browser. You make a mess, and the hole still finishes the heart.)

**Definition 7.1.** Fix a kind of imitation: exact, which means that for every finite part $F$ of the group there is a one-to-one map from $F$ to a finite group that respects all products inside $F$; by permutations (sofic); by matrices with small average error (hyperlinear); by matrices with small error on every vector (MF). A *law of finiteness* of this kind is a finite implication between equations,

$$ \text{if } r_1 = \dots = r_k = 1, \text{ then } w = 1, $$

that holds for all elements of all groups that can be imitated in this way. A group *breaks* the law if it contains elements with $r_1 = \dots = r_k = 1$ and $w \ne 1$.

**Example.** *If $ba^2b^{-1} = a^3$, then $bab^{-1}$ commutes with $a$.* This is a law for exact imitation. It is enough to check it in finite groups, because it involves only finitely many products. In a finite group $a^2$ and $a^3$ have the same order. It follows that the order of $a$ has no common factor with 2 or 3. So $a$ is a power of $a^2$, and $bab^{-1}$ is a power of $ba^2b^{-1} = a^3$. The group with the generators $a, b$ and this one relation breaks the law **[published]**. For in this group $a$ has infinite order, so $a$ is neither a power of $a^2$ nor of $a^3$. By Britton's lemma ([proof with a picture](../rooms-and-doors.md)) the word $b\,a\,b^{-1}\,a\,b\,a^{-1}\,b^{-1}\,a^{-1}$ is then not 1, and this is the commutator of $bab^{-1}$ and $a$. But the group is sofic **[published]** ([proof](../floors.md)). So this is not a law for permutations with small errors.

**Theorem 7.2 (there is always a finite reason).** *A countable group can be imitated if and only if it breaks no law of the kind in question.* (A standard fact in the spirit of Malcev **[published]**; see the [page](../../research/nonimitable-groups-break-a-finite-law.md).)

*Proof.* One direction is the definition. For the other, let $G$ break no law. List its relations $r_1, r_2, \dots$, and let $w \ne 1$ in $G$. For each $m$, "if $r_1 = \dots = r_m = 1$ then $w = 1$" is not a law, because $G$ would break it. So there is a group $L_m$ that can be imitated, and in it elements with $r_1 = \dots = r_m = 1$ and $w \ne 1$. As in the proof of Theorem 5.1 we find a limit $L$ of these groups. Limits of groups that can be imitated can be imitated, for each of the four kinds; for MF this needs a short argument ([proofs](../small-steps-about-imitation.md)). This limit is a quotient of $G$ in which $w \ne 1$. Do this for every $w$. Then $G$ is a subgroup of a product of groups that can be imitated, and countable subgroups of such products can be imitated ([same page](../small-steps-about-imitation.md)). $\square$

So "$G$ cannot be imitated" is never an infinite accident. There are finitely many equations $r_i = 1$ and a word $w$ such that $G$ has a solution with $w \ne 1$, while in finite systems of this kind every solution has $w = 1$. If the kind allows small errors, then every near-solution has $w$ near 1, with a bound that does not depend on the size. 

**A reason in one table.** Take a multiplication table in which only some cells are filled, with no symbol twice in a row or in a column. A group *fills* it if one can put different elements on the rows, different ones on the columns and different ones on the symbols, such that row times column is the symbol in every filled cell. The smallest table that some infinite group fills and no finite group does has 12 filled cells ([Dietrich and Wanless](https://arxiv.org/abs/1705.02540)) **[published]**. The smallest one that some group fills and no sofic group does has at least 13 and at most 144 **[written here]** ([page](../../research/smallest-table-only-nonsofic-groups-fill.md), [with a picture](../new-branches/the-smallest-table.md)). The table with 144 cells comes from $2V$, and no hyperlinear group fills it either.

**Two copies of itself.** The even rooms of an infinite hotel are as many as all rooms, and so are the odd ones. Can a group $G \ne 1$ do the same: can it be isomorphic to $G \times G$, two copies of itself that know nothing of each other? With infinitely many generators this is easy (take infinitely many light switches), and with finitely many it was done by Tyrer Jones in 1974 **[published]**. Whether finitely many relations can be enough is a question in several printed lists of problems, among them the Kourovka Notebook (Problem 21.47, for $G \times H$ with any $H \ne 1$ in the place of $G \times G$). Probably others answered it before us: the title of a [preprint](https://doi.org/10.13140/RG.2.2.26320.14080) by Wei Ji and Jiang Yang, registered on 14 December 2026, announces a finitely presented group that is isomorphic to its direct square. We know only the title and have not been able to read the text. We found the proof below on 16 December, before we knew of the preprint.

**Theorem (two copies)** **[written here]** **[Lean]** ([page](../../research/fp-group-isomorphic-to-its-direct-square.md), [with a picture](../new-branches/two-copies-of-itself.md)). *There is a group $G \ne 1$ with finitely many generators and finitely many relations that is isomorphic to $G \times G$.*

Such a group has no exact finite picture at all. For $G$ is also isomorphic to $G^n$. If $G$ had a homomorphism to a finite group $Q$ that is not trivial, each of the $n$ factors would give its own, so there would be at least $n$ of them, for every $n$. But finitely many generators have only finitely many choices of images in $Q$.

*The idea.* First build a ring that is two copies of itself. Let $y$ be an element of a ring $R$ that commutes with everything, with $y^2 = 1$, and let 2 have an inverse. Then $R$ falls into two parts, one with $y = 1$ and one with $y = -1$. Both should look like $R$. So take a group $K$ with two elements $y, z$ of order 2 that commute with everything, form sums of elements of $K$ with coefficients in $\mathbb Z[\tfrac12]$, and put $z = -1$. If $K$ has a symmetry that fixes $z$ and takes $y$ to $yz$, it exchanges the two parts. If $K$ is still the same group, with the same $z$, after we put $y = 1$, then the first part is $R$ itself. A group of $5 \times 5$ matrices, similar to one of Abels (1979), leads to such a $K$ with finitely many relations. Then take for $G$ the group with the generators $x_{ij}(r)$, "add $r$ times row $j$ to row $i$", for $r$ in $R$ and five rows, with the usual rules for such steps (a *Steinberg group*). If $R$ is two copies of itself, so is $G$. (Chifan, Drimbe and Ioana, [arXiv:2612.06551](https://arxiv.org/abs/2612.06551), took this step from a ring to a group before, for finitely many generators.) The [Lean proof](../../GroupApproximation/DirectSquare/Main.lean) follows the same plan with a ring that is given by explicit relations. We have not checked whether it is the same ring, and the theorem does not need it.

## 7.2 Five instruments

A definition is not yet a method. How does one find a law? This book mentions five instruments. They belong to different kinds of error.

| Instrument | Works for | Where in this book |
|---|---|---|
| *Compare sizes.* A finite set, or a space of finite dimension, has no copy of itself as a proper part | no errors | 2.3 and 7.1 |
| *Count calm vectors.* How many directions hardly move? | small error on every vector | 2.6 and 7.3 |
| *Play a fair game.* If one may mix, some move is never beaten (Theorem 2.4) | small error on average | Chapters 2 and 3 |
| *Use rigidity.* Property (T) saves the comparison of sizes | permutations; small error on average | 6.3 |
| *Count dimensions over a finite field.* Permutations act on lists of numbers modulo $p$ | permutations | Chapters 1 and 4: $ab = 1$ implies $ba = 1$ |

The page [The price of a loop, and three reasons](../new-branches/only-two-reasons.md) asks why known groups are not sofic, and finds three reasons: cheap copying (Chapters 2 and 3), rigidity, and counting dimensions over a finite field.

Rigidity gives the law of Chapter 6: *if $E(x, y, z) = 1$ and $E(x, y', z') = 1$, then $y = y'$*, although $y$ is not a word in $x$. It holds for permutations and for matrices with small average error.

**Escher's staircase.** The first instrument also gives a law with a number in it. On Escher's staircase everybody walks down and still comes back to the start. In a finite world this cannot be: if a move permutes a finite set, and some quantity never rises under this move, then it never falls either. But how few rises are enough to pay for all the falls? On a ring of 8 steps one step up pays for seven steps down, and on longer rings it pays for more. With several moves that obey rules this can change. Take a town in which three streets meet at each crossing. A walker goes along a street, turns left or right at its end, and never turns back. Give each street two heights, one for each direction, as you like.

![On a ring, and at two kinds of crossings](pictures/escher-staircase.svg)

*In every finite town of this kind, and for all heights, the turns that go up are more than $\tfrac{1}{11}$ of those that go down, if any go down. No number larger than $\tfrac{1}{11}$ will do* **[written here]** ([page](../../research/climbing-number-of-no-u-turn-moves.md)). The rules do not seem to force this, for no sequence of left and right turns brings the walker home in every town.

One can ask for this number in every group with a finite set of moves, when the moves act on finite sets and obey the rules with small errors. For the matrices $\begin{pmatrix}1&1\\0&1\end{pmatrix}$ and $\begin{pmatrix}1&0\\1&1\end{pmatrix}$, which generate $SL_2(\mathbb Z)$, it is $\tfrac{1}{23}$, and no action of this group on a finite set reaches this value **[written here]** (same page). It is 0 for a certain finitely generated simple group that is not amenable, with suitable moves. And it is positive for eight words in the free group with two generators, although no product of these words is 1 **[written here]** ([page](../../research/climbing-number-zero-without-amenable-quotient.md)). If no two heights are equal and no two crossings are joined by more than one street, the bound $\tfrac{1}{11}$ follows from earlier work on graphs and networks, which the first page names. We found no earlier statement of the rest. When is the number 0? The [note](../new-branches/escher-staircase.md) has this and two more open problems.

**Everybody gets rich.** Here is another law with a number in it. Every inhabitant of a town has one coin and may give it to somebody at a distance of at most $r$. If the town is finite and somebody has two coins afterwards, then somebody has none. In an infinite tree everybody can have many.

![Coins that flow towards the root of a tree](pictures/coins.svg)

Let the town be an infinite group with finitely many generators, and let $m(r)$ be the largest number such that within distance $r$ of every finite set $F$ there are at least $m(r)\,|F|$ places. By Hall's marriage theorem everybody can have $M$ coins exactly if $M \le m(r)$ (Deuber, Simonovits and Sós 1995) **[published]**. This number grows about like $\gamma^r$ for some $\gamma \ge 1$, and $\gamma = 1$ exactly if the group is amenable. So in an amenable group, as in a finite town, it cannot happen that everybody has two coins. In all other groups it can, if $r$ is large enough. How fast can everybody get rich?

**Theorem (coins)** **[written here]** ([page](../../research/how-fast-a-group-can-make-everybody-rich.md)). *1. In a hyperbolic group without a cyclic subgroup of finite index there is a $c > 0$ such that for every $r$ everybody can have the share $c$ of all coins within distance $r$, rounded down. 2. If $A$ is an amenable normal subgroup of $G$, then $G$ and $G/A$ have the same numbers $m(r)$. 3. $m(r)$ is the largest value of $1/\lVert P \rVert^2$ for random walks $P$ on $G$ with jumps of length at most $r$, whose rule may be different at different places.*

Here $\lVert P \rVert$ is the norm of $P$ on $\ell^2(G)$. By part 2 a group can have many more places than riches: give every place of the free group with two generators a lamp with two states. Then $m(r) = 3^r$, as without lamps, but the number of places within distance $r$ grows at least like $3.79^r$. For part 3 let the walker run against the stream of the coins. Some of these facts were known in other words (Arzhantseva, Burillo, Lustig, Reeves, Short and Ventura 2005) **[published]**; the page says which.

Of the five instruments, the second one needs an explanation.

## 7.3 Calming machines

Let $S$ be a finite set of moves in a group $G$, and let $A$ be the group that they generate. Suppose that $G$ acts on a Hilbert space by linear maps that keep lengths. For a vector $v$ let $E(v)$ be the square root of $\sum_{s \in S} |sv - v|^2$. If $E(v)$ is small compared with $|v|$, call $v$ *calm*.

**Definition 7.3.** The set $S$ and an element $g$ of $G$ form a *calming machine* if there is a fixed combination $\Lambda$ of elements of $G$, with real coefficients of sum 1, and numbers $K$ and $\theta < 1$, such that in every action as above and for every vector $v$

$$ |\Lambda v - v| \le K\,E(v), \qquad E(g^{-1}\Lambda v) \le \theta\, E(v). $$

In words: correct $v$ a little, apply $g^{-1}$, and the result is calmer than $v$ by a fixed factor.

**Theorem 7.4 (machines run backwards in finite dimension)** **[written here]** ([page](../../research/calming-machines-reverse-in-finite-dimension.md)). *Let $S$ and $g$ form a calming machine in $G$. In every action as above on a space of finite dimension, $g$ maps the vectors that are fixed by $A$ onto the vectors fixed by $A$. For matrices with small error on every vector the same holds for nearly fixed vectors. In infinite dimension it can fail.*

*Proof without errors.* Let $W$ be the space of vectors fixed by $A$. For $v$ in $W$ we have $E(v) = 0$. So $\Lambda v = v$, and $E(g^{-1}v) = 0$. So $g^{-1}$ maps $W$ into $W$. Since $W$ has finite dimension and $g^{-1}$ loses no vector, it maps $W$ onto $W$. $\square$

*Idea with errors.* Now there may be no fixed vector at all. Count calm vectors instead. Let $d(\alpha)$ be the largest dimension of a space in which $E(v) \le \alpha|v|$ for all $v$ in it. If $\alpha$ is below a fixed number $\alpha_0$, then $|\Lambda v - v| \le K\alpha|v| < |v|$. So no vector is lost, and the machine turns such a space into one of the same dimension that is calmer by a fixed factor below 1. So $d(\alpha)$ does not go down if we make $\alpha$ smaller step by step, until we reach the size of the errors. Now $d(\alpha)$ is the number of eigenvalues of $\sum (s-1)^*(s-1)$ up to $\alpha^2$. If $d$ does not change, there are no eigenvalues in between. So there is a gap: a calm vector is close to a vector that is as calm as the errors allow. On these $g^{-1}$ acts nearly as in the exact case.

*From a machine to a law.* Let $x$ commute with $S$, and put $y = gxg^{-1}$. Let $G$ act on matrices $m$ by $m \mapsto hmh^{-1}$. Then $x$ is a fixed vector of $A$. In finite dimension $y$ is fixed too, so $y$ commutes with $A$. In infinite dimension it need not. For example:

**Consequence.** *Let $S$ and $g$ form a calming machine, let $x$ commute with $S$, and let $y = gxg^{-1}$ have odd order. If $hyh^{-1} = y^{-1}$ for some $h$ in $A$, then every homomorphism from $G$ to an MF group sends $y$ to 1* **[written here]** (same page). A second consequence on that page: *if $z = yhy^{-1}h^{-1}$ or $z = y\,(hyh^{-1})\,y^{-1}(hyh^{-1})^{-1}$ commutes with everything and has finite order, then $z$ goes to 1.*

For every machine $gAg^{-1}$ lies in $A$. Call the machine *reversible* if $gAg^{-1} = A$. Then $gxg^{-1}$ commutes with $A$ whenever $x$ does, and we learn nothing.

**Where machines come from.** One source is a group $A$ that is rigid in the sense of Chapter 6, with $gAg^{-1}$ in $A$. The other is *cheap copying*. Let the moves in $S$ have order 2. If $N$ commuting copies of each of them can be made together for fewer than about $\sqrt N$ letters, then $S$, together with a move that zooms into a room, forms a calming machine **[written here]** ([page](../../research/cheap-copies-give-a-calming-machine.md)). The reason was given in Chapter 3: a calm vector is disturbed little by a short word, and the average copy gets only a small part of this. Brin's group $2V$ and the lamp group of Chapter 2 have such machines. For a machine of this sort all hypotheses are finitely many equations and one inequality between numbers. So each such machine gives a law in the sense of 7.1, and in a group with solvable word problem a program can check it.

**Where the instrument is silent.** In amenable groups, in free groups and in Thompson's group $V$ every calming machine is reversible **[written here]** ([page](../../research/a-t-menable-groups-have-no-one-way-machine.md)). So this method can never show that $V$ is not MF. Whether $V$ is MF is open.

**Two different worlds.** There is a sofic group in which the second consequence above fails for homomorphisms to sofic groups: it has a calming machine and an element $z \ne 1$ as described **[written here]** (same page as Theorem 7.4). So it is not MF. Being sofic, it obeys all laws for permutations and all laws for small average errors. So the kinds of imitation have really different laws, and the count of calm vectors has no version for average errors that holds for all groups.

## 7.4 How early does infinity show itself?

Take a group that is not hyperlinear (Chapter 2). By Theorem 7.2 there are words such that $r_1 = \dots = r_k = 1$ and $\tau(w) = 0$ has a solution in some infinite system with a trace $\tau$ (in the algebra of the group itself $\tau(w) = 0$ for every $w \ne 1$, Section 4.2), and not even nearly one in matrices. How small can such a system be? Here is a version of the question that a physicist would ask.

Two players sit in separate rooms. A referee asks each of them a yes/no question, and pays them according to the answers. They cannot talk, but they may share a quantum system. *Is there a game in which an infinite system beats all finite ones by a clear margin?* Ji, Natarajan, Vidick, Wright and Yuen showed in 2020 that there is, if longer answers are allowed ([MIP* = RE](https://arxiv.org/abs/2001.04383)) **[preprint]**. With a theorem of Russell this gives yes/no games too. The game is enormous.

We ask that the two players give equal answers to equal questions. Then one list of operators describes both. In mathematical form a *yes/no game* with $n$ questions is a list of real numbers $b_i$ and $r_{ij}$. A strategy is a list of symmetries $X_1, \dots, X_n$, that is, $X_i = X_i^*$ and $X_i^2 = 1$, in an algebra with a trace $\tau$. Here $\tau(1) = 1$, $\tau(ab) = \tau(ba)$ and $\tau(a^*a) \ge 0$, as for the trace of a matrix divided by its size. The strategy earns

$$ \sum_i b_i\,\tau(X_i) + \sum_{i<j} r_{ij}\,\tau(X_iX_j). $$

Let $v_{\mathrm{fin}}$ be the best value that matrices of finite size can approach, and $v_{\mathrm{inf}}$ the best value for all algebras with a trace.

**A draw that only infinity can reach.** Before the clear margin, here is a smaller difference with its whole proof. Let $P_i = \tfrac12(1 + X_i)$ be the projection that belongs to the answer yes, and let a strategy for five questions earn

$$ -\tau\big((P_1 + \dots + P_5 - \alpha)^2\big), \qquad \alpha = \tfrac{3 + \sqrt5}2 = 2.618\dots $$

Multiplied out, this is a fixed number plus a sum of the form above. So it is a yes/no game. Nobody earns more than 0, and one earns 0 if the five projections add up to $\alpha$ times the identity. With matrices this is the only way. *No matrices of finite size do it, and some infinite system does.*

*Matrices.* The trace of a projection of size $d$, not divided by $d$, is its rank, a whole number. So $\alpha d$ would be a whole number. But $\alpha$ is not a fraction.

![A circle with two mirrors](pictures/two-mirrors.svg)

*An infinite system.* Take a circle of length 1 with the places $0 < x < 1$, and let $t = \alpha - 2$. The first mirror $M$ sends $x$ to $-x$, and the second mirror $M'$ sends $x$ to $2t - x$. They act on the functions on the circle. The function $s(x) = x - \tfrac12$ changes its sign under $M$, and $\sqrt{1 - s^2}$ does not change. So $X_{1,2} = s \pm \sqrt{1 - s^2}\,M$ are symmetries: in the square the mixed terms cancel, and $s^2 + (1 - s^2) = 1$ is left. They give $P_1 + P_2 = 1 + s$. In the same way the second mirror and $s'(x) = -s(x - t)$ give $P_3 + P_4 = 1 + s'$. Now $s + s'$ is $t - 1$ on the arc from 0 to $t$, and $t$ elsewhere. Let $P_5$ be 1 on the arc and 0 elsewhere. Then all five add up to $2 + t = \alpha$. The operators that we use are sums of functions times products of mirrors. Here products in which the mirrors cancel, such as $MM$, count as "no mirror". Since $t$ is irrational, different products of mirrors move almost every place to different places, so the functions are determined by the operator. The trace is the average over the circle of the function that stands without a mirror. It satisfies $\tau(ab) = \tau(ba)$, because mirrors keep lengths. And $\tau(a^*a)$ is the sum of the averages of $|f|^2$ over all functions $f$ in $a$, so it is not negative. $\square$

If one replaces $t$ by a fraction $m/n$ near it and the circle by the $n$ points $\tfrac1{2n}, \tfrac3{2n}, \dots, \tfrac{2n-1}{2n}$, which both mirrors carry to each other, the same formulas give matrices of size $n$ that earn $-(m/n - t)^2$. So finite systems come as near to the draw as they like, and here $v_{\mathrm{fin}} = v_{\mathrm{inf}}$. That five questions are enough for such a game is a theorem of [Dykema, Paulsen and Prakash](https://arxiv.org/abs/1709.05032) **[published]**, with a shorter proof by [Musat and Rørdam](https://arxiv.org/abs/1806.10242) **[published]**. The two mirrors are **[written here]**; the [page](../games-that-only-infinity-can-win.md) tells the story with two players and money. For a clear margin one needs other games:

**Theorem 7.5** ([Gao, Yu and Zhi](https://arxiv.org/abs/2612.09484)) **[preprint]** ([page](../../research/infinity-needs-5-to-8-yes-no-questions.md)). *Let $N$ be the smallest number of questions of a yes/no game with $v_{\mathrm{fin}} < v_{\mathrm{inf}}$. Then $5 \le N \le 8$.*

So infinity begins to matter at 5, 6, 7 or 8 questions, and nobody knows for certain at which. The authors write that they have also checked both halves in Lean, and they mention an argument for six questions that they have not yet checked. A few weeks earlier the bounds were still 4 ([Russell](https://arxiv.org/abs/1910.01696)) and 214 (from a theorem of [J. Wang](https://arxiv.org/abs/2611.02604) **[preprint]**; [page](../../research/infinity-needs-4-to-214-yes-no-questions.md)).

It also matters which questions are asked together. Draw a dot for each question, and a line between two dots if $r_{ij} \ne 0$ is allowed. Call the drawing *tame* if no game on it has $v_{\mathrm{fin}} < v_{\mathrm{inf}}$.

**Theorem 7.6** **[written here]** ([first page](../../research/yes-no-games-tame-graphs-are-minor-closed.md), [second page](../../research/yes-no-games-without-3-sun-split-k4-are-tame.md)). *If one removes a line or a dot from a tame drawing, or shrinks a line to a point, the result is tame. If two dots meet all lines, the drawing is tame. All rings are tame. And a drawing is tame if one cannot get either of these two from it by removing and shrinking: the* 3-sun *(a triangle with one more triangle on each of its three sides), and the full graph on four dots with one extra dot on one of its lines.*

So the *gem* (a ring of five with two more lines from one dot) and the *domino* (a ring of six with one line across the middle) are tame. For drawings that contain the full graph on four dots the last part uses the theorem of Gao, Yu and Zhi that four questions are never enough. On a ring one can say more: the best value is reached either without entanglement or with all numbers $b_i$ idle, and no mixture of the two does better ([page](../../research/yes-no-games-on-cycles-do-not-need-infinity.md)).

![Six drawings of games](pictures/tame.svg)

Not all drawings are tame: by Theorem 7.5 the full graph on eight dots is not. So by a famous theorem of Robertson and Seymour **[published]** there is a *finite list* of forbidden drawings that decides everything. We do not know a single drawing that is certainly on it. We only know that from each drawing on the list one gets one of the two drawings of Theorem 7.6.

*Why shrinking is allowed.* Give two questions $i$ and $j$ a very large reward for equal answers. In a good strategy $X_i$ and $X_j$ are then nearly the same, and the two dots act as one. How near depends only on the reward, not on the size of the matrices. If both dots were joined to a third one, give one of the two lines the number 0.

## 7.5 Can the laws be listed?

> **The main question of this chapter.** *Is there a program that prints all laws of finiteness, for example all for permutations with small errors?*

For exact imitation there is none (from a theorem of Slobodskoi, 1981) **[published]**. For algebras with a trace in the place of groups there is none either ([Goldbring and Hart](https://arxiv.org/abs/2006.05629)) **[published]**, by MIP* = RE. For sofic, hyperlinear and MF groups the question is open.

We expect the answer no **[guess]**, because it is no in the two cases that are known. It would mean: for every list of laws that a program can print there is a group that obeys all of them and still has no finite imitation. So there would be no last instrument. Each method whose laws a program can print would leave something undetected.

## Exercises

**7.1.** Show that a finite group obeys the example of 7.1: fill in the step from "$a^2$ and $a^3$ have the same order" to "the order of $a$ has no common factor with 2 or 3".

**7.2.** Let $A$ and $B$ be square matrices with $AB = 1$. Prove $BA = 1$ in the spirit of the hotel. Then find operators on the space of square-summable sequences with $AB = 1$ and $BA \ne 1$.

**7.3.** Prove the first consequence in Section 7.3 for groups of unitary matrices of finite size, without errors.

**7.4.** Show that for a game without lines, $v_{\mathrm{fin}} = v_{\mathrm{inf}}$, and that numbers $\pm 1$ are enough. Show the same for a tree if all $b_i = 0$.

**7.5.** Take three questions, all $b_i = 0$ and all $r_{ij} = -1$. Show that numbers $\pm 1$ earn at most 1, that $2 \times 2$ matrices can earn $3/2$, and that nothing earns more.

**7.6.** Show that some program lists all pairs $(r_1, \dots, r_k; w)$ that are *not* laws for finite groups. Why does this not contradict Section 7.5?

*Hints.* 7.1: the order of $a^k$ is the order of $a$ divided by its greatest common factor with $k$. 7.3: $h$ commutes with $y$, so $y = y^{-1}$. 7.5: three reflections of the plane whose axes are 60 degrees apart; and $\tau\big((X_1 + X_2 + X_3)^2\big) \ge 0$. 7.6: try all finite groups. A set can be listed without its complement being listable.

## What we do not know

- **The main question** of 7.5.
- **The smallest table.** Which number between 13 and 144 is it (7.1)?
- **Five, six, seven or eight?** Which of these numbers is $N$?
- **Two drawings.** Are the 3-sun and the full graph on four dots with an extra dot on one line tame?
- **One forbidden drawing.** Find any drawing that is certainly on the finite list.
- **A visible gap.** Is there a game with at most 1000 questions in which infinity wins by at least 1/1000, if the numbers $|b_i|$ and $|r_{ij}|$ add up to 1? The smallest yes/no game for which we know a number has 2035 questions, all payments are 1 or $-1$, and the gap is at least $10^{-900}$ at a value of 3312 **[written here]** ([page](../../research/linear-systems-as-yes-no-games-with-unit-payments.md)).
- **The average.** Under which conditions does a calming machine run backwards for matrices with small average error? Cheap copies, a mirror and many rooms are enough (Chapter 3): then the image of $A$ is commutative and finite, so nothing can be one-way.
- **Two reasons of one kind.** Is there a group that is not hyperlinear and has only reversible machines?
