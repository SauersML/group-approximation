# Chapter 8. Computing with such groups

*The question of this chapter: what can a program do with a group that no finite system can imitate, and where does it have to give up?*

The marks **[published]**, **[preprint]**, **[written here]**, **[Lean]** and **[guess]** are explained in the [preface](README.md).

## 8.1 A group you can hold in your hand

"No finite system can imitate it" sounds as if one could not compute with the group. The opposite is true. Brin's group $2V$ is one of the easiest groups to write down.

A point of the square is a pair $(x, y)$ of infinite strings of digits 0 and 1. A *brick* is the set of all points with a given beginning of $x$ and a given beginning of $y$. A *move* is a table with finitely many rows. It cuts the square into bricks, and it carries each brick to a brick of another cut by replacing the two beginnings. The rest of the digits is copied.

![A move of 2V as a table](pictures/table-2v.svg)

To multiply two moves, cut the bricks finer until the output rows of the first table fit the input rows of the second. To compare two moves, cut both until the input bricks are the same. A page of code does it. So all questions of the form "is this product of moves equal to 1?" can be answered: the *word problem* of $2V$ is solvable.

How hard is it? A word of length $n$ may need a table with exponentially many rows. But if the word is *not* 1, there is a short proof of that: a point that it moves, given by a number of digits proportional to $n$. Problems in which every answer "no" has a short proof that can be checked quickly are called coNP. If this holds for the answer "yes", they are called NP.

**Theorem 8.1 ([Birget](https://arxiv.org/abs/1902.03852))** **[published]**. *The word problem of $2V$ is coNP-complete.* So it is as hard as the question whether a formula built from yes/no variables with "and", "or", "not" is always true.

## 8.2 A computer inside a move

One question about a single move is beyond every program.

**Theorem 8.2 ([Belk and Bleak](https://arxiv.org/abs/1405.0982))** **[published]**. *No algorithm decides whether a given move of $2V$ has finite order, that is, whether repeating it brings all points back.*

*Why this is plausible.* Think of $x$ as the right half of the tape of a computer and of $y$ as the left half, read outwards from the head. The *baker's move* of Chapter 3 takes the first digit of $x$ and puts it in front of $y$. This moves the head by one step. Other rows of the table can read and change a few digits near the head. The state of the machine is written in front of one of the two strings. So one move of $2V$ can be one step of a machine whose steps can be undone, and repeating the move runs the machine. Kari and Ollinger (2008) had shown that no algorithm decides whether such a machine comes back to its starting position from every starting position **[published]**.

In Thompson's group $V$, with one string in the place of two, a move has only half a tape. There the question can be decided (Higman) **[published]**. So the second string, which made cheap copies possible in Chapter 3, also makes room for a computer.

**How many robots?** A distance can also be a memory. A robot with a finite memory walks on the map of an infinite group. All robots start at the same place and move in step: in each step every robot follows one of the generators or waits. A robot sees another one only if both stand on the same place. How many robots, each with its own program and without coins, must work together to visit every place?

![Robots on infinite groups](pictures/robots.svg)

**Theorem (two, three or never)** **[written here]** ([page](../../research/finite-robot-teams-on-infinite-groups.md)). *Let $G$ be an infinite group with finitely many generators, and let the robots move in step and without coins. If $G$ has a cyclic subgroup of finite index, the least number of robots is two. If it has no such subgroup, but an element of infinite order, the number is three. If every element has finite order (a torsion group), no finite number of robots is enough.*

Much of this was known. Salo and Törmä (*Group-walking automata*, 2015, and *Independent finite automata on Cayley graphs*, Natural Computing 2017) proved that in a torsion group every such team stays within a bounded distance of its start. Their second paper also contains, in substance, the proof that three robots are enough if some element has infinite order **[published]**. That a finite team exists exactly in this case was stated by [Gusev, Ivanov-Pogodaev and Kanel-Belov](https://arxiv.org/abs/1812.00716) **[published]**. For the grids $\mathbb Z^d$, $d \ge 2$, the number three was known, too (Emek and coauthors 2015 for $d = 2$ **[published]**; [Brandt, Portmann and Uitto](https://arxiv.org/abs/2005.12623)). What we add is that two robots are not enough if $G$ has no cyclic subgroup of finite index. We found no earlier proof of this for general groups.

*Why three.* Let $g$ have infinite order. Two robots on the line $y, yg, yg^2, \dots$ store a number as their distance. A third one helps them to calculate with it and to carry it to another line. This is a computer again, and it can be told to walk along all words, one after the other. If every element has finite order, there are no straight lines. A robot repeats a word $w$ sooner or later, some power of $w$ is 1, and so it walks in a circle. If the robots may flip coins, they can leave the circle. But then the team falls apart into clusters that never meet again (perhaps there is only one), and with probability 1 infinitely many places are never visited **[written here]** (same page).

## 8.3 How to check a proof about such a group

The groups of this book have rules that fit on one page. This makes the proofs easier to check than one might expect. There are three levels.

1. *Try it.* The script [check.py](../short-proof/check.py) tests the rules between the moves of the lamp group of Chapter 2 on random states of the lamps. Two others test, on small random examples, the rules of the score ([check_score.py](../short-proof/check_score.py)) and single steps of the two proofs ([check_numbers.py](../short-proof/check_numbers.py)). This proves nothing, but it finds mistakes quickly.
2. *Do it by hand.* An identity between tables is a finite check. An identity for infinitely many moves at once, such as "$p_j$ commutes with every $b_k$ if $j \ne k$", is checked once for each kind of position.
3. *Let a proof assistant do it.* The theorem that no unitary matrices imitate $2V$ is proved in **[Lean]**, with the definition of $2V$ and all steps ([page](../../research/brin-2v-trivial-maps-to-matrix-ideal-quotients.md)), and so is Theorem 2.5 on the lamp group ([paper and Lean, statement by statement](../short-proof/lean.md)). Then only the statement and the definitions have to be read by a person. (So far only AI agents have read them.)

There is something that a program cannot do in this way: *search* for finite models and conclude from failure that there are none. For each size there are only finitely many permutations to try. But the next size could work. Theorem 7.2 tells us what a proof needs instead: one finite system of equations with one inequality $w \ne 1$, and an argument that covers all sizes at once. Machines that learn meet the same wall: matrices of the least possible weight can answer the questions "is $xyz = 1$?" about every finite part of a group as well as we like if and only if the group is hyperlinear, however large the matrices may be **[written here]** ([page](../../research/matrix-scores-fit-a-group-iff-hyperlinear.md), [invitation](../new-branches/tables-that-matrices-cannot-learn.md)).

## 8.4 What no program can recognize

Suppose that somebody gives you generators and finitely many relations. Can the group be imitated?

**Theorem 8.3** **[written here]**. *No algorithm decides, for a finite presentation, whether its group is hyperlinear ([page](../../research/hyperlinear-recognition-undecidable.md)). And no algorithm lists exactly those finite presentations whose groups are not hyperlinear. The same holds for "sofic" ([page](../../research/sofic-recognition-finite-presentations-arithmetical-position.md)) and for "MF" ([page](../../research/mf-recognition-undecidable.md)).* For "sofic" and "MF" both halves are checked in **[Lean]**.

*Idea of the proof* ([all details, with a picture](../what-no-program-can-recognize.md)). By a classical method of Adian and Rabin one can build, from a word $w$ in a finitely presented group with unsolvable word problem (Novikov, Boone; [proof with a picture](../groups-that-run-programs.md)), a finite presentation of a group $G_w$ with this property: if $w = 1$, then $G_w$ is trivial, and if $w \ne 1$, then $G_w$ contains $2V$. (This needs that $2V$ has a finite presentation, a theorem of Brin, [proof](../rules-of-the-square.md).) In the first case the group can be imitated, in the second it cannot. An algorithm for our question would solve the word problem. An algorithm that lists exactly the presentations whose groups cannot be imitated would do it too. We could list all words $w \ne 1$: wait until the presentation of $G_w$ appears. The words with $w = 1$ can be listed anyway, and every word is in one of the two lists. $\square$

The second half may surprise, because every failure has a finite reason (Theorem 7.2). In this proof the reason is always the same one, taken from $2V$. What no program can see in every case is that the group really contains it, and that nothing in it has become 1.

How far from decidable is the question? "Can be imitated" has the form: *for every* finite piece and every error *there is* a model. For the piece and the error we must try all, one after the other. For each of them we search, and we never know whether a search without success will end. So two unlimited searches are nested. For MF groups this cannot be simplified:

**Theorem 8.4** **[written here]**, using a theorem from a [preprint of Shulman](https://arxiv.org/abs/2603.13564) ([page](../../research/mf-recognition-finite-presentations-is-pi2-complete.md)). *There is a program that turns every question "for all whole numbers $a$ there is a whole number $b$ such that $T(a, b)$", with a test $T$ that a program can do, into a finite presentation whose group is MF exactly if the answer is yes.*

For sofic and for hyperlinear groups we expect the same **[guess]**, because the question has the same form; it is open ([page](../../research/sofic-recognition-finite-presentations-is-pi2-complete.md), [page](../../research/hyperlinear-fp-recognition-is-pi2-complete.md)). It is known if infinitely many relations, listed by a program, are allowed **[written here]** (same pages).

**Shadows of a group.** The theorems above ask about all groups. Here is a question about one single group that no program can answer. Let $g_1, \dots, g_r$ generate a group, and choose for each $g_i$ an element $d_i$ of a finite group. Does the choice respect all products: if a product of the $g_i$ and their inverses is $1$, is the same product of the $d_i$ also $1$? For a *finitely presented* group (finitely many such rules imply all others) a program can check this: it tests these rules.

**Theorem (shadows that no program can compute)** **[written here]**. *$F_2 \times F_2$ has a subgroup $P$ with finitely many generators for which no program answers this question for all finite groups and all choices.*

The matrices $\begin{pmatrix}1&2\\0&1\end{pmatrix}$ and $\begin{pmatrix}1&0\\2&1\end{pmatrix}$ generate a copy of $F_2$ in $SL_2(\mathbb Z)$ **[published]** ([proof](../letters-and-rules.md)). So finitely many matrices in $SL_4(\mathbb Z)$ generate $P$. This answers questions of Rauzy ([Problem 19](https://arxiv.org/abs/2002.02541v2)) and of Dong and Rauzy ([Problem 6](https://arxiv.org/abs/2609.15378v1)). We found no earlier answer.

![Cards on a circle](pictures/finite-shadows.svg)

*Proof.* Number the programs $0, 1, 2, \dots$ Let $S$ be generated by $a, b, c$ with one rule for each program $i$ that stops: $c$ commutes with $b^{2^i} a\, b^{-2^i}$. A program can list these rules. So $S$ lies in a finitely presented group $W$, by Higman's theorem ([proof](../groups-that-run-programs.md)).

*The group.* Let $G = W \times L$, with $L$ free on $p, q$. In $G$ the elements $A = ap$, $B = bq$ and $c$ generate a copy of $S$ (look at the part in $W$). Let $G'$ be a second copy of $G$, and $F$ the free group on the generators of both. The *relators* are those of $G$ and $G'$, and $A(A')^{-1}$, $B(B')^{-1}$, $\delta = c(c')^{-1}$. Let $P$ consist of the pairs $(u, v)$ in $F \times F$ for which $uv^{-1} = 1$ follows from the relators. The pairs $(y, y)$, $y$ a generator of $F$, and $(r, 1)$, $r$ a relator, generate $P$. And $F_2$ contains a copy of $F$, because a subgroup of index $n$ in $F_2$ is free with $n + 1$ generators ([proof](../close-the-walk.md)). So $P$ lies in $F_2 \times F_2$.

*The choice.* Fix $j$. Put three cards at each of $2^{j+1}$ places on a circle. Let $\sigma$ turn the circle by one place, let $\tau$ swap two cards at place $0$, and let $\rho$ move the three cards at place $2^j$ around. Let $\alpha$ send $p, p'$ to $\tau$, $q, q'$ to $\sigma$, and $W, W'$ to $1$. Choose $\alpha(y)$ for $(y, y)$, $\rho$ for $(\delta, 1)$, and $1$ for the other $(r, 1)$. *This respects all products exactly if program $j$ never stops.* So answering our question would solve the halting problem.

*If program $j$ stops,* then $x = B^{2^j} A B^{-2^j}$ commutes with $c$, and $x'$ with $c'$. The relators for $A$ and $B$ give $x = x'$. So $x\delta x^{-1}\delta^{-1} = 1$ follows from the relators other than $\delta$. The pairs $(r, 1)$ of these relators go to $1$, so their conjugates and all products of them do, too. Hence $(x\delta x^{-1}\delta^{-1}, 1)$ must go to $1$. But $\alpha(x)$ swaps two cards at place $2^j$, and $\alpha(x)\rho\,\alpha(x)^{-1}\rho^{-1} = \rho^{-2} \ne 1$.

*If program $j$ never stops,* we build a group in which $\delta$ becomes $\rho$. Let $V$ be the commutative group of all moves that only turn the three cards around at some places. Let $V \rtimes G$ be the group of all products $vg$ with $v$ in $V$ and $g$ in $G$, calculated with the rule $gvg^{-1} = \alpha(g)\,v\,\alpha(g)^{-1}$ (a *semidirect product*). It contains $V \rtimes S$. There replace $c$ by $\rho c$, and keep $a$, $b$ and $V$. All rules stay true: $c$ moves no card and $V$ is commutative, so $\rho c$ acts on $V$ as $c$ does. And a program $i$ that stops swaps at place $2^i$ modulo $2^{j+1}$, never at $2^j$, so its swap commutes with $\rho$. This gives an automorphism $\theta$ of $V \rtimes S$.

Now glue $V \rtimes G$ to $V \rtimes G'$: identify each $h$ in $V \rtimes S$ with $\theta(h)'$. The result (an *amalgamated product*) contains both groups, by a theorem of Schreier **[published]** ([proof with a picture](../rooms-and-doors.md)). In it $V$ is normal, $A = A'$, $B = B'$ and $c = \rho c'$. So $\delta$ has become $\rho$, and the other relators have become $1$.

Let $\pi(u)$ be the value of the word $u$ in this group. For $(u, v)$ in $P$ the element $\pi(uv^{-1})$ lies in $V$, and we send $(u, v)$ to $\pi(uv^{-1})\,\alpha(v)$. These are the chosen values. Do they respect products? Let $(u_1, v_1)$ be another pair, and $z = \pi(u_1v_1^{-1})$. Conjugation by $\pi(u)$ and by $\alpha(u) = \alpha(v)$ is the same on $V$, and $V$ is commutative. So
$$ \pi(uu_1(vv_1)^{-1}) = \pi(u)\,z\,\pi(u)^{-1}\cdot\pi(uv^{-1}) = \pi(uv^{-1})\cdot\alpha(v)\,z\,\alpha(v)^{-1}. $$
Multiply by $\alpha(v)\alpha(v_1)$ on the right: the value of the product is the product of the values. $\square$

The theorem is about choices for given generators, not about the list of all finite quotients. More is in a [two-page note](../finite-shadows/shadows.pdf) and on the [page](../../research/f2xf2-subgroup-with-uncomputable-finite-quotients.md).

**Walls that calculate.** Any group with finitely many relations can hide in a jigsaw puzzle. A *brick* is a region of the square grid bounded by one closed path, and we have finitely many kinds of bricks. Which larger regions can be filled with them, if bricks may be moved but not turned? Conway and Lagarias (1990) **[published]** found a test. Walk once around a region, and write $u$ for a step to the right, $v$ for a step up, $u^{-1}$ and $v^{-1}$ for the steps back. Let $C$ be the group with the generators $u, v$ in which the words around all bricks are 1. If a region can be filled, the word around it is 1 in $C$.

![Five rows of bricks turn the word ststst into 1](pictures/walls.svg)

*How to read the picture.* The bumps on a horizontal side spell an element of a group, here of the six symmetries of a triangle, with two reflections $s, t$ and $r = st$. An orange brick multiplies: below it stand $x, y$ and above it $xy, 1$. A blue brick moves a 1 to the right, a grey one changes nothing. So each row is one step of a calculation, from the bottom up, and the wall can be filled because $ststst = 1$.

A *wall over* a word $w$ has $w$ on its bottom side, followed by as many 1s as one likes, and only 1s on its top side. Its left and right sides are equal.

**Theorem (walls)** **[written here]** ([page](../../research/walls-of-jigsaw-bricks-compute-in-any-group.md)). *For every group $Q$ with finitely many generators and relations there are finitely many kinds of bricks and a finite set of generators of $Q$ such that $Q$ is a subgroup of $C$, and for every word $w$ in these generators: if $w = 1$ in $Q$, then every wall over $w$ that is wide and high enough can be filled; if $w \ne 1$, no wall over $w$ can be filled.*

Now choose $Q$. If its word problem is unsolvable, no program can decide from $w$ whether some wall over $w$ can be filled. (For one single wall a program can try everything.) If $Q$ is $2V$ and $w \ne 1$, then no wall over $w$ can be filled, and the group $C$ sees it. But every homomorphism from $C$ to a group that can be imitated by permutations, or by matrices with small average error, sends the word around the wall to 1, because $2V$ is simple and not hyperlinear. So no test with such a group explains why the wall cannot be built.

## 8.5 One group for many

A group in which one can compute can also serve as a computer for other groups. We begin with a classical theorem on groups that contain others. It needs no computer.

**Theorem (Higman, B. H. Neumann and Hanna Neumann 1949)** **[published]**. *Every countable group $G$ is contained in a group with two generators.*

![A building with two moves](pictures/two-moves.svg)

*Proof* (with the method of B. H. and Hanna Neumann, 1959, told with permutations; we have not opened the papers of 1949 and 1959, and take from later papers whose method it is). Think of a building with a floor for each whole number, also for the negative ones, and on each floor a room for each whole number. In each room stands a copy of $G$. Write $G$ as an endless list $g_1, g_2, g_3, \dots$, with repetitions if necessary. There are two moves. The move $t$ is the lift: everything goes up one floor. The move $s$ depends on the floor. On floor 0 everything goes one room to the right. On floor $2n - 1$, for $n = 1, 2, 3, \dots$, each $x$ in the rooms $0, 1, 2, \dots$ becomes $g_nx$. Everything else stays where it is. Both moves can be undone. In a product the move on the right comes first.

*One room.* On a single floor let $r$ be the step to the right, and let $u$ multiply by $g$ in the rooms $0, 1, 2, \dots$ Then $ru^{-1}r^{-1}$ multiplies by $g^{-1}$ in the rooms $1, 2, 3, \dots$ So $u\,ru^{-1}r^{-1}$ multiplies by $g$ in room 0 and does nothing else.

*One floor.* The move $s_n = t^{-(2n-1)}\,s\,t^{2n-1}$ does on floor $k$ what $s$ does on floor $k + 2n - 1$. Let $c_n = s_n\,s\,s_n^{-1}s^{-1}$. On a floor where $s_n$ or $s$ does nothing, $c_n$ does nothing. Now $s$ does something only on the floors $0, 1, 3, 5, \dots$ If both do something on floor $k$, then $k$ and $k + 2n - 1$ are in this list. The second number is at least 1, so it is odd. So $k$ is even, and $k = 0$. On floor 0 the move $s$ is the step $r$, and $s_n$ multiplies by $g_n$ in the rooms $0, 1, 2, \dots$ So $c_n$ multiplies by $g_n$ in room 0 of floor 0 and does nothing else.

The multiplications by elements of $G$ in this one room form a copy of $G$, and each of them is some $c_n$, a product of $s$, $t$ and their inverses. $\square$

The word for $g_n$ has only $8n$ letters. One generator is not enough, since it gives only cyclic groups, and their subgroups are cyclic. An uncountable group does not fit, since with two letters one can write only countably many words. Exercise 8.7 asks which good properties of $G$ survive, and this [page](../two-moves.md) has the answers and more.

Can the large group be simple, and given by finitely many relations?

**Theorem 8.5 (OpenAI, September 2026; conjectured by Boone and Higman in 1973)** **[preprint]**. *Every group with finitely many generators and a solvable word problem is contained in a simple group with a finite presentation.* ([page](../../research/boone-higman-conjecture.md))

Being simple makes the word problem easy to understand: if $w \ne 1$, then adding the relation $w = 1$ kills the whole group. So one searches at the same time for a proof of $w = 1$ and for a proof that $w = 1$ would kill the group. One of the two searches ends. The theorem says that every solvable word problem can be explained in this way.

Can one simple group contain a whole class of groups?

**Theorem 8.6 (the list principle)** **[written here]**, from Theorem 8.5 and an idea of Boone and Rogers ([page](../../research/one-simple-host-iff-contained-in-a-decidable-list.md)). *A class of groups with finitely many generators fits into one simple group with a finite presentation if and only if all groups of the class occur in one list for which a single algorithm solves the word problems.*

| Class | One simple group for all? |
|---|---|
| [hyperbolic groups](../thin-triangles.md) | yes **[written here]**, from Theorem 8.5 ([page](../../research/all-hyperbolic-groups-lie-in-one-fp-simple-group.md)) |
| groups of matrices with finitely many generators, over all fields | yes **[written here]**, from Theorem 8.5 ([note](../new-branches/one-group-for-a-whole-class.md)) |
| residually finite, solvable groups with a finite presentation | no: their word problems can be as hard as one likes (theorem of Kharlampovich, Myasnikov and Sapir) **[published]**; the linked page has a proof of our own **[written here]** ([page](../../research/kms-arbitrarily-hard-fp-rf-groups.md)) |
| groups with finitely many generators whose word problem can be solved in polynomial time | no **[written here]** ([page](../../research/no-decidable-group-hosts-all-polytime-groups.md)) |
| groups with a finite presentation in which every word of length $n$ that equals 1 follows from at most $Kn^2$ uses of the relations, for some $K$ | no **[written here]**, given a construction in a [preprint of Wagner](https://arxiv.org/abs/2509.17841) ([page](../../research/no-markov-property-is-decidable-at-quadratic-dehn-function.md)) |

The class in the last row is the next one after the hyperbolic groups: if the number of uses that suffices grows more slowly than $n^2$, the group is hyperbolic **[published]** ([proof](../nothing-between-n-and-n-squared.md), [references](../thin-triangles.md)). The "no" is surprising at first. *It is not the groups that are difficult.* For each single group of that class the word problem is in NP. But no single algorithm solves the word problem for all finite presentations of such groups; in particular $K$ cannot be computed from the presentation. More is true, given an effective form of [Olshanskii's theorem](https://arxiv.org/abs/1710.00550) on such numbers of uses: let $K(N)$ be the largest $K$ that is needed for the presentations of length at most $N$ in the class. Then $K(N)$ finally outgrows every function that a program could compute, even a program that is told which programs halt **[written here]** ([page](../../research/quadratic-dehn-recognition-is-sigma2-complete.md)). So by Exercise 8.6 there is no common simple group. If fewer than about $n^2$ uses are always enough, the group is hyperbolic, and all is well (Gromov) **[published]**. So, given the same construction, there is a wall exactly at the exponent 2.

*One missing bit is enough.* The row on polynomial time is as surprising. For every program there is a solvable group with a finite presentation in which one central generator is trivial exactly if the program halts. Its word problem can be solved in time $O(n^d)$, with the same $d$ for all programs. (These groups are built from machines, in the way of Kharlampovich, Myasnikov and Sapir.) So each of these groups is easy, for those who know one bit about it. But a group with a solvable word problem that contained all of them would know all these bits, and it would solve the halting problem **[written here]** ([page](../../research/no-decidable-group-hosts-all-polytime-groups.md)). For residually finite groups with a finite presentation and a word problem in polynomial time the question is open.

The simple groups that the known proof of Theorem 8.5 produces contain $2V$ ([note](../new-branches/one-group-for-a-whole-class.md)). So they cannot be imitated by unitary matrices, and they could never have shown that all hyperbolic groups are sofic. In fact not all are, by [Sandhu and Thom](https://arxiv.org/abs/2610.24836) **[preprint]**. Whether all hyperbolic groups are hyperlinear is open.

## 8.6 Experiments that are worth doing

- *A calculator for $2V$.* Write the multiplication of tables, with a picture of the square after each step. With it, look at the words that make $2^k$ copies of a move (Chapter 3).
- *Models that nearly work.* Take the relations of $2V$ or of the group in the example of 7.1, choose a size, and improve permutations or unitary matrices step by step until the relations hold as well as possible. Plot the error of the relations against the distance of the generators from 1 (for the group of 7.1: of $bab^{-1}a\,ba^{-1}b^{-1}a^{-1}$ from 1). For $2V$ there is a law: if the error is small, all generators are near 1 **[Lean]**. The distance is even at most a constant times the error **[written here]** ([page](../../research/brin-2v-tracial-collapse.md)). How large is the constant in practice?
- *Random groups.* Take two or three generators and many random relations of the same length, and let a program look for finite quotients. When do they disappear? The programme page [What does the typical group do?](../new-branches/typical-groups.md) says what is known and what is open.

An experiment of this kind proves nothing about infinite groups by itself. Its use is to find a pattern, a word, or an equation, that one can then prove.

## Exercises

**8.1.** Let $g$ be the move in the picture. Compute the table of $g^2$. Show that $g$ has infinite order.

**8.2.** Write the baker's move as a table. Compute the table of its square, and of its inverse.

**8.3.** Show that a word of length $n$ in the generators of $2V$, if it is not 1, moves some point that can be described by a number of digits proportional to $n$, followed by zeros or by any other digits.

**8.4.** Let $G$ be a simple group with a finite presentation. Write the algorithm for its word problem in detail. Where does it use that $G$ is simple?

**8.5.** Show that a residually finite group with a finite presentation has a solvable word problem.

**8.6.** Suppose that one simple group with a finite presentation contains all groups of a class $\mathcal C$, and that each group of $\mathcal C$ is given by a finite presentation. Give a single algorithm for all word problems of the class. Its input is a presentation and a word, but not the embedding.

**8.7.** Let $H$ be the group generated by the moves $s$ and $t$ of Section 8.5. Show that $H$ is solvable if $G$ is, that $H$ has no elements of finite order except 1 if $G$ has none, and that $H$ is sofic if $G$ is.

*Hints.* 8.1: $g^2$ has four rows; look at the first one. 8.2: $(0\dots, \dots) \to (\dots, 0\dots)$ and the same with 1. 8.3: count how many digits each letter reads. This gives a row in which the two beginnings change. If one beginning continues the other, choose one more digit, different from the next digit of the longer one. 8.5: list all finite quotients, and at the same time all consequences of the relations. 8.6: search for elements of the big group that satisfy the relations and for which $w$ is not 1. 8.7: forget first the floors, then the rooms. What is left only multiplies, in each room by an element of $G$, so it lies in a product of copies of $G$. For the last part use Theorem 1.2.

## What we do not know

- **Is $2V$ already a host?** Does $2V$, or one of its relatives with more strings, contain all hyperbolic groups?
- **Nonpositive curvature.** Do the groups that act nicely on spaces of nonpositive curvature fit into one simple group? One would have to put them in one list with a single algorithm. To compute $K$ from the presentation would give a single algorithm, but not yet a list. What is a finite certificate for nonpositive curvature? ([programme page](../new-branches/the-wall-at-exponent-two.md))
- **The level of "sofic" and "hyperlinear".** Prove Theorem 8.4 for these kinds, or show that it is false.
- **The smallest certificate.** What is the shortest list of equations between moves of $2V$ that unitary matrices can satisfy with small error only if all of them are near 1? We have a list of 227 equations between 185 moves of order 2, where the moves in one equation must also commute **[written here]** ([page](../../research/linear-system-of-232-equations-separates-quantum-models.md)).
