# Chapter 2. Why imitation fails

*The question of this chapter: what stops a finite system from imitating every group? For exact imitation the answer takes three lines. For imitation with small errors it takes a game.*

The marks **[published]**, **[preprint]**, **[written here]**, **[Lean]** and **[guess]** are explained in the [preface](README.md).

## 2.1 A part as large as the whole

A finite set is never as large as a proper part of itself. A finite-dimensional space is never as large as a proper subspace. Infinite systems do not know this rule: the even numbers are a proper part of the whole numbers and a perfect copy of them.

This difference alone proves nothing about groups. Take the group with two generators $a, t$ and the single rule $tat^{-1} = a^2$. Conjugation by $t$ turns the powers of $a$ into the *even* powers of $a$, a proper part that is a perfect copy. Still this group has very good finite pictures. In each of them the even powers of $a$ and all powers of $a$ must have the same number of elements, so they coincide, and nothing is wrong with that: $a$ simply has odd order there.

So the finite picture does not break. It is *forced to say something*: that two collections of moves are equal. To get a contradiction one needs a group in which such an equality is absurd. The next section builds one.

## 2.2 Lamps and rooms

There are infinitely many lamps, in two halves, left and right. Each half is divided into rooms $0, 1, 2, \dots$, and every room is a small copy of a whole half, so it is again divided into rooms, and so on without end. A *state* says which lamps are lit (finitely many) and carries a sign, $+$ or $-$. The moves are of these kinds.

- *Rearranging.* Lamps are carried to other places. Lit lamps stay lit.
- *The sign move* $c$. It flips the sign, always.
- *Sign checks.* The check of a region flips the sign if the number of lit lamps in the region is odd.
- *The switch* $x$. It turns one special lamp in room 0 of the right half on or off.

We write $gk$ for "first $k$, then $g$". Let $w$ be the sign check of room 0 of the right half. The switch changes the number of lit lamps in that room by one. So doing $x$ and then $w$ gives the same lamps as doing $w$ and then $x$, but the opposite sign:

$$ w\,x = c\,x\,w . $$

Now choose a certain finite list of basic moves of the left half and call everything made from them a *program*. Let $A$ be the group of programs. Three properties matter.

1. The sign check $z$ of the whole left half is a program.
2. One move $\sigma$ exchanges the two halves.
3. For each $j$ one move $p_j$ squeezes the whole right half into its room $j$, and spreads the left half over the left half and all other rooms.

So the programs can be run *inside* room $j$: first undo $p_j$, exchange the halves, run the program, and go back. They can also be run *outside* room $j$, that is, on everything except room $j$: undo $p_j$, run the program, redo $p_j$. Call these two groups of moves $\mathrm{In}(j)$ and $\mathrm{Out}(j)$. In symbols, with $A' = \sigma A \sigma^{-1}$,

$$ \mathrm{In}(j) = p_j A' p_j^{-1}, \qquad \mathrm{Out}(j) = p_j A\, p_j^{-1}. $$

The list of basic moves is chosen so that a program run in a single small room is again a program. Now look at everything outside room $j$ as if it were the left half. Then room $i$, for $i \ne j$, is only a small room inside room 0 of this left half. So a program run in room $i$ is again a program there: $\mathrm{In}(i)$ is part of $\mathrm{Out}(j)$ whenever $i \ne j$.

![Four collections of moves](pictures/four-collections.svg)

## 2.3 The exact case

**Theorem 2.1.** *Let $G$ be a group with a subgroup $A$ and elements $\sigma, p_0, p_1, p_2$. Put $A' = \sigma A\sigma^{-1}$ and suppose that $p_iA'p_i^{-1} \subseteq p_jAp_j^{-1}$ for $(i,j) = (0,2), (1,2), (1,0)$. Let $\pi$ be a homomorphism from $G$ to a finite group, or to the invertible $d \times d$ matrices over a field. If $y$ in $G$ commutes with every element of $p_0Ap_0^{-1}$, then $\pi(y)$ commutes with every element of $\pi(p_0A'p_0^{-1})$.*

*Proof.* For matrices, let the *reach* of a collection of moves be the space of all matrices that one gets from its images by adding and stretching. All four reaches

$$ \mathrm{In}(0) \subseteq \mathrm{Out}(2) \supseteq \mathrm{In}(1) \subseteq \mathrm{Out}(0) $$

have the same dimension, because the four groups are conjugate in $G$. A subspace of the same finite dimension is the whole space. So all four reaches are equal, the first and the last too. The image of $y$ commutes with the last, hence with the first. For finite groups read "image" for "reach" and "number of elements" for "dimension". $\square$

**Corollary 2.2.** *In the lamp group, every homomorphism to a finite group or to matrices of finite size sends the sign move $c$ to the identity.*

*Proof.* The switch $x$ commutes with $\mathrm{Out}(0)$: moves outside room 0 neither carry nor count its lamp. The check $w$ lies in $\mathrm{In}(0)$: it is the check of a whole half, run inside room 0. By the theorem the images of $w$ and $x$ commute. Since $wx = cxw$, the image of $c$ is the identity. $\square$

This is the three-line proof. It is complete once the finite list of basic moves is found, and that is Lemma 2 of the [short paper](../short-proof/lamps.pdf). A [three-page story in pictures](../short-proof/story.pdf) tells the same argument for a reader of 16.

*Where does the infinite group itself escape?* In the group, $\mathrm{In}(0)$ is a proper part of $\mathrm{Out}(2)$ and also conjugate to it. That is no more strange than the even numbers.

## 2.4 What small errors change

Imitation, in the sense of this book, allows small errors. For finitely many moves $g, k$ the matrix of $gk$ need only be close to the product of the matrices. Then dimensions are of no use: two matrices equal to the identity generate a space of dimension 1, and after a tiny change they can generate all matrices, a space of dimension $d^2$.

The gap is real. Thompson's group $V$ is infinite, simple and finitely generated, so by a classical theorem of Malcev **[published]** its only homomorphism to matrices of finite size over a field is the trivial one. Yet permutations of finite sets imitate it as well as one likes **[preprint]** ([page](../../research/thompson-v-is-sofic.md)). *Having no exact finite pictures is common. Having no approximate ones is a much stronger property.*

Two further ideas carry the proof over to small errors. In what follows a matrix $u$ of size $d$ is measured by $|u|$, where $|u|^2$ is the sum of the squares of the absolute values of its entries, divided by $d$. All moves are given by *unitary* matrices, which keep lengths.

## 2.5 First idea: one price for all rooms

In the lamp group the program "do $s$ in *every* room" is a single move. It has a fixed price. All the single rooms share it. We may assume that the basic moves satisfy $s^2 = 1$. In the lemma $r_1, \dots, r_{N-1}$ are $s$ in the single rooms $0, \dots, N-2$, the last one is $s$ in all remaining rooms, and $R$ is $s$ in every room.

**Lemma 2.3 (one budget).** *Let $r_1, \dots, r_N$ be commuting unitary matrices with $r_j^2 = 1$, and let $R = r_1r_2\cdots r_N$. For a vector $v$ of length $|v|$ let $v_j$ be its part on which $r_j$ acts as $-1$ and all other $r_i$ act as $+1$. Then*

$$ |v_1|^2 + \dots + |v_N|^2 \le \tfrac14\,|v - Rv|^2 . $$

*Proof.* The parts of $v$ that belong to different patterns of signs are perpendicular. On the pattern of $v_j$ the product $R$ acts as $-1$, so $v - Rv$ contains the part $2v_j$. Add the squares, by Pythagoras. $\square$

![One budget shared by all rooms](pictures/one-budget.svg)

The lemma speaks about the part $v_j$ that only copy number $j$ disturbs. (Two copies that both act as $-1$ hide each other in $R$.) So first average $v$ over the other copies, which hardly moves a vector that is calm. What is left of it is disturbed by copy $j$ alone, and on average by a factor $\sqrt N$ less than $R$ disturbs $v$. *With many rooms, the average copy is almost free.* The number $N$ of rooms is fixed first and the errors of the imitation go to zero afterwards. This order is what makes the lemma safe to use: for a fixed $N$ the matrices almost commute as well as we like.

## 2.6 Second idea: a fair game

In the exact proof "same dimension" said that neither of two collections is larger. The replacement is a game between two players, one for each half.

Each player brings a *list* of matrices that the programs hardly disturb. Your score lies between 0 and 1. It says how *badly* products $uv$, with $u$ from the opponent's list and $v$ from yours, can be guessed from $u$ alone: the mistakes of the best linear rule, plus the size of the rule. A low score is good for you. It means that your list is cut into finer pieces than the opponent's. If the players exchange their lists, the score $s$ becomes $1 - s$. So the game is fair.

As in rock, paper, scissors, each of a few given lists may be beatable. But one may mix them, and a mixture of lists is again a list.

**Theorem 2.4 (you need not lose).** *Let $K$ be a non-empty, closed, bounded and convex set in a space of finite dimension, and let $f(X, D)$ be a continuous function of two points of $K$ with $f(D, X) = -f(X, D)$ that is concave in $D$. Then some $X$ in $K$ satisfies $f(X, D) \le 0$ for all $D$ in $K$.*

*Proof.* By the exchange rule $f$ is convex in $X$. So the minimax theorem applies (von Neumann 1928; in this generality Sion 1958) **[published]**: the smallest value over $X$ of $\max_D f(X, D)$ equals the largest value over $D$ of $\min_X f(X, D)$. Call it $v$. By the exchange rule the second number is $-v$. So $v = 0$. $\square$

Here $f$ is the score minus $\tfrac12$, and $K$ is the set of all lists of one player in a suitable form. *This is the only place where the proof uses that the matrices have finite size.* For infinite systems the game can look like "name the larger number", in which nobody has a safe way to play (Exercise 2.4). Chapter 7 makes a subject out of this: a *law of finiteness* is a statement of this kind, true for matrices of every size and false in some infinite system.

## 2.7 The end of the proof

Suppose that the lamp group could be imitated. After passing to a part of the matrices one may assume that $c$ is given by $-1$. So $w$ and $x$ almost anticommute, which is easy to arrange for two matrices. Then:

1. You play a mixture $Y$ of copies of a safe list $X$, one copy in each of the rooms $1, \dots, n$ of the right half. The opponent plays products of your own matrices, some of them with the switch $x$ hidden inside: $Y$, $YxY$ and $YYY$.
2. Leave out one room $i$. A list is legal if the programs disturb it by at most a fixed small amount $\alpha$. What the opponent has left lives outside room $i$. Seen from room $i$ it lies in the other half, and the first idea brings its disturbance back below $\alpha$. So it is a legal opponent for the copy of $X$ in room $i$ and does not beat it. With many rooms, leaving one out changes little. So the opponent beats you by at most a small amount $\varepsilon_n$ that goes to 0 as $n$ grows.
3. If you were told the front factor of a product, you could take it off, guess, and put it back. The best rule is not told, and it costs hardly more. So it must do almost exactly that: take the front factor off, guess, put it back.
4. The best rule for $Y$ itself answers with products of your matrices, without $x$. By step 3, after a front factor that contains $x$, these answers almost agree with products that contain $x$ exactly once. Let $w$ act on the answers only. The first kind hardly changes, and the second kind changes its sign. So the two can agree only if, suitably weighted, both are almost zero. The best rule is very small.
5. The products $YYY$ show that so small a rule cannot guess well: a certain sum would have to be at least $\tfrac1{16}$ and at the same time almost 0. This is the contradiction.

**Theorem 2.5** **[written here]**. *There is a group with two generators that is not sofic, not hyperlinear and not MF.*

The lamp group itself is countable, and every countable group lies inside a group with two generators (Higman, Neumann and Neumann 1949) **[published]**. Whoever imitates a group also imitates every group inside it.

The five steps with all estimates take five pages: [paper](../short-proof/lamps.pdf), [exact statement](../../research/lamp-rooms-group-has-no-matrix-imitation.md), [report of the AI agent that derived the proof again](../short-proof/referee-report.md). No human expert has checked it.

**The same ideas, checked by a computer.** Brin's group $2V$ also has rooms and a mirror. There $N$ copies are not one move, but they cost only about $\log N$ letters, and that is enough.

**Theorem 2.6** **[Lean]**. *Every homomorphism from $2V$ to a group of unitary matrices of finite sizes with errors, for any reasonable meaning of "small error", is trivial. In particular $2V$ is not sofic, not hyperlinear and not MF.*

The exact statement, with "small error" replaced by an arbitrary ideal, is on this [page](../../research/brin-2v-trivial-maps-to-matrix-ideal-quotients.md). So for this group no trust in a long text is needed: the proof is in the folder [TwoTapes](../../GroupApproximation/TwoTapes/Main.lean). Chapter 3 explains what $2V$ and the lamp group have in common.

*Others were first.* The first group that is not sofic is due to OpenAI, August 2026 ([page](../../research/openai-leavitt-unit-nonsofic.md)). A second proof, written here with a criterion of OpenAI and theorems of Kun and Thom, is checked in Lean ([page](../../research/universal-leavitt-el4-nonsofic.md)) **[Lean]**. The first groups that are not hyperlinear are due to Liu and to [Alekseev, Liu and Thom](https://arxiv.org/abs/2609.37761), September 2026 **[preprint]** ([page](../../research/non-hyperlinear-group.md)). Those proofs go by other ideas. Groups with all three properties at once are due to Fournier-Facio, in an appendix to [Sauer and Schesler](https://arxiv.org/abs/2610.09524), October 2026 **[preprint]**: Brin's groups $nV$ for large $n$. The [overview](../ga-overview.md) says who proved what.

## 2.8 Why the same proof does not kill everything

A proof of this kind must fail for groups that *can* be imitated. It is a good habit to ask where.

| Group | What is missing |
|---|---|
| Lamps along a line, with the shift | No rooms. A long circle of lamps is a good imitation |
| Groups in which every move is seen in some finite quotient | By Theorem 2.1 they cannot contain such moves with $c \ne 1$ |
| Amenable groups | Every set of positions has a share between 0 and 1 that the moves do not change. Everything has share 1, and shares of separate sets add up. Infinitely many separate rooms, all with the share of a half, force this share to be 0, and then everything has share 0 |
| Thompson's group $V$ | It has rooms and a mirror. But $N$ copies cost at least $N$ letters, so Lemma 2.3 gives nothing **[written here]**. See [Chapter 3](03-paradox-and-cheap-copying.md) |
| The lamp group acting on its own infinite Hilbert space | Everything works except Theorem 2.4 |

The first three rows and the last are explained in the remarks of the [paper](../short-proof/lamps.pdf).

## 2.9 How large must a liar be?

Without errors, matrices of any finite size say that the sign move $c$ of the lamp group is the identity (Corollary 2.2). With small errors they could try to lie. A *liar* of size $d$ with error $\varepsilon$ consists of unitary $d \times d$ matrices $\hat g$ with $\hat c = -1$ such that $\hat g \hat k$ and $\widehat{gk}$ differ by at most $\varepsilon$, on average over the coordinates, for all pairs from a fixed finite list. The contradiction is still there. It is only spread so thinly over the $d$ coordinates that no single product shows it. How large must $d$ be?

**Theorem 2.7 (a liar is huge)** **[written here]** ([page](../../research/rooms-force-exponentially-large-imitations.md), [proof in five pages](../short-proof/size.pdf)). *For the lamp group there are a finite list of pairs and a number $\kappa > 0$ such that every liar with error $\varepsilon > 0$ has size at least $e^{\kappa/\varepsilon^2 - 1}$.*

![The list no longer fits](pictures/liar.svg)

*Idea of the proof.* Take a list of matrices that the programs hardly change, at first only the matrix 1. Its total squared length is 1. One lap turns it into a new list that the programs again hardly change. In the new list no direction in the space of matrices holds more than half as much as the fullest direction did before. Two matrices $w$ and $x$ from another room do the cutting: $w$ splits the list into two perpendicular parts, and this works because $wx$ is close to $-xw$, which is the lie. Each lap costs a little length. But $d \times d$ matrices have only $d^2$ directions. After about $2\log_2 d$ laps there is no room for the list, unless the laps have used it up before. So the laps must cost a lot in total: the number of laps times the cost of one lap is at least a constant.

Why is the cost of one lap $\varepsilon^2$ and not $\varepsilon$? By Pythagoras. If a vector of length 1 is at distance $\varepsilon$ from a plane, then its shadow on the plane has squared length $1 - \varepsilon^2$. $\square$

**A cheap liar.** That $\hat c = 1$ without errors is not enough for such a theorem. Take the group of Section 2.1, with the rule $tat^{-1} = a^2$, and add a move $x$ and a central move $c$ with $axa^{-1} = cx$ and $x^2 = c^2 = 1$. Without errors $\hat c = 1$ again: the matrices that commute with $\hat a^2$ and those that commute with $\hat a$ form spaces of the same dimension, one inside the other, and $\hat x$ is in the larger one. But here a liar needs only a size of about $1/\varepsilon$ (Exercise 2.6). This group does not have many rooms that share one fixed price, so nothing makes the lie expensive.

So the least size of a liar measures how strongly a group resists.

| Group | Size of a liar with error $\varepsilon$ |
|---|---|
| the group with $tat^{-1} = a^2$ above | about $1/\varepsilon$: a constant times this is enough, and a smaller constant times this is needed (Exercises 2.6 and 2.9) |
| the lamp group, by the short proof | at least $e^{\kappa/\varepsilon^2 - 1}$ |
| the lamp group, by Theorem 2.5 and its proof | for small $\varepsilon$ no size is enough |
| Brin's group $2V$, for a similar kind of lie | at least $e^{\kappa/\varepsilon^2}$ ([page](../../research/two-tapes-exponential-hs-profile.md)) **[written here]**; by Theorem 2.6 no size is enough for small $\varepsilon$ |

An exponential of about $1/\varepsilon^2$ does occur in nature. [Douglas and Mghirbi](https://arxiv.org/abs/2610.04271) have an amenable group, so one that can be imitated, in which chosen elements stay visible only at sizes of at least about $e^{1/\varepsilon^2}$, up to logarithms in the exponent. Permutations of nearly that size are enough **[preprint]**. Before that, [Slofstra](https://arxiv.org/abs/1806.05267) had a finitely presented group with the bound $e^{C/\varepsilon^\alpha}$ for every $\alpha < 1/2$ **[preprint]**.

## Exercises

**2.1.** Let $u, v$ be $d \times d$ matrices with $uv = 1$. Show that $vu = 1$. Find two infinite matrices for which this fails. Which step of your proof used the finite size?

**2.2.** In every finite quotient of the group $\langle a, t \mid tat^{-1} = a^2\rangle$ the element $a$ has odd order. Prove it. For every odd $n$ find a finite quotient in which $a$ has order $n$.

**2.3.** Show that the constant in Lemma 2.3 cannot be improved: let $r_j$ be the $N \times N$ diagonal matrix with $-1$ at place $j$ and $1$ elsewhere, and find all vectors $v$ with equality.

**2.4.** Two players each name a whole number, and the larger one wins. Show that no way of playing is safe: for every probability distribution $p$ on the whole numbers there is a number that beats $p$ with probability more than $\tfrac12$. Where does the proof of Theorem 2.4 break?

**2.5.** Put lamps on a circle of $n$ places. Let $x$ switch lamp 0, let $w$ flip the sign if lamp 0 is lit, and let $h$ turn the circle by one step. Show that these moves form a finite group in which $wx = cxw$ with $c \ne 1$. Which words in $x, w, h$ of length less than $n/2$ are trivial here but not for lamps along an infinite line?

**2.6.** Let $d$ be even and $\omega = e^{2\pi i/d}$. Put $\hat a e_k = \omega^k e_k$, $\hat x e_k = e_{k+d/2}$, $\hat t e_{2k} = e_k$ and $\hat t e_{2k+1} = e_{k+d/2}$ for $0 \le k < d/2$, with numbers modulo $d$. Show that $\hat a \hat x \hat a^{-1} = -\hat x$ holds exactly and that $\hat t \hat a \hat t^{-1}$ differs from $\hat a^2$ by at most $2\pi/d$.

**2.7.** Suppose that a lap cost a constant times $\varepsilon$ and not $\varepsilon^2$. Which bound for $d$ would the picture give?

**2.8.** Without errors nothing is lost. How many laps are then possible for matrices of size $d$, and why does this prove Corollary 2.2 once more?

**2.9.** Show that the liar of Exercise 2.6 has nearly the least size: in this group a liar with error $\varepsilon$ has size at least a constant times $1/\varepsilon$.

*Hints.* 2.1: compare ranks; a shift. 2.2: $a$ and $a^2$ have the same order; let $t$ act on $\mathbb Z/n$ by doubling. 2.3: all of them. 2.4: choose $m$ with $p(X \ge m) < \tfrac12$. The distributions form a set in a space of infinite dimension, and this set is not compact, so the minimax theorem does not apply. 2.5: none. 2.6: look at $e_k$ and $e_{k+d/2}$ separately; for $\hat t \hat a \hat t^{-1}$ only the vectors $e_k$ with $k \ge d/2$ show an error. 2.7: $e^{\kappa/\varepsilon}$, up to a constant factor. 2.8: after $m$ laps the list has length 1 and no direction holds more than $2^{-m}$, so $2^m \le d^2$; but laps can always be repeated. 2.9: give each eigenvalue of $\hat a$ the weight $1/d$, and measure how far weights have to be carried along the circle, in the mean square. The eigenvalues are nearly the same as their squares and nearly the same as their opposites (for unitary matrices this follows from the Hoffman–Wielandt inequality). Replace each point by its two square roots, each with half the weight. This halves all distances, and the uniform distribution stays as it is. So the distance $D$ of the weights to the uniform distribution satisfies $D \le C\varepsilon + D/2$, hence $D \le 2C\varepsilon$. But $d$ points with equal weights are at least about $1/d$ away from it. (The finite list of pairs must contain those that occur in the two rules.)

## What we do not know

- **A small test.** By a general argument (first remark of the paper) finitely many products and one fixed error already show that the lamp group cannot be imitated. Nobody has written down such a list with a good error. An explicit short list would be a test that finite quantum systems fail and infinite ones pass.
- **A winner without a game.** It would be simpler to name the safe list directly, for example the list with the largest entropy. This fails because entropy is not continuous uniformly in the matrix size, so small errors can change it a lot. Is there a bounded quantity that grows when lists are multiplied, and whose maximum is safe? (More failed shortcuts are in the [attempts table](../short-proof/README.md).)
- **One idea or many?** As far as we can see, every known proof that a group cannot be imitated uses cheap copying, or a strong form of rigidity, or (for permutations) counting dimensions over a finite field ([page](../new-branches/only-two-reasons.md)). Is there a fourth reason?
- **Patient liars.** Is there a group with rooms, as in the theorem, in which there are liars for every $\varepsilon > 0$? The lamp group is not one: there no liar has a very small error.
