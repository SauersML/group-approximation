# Chapter 1. What it means to imitate

*The question of this chapter: what is a finite imitation of an infinite group, and what was it good for?*

The marks **[published]**, **[preprint]**, **[written here]**, **[Lean]** and **[guess]** are explained in the [preface](README.md).

## 1.1 The idea

Take the whole numbers with the move "one step to the right". No finite system has a move that goes on for ever without coming back. But a long circle does well for a long time.

![A long circle imitates the whole numbers](pictures/line-and-circle.svg)

On a circle of $n$ points, let the number $k$ act as $k$ steps. Every sum is respected exactly. For $0 < k < n$ no point comes back to itself after $k$ steps. So as long as we ask about finitely many numbers, a circle that is large enough gives no wrong answer.

For most groups no exact finite copy exists, not even for finitely many moves. So we allow small errors. An imitation should be *right about any finitely many moves, up to an error as small as we like, and it should not confuse any of these moves with "do nothing"*.

**Definition 1.1.** Fix a family of groups, each with a distance $d$ that does not change if both elements are multiplied by the same element, on the left or on the right. A countable group $G$ *can be imitated* by the family if every $g \ne 1$ in $G$ has a number $\delta_g > 0$ such that for every finite set $F \subset G$ and every $\varepsilon > 0$ there are a member $K$ of the family and a map $\varphi : G \to K$ with

- $d(\varphi(gh), \varphi(g)\varphi(h)) \le \varepsilon$ for all $g, h$ in $F$ (products are nearly right), and
- $d(\varphi(g), 1) \ge \delta_g$ for all $g \ne 1$ in $F$ (nothing is lost).

## 1.2 Five families

| Name | Members of the family | Distance of $u$ and $v$ |
|---|---|---|
| **sofic** | all permutations of $n$ points | the share of points that $u$ and $v$ send to different places |
| **hyperlinear** | unitary $n \times n$ matrices | $\lvert u-v\rvert$, where $\lvert m\rvert^2$ is the sum of the squares of the absolute values of the entries of $m$, divided by $n$ |
| **MF** | unitary $n \times n$ matrices | the largest factor by which $u - v$ stretches a vector |
| **linear sofic** over a field | invertible $n \times n$ matrices over the field | the rank of $u - v$, divided by $n$ |
| **weakly sofic** | all finite groups | any distance as in the definition |

In the first two rows an error may be large in a few places if it is small on average. In the third row it must be small everywhere. The name MF comes from "matricial field", and some papers use it for a stronger property.

![How the five kinds are related](pictures/five-kinds.svg)

The two upper arrows are easy: a permutation is a unitary matrix, and it is an invertible matrix over every field. The lower arrow is easy over a finite field, where the invertible matrices of one size form a finite group. Over the complex numbers it is a theorem of [Arzhantseva and Păunescu](https://arxiv.org/abs/1212.6780) **[published]** ([proof with an example](../from-matrices-to-finite-groups.md)), and for the other fields see this [page](../../research/linear-sofic-implies-weakly-sofic-over-every-field.md) **[written here]**.

No other arrow is known. If "linear sofic" means over the complex numbers, twelve of the missing arrows are known to be false, by preprints of 2026 and by arguments written here, and four are open: whether every hyperlinear group, or every MF group, is weakly sofic, or even linear sofic over the complex numbers ([table](../../research/approximation-classes-have-only-known-inclusions.md)). For one of the twelve no preprint is needed. That a weakly sofic group need not be sofic follows from a group whose failure to be sofic is proved in **[Lean]**, together with a theorem of Glebsky, 2023 **[published]** ([page](../../research/weakly-sofic-not-sofic-via-lean-double.md)).

## 1.3 Who can be imitated

- **Groups with many finite quotients.** If every $g \ne 1$ stays different from $1$ in some finite quotient, then finite quotients imitate the group without any error. Such a group is called *residually finite*. Every finitely generated group of matrices over a field is one, by a theorem of Malcev **[published]** ([proof with a picture](../shadow-mod-p.md)). So are free groups, as we shall see in a moment.
- **Groups with large pieces that have small edges** (*amenable* groups; [another way to see them](../runs-away.md), by random walks, with proofs). Let the group act on itself by $p \mapsto gp$. Cut out a finite piece $P$ of the group such that each of the finitely many $g$ in question carries only few points of $P$ out of $P$. Repair these few points in any way. The result is a permutation of $P$ with a small error. So amenable groups are sofic. The whole numbers, the lattice $\mathbb Z^2$ and all solvable groups are of this kind ([proofs with a picture](../small-edges.md)).
- **Groups built from these.**

*Why small edges are enough.* Let $F$ and $\varepsilon \le 1$ be as in Definition 1.1, and let $E$ contain $F$ and all products of two elements of $F$. Choose $P$ such that each $g$ in $E$ carries at most $\tfrac12\varepsilon|P|$ points of $P$ out of $P$. Let $\varphi(g)$ send $p$ to $gp$ if $gp$ is in $P$. Then as many points of $P$ still need a goal as there are places in $P$ that nobody has reached. Send the first to the second, one to one, in any way. Now $\varphi(g)$ is a permutation of $P$. (All other elements of the group go to 1.) *Products are nearly right:* if $hp$ and $ghp$ are in $P$, then $\varphi(g)\varphi(h)$ and $\varphi(gh)$ both send $p$ to $ghp$. This fails for at most $\varepsilon|P|$ points $p$. *Nothing is lost:* if $g \ne 1$, then $gp \ne p$ for every $p$. So $\varphi(g)$ moves all points of $P$ except at most $\tfrac12\varepsilon|P|$, and $\delta_g = \tfrac12$ will do for every $g$.

**Theorem 1.2** **[published]**. *Subgroups, direct products, increasing unions and free products of sofic groups are sofic. If $N$ is a normal subgroup of $G$, $N$ is sofic and $G/N$ is amenable, then $G$ is sofic.* ([Elek and Szabó](https://arxiv.org/abs/math/0305352); [page](../../research/elek-szabo-sofic-permanence.md); [proof of the last two statements, with a picture](../floors.md))

The order in the last sentence matters. A group with an amenable, even commutative, normal subgroup and a sofic quotient need not be sofic: examples are the wreath products of [Kun and Thom](https://arxiv.org/abs/2608.06222) **[preprint]** ([page](../../research/kun-thom-nonsofic-wreath.md)).

**Close the walk.** Why are free groups residually finite? The *free group* with the letters $a, b, \dots$ consists of all words in these letters and their inverses in which no letter stands next to its inverse. To multiply two words, write one behind the other and cancel. The letters obey no rule: one may choose any elements of another group for them, and this always extends to a homomorphism ([proofs, and groups given by rules](../letters-and-rules.md)). Now take one of these words that is not empty, such as $ba^{-1}ba$. Let it have $n$ letters. Put $n + 1$ points in a row and read the word from right to left as a walk along the row: for each letter draw an arrow with its name, and for an inverse letter draw it backwards.

![A walk, closed up so that each letter is a permutation](pictures/close-the-walk.svg)

At each point at most one arrow $a$ leaves, and at most one arrives, because no letter stands next to its inverse. So as many points lack a leaving arrow $a$ as lack an arriving one. Join the first to the second by new arrows $a$, one to one, in any way. Do this for each letter. Now each letter is a permutation of the $n + 1$ points, and this is all that is asked of the letters of a free group. So this is a picture without errors. The old walk is still there, and it leads from the first point to the last. So the word does not become "do nothing". $\square$

The right part of the drawing shows the same method at work for a theorem of M. Hall (1949) **[published]**: if a subgroup $H$ of a free group has finitely many generators and $w$ is not in $H$, then there is a finite picture with a point that all elements of $H$ fix and $w$ moves ([page with proof](../close-the-walk.md)).

**How large must an exact picture be?** For a word with $n$ letters in a free group $n + 1$ points are enough. Another example is the group of a knot (the loops in the space around it). It is residually finite, by a theorem of Hempel, which rests on Thurston's work **[published]** (see Section 11 of [Hass, Lagarias and Pippenger](https://arxiv.org/abs/math/9807016)). For the unknot, a round ring, it is $\mathbb Z$, and all its pictures are commutative. A knotted ring can look the same for a while: for each $n$ there is a knot whose group has only commutative pictures by shuffles of $n$ things. This follows from Proposition 2.11 of [Ishikawa, Morifuji and Suzuki](https://arxiv.org/abs/2310.10936v2). So no fixed number of things is enough for all knots. But some knots hide badly. *Take the twist knots (a loop, twisted several times, whose ends are hooked together) with at most $c$ crossings. The one that hides best is found out with $(1 + o(1)) \log c$ things* **[written here]** ([page](../../research/sheets-needed-to-see-a-twist-or-torus-knot.md)). We found no earlier growth law.

Some groups can be imitated although they have no finite quotients at all. Thompson's group $V$ is one **[preprint]** ([page](../../research/thompson-v-is-sofic.md)).

## 1.4 If imitation fails, a finite part is to blame

**Theorem 1.3.** *If $G$ is not sofic, then there are a finite set $F \subset G$ and an $\varepsilon > 0$ such that no permutations of any finite set are $\varepsilon$-right about the products in $F$ and move, for every $g \ne 1$ in $F$, at least half of the points. The group $G'$ that has one generator $x_g$ for each $g$ in $F \cup FF$ and the relations $x_gx_h = x_{gh}$ for $g, h$ in $F$ is not sofic either.*

*Proof.* If the first sentence were false, $G$ would be sofic with $\delta_g = \tfrac12$ for all $g$. For the second, send $x_g$ to $g$. This respects the relations, so it is a homomorphism ([why this is enough](../letters-and-rules.md)) $G' \to G$, and $x_g \ne 1$ in $G'$ whenever $g \ne 1$. Suppose that $G'$ is sofic. Then permutations imitate $G'$ on the finitely many $x_g$ and move at least half of the points for each $x_g \ne 1$, by Exercise 1.4. This is what we excluded for $F$. $\square$

So the failure is always visible in a finite table of products, and it spreads to a group with finitely many generators and finitely many relations. The same proof works for the other families, as long as one fixed $\delta$ serves for all $g$. For the hyperlinear case this is again an exercise.

## 1.5 What imitation was good for

Here is the pattern. Let a statement of the form "if these products come out so, then that one comes out so" hold in all finite systems, *also when the assumptions are only nearly true*, with an error bound that does not depend on the size. Then it holds in every group that can be imitated. The words in italics are needed. In a finite group $a^{-1}b^2a = b^3$ forces $a^{-1}ba$ and $b$ to commute, and there are sofic groups in which this fails. Permutations that satisfy the relation almost can be far from commuting. Now one example of the pattern, with its full proof.

Let $K$ be a field. The *group ring* $K[G]$ consists of finite sums $\sum a_g\, g$ with $a_g$ in $K$. For square matrices $AB = 1$ implies $BA = 1$. Is this true in $K[G]$?

**Theorem 1.4** ([Elek and Szabó](https://arxiv.org/abs/math/0305440)) **[published]**. *If $G$ is sofic and $a, b$ in $K[G]$ satisfy $ab = 1$, then $ba = 1$.*

*Proof.* Take permutations $\varphi(g)$ of $n$ points that imitate $G$ very well on a large finite set and move nearly all points for each $g \ne 1$ in it (Exercise 1.4). Read them as matrices over $K$. For $a = \sum a_g g$ and $b = \sum b_h h$ put $A = \sum a_g\varphi(g)$ and $B = \sum b_h\varphi(h)$. These are $n \times n$ matrices.

1. $AB$ is the sum of all $a_gb_h\,\varphi(g)\varphi(h)$. At all but $\varepsilon n$ points $\varphi(g)\varphi(h) = \varphi(gh)$ for all $g, h$ that occur, and there the coefficients add up to those of $ab = 1$. Also $\varphi(1)$ leaves nearly every point where it is, because $\varphi(1)\varphi(1)$ is nearly $\varphi(1)$. So $1 - AB$ kills all but $\varepsilon n$ basis vectors, and its rank is at most $\varepsilon n$.
2. The matrices $1 - AB$ and $1 - BA$ have the same rank. For $v \mapsto Bv$ maps the kernel of the first onto the kernel of the second, and $A$ maps back. So the rank of $1 - BA$ is at most $\varepsilon n$ too.
3. Suppose $e = 1 - ba$ is not 0. Write $e = \sum_{i=1}^m e_ig_i$ with different $g_i$ and all $e_i \ne 0$, and put $E = \sum e_i\,\varphi(g_i)$. As in step 1, $1 - BA$ and $E$ differ by a matrix of rank at most $\varepsilon n$. *But the rank of $E$ is at least $n/(2m^2)$.* Call a point $p$ good if the $m$ points $\varphi(g_1)p, \dots, \varphi(g_m)p$ are all different. For $i \ne j$ the permutation $\varphi(g_i)^{-1}\varphi(g_j)$ is nearly $\varphi(g_i^{-1}g_j)$, and this moves nearly all points. So at least half of all points are good. Choose good points $p_1, p_2, \dots$ one after the other, such that the sets $\lbrace\varphi(g_1)p_k, \dots, \varphi(g_m)p_k\rbrace$ have no point in common. A point $p_k$ that is already chosen forbids only those $p$ with $\varphi(g_i)p = \varphi(g_j)p_k$ for some $i, j$. These are at most $m^2$ points. So we can go on until we have at least $n/(2m^2)$ points. The matrix $E$ carries the basis vector of $p_k$ to $\sum_i e_i\,\varphi(g_i)p_k$. This is not 0, and it uses only the basis vectors of the $k$-th set. Vectors that use disjoint sets of basis vectors are independent.

So the rank of $1 - BA$ is at most $\varepsilon n$ by step 2, and at least $n/(2m^2) - \varepsilon n$ by step 3. For small $\varepsilon$ this is a contradiction. $\square$

Look at what was used. Step 2 is a *law of finite matrices* with no error at all. Steps 1 and 3 carry it over. Nothing about the group was needed except that it can be imitated.

The same pattern gave much more.

| For every sofic group | Who | For every group? |
|---|---|---|
| $ab = 1$ implies $ba = 1$ in $K[G]$ | Elek and Szabó, 2004 | Yes in characteristic 0 (Kaplansky) **[published]**. No in every positive characteristic **[preprint]** ([page](../../research/direct-finiteness-fails-in-every-positive-char.md)) |
| A local rule on patterns with finitely many colours that never merges two patterns reaches every pattern | [Gromov 1999](https://doi.org/10.1007/PL00011162), Weiss 2000 ([page](../../research/sofic-groups-are-surjunctive.md)) | No **[preprint]** ([page](../../research/some-group-is-not-surjunctive.md)) |
| Square matrices over $\mathbb Z[G]$ without kernel have Fuglede-Kadison determinant at least 1. (This determinant is a substitute for the absolute value of the usual one, see Chapter 4) | [Elek and Szabó 2005](https://arxiv.org/abs/math/0408400) ([page](../../research/determinant-conjecture-holds-for-sofic-groups.md)) | No **[preprint]** ([page](../../research/determinant-conjecture.md)) |
| Every equation $w(t) = 1$ over $G$ in which the exponents of $t$ do not add up to 0 has a solution in a larger group | Pestov, with Gerstenhaber and Rothaus, also for hyperlinear groups ([page](../../research/kervaire-laudenbach-holds-for-hyperlinear.md)) | Yes, by OpenAI, October 2026 **[preprint]** ([page](../../research/kervaire-laudenbach-nonsingular-conjecture.md)) |
| Actions have an entropy that counts finite models | [Bowen 2010](https://arxiv.org/abs/0804.3582) | See Chapter 4 |

So the last column splits. Some of these theorems are true for all groups for another reason, and some die with the finite models. Chapter 4 looks for the principle behind the split.

## 1.6 What 2026 changed

| Can every group be imitated in this way? | Answer | First |
|---|---|---|
| sofic | No **[Lean]** ([page](../../research/universal-leavitt-el4-nonsofic.md)) | OpenAI, August 2026 |
| hyperlinear | No **[Lean]**, for Brin's group $2V$ ([page](../../research/brin-2v-trivial-maps-to-matrix-ideal-quotients.md)) and for the lamp group of Chapter 2 ([page](../short-proof/lean.md)) | Liu; Alekseev, Liu and Thom, September 2026, for other groups ([page](../../research/non-hyperlinear-group.md)) |
| MF | No **[Lean]** ([page](../../research/finitely-presented-sofic-non-mf.md)) | Sauers, in this repository: written proof and complete Lean proof that such groups exist public since 13 August 2026, a Lean proof registered at Palomar on 24 August 2026; then Eckhardt, 28 August |
| linear sofic over a field of positive characteristic | No **[preprint]** ([page](../../research/group-not-linear-sofic-in-any-positive-characteristic-exists.md)) | OpenAI, September 2026, for characteristic 2; Mghirbi and Douglas, November 2026, for the others |
| linear sofic over the complex numbers | No **[preprint]**, if one step of the manuscript and one of two theorems on unitary matrices are right ([page](../../research/non-linear-sofic-group.md)) | *A group which is not linearly sofic*, by GPT-6.3 Astra with minor help of Gabor Elek, December 2026 |
| weakly sofic | Open ([page](../../research/non-weakly-sofic-group-exists.md)) | |

The marks here say how the proof that we link is checked. The [overview](../ga-overview.md) has the credits and the fine print.

**The ladder.** How loose may an imitation be before every group has one? The picture shows nine kinds of imitation, the strictest at the bottom. On each side a higher rung allows more. The three fields on the right are one rung, and the picture claims no order among them.

![How loose may an imitation be before every group has one?](pictures/ladder.svg)

In each field stands the smallest group we know that fails there. "Smallest" is measured by a multiplication table in which only some cells are filled, and which only groups that fail can fill (Section 7.1). For Baumslag's group the table has 12 cells, and no smaller one exists **[published]**. Every group that fills the table with 144 cells contains Brin's group $2V$ **[written here]** ([page](../../research/smallest-table-only-nonsofic-groups-fill.md)), so it fails in all four ways that show this table. Two fields are empty: there nobody knows a group that fails.

The field "matrices over one field" is the least certain one. It rests on preprints, and for the complex numbers also on the step that is named in the table above.

In the field "sum" the size of an error is the $p$-norm of its singular values, for a finite $p \ge 1$, and it is not divided by the size of the matrix. The first groups that fail there are due to [De Chiffre, Glebsky, Lubotzky and Thom](https://arxiv.org/abs/1711.10238) for $p = 2$ **[published]**, to [Lubotzky and Oppenheim](https://arxiv.org/abs/1807.06790) for $1 < p < \infty$, and to [Bachner, Dogon and Lubotzky](https://arxiv.org/abs/2508.17392) for $p = 1$. How do the three fields on the right compare? A group that can be imitated with $p = 1$ is MF, and one that can be imitated with $p = 2$ is hyperlinear **[written here]** ([page](../../research/schatten-classes-nest-modulo-nilpotent-kernels.md)). For the other $p$ both questions are open.

## Exercises

**1.1.** Let $P$ be the square of side $n$ in $\mathbb Z^2$. Let each vector $g$ of length at most 20 act on $P$ by $p \mapsto p + g$, and repair the points that leave $P$ in any way that gives a permutation $\varphi(g)$. Show that for $g, h$ of length at most 10 the permutations $\varphi(g)\varphi(h)$ and $\varphi(g+h)$ differ at no more than $Cn$ of the $n^2$ points. Now repair by wrapping around. What is the error?

**1.2.** Let $T$ be a large ball in the free group on two letters. Show that more than two thirds of its points lie on the edge. Other finite pieces are no better: join neighbours in a finite piece $P$ by lines. There are no loops, so there are fewer lines than points. Deduce that the method for amenable groups fails. Section 1.3 has finite systems that imitate the free group without any error. Find others, made of matrices.

**1.3.** Show that $d(u, v) = \mathrm{rank}(u - v)/n$ satisfies the triangle inequality and does not change if $u$ and $v$ are multiplied by the same invertible matrix.

**1.4.** Let $\varphi(g)$ move at least the share $\delta$ of the points. Let it act on lists of $k$ points, in each place separately. Show that now it moves at least the share $1 - (1-\delta)^k$ of the lists, and that all errors grow at most by the factor $k$. Deduce that in the definition of "sofic" one may ask for $\delta_g = \tfrac12$ for all $g$, or for any number below 1.

**1.5.** Let $H$ be a finite group with $m$ elements that acts on $n$ points such that no $h \ne 1$ fixes a point. Let $e$ be the sum of all elements of $H$. Show that $e$ becomes a matrix of rank exactly $n/m$, over every field. So the bound $n/(2m^2)$ in step 3 of the proof of Theorem 1.4 cannot be replaced by anything larger than $n/m$.

**1.6.** For unitary matrices the counterpart of lists is the tensor product $u \otimes u \otimes \cdots \otimes u$. But $(-1) \otimes (-1) = 1$, so tensor powers can lose the distance from 1. Replace $u$ by the matrix with blocks $u$ and $1$ of equal size, and then take tensor powers. Show that this works for the average distance.

*Hints and answers.* 1.1: wrapping around gives no error. 1.4: a list stays where it is only if each of its $k$ points does, and two permutations differ at a list only if they differ at one of its $k$ points. 1.5: look at one orbit. 1.2: matrices with whole-number entries modulo a prime. 1.6: look at the trace. For the new matrix the trace $t$ satisfies $\lvert t\rvert \le 1 - \eta$ with $\eta > 0$ depending on $\delta$.

## What we do not know

- **One of the four open arrows.** Is every hyperlinear group linear sofic over the complex numbers? ([page](../../research/approximation-classes-have-only-known-inclusions.md))
- **Local rules and matrices.** Is every hyperlinear group surjunctive, that is, does the second row of the table in 1.5 hold with unitary matrices in the place of permutations? ([page](../../research/hyperlinear-nonsurjunctive-group.md))
- **The size of an imitation.** How many points does one need for all products of at most $n$ letters with error $1/n$? For few groups is the growth of this number known. It can be small although the group is large ([page](../../research/linear-group-exponential-growth-small-sofic-profile.md)).
