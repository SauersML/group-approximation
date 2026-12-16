# Chapter 5. How far from imitable?

*The question of this chapter: if finite systems are not enough to imitate a group, what else is needed?*

The marks **[published]**, **[preprint]**, **[written here]**, **[Lean]** and **[guess]** are explained in the [preface](README.md). More for experts is on the programme page [Degrees of approximability](../new-branches/degrees-of-approximability.md).

## 5.1 From yes or no to how much

For a long time there was one question about a group: can it be imitated or not? Now that both answers occur, it is a poor question. "Not sofic" says as little about a group as "not solvable by a program" says about a problem.

**Perfect or guessing.** Why not simply measure how small the errors can be made? Let us try it with matrices. Give each element $x$ of a finite piece of the group a unitary matrix $u_x$, with $u_1 = 1$, and let two things be wrong by at most a number $q$: the distance between $u_xu_y$ and $u_{xy}$, on average over the coordinates, and, for $x \ne y$, the average of the numbers on the diagonal of $u_x^*u_y$, which should be 0, so that one can tell $x$ from $y$. There is a cheap way to do this without knowing anything about the group. For each $x \ne 1$ let $u_x$ be the identity on a part $t$ of the coordinates, and a random matrix on the rest. If the matrices are large, then the second error is about $t$, and the square of the first is about $2(1 - t)$. The two errors are equal for $t = \sqrt 3 - 1 = 0.732\dots$ We call this *guessing*.

**Theorem (perfect or guessing)** **[written here]** ([page](../../research/imitation-by-matrices-is-perfect-or-guessing.md)). *Let a countable group $G \ne 1$ contain a copy of $G \times G$. Suppose that for some number $q < \sqrt 3 - 1$ all finite pieces of $G$ can be imitated by matrices with both errors at most $q$. Then $G$ is hyperlinear, so the errors can be made as small as we like.*

For example, Brin's group $2V$ contains its own square, since it can act in two halves separately. It is not hyperlinear (Theorem 2.6). So no margin over guessing, however small, can be kept for all its finite pieces at once. For one single piece a little better than guessing is always possible, but this gain goes to 0 as the pieces grow.

The reason for the theorem is that a group with its own square contains any number of independent copies of itself. Suppose that all these copies together are imitated better than by guessing, by a fixed margin. One can compare each element with elements that are very far away, and in the limit a representation without errors remains. It might be blind to some elements $c \ne 1$. But then $b$ and $cb$ would look alike in the limit for far away elements $b$, although the imitation has to keep them apart. A short calculation shows that both together are possible only if the errors are at least as large as for guessing. So the representation sees every element, and the group is hyperlinear.

For such groups this measure says yes or no once more, and nothing in between. For other groups there may be a middle. A certain central extension of the group of symplectic $4 \times 4$ matrices of whole numbers (Deligne 1978) can be imitated with $q = 0.36$ **[written here]** ([page](../../research/small-central-extensions-have-a-fixed-quality.md)), and nobody knows whether it is hyperlinear. In this chapter we take another way.

Turing had a better idea for problems. Give the machine an *oracle*, a black box that answers one unsolvable problem, and ask what else can be solved. This puts all unsolvable problems in order. We shall do the same with groups. But first there is a simpler measure: how much of the group can be seen?

## 5.2 The visible part

All groups in this chapter are countable. Fix a kind of imitation, by permutations (sofic) or by unitary matrices with small average error (hyperlinear). Call an element $g$ of $G$ *invisible* if every homomorphism from $G$ to a group of this kind sends $g$ to 1. The invisible elements form a normal subgroup $R(G)$. The quotient $S(G) = G/R(G)$ is again of this kind, and it is the largest such quotient: the *visible part* of $G$.

- For a group of the kind itself everything is visible.
- For a simple group that is not of this kind nothing is visible. This holds for $2V$, for both kinds (Chapters 2 and 3).
- In between are the lamp groups of Kun and Thom. (They are not the lamp group of Chapter 2.) A group $Q$ acts on a set $X$ of places, and at each place there is a lamp with two states. The set $X$ is divided into infinitely many classes. What can be seen by permutations is the motion of $Q$ and, for each class, whether the number of burning lamps is even or odd. Which lamp of the class is burning cannot be seen **[written here]**, from theorems of [Kun and Thom](https://arxiv.org/abs/2608.06222) **[preprint]** ([page](../../research/lamp-degrees-are-ordered-by-divisibility.md)).

**Theorem 5.1 (a finite reason).** *Let $G$ have generators $X$ and relations $r_1, r_2, \dots$ If a word $w$ is invisible in $G$, then it is already invisible in the group with the relations $r_1, \dots, r_m$, for some $m$.*

*Proof.* We write it for sofic groups; for matrices it is the same. Suppose the claim is false. Then for each $m$ there is a sofic group $L_m$ generated by images of $X$ in which $r_1, \dots, r_m$ hold and $w \ne 1$. By compactness a subsequence of the $L_m$ converges, in the sense of Chapter 4, to a group $L$. (For infinitely many generators, "converges" means: each single word is, for all large $m$ of the subsequence, trivial in $L_m$ exactly if it is trivial in $L$. There are countably many words, so there is such a subsequence.) In $L$ all relations $r_i$ hold and $w \ne 1$. And a limit of sofic groups is sofic: for large $m$ of the subsequence a given finite piece of $L$ has the same products in $L_m$, so an imitation of $L_m$ is also one of this piece. (By Exercise 1.4 the number $\delta_g = \tfrac12$ serves in all these groups; for matrices see Exercise 1.6. All this is proved on [a page of its own](../small-steps-about-imitation.md).) So $L$ is a quotient of $G$ in which $w$ is visible. $\square$

The visible part can be computed for many constructions. Here are some rows of a longer table **[written here]** ([page](../../research/visible-quotient-permanence-table.md)).

| Construction | Visible part |
|---|---|
| product $G \times G'$ | $S(G) \times S(G')$ |
| free product $G * G'$ | $S(G) * S(G')$ |
| a subgroup $H$ of finite index in $G$ | the invisible parts are the same: $R(H) = R(G)$ |
| lamps with states $B$ over $L$, one for each element of $L$, with $B$ sofic and not trivial (for permutations) | the same construction with $S(L)$; but if anything other than 1 in $L$ is invisible, then of $B$ only the largest commutative quotient is visible |

The last row is a chain reaction. *One invisible element other than 1 in the group that moves the lamps makes all commutators of the lamps invisible.*

One warning. A group can hide something although all its parts are visible. In the lamp groups of Kun and Thom the lamps form a commutative group and $Q$ is residually finite. What is hidden is how the one moves the other.

## 5.3 Different eyes

Not all kinds of imitation see the same. Compare permutations (sofic), matrices with small average error (hyperlinear), and matrices with small error on every vector (MF).

**Theorem 5.2** **[written here]**, with input from several preprints **[preprint]**. *There are finitely presented groups that are*

- *sofic but not MF;*
- *MF but not hyperlinear, hence not sofic;*
- *hyperlinear and MF but not sofic.*

([page](../../research/sofic-hyperlinear-mf-and-mf-with-traces-have-eight-regions.md), which treats a fourth kind too and names a group for every combination that is not excluded. For the second group it uses the pair of Kun and Thom, a theorem of Liu with an argument of Thom, and work of Shulman. That the third group is not sofic is due to [Burton and Juschenko](https://arxiv.org/abs/2612.02968).)

So "cannot be imitated" is not one property. The kinds of imitation form a web and not a ladder.

**A clock.** Here is one place where permutations and matrices part. Let $z$ be an element of infinite order in a group $E$ that commutes with everything. Think of it as the hand of a clock that never comes back. Add the rule $z^n = 1$, and the hand comes back after $n$ steps; call this group $E_n$. A matrix can turn by any angle, and by different angles in different blocks. So one can sort an imitation of $E$ by the angles by which $z$ turns, and the block with the right angle gives an imitation of $E_n$ (an idea of Thom). *Hence $E$ is hyperlinear exactly if all $E_n$ are* **[written here]** ([page](../../research/lifts-of-hyperbolic-groups-hyperlinear-or-sofic.md)). A permutation has no angle, and for "sofic" this is false: *there is a group $E$ with exact finite pictures for which no $E_n$ is sofic* **[written here]**, from a preprint of [Burton and Juschenko](https://arxiv.org/abs/2612.02968) **[preprint]** (same page).

## 5.4 Imitation with an oracle

Now let the finite system have help from a group $H$. Take $n$ points. A move permutes the points, and each arrow of the permutation carries a label from $H$. If two moves follow each other, the labels are multiplied, the later one on the left. A move *does nothing* at a point only if the arrow returns to the point and its label is 1. All moves form a group, written $H \wr \mathrm{Sym}(n)$. The distance of two moves is the share of points at which they differ, in the arrow or in the label.

![A loop with labels, and the order of the lamp groups](pictures/degrees.svg)

**Definition 5.3.** $G$ is *imitated with labels in $H$ with share $c$*, for $0 < c \le 1$, if for every finite part $F$ of $G$ and every $\varepsilon > 0$ there are $n$ and a map $\varphi$ from $G$ to $H \wr \mathrm{Sym}(n)$ such that $\varphi(g)\varphi(h)$ and $\varphi(gh)$ are at distance at most $\varepsilon$ for $g, h$ in $F$, and $\varphi(g)$ does something at a share at least $c - \varepsilon$ of the points for $g \ne 1$ in $F$. The largest such $c$ is written $c(G|H)$. It is 0 if there is none.

We say that $G$ is *below* $H$ if $c(G|H) > 0$. It is *strictly below* $H$ if, in addition, $H$ is not below $G$. Two groups have the same *degree* if each is below the other. If $H$ is the trivial group, there are no labels, and "$G$ is below $H$" means that $G$ is sofic.

The strongest form, $c(G|H) = 1$, is already in a preprint. It is the *relative soficity* of [Ji, Ogle and Ramsey](https://arxiv.org/abs/1807.07600), who withdrew their paper because of an error in a later theorem, which we do not use. We found no earlier use of it to compare groups that are not sofic.

**Theorem 5.4 (rules)** **[written here]** ([page](../../research/imitation-order-carries-the-sofic-radical.md)).

1. *$c(G|K) \ge c(G|H)\, c(H|K)$. So if $G$ is below $H$ and $H$ is below $K$, then $G$ is below $K$.*
2. *A subgroup $G$ of $H$ has $c(G|H) = 1$.*
3. *If $H$ is sofic, then $c(G|H)$ is 1 or 0: 1 if $G$ is sofic, and 0 if not. The sofic groups form the lowest degree.*
4. *A group has the same degree as each of its subgroups of finite index, and as each normal subgroup with amenable quotient.*
5. *$G \times H$ is the least upper bound of $G$ and $H$.*

*Idea for 1.* Replace each point by a block of new points. Inside the blocks imitate the labels. $\square$

For share 1, rule 1 and the main parts of rules 3 and 4 are already in the paper of Ji, Ogle and Ramsey.

## 5.5 The labels must carry what is hidden

How can one show that $G$ is *not* below $H$? For the next theorem "visible" means visible for permutations.

**Theorem 5.5** **[written here]** (same page). *Let $G$ be below $H$ with share $c$. Then every finite piece of $R(G)$ can be sent to $R(H)$ at random, always respecting the multiplication, such that each given element other than 1 of the piece survives with chance nearly $c$ or more. In particular every law that holds in $R(H)$ holds in $R(G)$.*

*Idea of the proof.* Take a good imitation of $G$ with labels in $H$. Now look at it through dirty glasses: replace each label by its class in the visible part $S(H)$. The result imitates a quotient of $G$ with labels in a sofic group, so, as in rule 3, it shows only a sofic quotient of $G$. (Here the share may depend on the element. For permutations this does no harm, by Exercise 1.4.) So an invisible element $g$ of $G$ must seem to do nothing, at almost all points. In the original this means: $g$ fixes almost every point, and its label there lies in $R(H)$. Choose a point at random and read off the labels of the invisible elements. At almost every point the labels multiply as the elements do. This is the random map. Since $g$ does something at a share $c$ of the points, its label is not 1 with that chance. $\square$

So permutations cannot help with the hidden part at all. *Only the labels can carry it.*

## 5.6 Three computed cases

**Lamps.** Fix one of the pairs $Q$, $X$ of Kun and Thom. Let $W_n$ be the lamp group over this pair with lamps that have $n$ states, forming the cyclic group $\mathbb Z/n$. The hidden part is commutative, and it contains elements of each order that divides $n$, and of no other order. In $R(W_n)$ every $n$-th power is 1. If $W_m$ is below $W_n$, the same law holds in $R(W_m)$, by Theorem 5.5. But $R(W_m)$ has an element of order $m$, so $m$ divides $n$. Conversely, if $m$ divides $n$, then $\mathbb Z/m$ lies in $\mathbb Z/n$, so $W_m$ is a subgroup of $W_n$, and rule 2 applies. This proves:

**Theorem 5.6** **[written here]**, from theorems of Kun and Thom **[preprint]**. *$W_m$ is below $W_n$ if and only if $m$ divides $n$.* ([page](../../research/lamp-degrees-are-ordered-by-divisibility.md))

So $W_2$ and $W_3$ cannot imitate each other, and $W_2$ lies strictly between the sofic groups and $W_4$. There is no ladder of difficulty here either.

**Copies.** [Sandhu and Thom](https://arxiv.org/abs/2610.24836) found a [hyperbolic group](../thin-triangles.md) $D \ne 1$ without elements of finite order of which nothing is visible to permutations **[preprint]**. Let $D^k$ be the product of $k$ copies of $D$. How well does $D$ imitate $D^2$?

**Theorem 5.7** **[written here]**, for the group $D$ of Sandhu and Thom **[preprint]**. *$c(D^k | D^m) = m/k$ for $k \ge m$.* ([page](../../research/copies-of-a-hyperbolic-group-are-logarithmically-apart.md))

*Proof for $m = 1$.* At least $1/k$: choose one of the $k$ factors at random and look only at it. At most $1/k$: everything in $D^k$ is hidden. So by Theorem 5.5 a finite piece of $D^k$ goes at random to $D$. Hyperbolic groups have finite presentations **[published]** ([proof](../thin-triangles.md)). So, for a large piece, there is a homomorphism $f : D^k \to D$ that agrees with the random map on the generators and on any few elements that we choose. Suppose that $f$ is not trivial on two of the factors. The two images commute. In $D$ the elements that commute with a given element other than 1 form a cyclic group **[published]** ([proof](../sliding-along-a-road.md)). So both images are commutative, and then they are trivial, since $D$ has no visible quotient except 1. So each $f$ is nontrivial on at most one factor. Fix $g \ne 1$ in $D$, and let $g_i$ be its copy in the $i$-th factor. By Theorem 5.5 each $g_i$ survives with chance at least $c - \varepsilon$. These $k$ chances add up to at most 1. So $k(c - \varepsilon) \le 1$ for every $\varepsilon$, and $c \le 1/k$. $\square$

For permutations without labels the best share is always 0 or 1, since one can let the permutations act on lists of points (Exercise 1.4). With labels this fails: a list of $k$ points carries $k$ labels, so its label lies in $H^k$ and not in $H$. Here the best share is a number in between, and this number counts copies. Infinitely many blocks give all other numbers: *every real number from 0 to 1 is $c(G|H)$ for two groups with finitely many generators* **[written here]**, from the theorem of Sandhu and Thom **[preprint]** ([page](../../research/every-number-from-0-to-1-is-an-imitation-share.md)). The blocks are quotients $D_p$ of $D$, one for each prime $p$ in a list, without homomorphisms from one to another except the trivial ones.

The lamp groups $W_n$, $n \ge 2$, and $D$ cannot imitate each other: the hidden part of $W_n$ is commutative and has elements of finite order, and the hidden part $D$ has neither property. (At random, an element of finite order can only go to an element of finite order, and in $D$ this is 1.) This is on the same page, and it rests on the theorems of Kun and Thom and of Sandhu and Thom **[preprint]**.

**A map of groups.** The shares make a distance: take the smaller one of $c(G|H)$ and $c(H|G)$, and minus its logarithm. By rule 1 a detour is never shorter. All sofic groups together are one point, infinitely far from all others. But every finite road map, with the lengths of its shortest ways, can be drawn with finitely generated groups without any error **[written here]**, from the theorem of Sandhu and Thom **[preprint]** ([page](../../research/imitation-distance-on-groups.md)).

**The motion of the hidden part.** Is it enough that the labels have room for the hidden part? No. Let $H$ be the sum of infinitely many copies of $D$, and let $E$ be the lamp group of Kun and Thom with states in $D$. The hidden parts of $E$ and $H$ are isomorphic. But $E$ is not below $H$ **[written here]**, from the theorems of Kun and Thom and of Sandhu and Thom **[preprint]** ([page](../../research/sofic-radical-does-not-determine-the-imitation-degree.md)). The labels have room for all the lamps, but no imitation can keep track of which lamp is which.

## 5.7 The top

Some groups can imitate all others, for example a finitely presented group that contains all finitely presented groups; Higman constructed one **[published]**. They form the greatest degree.

**Theorem 5.8** **[written here]** ([page](../../research/top-imitation-degree-is-never-decidable.md)). *A group with a solvable word problem (a program decides which products of generators are 1) never has the greatest degree. For each such group there is another one with a solvable word problem that lies strictly above it.*

Groups of the greatest degree are called *locally universal* ([Goldbring](https://arxiv.org/abs/1901.02445)) **[preprint]**. For groups with a finite presentation the first part is close to a result of C. F. Miller III.

So every group in which we can compute misses something that another such group has. This is again as with Turing's oracles, except that for groups there is a top, and it lies beyond all programs.

## Exercises

**5.1.** Show that a homomorphism $G \to G'$ maps $R(G)$ into $R(G')$. Deduce $S(G \times G') = S(G) \times S(G')$.

**5.2.** Show that a subgroup of a sofic group is sofic, and that the product of countably many sofic groups has only sofic countable subgroups. Why does this show that $S(G)$ is sofic?

**5.3.** Prove rule 1 of Theorem 5.4: write down the move on blocks, and count at how many points it does something.

**5.4.** Let $M$ be a subgroup of index $n$ in $G$. Find a homomorphism from $G$ to $M \wr \mathrm{Sym}(n)$ in which each $g \ne 1$ does something at every point. Conclude that $c(G|M) = 1$.

**5.5.** Prove the lower bound $c(D^k|D^m) \ge m/k$ for all $m \le k$, and the upper bound.

**5.6.** Show with Theorem 5.5 that $W_4$ is not below $W_2$, and that the free product $W_2 * W_2$ is not below $W_2$.

**5.7.** Let $D$ be as in Theorem 5.7. (a) Show that $D^2 * D$ is not below $D^m$ for any $m$: take $x, y \ne 1$ in $D$ and $a \ne 1$ in the last factor, and look at the commutator of $(x, 1)$ and $a\,(1, y)\,a^{-1}$. (b) Conclude that $D$ and $D^2$ have the same degree, that $D * D$ is below $D$, but that $D^2 * D^2$ is not below $D^2$. So free products cannot be defined for degrees. (c) Take a finite graph, one copy of $D$ for each point, and let two copies commute if their points are joined. For which graphs is this group below $D$ (that is, has a share greater than 0), and what is the share? The [solution](../../research/graph-products-of-d-have-shares-zero-or-one-over-k.md) is on a page of its own **[written here]**. The trick in (a) is known for free groups (B. Baumslag 1967; see Lemma 1.8 of [Wilton](https://arxiv.org/abs/0802.0883)).

*Hints.* 5.3: a block that moves counts fully. 5.4: number the cosets; if $g$ fixes a coset, its label is a conjugate of $g$. 5.5: choose $m$ factors at random; each of the $m$ coordinates sees at most one factor. 5.6: in $R(W_2)$ all squares are 1; $R(W_2 * W_2)$ contains a free group. 5.7: every homomorphism $D^2 \to D$ is trivial on one factor; for $D * D$ use $c(D * D|D) = 1$ from the page of Theorem 5.7; a free product of finitely many copies of $D$ lies in $D * D$; (c) if some three points have exactly one line, the share is 0; if not, the points fall into $k$ classes such that exactly the points of different classes are joined, and the share is $1/k$.

## What we do not know

- **The lowest step.** Is there a group that is not sofic and has only sofic groups strictly below it? A first case: is there a group that is not sofic and lies strictly below $W_2$? If not, $W_2$ is such a lowest step.
- **A short list.** A graph can be drawn in the plane unless it contains one of two graphs. Is there a finite or countable list of groups that are not sofic such that each group that is not sofic lies above one of them?
- **The size of the reason.** By Theorem 1.3 each group that is not sofic has a finite set whose multiplication table alone rules out permutations. If $G$ is below $H$, then a group of the degree of $H$ contains the table of $G$, so higher degrees never need larger tables. Are there degrees whose smallest table is as large as we like?
- **Which numbers are shares?** For groups with finitely many generators, all numbers from 0 to 1. For groups with a finite presentation we know all fractions. There are only countably many such groups, so not every number can occur. Can $c(G|H)$ be irrational for them? ([page](../../research/some-share-of-finitely-presented-groups-is-irrational.md))
- **Matrices with labels.** Replace permutations by unitary matrices with entries in the algebra of $H$. Then Theorem 5.5 cannot hold word for word. Let $c$ be the hidden element of order 2 in $W_2$, take the $2 \times 2$ matrix with $c$ and 1 on the diagonal, and conjugate it by the matrix with rows $(1, 1)$ and $(1, -1)$, divided by $\sqrt 2$. The group generated by $W_2$ in the upper left corner and by the same copy conjugated in this way contains both matrices. Both are hidden (Exercise 5.1), and they do not commute. What is true instead? Do the hidden elements of $G$ at least disappear when those of $H$ are set to 1?
