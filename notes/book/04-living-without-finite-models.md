# Chapter 4. Living without finite models

*The question of this chapter: how do we study an infinite group if nothing finite can imitate it?*

The marks **[published]**, **[preprint]**, **[written here]**, **[Lean]** and **[guess]** are explained in the [preface](README.md). This chapter also uses Hilbert spaces, orthogonal projections and bounded operators, in 4.3 the spectral theorem and in 4.4 Baire's theorem. The chapter follows the programme page [Life after sofic](../new-branches/life-after-sofic.md), which has more for experts. A longer list of theorems that needed finite models, with sources, is on the page [What were finite models needed for?](../new-branches/what-finite-models-were-for.md)

## 4.1 The short answer

An infinite group cannot be counted, but it can still be *weighed*. Every group acts on its own space of square-summable functions, and there one can say "this part is one third of the whole". No finite model is needed for that.

What is lost is *arithmetic*. A finite model is made of whole numbers, and a whole number that is not 0 is at least 1 in size. Infinite systems need not obey such a rule.

So here is the guide for this chapter. *A theorem whose proof only weighs should survive. A theorem whose proof counts, or uses whole numbers, can break.* This is a guide and not a theorem. We try it on eleven cases, and we shall meet a question that it does not decide. *Weighing* here means over the real or complex numbers. Over a field with $p$ elements a general group has no scale (4.5).

![Four things that a finite model gives](pictures/four-pillars.svg)

## 4.2 How to weigh

Let $\ell^2(G)$ be the space of all functions $\xi : G \to \mathbb C$ for which the sum of all $|\xi(g)|^2$ is finite. The group acts on it from the left and from the right. Write $\delta_g$ for the function that is 1 at $g$ and 0 elsewhere. Let $N(G)$ be the algebra of all bounded operators on $\ell^2(G)$ that commute with the action from the right. It contains the group ring $\mathbb C[G]$, acting from the left. For $T$ in $N(G)$ put

$$ \tau(T) = \langle T\delta_1, \delta_1\rangle . $$

This number is called the *trace*. For $a = \sum a_g g$ in the group ring it is simply the coefficient $a_1$. Two properties do all the work **[published]** ([proofs with a picture](../one-entry-is-enough.md)):

- $\tau(ST) = \tau(TS)$;
- $\tau(T^*T) = |T\delta_1|^2$, and this is 0 only if $T = 0$.

A closed subspace of $\ell^2(G)$ that is carried to itself by the action from the right has a *weight*, or *dimension*: the trace of the orthogonal projection onto it. It is a number between 0 and 1. If $G$ is finite, it is the usual dimension divided by the number of elements of $G$. For $n \times n$ matrices over the group ring one uses $\ell^2(G)^n$ and adds up the traces on the diagonal, so weights lie between 0 and $n$.

**Theorem 4.1 (Kaplansky)** **[published]**. *Let $G$ be any group. If $a, b$ in $\mathbb C[G]$ satisfy $ab = 1$, then $ba = 1$.*

*Proof.* Put $f = 1 - ba$. Then $f^2 = f$, because $b(ab)a = ba$. And $\tau(f) = 1 - \tau(ba) = 1 - \tau(ab) = 0$. Let $p$ be the orthogonal projection onto the range of $f$. It lies in $N(G)$, because the action from the right carries the range of $f$ to itself. As $f$ is the identity on its range, $fp = p$. As the range of $f$ lies in the range of $p$, $pf = f$. So $\tau(p) = \tau(fp) = \tau(pf) = \tau(f) = 0$. But $p = p^*p$, so $p = 0$, and $f = 0$. $\square$

The same holds over every field of characteristic 0, because the finitely many coefficients lie in a field that embeds in $\mathbb C$.

Compare this with the proof in Chapter 1. There, matrices of finite size did the job, and the group had to be sofic. Here the group brings its own scale. The proof is shorter and holds for all groups.

The same change of view settled a much harder question in 2026.

**Theorem 4.2 (OpenAI)** **[preprint]**. *Let $G$ be any group, and let $w(t) = 1$ be an equation with coefficients in $G$ in which the exponents of the unknown $t$ do not add up to 0. Then the equation has a solution in some group that contains $G$.* ([page](../../research/kervaire-laudenbach-nonsingular-conjecture.md), and for systems of equations [here](../../research/nonsingular-systems-over-groups-are-solvable.md))

For groups that unitary matrices can imitate (hyperlinear groups) this was known: one solves the equation in the unitary matrices, by a topological argument of Gerstenhaber and Rothaus. The new proof still uses the topology of unitary matrices, but they no longer imitate $G$. All it needs from $G$ is the trace of its own algebra.

## 4.3 Half of a limit theorem

Finite models also served to compute. Take a matrix with whole-number coefficients over a residually finite group, and a decreasing chain of normal subgroups of finite index with trivial intersection. Lück's approximation theorem says that the weight of the kernel is the limit of the ordinary dimensions over the finite quotients, each divided by the order of the quotient **[published]**. What can be said for limits of arbitrary groups?

Let $F$ be a free group with finitely many letters. A group with chosen generators is a quotient $F/N$. Say that $F/N_k$ *converges* to $F/N$ if for every length $L$ the words of length at most $L$ that are trivial in $F/N_k$ are, for all large $k$, the same as those in $F/N$. For a matrix $A$ over $\mathbb C[F]$ let $\dim_N \ker A$ be the weight of its kernel over the group $F/N$.

**Theorem 4.3 (the half that is free).** *If $F/N_k$ converges to $F/N$, then $\limsup \dim_{N_k} \ker A \le \dim_N \ker A$. Nothing is assumed about the groups.*

*Proof.* Choose $c$ so large that $B = A^*A/c$ has norm at most 1 over every quotient of $F$, and put $C = 1 - B$. The powers of $C$ decrease to the projection onto the kernel of $A$ (by the spectral theorem, since $0 \le C \le 1$, and $Cv = v$ means $A^*Av = 0$, so $Av = 0$). So for every $m$ the weight of the kernel is at most $\tau(C^m)$, and over $F/N$ these numbers come as close to it as we like. But $\tau(C^m)$ depends only on finitely many words. So for each fixed $m$ it is the same over $F/N_k$ and over $F/N$ as soon as $k$ is large. $\square$

The proof looks at finitely many products at a time and needs no finite model. (The general statement is Proposition 7.2 of [Jaikin-Zapirain and López-Álvarez](https://arxiv.org/abs/1810.12135). For the first $L^2$-Betti number it is due to Pichot, 2006.)

Is there equality in the limit? Finite models give it by arithmetic. The product of the nonzero eigenvalues of a whole-number matrix is, up to sign, a whole number that is not 0. So, if the norm is bounded, only a small share of the nonzero eigenvalues can be close to 0, with a bound that does not depend on the size. Our guide does not decide the general case: the statement only weighs, but the known proof for sofic groups uses whole numbers.

> **The main question of this chapter.** *Let the entries of $A$ have whole-number coefficients. Does $\dim_{N_k}\ker A$ converge to $\dim_N\ker A$ whenever $F/N_k$ converges to $F/N$?* It is open ([page](../../research/kernel-dimensions-pass-to-limits-of-groups.md)).

If the answer is yes, weighing has a reason of its own to be continuous. If it is no, a group can differ in weight from groups that agree with it on larger and larger finite pieces, and no finite piece shows why. What is known: yes if all $F/N_k$ are sofic (Lück, Schick, Elek and Szabó) **[published]**, and yes if the limit is a free group, a group with one relation, or more generally virtually locally indicable (Jaikin-Zapirain and López-Álvarez, same paper) **[published]**. And one more case, with a method that is worth knowing.

## 4.4 Ask the typical group

If a statement cannot be proved for every group, ask whether it holds for *almost every* group. The groups with $d$ generators form a compact space, with the convergence just defined. In a closed part $M$ of it, call a property *typical* if it holds on a set that contains a countable intersection of dense open sets. By Baire's theorem such sets are dense, and countably many typical properties hold together.

A function that can only jump up in the limit is continuous at typical points (Exercise 4.6). This is a fact about functions, not about groups. By Theorem 4.3 it applies to weights of kernels. Norms can only jump *down* in the limit, and the same argument applies to them.

**Theorem 4.4** **[written here]**. *Let $M$ be a closed family of groups with $d$ generators. A typical group $F/N$ in $M$ has this property: for every matrix $A$ whose coefficients are algebraic numbers, $\dim_{N_k}\ker A$ converges to $\dim_N\ker A$ for every sequence in $M$ that converges to $F/N$. The operator norms of such matrices converge too.* ([weights](../../research/kernel-dims-converge-at-free-and-typical-groups.md), [norms](../../research/reduced-norm-is-continuous-at-generic-groups.md))

So properties that pass to such limits pass from a dense set of groups to the typical group. In this way one learns something about groups that permutations cannot imitate, by comparing them with *infinite* groups that are better understood.

**Example.** Let $d \ge 2$, and let $M$ be the closure of the [hyperbolic groups](../thin-triangles.md) with $d$ generators that have no elements of finite order and are not cyclic. A typical group in $M$ has no quotient, except the trivial one, that permutations can imitate. In spite of this its reduced C\*-algebra, which is the closure of $\mathbb C[G]$ in the operator norm and much smaller than $N(G)$, embeds with its trace in an ultraproduct (a limit of a sequence of algebras) of those of such hyperbolic groups, and contains no projections except 0 and 1 **[written here]** ([page](../../research/reduced-norm-is-continuous-at-generic-groups.md); that it has no sofic quotient rests on a preprint of [Sandhu and Thom](https://arxiv.org/abs/2610.24836)). Hyperbolic groups have taken the place of the finite ones. Whether unitary matrices can imitate the typical group is open.

**The typical network.** One can ask the same about networks. Here a *network* is a connected graph in which every node has at most $d$ neighbours, for a fixed $d \ge 3$. In a finite network choose a node at random and look at everything within distance $R$. This gives a probability for each of the finitely many pictures that one can see. Take larger and larger finite networks for which all these probabilities converge, for every $R$. The limit is a *random infinite network*. We say that finite networks imitate it. All these limits form a compact space, so we may ask what is typical in it. One might expect that a typical infinite network cannot be broken at one place, and that one can recognize each node if one looks far enough. The opposite is true.

**Theorem (one cut is enough, and no node is special)** **[written here]** ([page with proof](../what-a-typical-infinite-network-looks-like.md)). *A typical random network that finite networks imitate has this property with probability 1. For every node $x$ and every $n$: (a) there is a single link such that, if it is cut, $x$ and all nodes within distance $n$ of $x$ are in a finite part; (b) there is a symmetry of the network that moves only finitely many nodes and carries $x$ to a node at distance at least $n$.*

![Two equal finite pieces hang at each station](pictures/swap.svg)

*Proof.* Fix $n$ and $k$. Consider the random networks with this property: for some $R$, with probability more than $1 - \tfrac1k$, one can see (a) and (b) for the chosen node and this $n$ inside the picture of radius $R$. Finitely many pictures decide this, so it is an open condition. We show that it is dense. Then by Baire's theorem a typical network satisfies it for all $n$ and $k$, and so (a) and (b) hold at the chosen node with probability 1.

Take a finite network $H$ that is close to a given limit. Its number $N$ of nodes can be as large as we like. Put a new node $t$ on one of its links. A *station* consists of two copies of this network, a node $s$ joined to $t$ and to its double $t'$, and a node $w$ joined to $s$. Put infinitely many stations on a line, join neighbouring nodes $w$, and choose a node at random in one station. This network is in our space, because longer and longer closed rings of stations converge to it. Only the nodes near $t$ or $t'$, and $s$ and $w$, see a difference from $H$. So for large $N$ the new network is close to the given limit. Now let $x$ be a node of a copy at distance at least $n$ from $t$. Cut the link between $t$ and $s$. The copy falls off, and it contains all nodes within distance $n$ of $x$. Next exchange the two copies and leave all other nodes where they are. Then $x$ goes to its double $x'$. The way there leads through $t$, $s$ and $t'$, so its length is twice the distance from $x$ to $t$, plus 2. For fixed $n$ only a bounded number of the $2N + 4$ nodes of a station is left out. So for large $N$ the condition holds.

It remains to go from the chosen node to all nodes. If in a finite network a share $\varepsilon$ of the nodes fails, then at most a share $(d+1)^m\varepsilon$ has a failing node within distance $m$. This passes to limits, and for a typical network $\varepsilon$ can be taken as small as we like. $\square$

The network in the picture has a line that runs through it, but a typical one has not: by (a) no path in it is infinite in both directions. For the same reason exactly one infinite part is left if one removes finitely many nodes. *Typical* speaks about closeness, not about chance. And it depends on the space in which one asks. Infinite random trees form a small part of our space. In a typical one some nodes have two infinite branches, and no symmetry moves these nodes **[written here]** ([page](../../research/symmetries-of-typical-random-networks.md)). There are also random infinite networks that finite networks do not imitate, although the chosen node is not preferred to any other (the word for this is *unimodular*). The first ones are due to [Bowen, Chapman, Lubotzky and Vidick](https://arxiv.org/abs/2408.00110) together with [Bowen, Chapman and Vidick](https://arxiv.org/abs/2501.00173) **[preprint]**; others come from $2V$. *In the space of all unimodular random infinite networks a typical one has nodes that stay in an infinite part whichever link is cut, and nodes that no symmetry moves* **[written here]** ([page](../../research/typical-networks-doubles-or-unique-vertices.md)).

## 4.5 What dies: arithmetic

No matrix of whole numbers has the eigenvalue $\tfrac12$. For such a matrix $A$, $\det(x - A)$ is a polynomial with whole coefficients and leading coefficient 1, and a rational root of such a polynomial is a whole number. By Thom, 2008, the same holds for matrices over $\mathbb Z[G]$ if $G$ is sofic **[published]**.

**Theorem 4.5** **[written here]**, from preprints of OpenAI and of Mghirbi and Douglas **[preprint]**. *For every prime $p$ there is a group $G$ with finitely many generators and a self-adjoint $2 \times 2$ matrix over $\mathbb Z[G]$ (equal to its transpose with every $g$ replaced by $g^{-1}$) that has the eigenvalue $1/p$: it sends some nonzero element of $\ell^2(G)^2$ to its $p$-th part.* ([page](../../research/integral-matrices-can-have-eigenvalue-one-over-p.md))

*Where it comes from.* In a finite model one matrix of whole numbers is seen by two judges, by the real numbers and by the prime $p$, and its determinant ties their opinions together. Over a general group the real side still has a weight. The side of $p$ has none: the coefficient of 1 still satisfies $\tau(ab) = \tau(ba)$, but $\sum a_g^2$ can be 0 modulo $p$, so it measures nothing. OpenAI found groups and elements with $ab = 1$ but $ba \ne 1$ in characteristic 2, and Mghirbi and Douglas did so for every prime; see also [Jaikin-Zapirain](https://arxiv.org/abs/2611.08268) **[preprint]** ([page](../../research/direct-finiteness-fails-in-every-positive-char.md)). From this OpenAI built, for $p = 2$, a projection that weighs more than $d$ on the real side and passes modulo $p$ through only $d$ columns; the same works for every $p$. In a finite system no rank can do that. Theorem 4.5 is a short step from there.

## 4.6 The list

The middle column is our reading of the known proofs, made after the answers were known. Three words need an explanation.

- *Determinant.* For a square matrix $A$ over $\mathbb Z[G]$ without kernel, the Fuglede–Kadison determinant is $\exp \tau(\log |A|)$. For a finite group with $n$ elements it is $|\det A|^{1/n}$.
- *Information* is Shannon's entropy. Colour all places of $G$ at random, independently, by the same lottery. The information of one colour is the entropy of the lottery.
- *The information needed to describe* an action (Rokhlin entropy) is the least entropy of a lottery whose outcomes, read at all places, determine everything.

| Known for sofic groups | The proof uses | For all groups |
|---|---|---|
| $ab = 1$ implies $ba = 1$, characteristic 0 | dimension | **true** (Theorem 4.1) |
| Equations as in Theorem 4.2 can be solved | topology of unitary matrices, and dimension | **true** **[preprint]** |
| $\limsup$ of weights of kernels | dimension | **true** (Theorem 4.3) |
| $ab = 1$ implies $ba = 1$, characteristic $p$ | dimension over the field with $p$ elements | **false** **[preprint]** ([page](../../research/direct-finiteness-fails-in-every-positive-char.md)) |
| Determinants of whole-number matrices are at least 1 | arithmetic | **false** **[preprint]** ([page](../../research/determinant-conjecture-counterexample-exists.md)) |
| Eigenvalues of such matrices are algebraic integers | arithmetic | **false** (Theorem 4.5) |
| A positive $L^2$-Betti number of a finite complex shows in the homology of some finite covering (known if the group is *residually finite*) | arithmetic, for uniformity | **false** **[written here]**, from the preprints named at Theorem 4.5 ([page](../../research/vanishing-homology-in-all-covers-positive-l2-betti.md)) |
| A local rule that never merges two patterns reaches every pattern | counting | **false** **[preprint]** ([page](../../research/some-group-is-not-surjunctive.md)) |
| The information needed to describe independent random colours at all places equals the information of one colour | counting | **false** **[written here]**, from the preprints named at Theorem 4.5 ([page](../../research/tester-host-has-zero-rokhlin-entropy.md)) |
| Random colourings with different amounts of information per place are different as actions | counting | **false for some group**, as reported in November 2026, with a Lean proof that we have not run ([page](../../research/burton-group-has-all-bernoulli-shifts-isomorphic.md)) |
| Weights of kernels converge | arithmetic, for uniformity | **open** (4.3) |

Two warnings. First, *failure does not begin exactly at the groups that cannot be imitated.* The wreath products of Kun and Thom with two-state lamps over a residually finite group are not sofic **[preprint]**. Still they satisfy the fourth row over every field, and the one from their Theorem E also satisfies the eighth row **[written here]** ([page](../../research/kun-thom-wreath-stably-finite.md), [page](../../research/surjunctive-nonsofic-group-exists.md)). The group on the line at the end of Section 3.4 satisfies the fourth row as well. So a false theorem can still hold for some groups that cannot be imitated, and we do not know for which. Second, *not everything about the trace survives.* Matrices of all sizes obey inequalities that fail in some infinite systems with a trace ([Ji, Natarajan, Vidick, Wright and Yuen](https://arxiv.org/abs/2001.04383)) **[preprint]**. That is the subject of Chapter 7.

## 4.7 Portrait of a group without finite pictures

Brin's group $2V$ is the best example that we have. No unitary matrices imitate it: it is not sofic, not hyperlinear and not MF **[Lean]** ([page](../../research/brin-2v-trivial-maps-to-matrix-ideal-quotients.md)). Whether invertible matrices with the rank distance can imitate it is open. What can one still say?

- *It is concrete.* A move is a finite table that replaces first digits of two strings. Tables can be multiplied and compared by hand (Chapter 8).
- *It is simple, and finitely many relations describe it* **[published]** ([page](../../research/brin-groups-nv-are-fp-and-simple.md)). So it is alone: a group that agrees with $2V$ on a certain finite piece, and is generated by it, *is* $2V$. Approximation by other groups with the same finite pieces says nothing new.
- *What it acts on.* Whenever it acts on a CAT(0) space built from cubes (no positive curvature and no holes, for example a tree), some point is fixed by the whole group **[written here]** ([page](../../research/brin-thompson-2v-has-property-fw.md)). This rests on another result of the project, that $2V$ has Kazhdan's property (T).
- *What it contains.* All groups with finitely many generators in which some pairs of generators commute and there are no other relations ([Salo](https://arxiv.org/abs/2103.06663)) **[preprint]**.
- *How it weighs.* Its first $L^2$-Betti number is 0, and for every action on a space of total volume 1 that preserves volume and in which each $g \ne 1$ moves almost every point, the orbits can be connected with hardly more lines than for the whole numbers (cost 1) **[written here]** ([page](../../research/micro-supported-groups-have-fixed-price-one.md)). For $V$ and other topological full groups this is due to [Slutsky](https://arxiv.org/abs/2607.20273) **[preprint]**.
- *What it costs.* $N$ copies of a move cost about $\log N$ letters (Chapter 3).

This is the general method. *Instead of one finite picture that shows everything, use many partial views, each of them exact:* its algebra with the trace, the spaces on which it acts, the groups inside it, its neighbours in the space of groups, its largest quotient that can be imitated (Chapter 5), the length of its words, and its shape from far away (4.9).

## 4.8 Throw points at random

The trace of Section 4.2 gives the number 1 to the move 1 and the number 0 to every other move. It is one of many. A *character* of a group is a function $\tau(g) = \langle gv, v\rangle$ that takes the same value on conjugate elements. Here the group acts on a Hilbert space by linear maps that keep lengths, and $v$ is a vector of length 1. An average of two characters is again a character. Those that are not an average of two others are called *basic*. The constant 1 is basic, and it says nothing. Every imitation by unitary matrices leaves a character behind, the limit of the averages of the diagonal entries. So a list of all basic characters tells how a group can appear in systems with a trace, finite or not.

There is a third kind, and it needs no algebra. Let the group move the points of a space, and throw a point at random by a law that the moves do not change. Then $\tau(g)$, the chance that $g$ leaves the point where it is, is a character. So is the chance that $g$ fixes $k$ points that are thrown independently.

Can there be more? Let a countable group act on the Cantor set, the space of all endless sequences of digits 0 and 1, such that every orbit comes near every point. Suppose that the action is *almost finite*: the space can be cut into finitely many towers of pieces, on which the group acts almost like a permutation of the levels, with as small an error as one likes. All free actions of this kind of the group $\mathbb Z^2$ are almost finite **[published]**. Look at all rearrangements of the space that agree near each point with some element of the group, and let $A$ be generated by those that move three pieces in a ring.

**Theorem 4.6 (conjectured by Dudko and Medynets)** **[written here]** ([page](../../research/characters-of-full-groups-of-almost-finite-systems.md)). *The basic characters of $A$ are the constant 1, the trace of Section 4.2, and the chances that $g$ fixes $k \ge 1$ random points, thrown independently, each by a law that the action does not change and that is not an average of two others. There are no more.*

[Dudko and Medynets](https://arxiv.org/abs/2602.16885) proved this for a single map and its powers, and for the full groups of Bratteli diagrams **[preprint]**, and part of the proof is theirs. For Thompson's group $V$ no law of throwing points stays unchanged. There the constant 1 and the trace are the only basic characters ([Dudko and Medynets](https://arxiv.org/abs/1212.1230)) **[published]**. So in the limit of any imitation of $V$ all moves other than 1 have the same average on the diagonal.

**Throw a tiling at random.** Whether there is a law that the moves do not change can depend on what is thrown. A *tile* is a finite set in a group whose translates can fill the group so that each element is covered exactly once. Is there a law for throwing such a filling that does not change when the group moves it? If the group is amenable, there always is one, because the fillings form a compact Hausdorff space ([proof](../small-edges.md)). Otherwise it can be missing. *Take a group $G$ with two generators in which every element has finite order. It is amenable exactly if for every finite abelian group $F$ every tile of $G \times F$ has such a law* **[written here]** ([page](../../research/tiles-without-invariant-random-tilings.md)). So the tiles notice that a free Burnside group with two generators and a large odd exponent is not amenable (a theorem of Adian), although it contains no free group with two generators.

*A ruler with five marks.* For these Burnside groups one sees the reason, and no factor $F$ is needed. The differences of the marks 0, 1, 2, 6, 9 are all the numbers from 1 to 9. Let $a$ have order at least 10, and let a tile $T$ contain $1, a, a^2, a^6, a^9$. Call $c$ the start of the translate $cT$. Among the ten points $g, ga, \dots, ga^9$ at most one can be a start, because any two of these ten translates overlap. If the law does not change when the group moves the filling, every point is a start with the same probability, and this is $1/|T|$, since each point is covered once. So $|T| \ge 10$. In an amenable group every such tile obeys this. *But a free Burnside group with at least two generators and a large odd exponent has such a tile with at most eight elements* **[written here]** ([page](../../research/small-tiles-without-invariant-random-tilings.md)). So there is no such law for this tile.

![Five marks measure every distance from 1 to 9, so two copies start at least ten apart](pictures/ruler.svg)

## 4.9 Look from far away

Here is one more view that needs no finite model. A group with finitely many generators has a shape: the distance between $g$ and $h$ is the number of letters in the shortest word for $g^{-1}h$. Two groups *look the same from far away* if there is a map from one to the other that changes large distances at most by a bounded factor and comes near every element. (The usual word is *quasi-isometric*.) Other generators for the same group do not change this view.

It shows a lot. If the number of elements within distance $n$ of 1 grows at most like a power of $n$, then the group has a nilpotent subgroup of finite index (Gromov 1981) **[published]**. It does not show whether there are finite pictures. Some infinite simple groups look from far away like the product of two free groups (Burger and Mozes 2000) **[published]**. The product has many exact finite pictures, and an infinite simple group has none.

**One network, two answers.** Even from close by one does not see everything. Draw a point for each element of a group and a line from $g$ to $gs$ for each generator $s$, and forget which line belongs to which generator. *There are two groups with finitely many generators and relations that give exactly the same network, with this difference: permutations can imitate both, but matrices with small error on every vector (MF) can imitate only one of them* **[written here]** ([page](../../research/mf-not-visible-in-unlabelled-cayley-graphs.md), [more on blurred views](../new-branches/blurred-glasses.md)).

*Where the difference hides.* Both groups contain a group $P$ and a group $A$ with 16 elements. In the network one sees clusters of 16 points, the translates of $A$. In the first group $P$ commutes with $A$. In the second one conjugation by $P$ moves some elements of $A$ to others. The network does not notice this, because it changes only the names of the 16 points. Matrices do notice it. Some element $t$ squeezes $P$ into a part $T = tPt^{-1}$ of itself. Let $P$ act by conjugation on the space of all matrices of one size. What $P$ fixes, $T$ fixes too, and the two fixed spaces have the same dimension, because $P$ and $T$ are conjugate. So they are equal. But in the second group one can build from $A$ a projection that $T$ fixes and $P$ moves, if a certain element $c \ne 1$ of $A$ is not sent to 1. So $c$ is sent to 1. For matrices with small errors one needs in addition that $P$ is rigid (Chapter 6). The step with the fixed spaces is due to [Eckhardt](https://arxiv.org/abs/2608.28772) **[preprint]**.

How much is lost at a great distance? Let us ask the nilpotent groups themselves. If such a group has finitely many generators and no elements of finite order, we can fill the gaps between its elements and get a continuous space, a simply connected nilpotent Lie group. Different groups can fill up to the same space, and then they look the same from far away.

![Sheets with and without a twist](pictures/sheets.svg)

Think of a stack of flat sheets that slide over each other as you walk forward. For example, let there be five directions $a, y_1, y_2, y_3, y_4$ with the rules $[a, y_1] = y_2$, $[a, y_2] = y_3$, $[a, y_3] = y_4$, and let all $y_i$ commute with each other. Now give the sheets a slight twist, by one more rule $[y_1, y_2] = y_4$. On a walk of length $n$ the first three rules can carry you about $n^4$ far in the direction $y_4$, but the twist adds only about $n^3$. So from very far away the twist blurs, and the twisted stack seems to be the flat one.

Call a nilpotent Lie group a *flat stack* if it looks the same at every scale (it is a Carnot group), and if all its directions but one form an abelian normal subgroup.

**Theorem 4.7 (what is not lost)** **[written here]**. *1. If two simply connected nilpotent Lie groups of dimension at most six look the same from far away, then they are the same group* ([page](../../research/qi-nilpotent-lie-groups-up-to-dim-six-isomorphic.md)). *2. If a simply connected nilpotent Lie group of any dimension looks from far away like a flat stack, then it is this flat stack* ([page](../../research/abelian-by-line-cone-first-deformation-qi-invariant.md)). For part 1, theorems of Pansu, Shalom and Sauer separate all but three pairs of groups in dimension six **[published]**. The new argument is needed for these three, and for one pair in dimension five. For the simplest flat stacks, such as the spaces $\mathbb R^k$, part 2 was known before.

*The idea for the second part.* Look at two different distances at once, a shorter one forwards and a longer one along the sheets. If they are chosen well, the first of the lost rules can still be seen. In the limit a map that keeps large distances turns into a wave: something is transported and conserved, and the lost rule comes back as a gain or a loss of what the wave carries ([page](../../research/qi-two-speed-limits-give-conservation-laws.md)). In the example it would be a wave that never breaks and still loses energy, and there is no such wave ([page](../../research/nilpotent-l56-and-l57-are-not-quasi-isometric.md)).

*A far view that cannot bend.* Stacks are flexible: a map may push each sheet by a different amount. The far view of other groups (their *asymptotic cone*) is stiff. Every map of it to itself that changes distances at most by a bounded factor is a translation followed by an automorphism, and even locally its smooth symmetries form a family of finite dimension. An example is the group of upper triangular real $n \times n$ matrices with 1 on the diagonal, for $n \ge 4$. If two simply connected nilpotent Lie groups with a stiff far view look the same from far away, then the map between them is straight in its coarsest part, up to a tremble whose average size stays bounded. *If moreover the groups have class at most 5 (all commutators of six elements, one inside the other, are trivial), then they are the same group* **[written here]** ([page](../../research/rigid-cone-nilpotent-groups-qi-iff-isomorphic.md)).

*What this does not say.* The method for stacks compares two twisted stacks, too, but it sees only the first trace of the twist, and only for stacks of this kind. That two simply connected nilpotent Lie groups which look the same from far away are always the same is a conjecture ([Cornulier's survey](https://arxiv.org/abs/1212.2229), Conjecture 19.114). A [preprint of Das](https://arxiv.org/abs/2611.12009) announces a proof for the spaces that belong to finitely generated nilpotent groups without elements of finite order. The [page](../../research/nilpotent-l56-and-l57-are-not-quasi-isometric.md) on the example names a point that has to be cleared up before we can use it.

*A far view that bends.* The Heisenberg group has three directions $x$, $y$, $t$ and one rule, $[x, y] = t$. All points with the same $x$ and $y$ form a *vertical line*. To go up by $t$ along such a line costs only about $\sqrt t$ steps. Take a map that changes no distance by more than a fixed factor. Does it have to carry vertical lines near vertical lines? No. *There is such a map of the Heisenberg group onto itself after which no vertical line stays within a bounded distance of a vertical line* **[written here]** ([page](../../research/nilpotent-qi-may-lose-fibres-logarithmically.md), part 3). It comes from a flow.

![Vertical lines before and after the flow](pictures/flow.svg)

The picture is exact. It shows the plane $x = 0$, which the flow carries into itself. There each point moves to the right at its own height, with a speed that is about its distance from the origin. The red line becomes the curve $y = c\,(1 + t^2)^{1/4}$ with $c = 1.046\dots$; the dashed curves show it on its way. So at height $t$ it has moved by about $\sqrt t$, and this is as far as the height itself is away. The question whether such a map exists is from [Xie](https://arxiv.org/abs/1308.3034) (Section 3). We found no earlier answer.

## 4.10 Put the elements in order

A *left order* of a group is a total order of its elements in which $g < h$ implies $fg < fh$ for all $f$. Call $g$ positive if $g > 1$. An order can replace finite pictures: it gives $ba = 1$ whenever $ab = 1$ in the group algebra over a field **[published]**, for the reason in Section 3.4. (It does not make a group imitable: the group on the line in that section has a left order. Compare two moves at the first point of a dense sequence where they differ.)

How many orders does a group have? Fix a whole number $n \ne 0$. Let $G_n$ consist of all pairs $(x, k)$, $k$ a whole number, $x$ a fraction whose denominator is a power of $n$, with $(x,k)(x',k') = (x + n^k x', k + k')$. $G_1$ is $\mathbb Z^2$, and $G_{-1}$ is the fundamental group of the Klein bottle. For $n \ge 2$, $(x,k)$ is the map $y \mapsto n^k y + x$. Put $[k] = \frac{n^k - 1}{n - 1}$, and $[k] = k$ if $n = 1$.

**Theorem (orders on a circle).** *Let $n \ge 1$. Each direction $\theta$ on the circle gives an order: $(x,k)$ is positive if $x \cos\theta + [k] \sin\theta > 0$. If $\tan\theta$ is rational or infinite, this leaves some signs open, and there are two orders: take the signs just after $\theta$, or just before. There are no other orders. For $n < 0$ there are exactly four.*

![All orders of these groups in one picture](pictures/orders.svg)

An order is *lonely* if finitely many of its inequalities determine it. For $n \ge 1$ none is: they always leave a whole arc. The group acts on its orders ($h$ becomes positive if $g^{-1}hg$ was): $(x,k)$ carries $\tan\theta$ to $n^k \tan\theta + (n-1)x$. For $n = 1$ nothing moves. For $n \ge 2$ the whole group fixes exactly four orders, two at the top and two at the bottom, where $\tan\theta$ is infinite. For $n < 0$ all four are lonely, and $(0,1)$ swaps them in pairs.

*Proof that there are no others.* Any two fractions have a common multiple, so all $(x,0)$ with $x > 0$ have the same sign. We may assume that they are positive; otherwise reverse the order. If $(x,k) > 1$ and $d > 0$, then $(x+d,k) = (d,0)(x,k) > (d,0) > 1$. So there are thresholds $c_k$, perhaps infinite: $(x,k) > 1$ for $x > c_k$, and $(x,k) < 1$ for $x < c_k$.

Let $n \ge 2$. If $c_1 = \pm\infty$, all $(x,1)$ have the same sign, and we are at the top or the bottom. If not, multiplying gives, as the fractions $x$ are dense in the line, $c_k + n^k c_1 = c_{k+1} = c_1 + n c_k$. So $c_k = c_1[k]$ and $\tan\theta = -c_1$. For $n = 1$ first allow all fractions $x$: call $(x,k)$ positive if a positive multiple in $\mathbb Z^2$ is. Then $c_{k+1} = c_k + c_1$, so $c_k = c_1[k]$ again. The elements exactly on the thresholds form a group in which $k$ determines $x$. If it is not trivial, it is a copy of $\mathbb Z$, and $\mathbb Z$ has two orders.

Let $n < 0$. The inverse of $(x,1)$ is $(x/|n|, -1)$. If some $(x,1) > 1$, then $(y,-1) < 1$ for all large $y$, so for all $y$, and so all $(x,1) > 1$. Hence the signs of $(1,0)$ and $(0,1)$ determine the order. All four choices occur: look first at the sign of $k$, and if $k = 0$, at the sign of $x$. $\square$

For $n = 2$ all this is due to Rivas ([arXiv:0907.4340](https://arxiv.org/abs/0907.4340)), who says that it extends to many similar groups; groups with finitely many orders were classified by Tararin **[published]**. This proof is **[written here]**; the [longer version](../orders-you-can-see.md) has the details.

*With weak eyes.* Suppose that one may ask "is $g > 1$?" only for elements $g$ of length at most $r$. How many orders can one still tell apart? For $\mathbb Z^2$ about $r^2$, because each question cuts the circle at a fraction, and so many fractions can be seen. *Now take any group with a left order that is built from finitely many cyclic groups, one on top of the other (a polycyclic group). Then the number is bounded, or it lies between $c\,r^2$ and a power of $r$, or it grows exponentially.* So growth like $r$ does not occur **[written here]** ([note with a picture](../orders-you-can-tell-apart.md)).

## 4.11 Groups of closed spaces

The loops in a closed space, up to deformation, form a group. If the space looks very regular, does its group behave well? Does it have finite pictures? Here are three answers.

**A round horizon.** From far away (Section 4.9) a hyperbolic group shows a horizon, its *boundary at infinity*. If the group belongs to a closed Riemannian manifold of dimension $n$ with negative curvature, the horizon is a sphere of dimension $n - 1$. Is it true the other way round: does a round horizon come from such a smooth space? No, not even if the group belongs to a closed manifold that is negatively curved in the sense of triangles (locally CAT($-1$): small triangles are at least as thin as in the hyperbolic plane). *In every dimension $n \ge 4$ there is a closed smooth manifold with such a metric and with a sphere as its horizon that has no Riemannian metric of nonpositive curvature. Its group is not even contained in the group of a complete Riemannian manifold of nonpositive curvature, of any dimension* **[written here]** ([page](../../research/smooth-cat-minus-one-n-manifolds-not-riemannian.md), [construction](../../research/triangle-complexes-in-closed-cat-minus-one-manifolds.md)). The question is from [Davis, Januszkiewicz and Lafont](https://arxiv.org/abs/1002.4235). In dimension at most 3 there is no such closed manifold. Nor does a round horizon give finite pictures: *in every dimension $n \ge 4$ there is a closed smooth manifold with a metric with thin triangles (locally CAT($-1$)) and with a sphere as its horizon whose group is not sofic* **[written here]**, from the theorem of [Sandhu and Thom](https://arxiv.org/abs/2610.24836) **[preprint]** ([page](../../research/closed-cat-minus-one-n-manifold-group-not-sofic.md)).

**The way through cubes.** Not every hyperbolic group can be imitated by permutations ([Sandhu and Thom](https://arxiv.org/abs/2610.24836)) **[preprint]**. How can one see that a given one has many exact finite pictures? A strong way leads through cubes. Suppose that the hyperbolic group acts on a simply connected space which is built from cubes and is nowhere positively curved (a *CAT(0) cube complex*), properly and with a compact quotient. Then it is a group of matrices ([Agol](https://arxiv.org/abs/1204.2810), Theorem 1.1 and Corollary 1.2), and so it is residually finite **[published]**. The groups of closed hyperbolic manifolds of dimension three act in this way ([Bergeron and Wise](https://arxiv.org/abs/0908.3609), Theorem 5.3, after Kahn and Markovic) **[published]**.

A few bad points can close this way. [Manning and Ruffoni](https://arxiv.org/abs/2601.02655) built closed spaces of dimension three with thin triangles (locally CAT($-1$)) that are manifolds except at finitely many points, and whose groups have no proper action on any CAT(0) cube complex **[preprint]**. They asked whether such spaces can also be glued from hyperbolic polyhedra. *They can* **[written here]** ([our example](../../research/piecewise-hyperbolic-3-pseudomanifold-not-cubulable.md); a shorter answer, [for their own spaces](../../research/cone-offs-piecewise-hyperbolic-cat-minus-one.md)). They also ask whether the groups of their spaces are residually finite. We know no answer.

![How the pattern is built: each triangle gets a tetrahedron on both sides, and more tetrahedra fill the gaps](pictures/four-tetrahedra.svg)

*How our example is built.* Take a complex $K$ of triangles whose group is infinite, but has a fixed point whenever it acts on a CAT(0) cube complex. Every triangle of $K$ gets a tetrahedron on each side. Two triangles with a common edge give four tetrahedra along this edge (in the real examples there are many more), and further tetrahedra fill the gaps, until they close up around it. Around a corner of $K$ the tetrahedra form a cone over a closed surface. Where this surface is not a sphere, the space is not a manifold. All this is only a plan, and the shapes in the picture mean nothing: the plan tells how copies of one hyperbolic block are glued. In the space that comes out, $K$ keeps its own metric, and its group is a subgroup of the whole group. But an infinite group with a fixed point does not act properly. So the whole group has no proper action on a CAT(0) cube complex.

**Cones over tori.** Other spaces that are manifolds except at finitely many points can have a hyperbolic group that is not even sofic. *There is a compact 3-manifold whose boundary consists of tori, with this property: glue a cone over each torus. The universal covering of the space that comes out can be contracted to a point, and the group of the space is hyperbolic, but not sofic* **[written here]** ([page](../../research/aspherical-3-pseudomanifold-hyperbolic-nonsofic.md)). This rests on the theorem of Sandhu and Thom **[preprint]** and joins constructions of others, which the page names. If one fills each torus with a solid torus instead, the group is always residually finite, like the group of every compact 3-manifold **[published]**. We do not know whether these spaces have a metric with thin triangles like those of Manning and Ruffoni. If cones over other closed surfaces are allowed, too, then there is a space with such a metric whose group is not sofic **[written here]**, again from the theorem of Sandhu and Thom ([page](../../research/two-complexes-in-cat-minus-one-3-pseudomanifolds.md)).

**A closed world without coverings.** A closed manifold is *aspherical* if its universal covering can be contracted to a point. Then the group determines the manifold up to deformation. In the dimensions 1, 2 and 3 such a group is always residually finite (in dimension 3 by Hempel and the geometrization theorem) **[published]**. So the manifold has many finite coverings. From dimension 4 on this can fail completely.

**Theorem (one copy is enough)** **[written here]** ([construction](../../research/closed-aspherical-n-manifold-generated-by-copies.md), [one copy](../../research/fp-groups-as-aspherical-manifold-groups-mod-copies.md)). *Let $H$ be a nontrivial group that belongs to a finite two-dimensional complex whose universal covering can be contracted to a point, and let $n \ge 4$. Then there is a closed aspherical smooth manifold of dimension $n$ whose group contains a copy of $H$ with this property: if all elements of this copy are made equal to 1, the whole group becomes trivial.*

Take for $H$ an infinite simple group of Burger and Mozes that belongs to such a complex, the quotient of a product of two trees **[published]**. Every homomorphism from $H$ to a finite group is trivial, and so is every homomorphism to matrices over a field. So a homomorphism from the big group to such a group is trivial on the copy of $H$, and then everywhere. *There is a closed aspherical manifold of dimension 4 that has no connected finite covering except itself.*

![Four regions around the circle x, and the surface F over them](pictures/four-regions.svg)

*The heart of the construction.* Thicken the complex of $H$ to a manifold $V$ of dimension 4 with a boundary. The reflection trick of Davis builds a closed aspherical manifold out of copies of $V$, glued along pieces of their boundaries. But in its usual form something infinite is left when the copies of $H$ die. The way out that is used here is an element $h \ne 1$ of $H$ that commutes with something outside of $H$; the usual form has no such element. Choose a circle $x$ in the boundary of $V$ that represents $h$, divide the boundary near $x$ in a new way, and put other blocks between the copies of $V$. (There are four copies.) Four regions $W_1, D_1, W_2, D_2$ stand in a cycle around a disc $E$ (left), and all four, with the walls between them, run along the whole circle $x$ (middle; the two ends of the tube are joined). Over each of the four walls the trick puts a surface $A$ with two handles. Together with two copies of $E$ and four strips they form a closed surface $F$ with eight handles (right; two of the four surfaces $A$ are hidden behind). The product of $x$ and $F$ lies in the new space. So $h$ commutes with every loop on $F$. Along this product one can glue in a block that dies as soon as $x$ dies. Now let one copy of $H$ die. Then $x$ dies, so this block dies, and with it all loops on $F$. From there one block after the other dies. When all blocks between the copies of $V$ are dead, these copies are joined so closely that they have one and the same group. One of them is dead, so all are.

**Any finite pictures you like.** The same construction does more. *For every group $\Gamma$ with a finite presentation there is a closed aspherical manifold of dimension 4 whose group has the same finite quotients as $\Gamma$, and the same homomorphisms to matrices over fields* **[written here]** ([page](../../research/fp-groups-as-aspherical-manifold-groups-mod-copies.md)). So a closed aspherical manifold can have whatever finite pictures a finite presentation can have. For $\Gamma = \mathbb Z$ they are the finite cyclic groups and nothing else.

*The idea.* Let $E$ be the simple group from above. Take a free group on the generators of $\Gamma$. Where $\Gamma$ asks for a relation $r = 1$, do not make $r$ equal to 1, but glue in a copy of $E$, so that $r$ becomes an element of it. This gives a group $H$ that belongs to a complex as in the theorem. In a finite group the copies of $E$ die by themselves. Then every $r$ dies, and what is left of $H$ is $\Gamma$. The construction above puts $H$ into the group of a manifold, and when the copies of $E$ die there, nothing but $\Gamma$ is left there, too.

By a theorem of [Bridson and Wilton](https://arxiv.org/abs/1401.2273) no algorithm decides whether a finite presentation gives a group with a finite quotient other than 1 **[published]**. *So no algorithm decides whether a closed aspherical manifold of dimension 4, given by a triangulation, has a connected finite covering other than itself* **[written here]** (same page).

*Who has read this.* Two AI referees, independent of each other, have checked the construction in full and found it correct, for four copies of $H$ instead of one. The second one asked for three additions, which are made and which nobody has read again. It also named the step that an expert should check first: that the product of $x$ and $F$ loses none of its loops in the new space. That one copy is enough, and the theorem on $\Gamma$, were checked by two AI referees, one after the other, and found correct; the last changes of wording have not been read again. The writer of the book has read both proofs once, the first one before the additions, and found no error. The result on cones over tori above was read in full by one AI referee, who closed a gap in the proof; a second AI agent checked that part. The writer has not checked it. No human expert has read any of these proofs.

## Exercises

**4.1.** Let $G$ be finite with $n$ elements. Show that the weight of a subspace as in 4.2 is its dimension divided by $n$. Find all weights for the group with 3 elements. Find a finite group for which some multiple of $1/n$ between 0 and 1 is not a weight.

**4.2.** Prove $\tau(ab) = \tau(ba)$ for $a, b$ in the group ring.

**4.3.** Let $g$ have order $n$. Show that the kernel of $1 - g$ has weight $1/n$. Show that it has weight 0 if $g$ has infinite order.

**4.4.** Let the cyclic groups $\mathbb Z/k$, each with one generator, converge to $\mathbb Z$. Verify the convergence of weights for $A = 1 - g$, and for any polynomial in $g$.

**4.5.** Where does the proof of Theorem 4.1 fail over the field with $p$ elements? Which of the two properties of the trace is lost?

**4.6.** Let $f$ be a bounded real function on a compact metric space with $\limsup f(x_k) \le f(x)$ whenever $x_k \to x$. Show that the set of points where $f$ is not continuous lies in a countable union of closed sets without interior.

**4.7.** Take the $3 \times 3$ matrices of whole numbers with 1 on the diagonal and 0 below it. Let $a$ have one more 1 at the place $(1, 2)$, and $b$ one at the place $(2, 3)$. Compute $a^nb^na^{-n}b^{-n}$. How many letters are enough to reach the number $n^2$ in the corner $(1, 3)$?

*Hints.* 4.1: the even permutations of 5 points, and $2/60$. 4.3: a square-summable function that is constant along infinite orbits is 0. 4.4: a polynomial has finitely many roots. 4.5: $\sum a_g^2$ can be 0. 4.6: for rational $q$ look at the boundary of the set where $f \ge q$. 4.7: $4n$. This is why $[a, y_1]$ grows like the square of the distance.

## What we do not know

- **The main question** of 4.3.
- **Which eigenvalues occur?** Which numbers are eigenvalues of whole-number matrices over groups? All algebraic numbers occur **[written here]**, from the preprints named at Theorem 4.5 ([page](../../research/integral-matrices-can-have-eigenvalue-one-over-p.md)). Dodziuk, Linnell, Mathai, Schick and Yates conjecture that no others do.
- **Without torsion.** Is there a group without elements of finite order that has a whole-number matrix with the eigenvalue $1/p$? The construction needs such elements.
- **One group, one theorem.** Does $ab = 1$ imply $ba = 1$ for $2V$ over the field with 2 elements? If the determinants over $2V$ behave as over sofic groups, then yes **[written here]** ([page](../../research/brin-2v-determinant-bound-forces-finiteness.md)).
