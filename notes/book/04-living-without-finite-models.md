# Chapter 4. Living without finite models

*The question of this chapter: how do we study an infinite group if nothing finite can imitate it?*

The marks **[published]**, **[preprint]**, **[written here]**, **[Lean]** and **[guess]** are explained in the [preface](README.md). The chapter follows the programme page [Life after sofic](../new-branches/life-after-sofic.md), which has more for experts. A longer list of theorems that needed finite models, with sources, is on the page [What were finite models needed for?](../new-branches/what-finite-models-were-for.md)

## 4.1 The short answer

An infinite group cannot be counted, but it can still be *weighed*. Every group acts on its own space of square-summable functions, and there one can say "this part is one third of the whole". No finite model is needed for that.

What is lost is *arithmetic*. A finite model is made of whole numbers, and a whole number that is not 0 is at least 1 in size. Infinite systems need not obey such a rule.

So here is the guide for this chapter. *A theorem whose proof only weighs should survive. A theorem whose proof counts, or uses whole numbers, can break.* This is a guide and not a theorem. We try it on eleven cases, and we shall meet a question that it does not decide. *Weighing* here means over the real or complex numbers. Over a field with $p$ elements a general group has no scale (4.5).

![Four things that a finite model gives](pictures/four-pillars.svg)

## 4.2 How to weigh

Let $\ell^2(G)$ be the space of all functions $\xi : G \to \mathbb C$ for which the sum of all $|\xi(g)|^2$ is finite. The group acts on it from the left and from the right. Write $\delta_g$ for the function that is 1 at $g$ and 0 elsewhere. Let $N(G)$ be the algebra of all bounded operators on $\ell^2(G)$ that commute with the action from the right. It contains the group ring $\mathbb C[G]$, acting from the left. For $T$ in $N(G)$ put

$$ \tau(T) = \langle T\delta_1, \delta_1\rangle . $$

This number is called the *trace*. For $a = \sum a_g g$ in the group ring it is simply the coefficient $a_1$. Two properties do all the work **[published]**:

- $\tau(ST) = \tau(TS)$;
- $\tau(T^*T) = |T\delta_1|^2$, and this is 0 only if $T = 0$.

A closed subspace of $\ell^2(G)$ that is carried to itself by the action from the right has a *weight*, or *dimension*: the trace of the orthogonal projection onto it. It is a number between 0 and 1. If $G$ is finite, it is the usual dimension divided by the number of elements of $G$. For $n \times n$ matrices over the group ring one uses $\ell^2(G)^n$ and adds up the traces on the diagonal, so weights lie between 0 and $n$.

**Theorem 4.1 (Kaplansky)** **[published]**. *Let $G$ be any group. If $a, b$ in $\mathbb C[G]$ satisfy $ab = 1$, then $ba = 1$.*

*Proof.* Put $f = 1 - ba$. Then $f^2 = f$, because $b(ab)a = ba$. And $\tau(f) = 1 - \tau(ba) = 1 - \tau(ab) = 0$. Let $p$ be the orthogonal projection onto the range of $f$. It lies in $N(G)$. As $f$ is the identity on its range, $fp = p$. As the range of $f$ lies in the range of $p$, $pf = f$. So $\tau(p) = \tau(fp) = \tau(pf) = \tau(f) = 0$. But $p = p^*p$, so $p = 0$, and $f = 0$. $\square$

The same holds over every field of characteristic 0, because the finitely many coefficients lie in a field that embeds in $\mathbb C$.

Compare this with the proof in Chapter 1. There, matrices of finite size did the job, and the group had to be sofic. Here the group brings its own scale. The proof is shorter and holds for all groups.

The same change of view settled a much harder question in 2026.

**Theorem 4.2 (OpenAI)** **[preprint]**. *Let $G$ be any group, and let $w(t) = 1$ be an equation with coefficients in $G$ in which the exponents of the unknown $t$ do not add up to 0. Then the equation has a solution in some group that contains $G$.* ([page](../../research/kervaire-laudenbach-nonsingular-conjecture.md), and for systems of equations [here](../../research/nonsingular-systems-over-groups-are-solvable.md))

For groups that unitary matrices can imitate (hyperlinear groups) this was known: one solves the equation in the unitary matrices, by a topological argument of Gerstenhaber and Rothaus. The new proof still uses the topology of unitary matrices, but they no longer imitate $G$. All it needs from $G$ is the trace of its own algebra.

## 4.3 Half of a limit theorem

Finite models also served to compute. Take a matrix with whole-number coefficients over a residually finite group, and a decreasing chain of normal subgroups of finite index with trivial intersection. Lück's approximation theorem says that the weight of the kernel is the limit of the ordinary dimensions over the finite quotients, each divided by the order of the quotient **[published]**. What can be said for limits of arbitrary groups?

Let $F$ be a free group with finitely many letters. A group with chosen generators is a quotient $F/N$. Say that $F/N_k$ *converges* to $F/N$ if for every length $L$ the words of length at most $L$ that are trivial in $F/N_k$ are, for all large $k$, the same as those in $F/N$. For a matrix $A$ over $\mathbb C[F]$ let $\dim_N \ker A$ be the weight of its kernel over the group $F/N$.

**Theorem 4.3 (the half that is free).** *If $F/N_k$ converges to $F/N$, then $\limsup \dim_{N_k} \ker A \le \dim_N \ker A$. Nothing is assumed about the groups.*

*Proof.* Choose $c$ so large that $B = A^*A/c$ has norm at most 1 over every quotient of $F$, and put $C = 1 - B$. The powers of $C$ decrease to the projection onto the kernel of $A$. So for every $m$ the weight of the kernel is at most $\tau(C^m)$, and over $F/N$ these numbers come as close to it as we like. But $\tau(C^m)$ depends only on finitely many words. So for each fixed $m$ it is the same over $F/N_k$ and over $F/N$ as soon as $k$ is large. $\square$

The proof looks at finitely many products at a time and needs no finite model. (The general statement is Proposition 7.2 of [Jaikin-Zapirain and López-Álvarez](https://arxiv.org/abs/1810.12135). For the first $L^2$-Betti number it is due to Pichot, 2006.)

Is there equality in the limit? Finite models give it by arithmetic. The product of the nonzero eigenvalues of a whole-number matrix is, up to sign, a whole number that is not 0. So, if the norm is bounded, only a small share of the nonzero eigenvalues can be close to 0, with a bound that does not depend on the size. Our guide does not decide the general case: the statement only weighs, but the known proof for sofic groups uses whole numbers.

> **The main question of this chapter.** *Let the entries of $A$ have whole-number coefficients. Does $\dim_{N_k}\ker A$ converge to $\dim_N\ker A$ whenever $F/N_k$ converges to $F/N$?* It is open ([page](../../research/kernel-dimensions-pass-to-limits-of-groups.md)).

If the answer is yes, weighing has a reason of its own to be continuous. If it is no, a group can differ in weight from groups that agree with it on larger and larger finite pieces, and no finite piece shows why. What is known: yes if all $F/N_k$ are sofic, or if the limit is a free group, a group with one relation, or more generally virtually locally indicable (Jaikin-Zapirain and López-Álvarez, same paper) **[published]**. And one more case, with a method that is worth knowing.

## 4.4 Ask the typical group

If a statement cannot be proved for every group, ask whether it holds for *almost every* group. The groups with $d$ generators form a compact space, with the convergence just defined. In a closed part $M$ of it, call a property *typical* if it holds on a set that contains a countable intersection of dense open sets. By Baire's theorem such sets are dense, and countably many typical properties hold together.

A function that can only jump up in the limit is continuous at typical points. This is a fact about functions, not about groups. By Theorem 4.3 it applies to weights of kernels. Norms can only jump *down* in the limit, and the same argument applies to them.

**Theorem 4.4** **[written here]**. *Let $M$ be a closed family of groups with $d$ generators. A typical group $F/N$ in $M$ has this property: for every matrix $A$ whose coefficients are algebraic numbers, $\dim_{N_k}\ker A$ converges to $\dim_N\ker A$ for every sequence in $M$ that converges to $F/N$. The operator norms of such matrices converge too.* ([weights](../../research/kernel-dims-converge-at-free-and-typical-groups.md), [norms](../../research/reduced-norm-is-continuous-at-generic-groups.md))

So properties that pass to such limits pass from a dense set of groups to the typical group. In this way one learns something about groups that permutations cannot imitate, by comparing them with *infinite* groups that are better understood.

**Example.** Let $M$ be the closure of the hyperbolic groups without elements of finite order, leaving out the cyclic groups. A typical group in $M$ has no quotient, except the trivial one, that permutations can imitate. In spite of this its reduced C\*-algebra, which is the closure of $\mathbb C[G]$ in the operator norm and much smaller than $N(G)$, embeds with its trace in an ultraproduct of those of hyperbolic groups, and contains no projections except 0 and 1 **[written here]** ([page](../../research/reduced-norm-is-continuous-at-generic-groups.md); that it has no sofic quotient rests on a preprint of [Sandhu and Thom](https://arxiv.org/abs/2610.24836)). Hyperbolic groups have taken the place of the finite ones. Whether unitary matrices can imitate the typical group is open.

## 4.5 What dies: arithmetic

No matrix of whole numbers has the eigenvalue $\tfrac12$. For such a matrix $A$, $\det(x - A)$ is a polynomial with whole coefficients and leading coefficient 1, and a rational root of such a polynomial is a whole number. By Thom, 2008, the same holds for matrices over $\mathbb Z[G]$ if $G$ is sofic **[published]**.

**Theorem 4.5** **[written here]**. *For every prime $p$ there is a group $G$ with finitely many generators and a self-adjoint $2 \times 2$ matrix over $\mathbb Z[G]$ (equal to its transpose with every $g$ replaced by $g^{-1}$) that has the eigenvalue $1/p$: it sends some nonzero element of $\ell^2(G)^2$ to its $p$-th part.* ([page](../../research/integral-matrices-can-have-eigenvalue-one-over-p.md))

*Where it comes from.* In a finite model one matrix of whole numbers is seen by two judges, by the real numbers and by the prime $p$, and its determinant ties their opinions together. Over a general group the real side still has a weight. The side of $p$ has none: the coefficient of 1 still satisfies $\tau(ab) = \tau(ba)$, but $\sum a_g^2$ can be 0 modulo $p$, so it measures nothing. OpenAI found groups and elements with $ab = 1$ but $ba \ne 1$ in characteristic 2, and Mghirbi and Douglas did so for every prime **[preprint]** ([page](../../research/direct-finiteness-fails-in-every-positive-char.md)). From this OpenAI built, for $p = 2$, a projection that weighs more than $d$ on the real side and passes modulo $p$ through only $d$ columns; the same works for every $p$. In a finite system no rank can do that. Theorem 4.5 is a short step from there.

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
| A positive $L^2$-Betti number of a finite complex shows in the homology of some finite covering (known if the group is *residually finite*) | arithmetic, for uniformity | **false** **[written here]** ([page](../../research/vanishing-homology-in-all-covers-positive-l2-betti.md)) |
| A local rule that never merges two patterns reaches every pattern | counting | **false** **[preprint]** ([page](../../research/some-group-is-not-surjunctive.md)) |
| The information needed to describe independent random colours at all places equals the information of one colour | counting | **false** **[written here]** ([page](../../research/tester-host-has-zero-rokhlin-entropy.md)) |
| Random colourings with different amounts of information per place are different as actions | counting | **open** ([page](../../research/bernoulli-shift-entropy-classifies-for-every-group.md)) |
| Weights of kernels converge | arithmetic, for uniformity | **open** (4.3) |

Two warnings. First, *failure does not begin exactly at the groups that cannot be imitated.* The wreath products of Kun and Thom are not sofic, **[preprint]**, and still they satisfy the fourth row over every field and the eighth row **[written here]** ([page](../../research/kun-thom-wreath-stably-finite.md), [page](../../research/surjunctive-nonsofic-group-exists.md)). So a false theorem can still hold for some groups that cannot be imitated, and we do not know for which. Second, *not everything about the trace survives.* Matrices of all sizes obey inequalities that fail in some infinite systems with a trace ([Ji, Natarajan, Vidick, Wright and Yuen](https://arxiv.org/abs/2001.04383)) **[published]**. That is the subject of Chapter 7.

## 4.7 Portrait of a group without finite pictures

Brin's group $2V$ is the best example that we have. No unitary matrices imitate it: it is not sofic, not hyperlinear and not MF **[Lean]** ([page](../../research/brin-2v-trivial-maps-to-matrix-ideal-quotients.md)). Whether invertible matrices with the rank distance can imitate it is open. What can one still say?

- *It is concrete.* A move is a finite table that replaces first digits of two strings. Tables can be multiplied and compared by hand (Chapter 8).
- *It is simple, and finitely many relations describe it* **[published]** ([page](../../research/brin-groups-nv-are-fp-and-simple.md)). So it is alone: a group that agrees with $2V$ on a certain finite piece, and is generated by it, *is* $2V$. Approximation by other groups with the same finite pieces says nothing new.
- *What it acts on.* Whenever it acts on a CAT(0) space built from cubes (no positive curvature and no holes, for example a tree), some point is fixed by the whole group **[written here]** ([page](../../research/brin-thompson-2v-has-property-fw.md)). This rests on another result of the project, that $2V$ has Kazhdan's property (T).
- *What it contains.* All groups with finitely many generators in which some pairs of generators commute and there are no other relations ([Salo](https://arxiv.org/abs/2103.06663)) **[preprint]**.
- *How it weighs.* Its first $L^2$-Betti number is 0, and for every action on a space of total volume 1 that preserves volume and in which each $g \ne 1$ moves almost every point, the orbits can be connected with hardly more lines than for the whole numbers (cost 1) **[written here]** ([page](../../research/micro-supported-groups-have-fixed-price-one.md)).
- *What it costs.* $N$ copies of a move cost about $\log N$ letters (Chapter 3).

This is the general method. *Instead of one finite picture that shows everything, use many partial views, each of them exact:* its algebra with the trace, the spaces on which it acts, the groups inside it, its neighbours in the space of groups, its largest quotient that can be imitated (Chapter 5), and the length of its words.

## 4.8 Throw points at random

The trace of Section 4.2 gives the number 1 to the move 1 and the number 0 to every other move. It is one of many. A *character* of a group is a function $\tau(g) = \langle gv, v\rangle$ that takes the same value on conjugate elements. Here the group acts on a Hilbert space by linear maps that keep lengths, and $v$ is a vector of length 1. An average of two characters is again a character. Those that are not an average of two others are called *basic*. The constant 1 is basic, and it says nothing. Every imitation by unitary matrices leaves a character behind, the limit of the averages of the diagonal entries. So a list of all basic characters tells how a group can appear in systems with a trace, finite or not.

There is a third kind, and it needs no algebra. Let the group move the points of a space, and throw a point at random by a law that the moves do not change. Then $\tau(g)$, the chance that $g$ leaves the point where it is, is a character. So is the chance that $g$ fixes $k$ points that are thrown independently.

Can there be more? Let a countable group act on the Cantor set, the space of all endless sequences of digits 0 and 1, such that every orbit comes near every point. Suppose that the action is *almost finite*: the space can be cut into finitely many towers of pieces, on which the group acts almost like a permutation of the levels, with as small an error as one likes. All free actions of this kind of the group $\mathbb Z^2$ are almost finite **[published]**. Look at all rearrangements of the space that agree near each point with some element of the group, and let $A$ be generated by those that move three pieces in a ring.

**Theorem 4.6 (conjectured by Dudko and Medynets)** **[written here]** ([page](../../research/characters-of-full-groups-of-almost-finite-systems.md)). *The basic characters of $A$ are the constant 1, the trace of Section 4.2, and the chances that $g$ fixes $k \ge 1$ random points, thrown independently, each by a law that the action does not change and that is not an average of two others. There are no more.*

[Dudko and Medynets](https://arxiv.org/abs/2602.16885) proved this for a single map and its powers **[preprint]**, and part of the proof is theirs. For Thompson's group $V$ no law of throwing points stays unchanged. There the constant 1 and the trace are the only basic characters ([Dudko and Medynets](https://arxiv.org/abs/1212.1230)) **[published]**. So in the limit of any imitation of $V$ all moves other than 1 have the same average on the diagonal.

## Exercises

**4.1.** Let $G$ be finite with $n$ elements. Show that the weight of a subspace as in 4.2 is its dimension divided by $n$. Find all weights for the group with 3 elements. Find a finite group for which some multiple of $1/n$ between 0 and 1 is not a weight.

**4.2.** Prove $\tau(ab) = \tau(ba)$ for $a, b$ in the group ring.

**4.3.** Let $g$ have order $n$. Show that the kernel of $1 - g$ has weight $1/n$. Show that it has weight 0 if $g$ has infinite order.

**4.4.** Let the cyclic groups $\mathbb Z/k$, each with one generator, converge to $\mathbb Z$. Verify the convergence of weights for $A = 1 - g$, and for any polynomial in $g$.

**4.5.** Where does the proof of Theorem 4.1 fail over the field with $p$ elements? Which of the two properties of the trace is lost?

**4.6.** Let $f$ be a bounded real function on a compact metric space with $\limsup f(x_k) \le f(x)$ whenever $x_k \to x$. Show that the set of points where $f$ is not continuous lies in a countable union of closed sets without interior.

*Hints.* 4.1: the even permutations of 5 points, and $2/60$. 4.3: a square-summable function that is constant along infinite orbits is 0. 4.4: a polynomial has finitely many roots. 4.5: $\sum a_g^2$ can be 0. 4.6: for rational $q$ look at the boundary of the set where $f \ge q$.

## What we do not know

- **The main question** of 4.3.
- **Which eigenvalues occur?** Which numbers are eigenvalues of whole-number matrices over groups? All algebraic numbers occur **[written here]** ([page](../../research/integral-matrices-can-have-eigenvalue-one-over-p.md)). Dodziuk, Linnell, Mathai, Schick and Yates conjecture that no others do.
- **Without torsion.** Is there a group without elements of finite order that has a whole-number matrix with the eigenvalue $1/p$? The construction needs such elements.
- **One group, one theorem.** Does $ab = 1$ imply $ba = 1$ for $2V$ over the field with 2 elements? If the determinants over $2V$ behave as over sofic groups, then yes **[written here]** ([page](../../research/brin-2v-determinant-bound-forces-finiteness.md)).
