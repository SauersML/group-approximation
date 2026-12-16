# Orders you can tell apart

*A group may have infinitely many orders, but with short elements one can only tell finitely many of them apart. How fast does this number grow when the elements get longer? For two large classes of groups it stops, or grows at least like the square and at most like a power, or grows at least exponentially. Nothing else happens.*

## The question

A *left order* of a group is a total order in which $g < h$ implies $fg < fh$. In [Orders you can see](orders-you-can-see.md) all left orders of some groups are drawn as the points of a circle. Now look at this circle with weak eyes. Fix generators, and let $o(r)$ be the number of orders that can be told apart by asking only "is $g > 1$?" for elements $g$ of length at most $r$. Each such question cuts the circle in two opposite directions, and $o(r)$ counts the arcs.

![Orders that can be told apart at length 1, 2, 3, 4, and the possible growths](book/pictures/orders-growth.svg)

| $r$ | 1 | 2 | 3 | 4 | 5 | 6 | growth |
|---|---|---|---|---|---|---|---|
| Klein bottle group | 4 | 4 | 4 | 4 | 4 | 4 | bounded |
| $\mathbb Z^2$ | 4 | 8 | 16 | 24 | 40 | 48 | $r^2$ |
| Klein bottle group $\times\ \mathbb Z$ | 8 | 24 | 56 | 104 | 184 | 264 | $r^3$ |
| Heisenberg group | 4 | 16 | 72 | 208 | 512 | 912 | $r^4$ |
| $BS(1,2)$ | 4 | 12 | 32 | 68 | 144 | 288 | exponential |

(The numbers were computed by a small program from the known description of all orders. For $r \le 3$ a search through all sign patterns gave the same numbers.)

## The answer for polycyclic groups

A group is *polycyclic* if it is built from finitely many cyclic groups, one on top of the other. The number $h$ of infinite ones is the *Hirsch length*. A group is *virtually nilpotent* if a subgroup of finite index is nilpotent; among finitely generated groups these are the groups in which the ball of radius $r$ grows only like a power of $r$ (Gromov).

**Theorem.** *Let $G$ be a polycyclic group that has a left order. Then one of these holds:*

- *$o(r)$ is bounded, and $G$ has exactly $2^h$ left orders;*
- *$G$ is virtually nilpotent, and $o(r)$ lies between $c\,r^2$ and $C\,r^k$ for some $k$;*
- *$G$ is not virtually nilpotent, and $o(r)$ lies between $e^{cr}$ and $e^{Cr}$.*

*Among these groups the growths $r^0, r^2, r^3, r^4, \dots$ all occur, and $r^1$ does not. For $\mathbb Z^d$ the growth is $r^{d(d-1)}$.*

The statement with all constants, and the proof, are in [how-many-orders-can-be-told-apart](../research/how-many-orders-can-be-told-apart.md).

**Why there is no $r^1$.** If a group of this kind has more than finitely many orders, then somewhere in it there is a free choice of a direction in a plane (or in a space of higher dimension). A direction in the plane is cut by all fractions $p/q$ that one can see, and there are about $r^2$ of them, not $r$.

**Why there is nothing between powers and exponentials.** If the group is not virtually nilpotent, then some element stretches such a space. Stretching produces exponentially many short names for vectors in different directions, and each direction is a cut.

## Free signs, or a dimension that orders can see

Say that $m$ elements have *free signs* if all $2^m$ choices "positive or negative" occur in left orders. In $\mathbb Z^d$ this means that the elements are linearly independent. So "largest number of elements with free signs" is a notion of dimension that makes sense in every group with a left order.

**Theorem.** *For polycyclic, virtually nilpotent groups this dimension is the Hirsch length $h$.* Moreover, on $N$ elements and their inverses there are at most as many sign patterns as $N$ hyperplanes in general position have regions in $\mathbb R^h$. So no group of this kind has more freedom than $\mathbb Z^h$.

**Fast growth forces something.** By a lemma of Sauer and Shelah the following holds in every finitely generated group with a left order: if $o(r)$ grows faster than every power of the size of the ball, then arbitrarily many elements have free signs. For the free group on two generators this is so; there $o(r) \ge \exp(\exp(cr))$.

## The example $BS(1,2)$

It is not polycyclic, but its orders are known: they are the points of the same circle as for $\mathbb Z^2$. With $(x,k)(x',k') = (x + 2^k x', k + k')$, the element $(x,k)$ cuts the circle at the directions $\theta$ with $x\cos\theta + (2^k - 1)\sin\theta = 0$. So $o(r)$ is the number of these directions for elements of length at most $r$. It is at most the size of the ball. For $k = 1$ the cut is at $\tan\theta = -x$. All whole numbers $x = e_0 + 2e_1 + \dots + 2^{n-1}e_{n-1}$ with digits $e_j \in \{0,1\}$ occur in elements $(x,1)$ of length at most $Cn$. So there are at least $2^n$ cuts, and the growth is exponential. The circle is the same as for the plane; only the speed at which the cuts become visible is different.

## Beyond polycyclic groups

What happens for the smallest groups that are not polycyclic? The proofs are in [counting-orders-beyond-polycyclic-groups](../research/counting-orders-beyond-polycyclic-groups.md).

**Theorem.** *For every finitely generated metabelian group with a left order, $o(r)$ is bounded, or lies between $c\,r^2$ and $C\,r^k$, or is at least $e^{cr}$.* So again there is nothing in between. (A group is metabelian if its commutator subgroup is commutative. $BS(1,n)$ and $\mathbb Z \wr \mathbb Z$ are of this kind.)

| group | Hirsch length | size of the ball | $o(r)$ |
|---|---|---|---|
| $\mathbb Z$ | 1 | $r$ | 2 |
| Klein bottle group | 2 | $r^2$ | 4 |
| $T_n$ | $n$ | $r^n$ | $2^n$ |
| $\mathbb Z^2$ | 2 | $r^2$ | $r^2$ |
| $T_n \times \mathbb Z$ | $n+1$ | $r^{n+1}$ | $r^{n+1}$ |
| Heisenberg group | 3 | $r^4$ | $r^4$ |
| $\mathbb Z^d$ | $d$ | $r^d$ | $r^{d(d-1)}$ |
| $\mathbb Z^2$ twisted by a stretching matrix | 3 | exponential | exponential |
| $BS(1,-2)$ | 2 | exponential | 4 |
| $E$ | 4 | exponential | $r^2$ |
| $BS(1,2)$ | 2 | exponential | exponential, $o(r)/\lvert B(r)\rvert \to 1$ |
| $\mathbb Z \wr \mathbb Z$ | infinite | exponential | $\exp(r^2)$ |
| $\mathbb Z \wr \mathbb Z^d$ | infinite | exponential | $\exp(r^{d+1})$ |
| free group | infinite | exponential | at least $\exp(\exp(cr))$ |

(All entries are up to constant factors, in the exponent for the exponential ones; the entries 2, 4 and $2^n$ are exact. $T_n$ has generators $g_1, \dots, g_n$; $g_{i+1}$ turns $g_i$ into its inverse, and all other pairs commute. $E$ is built from the plane $\mathbb Z^2$, a group $\mathbb Z[1/2]$ that turns the plane by thirds of a turn, and one more element that multiplies $\mathbb Z[1/2]$ by $-2$.)

**What the table shows.** The size of the group and the number of its orders are different things. $BS(1,2)$ and $BS(1,-2)$ look alike from far away, but one minus sign makes the second group rigid: it has only four orders. In $E$ this rigid part makes the group large, and one plane at the bottom gives $r^2$ orders.

**Almost every element asks a new question.** In $\mathbb Z^2$ two proportional vectors ask the same question, so $o(r)$ counts the vectors that are not multiples of others; their share of the ball goes to $6/\pi^2$, about 61 percent. In $BS(1,2)$ two elements ask the same question if they fix the same point of the line, that is, if they are powers of the same element. There almost no element is a proper power, and the share goes to 1.

**One cut per street.** For the upper bounds there is a simple general principle. Let $K$ be a subgroup. An order of the whole group restricted to $K$ is an order of $K$, and each coset $Kq$ is described by one cut: which elements of $K$ are smaller than $q$. So one needs an order of $K$ and as many cuts as there are cosets in sight. For $\mathbb Z \wr \mathbb Z$ this gives $\exp(Cr^2)$ at once.

## Who could use this

- Computer searches for left orders go through the sign patterns on a ball. The theorem says how many of them can survive: few for virtually nilpotent groups, exponentially many for other polycyclic groups with a left order.
- In computer algebra one chooses an order of the monomials. For $\mathbb Z^d$ the counting question was asked there first (Ritter and Weispfenning, *On the number of term orders*, AAECC 2 (1991), 55-79).

## Open

1. Is there a finitely generated group (by the theorems above it is neither polycyclic nor metabelian) in which $o(r)$ grows faster than every power of $r$ and slower than every exponential function? Is there one in which it is unbounded but slower than $r^2$?
2. Is the growth of every virtually nilpotent group exactly $r^k$ with a whole number $k$, and how does one read $k$ off the group?
3. Is the largest number of free signs equal to $h$ for all polycyclic groups?

## What is known, and what was checked

The main tool is a theorem of Plante (1983): polycyclic groups act on the line, up to semi-conjugacy, by maps $y \mapsto ay + b$. Groups with finitely many left orders were classified by Tararin. Rivas and Tessera ([arXiv:1209.3251](https://arxiv.org/abs/1209.3251)) showed that a countable virtually solvable group has finitely many left orders or a Cantor set of them. Eight web searches on 16 December 2026 (excerpts only) found no earlier paper that counts the left orders of non-commutative groups in this way.

The proofs were written by an AI agent. For each of the two proof pages another AI agent read it, tried to break it, and found no error; some sentences were changed afterwards. These readers have not read this page. No human expert has read any of it.
