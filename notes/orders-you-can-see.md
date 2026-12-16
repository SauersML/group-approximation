# Orders you can see

*All orders of a group in one picture. For one family of groups this works, and one number decides whether the picture stands still, flows, or shrinks to four points.*

## The groups

Fix a whole number $n \ne 0$. Let $A_n = \mathbb Z[1/n]$ be the group of all fractions whose denominator is a power of $n$, and let $G_n$ be the set of all pairs $(x,k)$ with $x \in A_n$ and $k \in \mathbb Z$, with the product

$$ (x,k)(x',k') = (x + n^k x',\ k + k'), \qquad (x,k)^{-1} = (-n^{-k}x,\ -k). $$

These are the Baumslag-Solitar groups $BS(1,n)$. $G_1$ is $\mathbb Z^2$, and $G_{-1}$ is the fundamental group of the Klein bottle. For $n \ge 2$ the element $(x,k)$ is the map $y \mapsto n^k y + x$ of the real line.

A *left order* of a group is a total order such that $g < h$ implies $fg < fh$ for all $f$. It is given by its *positive* elements $g > 1$: products of positive elements are positive, and for $g \ne 1$ exactly one of $g, g^{-1}$ is positive. An order is *lonely* (isolated) if there are finitely many elements such that no other left order has the same signs on them. The group acts on its orders: $g$ carries $<$ to the order in which $h$ is positive if $g^{-1}hg$ is positive before.

Put $[k] = \dfrac{n^k - 1}{n - 1}$ for $n \ne 1$, and $[k] = k$ for $n = 1$. So $[k+k'] = [k] + n^k [k']$.

## The picture

**Theorem.** *(1) Let $n \ge 1$. For a direction $\theta$ on the circle let $f_\theta(x,k) = x\cos\theta + [k]\sin\theta$.*

- *If $\tan\theta$ is irrational, "$g$ is positive if $f_\theta(g) > 0$" is a left order.*
- *If $\tan\theta$ is rational or infinite, the elements with $f_\theta(g) = 0$ form a subgroup that is not trivial. It is infinite cyclic, or $A_n$ if $\tan\theta$ is infinite. There are exactly two left orders in which all $g$ with $f_\theta(g) > 0$ are positive. They are the limits of the orders for directions that approach $\theta$ from the two sides.*

*These are all left orders of $G_n$, and they are all different. No order is lonely. The element $(x_0,k_0)$ carries the orders at $\theta$ to the orders at $\theta'$, where $\theta'$ is on the same half (left or right) of the circle and*

$$ \tan\theta' = n^{k_0} \tan\theta + (n-1)\,x_0 , $$

*and it keeps the two sides of a cut; at the top and at the bottom nothing changes. So for $n = 1$ no order moves. For $n \ge 2$ exactly four orders are fixed by the whole group: the two at the top and the two at the bottom.*

*(2) Let $n < 0$. There are exactly four left orders, one for each choice of the signs of $(1,0)$ and $(0,1)$. All are lonely. The element $(0,1)$ changes the sign of $(1,0)$ and keeps the sign of $(0,1)$; so no order is fixed by the group, and the four orders form two pairs.*

![All orders of the groups G_n](book/pictures/orders.svg)

So $\mathbb Z^2$ and $BS(1,2)$ have the same picture: a circle that is cut at every rational direction. (Only the cuts for fractions with small numbers are drawn.) A circle that is cut at a countable dense set of points is a Cantor set. What distinguishes the groups is the motion. For $n = 1$ all orders are invariant from both sides, and the picture stands still. For $n \ge 2$ it flows: $y \mapsto y + 1$ pushes every order on the right half towards the top, and $y \mapsto ny$ pushes away from the middle. The right half is the real line itself, on which the group acts: the order at $\theta$ compares elements by where they send the point $\varepsilon = \tan\theta/(n-1)$. On each half every orbit is dense, except for the fixed orders, since the points $n^k\varepsilon + x$ are dense in the line. For $n < 0$ only the four points at the top and the bottom are left.

## Proof

**The directions give orders** ($n \ge 1$). For $n = 1$, $f_\theta$ is a homomorphism to $\mathbb R$, and the elements with $f_\theta = 0$ form a subgroup. It is trivial if $\tan\theta$ is irrational, infinite cyclic if it is rational, and $\{(x,0)\}$ if it is infinite. Choose one of the two orders of this group; then "$f_\theta(g) > 0$, or $f_\theta(g) = 0$ and $g$ is positive in the subgroup" is a left order.

Let $n \ge 2$ and $\cos\theta \ne 0$, and $\varepsilon = \tan\theta/(n-1)$. Then

$$ f_\theta(x,k)/\cos\theta = x + (n^k - 1)\varepsilon = g(\varepsilon) - \varepsilon \quad\text{for } g = (x,k). $$

So for $\cos\theta > 0$, $f_\theta(g) > 0$ means that $g$ moves the point $\varepsilon$ to the right. The elements that fix $\varepsilon$ form a group; $(x,k) \mapsto k$ is injective on it, so it is trivial or infinite cyclic. If $\varepsilon$ is irrational, it is trivial. If $\varepsilon = p/q$ is rational, write $q = q_1 q_2$, where every prime factor of $q_1$ divides $n$, and $q_2$ has no common factor with $n$. For some $k \ge 1$ the number $n^k - 1$ is divisible by $q_2$, and then $((1 - n^k)\varepsilon, k)$ is an element of $G_n$ that fixes $\varepsilon$. Now order $G_n$ as follows: compare $g(\varepsilon)$ and $h(\varepsilon)$, and if they are equal, compare $g(\varepsilon + 1)$ and $h(\varepsilon + 1)$. As all elements of $G_n$ are increasing maps, and two of them that agree at two points are equal, this is a left order. With $\varepsilon - 1$ in place of $\varepsilon + 1$ we get another one, if $\varepsilon$ is rational. For $\cos\theta < 0$ take the opposite orders of those at $\theta + \pi$.

If $\cos\theta = 0$, then $f_\theta(x,k)$ has the sign of $k\sin\theta$. The elements with $k = 0$ form the group $A_n$, which has two orders. So we get four orders, two at the top and two at the bottom.

**Limits.** Let $\tan\theta$ be rational, $\cos\theta > 0$, and $f_\theta(x,k) = 0$ with $k > 0$. If $\theta'$ is a little larger than $\theta$, then $f_{\theta'}(x,k)/\cos\theta' = x + [k]\tan\theta' > 0$. So in all orders at directions just after $\theta$ the element $(x,k)$ is positive, and just before $\theta$ it is negative. The same computation for $\cos\theta < 0$ gives a similar answer with the signs exchanged. At the top, $(x,0)$ with $x > 0$ is positive just before ($\cos > 0$) and negative just after. The bottom is similar. So the two orders at a cut are the limits from its two sides.

**All these orders are different.** Two orders at the same direction differ in the subgroup $f_\theta = 0$. Let $\theta \ne \theta'$. There is a line through the centre in a rational direction that separates the two directions, and an element $g \ne 1$ with $f = 0$ on this line. So $f_\theta(g)$ and $f_{\theta'}(g)$ have opposite signs.

**No order is lonely.** Take finitely many elements $g \ne 1$. Each function $\theta \mapsto f_\theta(g)$ is 0 in exactly two opposite directions, and these are cuts. So the circle without these finitely many directions is a union of open arcs, and on each arc the signs are constant. Every order belongs to one of the arcs, or is the limit at one end of it, and has the same signs as all orders in this arc.

**There are no other orders.** Let $<$ be a left order of $G_n$, with $n$ of any sign. The subgroup $\{(x,0)\} = A_n$ has only two orders, since any two of its elements have a common multiple. Reversing the order of $G_n$ if necessary, let $(x,0)$ be positive for $x > 0$. If $(x,k)$ is positive and $d > 0$, then $(x+d,k) = (d,0)(x,k) > (d,0) > 1$. So for every $k$ there is a threshold $c_k$, a real number or $\pm\infty$, such that $(x,k)$ is positive for $x > c_k$ and negative for $x < c_k$.

*Let $n \ge 2$.* If $c_1 = -\infty$, all $(x,1)$ are positive, and so are their products, that is, all $(x,k)$ with $k > 0$. This is one of the orders at the top. If $c_1 = +\infty$, we get in the same way one of the orders at the bottom. Let $c_1$ be finite. The product of two positive elements is positive, and the product of two negative elements is negative. As $A_n$ is dense in $\mathbb R$, this gives first that $c_k$ is finite for all $k \ge 1$, by induction, and then

$$ c_{k+k'} = c_k + n^k c_{k'} \qquad (k, k' \ge 1). $$

Exchange $k$ and $k' = 1$: $c_k + n^k c_1 = c_1 + n c_k$. So $c_k = c_1 [k]$. Let $\tan\theta = -c_1$ with $\cos\theta > 0$. Then $(x,k)$ is positive if $f_\theta(x,k) > 0$, for all $k \ge 0$, and negative if $f_\theta(x,k) < 0$. For $k < 0$ take inverses: $f_\theta(g^{-1}) = -n^{-k} f_\theta(g)$. So $<$ is an order at $\theta$. Where $f_\theta$ is 0 there is at most one more choice, the sign of a generator of an infinite cyclic group.

*Let $n = 1$.* A left order of $\mathbb Z^2$ extends to $\mathbb Q^2$: call $g$ positive if some positive multiple of $g$ in $\mathbb Z^2$ is positive. Now the same argument works with $\mathbb Q$ in place of $A_n$, and gives $c_k = k c_1$.

*Let $n < 0$.* The inverse of $(x,1)$ is $(x/|n|, -1)$. Suppose that some $(x,1)$ is positive. Then $(x,1)$ is positive for all large $x$, so $(y,-1)$ is negative for all large $y$. By the threshold it is negative for all $y$. Taking inverses, $(x,1)$ is positive for all $x$, and so are all $(x,k)$ with $k > 0$. If no $(x,1)$ is positive, all $(x,k)$ with $k > 0$ are negative. So the signs of $(1,0)$ and $(0,1)$ determine the order. All four choices occur: let $(x,k)$ be positive if $k$ has the chosen sign, or if $k = 0$ and $x$ has the chosen sign.

**The motion.** Let $n \ge 2$ and let $<$ be the order that compares images of $\varepsilon$, and then of $\varepsilon + 1$. For $g \in G_n$ the new order has $h$ positive if $g^{-1}hg(\varepsilon) > \varepsilon$, that is, $h(g\varepsilon) > g\varepsilon$; and if there is equality, $h$ is positive if it moves the points on the right of $g\varepsilon$ to the right. So this is the order at $g\varepsilon$, on the same side. The other side is the same with $\varepsilon - 1$, and on the left half of the circle take the opposite orders. With $\tan\theta = (n-1)\varepsilon$ this is the formula in the theorem. The element $(1,0)$ moves every $\varepsilon$, so outside the top and the bottom no order is fixed by the whole group. At the top and the bottom the order depends only on the signs of $k$ and, for $k = 0$, of $x$, and conjugation changes neither, since $n > 0$. For $n < 0$ we have $(0,1)(x,0)(0,1)^{-1} = (nx,0)$, so the sign of $x$ changes. For $n = 1$ the group is commutative. $\square$

How many of these orders can be told apart with short elements is the subject of [Orders you can tell apart](orders-you-can-tell-apart.md).

## What is known

- The orders at $\varepsilon$ were introduced by Smirnov. That these, their opposites and four more are all left orders of $BS(1,2)$ is a theorem of C. Rivas, *On spaces of Conradian group orderings*, [arXiv:0907.4340](https://arxiv.org/abs/0907.4340), subsection on the Baumslag-Solitar group, with another proof. There the four special orders are those that are invariant from both sides. He also describes how the group moves the orders, shows that none is isolated, and says that his description extends to many similar groups.
- That the orders of $\mathbb Z^m$, $m \ge 2$, form a Cantor set is due to Sikora (*Topology on the spaces of orderings of groups*, Bull. London Math. Soc. 36 (2004)); we know this paper only from quotations.
- Groups with only finitely many left orders were classified by Tararin. The groups $G_n$, $n < 0$, are simple examples that are not commutative.
- The left orders of a countable group that is solvable, or has a solvable subgroup of finite index, are finite in number or form a Cantor set: C. Rivas and R. Tessera, [arXiv:1209.3251](https://arxiv.org/abs/1209.3251), main theorem.
- Some groups have lonely orders and uncountably many others at the same time. The braid group on three strands, which is also the group of the trefoil knot, is one of them (Dubrovina and Dubrovin; Navas, [arXiv:0909.4994](https://arxiv.org/abs/0909.4994); quoted from search excerpts). We do not know a picture of all its orders.

The proof above was written by an AI agent for this page. Another AI agent read it and found no error; a few sentences were changed afterwards. That one formula with $[k]$ covers $\mathbb Z^2$ and all $n \ge 2$ is only a convenient way to write known facts.
