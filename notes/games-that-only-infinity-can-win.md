# Games that only infinity can win

In the game on this page every finite team loses a little, as little as you like. Only an infinite team breaks even. So finite and infinite teams have the same best value, and the difference is whether it is reached. Whether five yes/no questions can also give infinity a clear margin is open.

*A page beside [Chapter 7](book/07-laws-of-finiteness.md) of the book: the simplest such game we know, with the whole proof. You need projections and the trace of a matrix. The marks in bold are explained in the [preface](book/README.md). Two AI readers have checked this page, one of them after the last corrections to the text. No human expert has.*

Alice and Bob sit in separate rooms. In each round the referee gives each of them a number from 1 to 5, at random and independently. Each answers yes or no. They cannot talk during the game, but they may prepare anything beforehand, also entangled particles. Then they pay or get money, and they win if they do not lose money on average:

| Answers | Money | Exactly |
|---|---|---|
| both yes | they pay 0.227 | $(1-\beta)^2$ |
| both no | they pay 0.274 | $\beta^2$ |
| different, and the numbers were different too | they get 0.249 | $\beta(1-\beta)$ |
| different, although the numbers were the same | they pay 2.751 | $3 - \beta(1-\beta)$ |

Here $\beta = \varphi^2/5$, with the golden ratio $\varphi = (1+\sqrt5)/2$. The last column defines the game; the amounts before it are rounded.

**Theorem** **[written here]**. *On average nobody makes money in this game. Every team with a finite quantum system loses money. Some team with an infinite one breaks even exactly.*

So breaking even is the best result there is, and only infinity reaches it. Finite teams come as close as they like, but they never get there. *Infinite* means here: one shared space of infinite dimension, on which Alice's operators commute with Bob's. The end of the page says why this matters.

## Finite teams lose

A team has a space $H$ with a unit vector $\psi$, the shared state. For the number $i$ Alice asks the state a yes/no question, a projection $P_i$; Bob uses $Q_i$. They sit in separate rooms, so $P_iQ_j = Q_jP_i$. For the numbers $i, j$ both say yes with probability $\langle P_i\psi, Q_j\psi\rangle$. The team is finite if $H$ has finite dimension. (Chance does not help: the loss is then an average of losses. More general measurements fit in, if one makes the space a little larger.)

Let $\alpha = \varphi^2 = 5\beta$, and

$$ u = (P_1 + \dots + P_5)\psi - \alpha\psi, \qquad v = (Q_1 + \dots + Q_5)\psi - \alpha\psi, \qquad D = \sum_i |P_i\psi - Q_i\psi|^2 . $$

Count yes as 1 and no as 0. For the answers $a, b$ the team pays $(a-\beta)(b-\beta)$, and 3 more if the numbers were the same and the answers were not. The average of $(a-\beta)(b-\beta)$ for the numbers $i, j$ is $\langle (P_i-\beta)\psi, (Q_j-\beta)\psi\rangle$. The sum over all 25 pairs $i, j$ is $\langle u, v\rangle$, because $5\beta = \alpha$. For the numbers $i, i$ the answers differ with probability $\langle P_i\psi, (1-Q_i)\psi\rangle + \langle (1-P_i)\psi, Q_i\psi\rangle = |P_i\psi - Q_i\psi|^2$. So the average payments, added up over all 25 pairs, are $L = \langle u, v\rangle + 3D$, and $\langle u, v\rangle$ is a real number. Now $u - v$ is the sum of the five vectors $P_i\psi - Q_i\psi$, so $|u-v|^2 \le 5D$. Hence

$$ L = \tfrac12\big(|u|^2 + |v|^2 - |u-v|^2\big) + 3D \;\ge\; \tfrac12\big(|u|^2 + |v|^2 + D\big) \;\ge\; 0 . $$

Nobody makes money. And a team that breaks even has $u = v = 0$ and $P_i\psi = Q_i\psi$ for all $i$.

Suppose that a finite team does this. Let $E$ be the space spanned by all vectors $w\psi$, where $w$ is any product of Bob's operators, also the empty one. Alice's operators pass through Bob's. So

$$ P_i\,w\psi = w\,P_i\psi = w\,Q_i\psi \in E, \qquad (P_1 + \dots + P_5)\,w\psi = w\,(P_1 + \dots + P_5)\,\psi = \alpha\,w\psi . $$

On $E$, then, the $P_i$ are five projections whose sum is $\alpha$ times the identity. And $E$ is not zero, as it contains $\psi$. Take the trace. The trace of a projection is its rank, a whole number. So $\alpha \dim E$ is a whole number and $\alpha$ is a fraction. But $\varphi^2 = (3+\sqrt5)/2$ is not a fraction. ∎

## An infinite team breaks even

![A circle with two mirrors. A dot that is reflected in one mirror and then the other never returns.](book/pictures/two-mirrors.svg)

Take a circle of length 1 with the places $x$ between 0 and 1, and let $t = \varphi - 1 = 0.618\dots$, so that $\alpha = 2 + t$. The first mirror sends $x$ to $-x$, the second sends $x$ to $2t - x$. Let $s(x) = x - \tfrac12$ for $0 < x < 1$, and $s'(x) = -s(x-t)$. (Here and below, countably many places do not matter.) The first mirror changes the sign of $s$, the second changes the sign of $s'$. On the arc from 0 to $t$ the place $x - t$ lies behind 0. It is the same place as $x - t + 1$, so $s(x-t) = x - t + \tfrac12$ there. Hence

$$ s(x) + s'(x) = s(x) - s(x-t) = \begin{cases} t - 1 & \text{on the arc,} \\ t & \text{elsewhere.} \end{cases} \tag{1} $$

For a function $f$ on the circle let $(Mf)(x) = f(-x)$ and $(M'f)(x) = f(2t-x)$. The five questions are

$$ P_{1,2} = \tfrac12\big(1 + s \pm \sqrt{1-s^2}\,M\big), \qquad P_{3,4} = \tfrac12\big(1 + s' \pm \sqrt{1-s'^2}\,M'\big), \qquad P_5 = \begin{cases} 1 & \text{on the arc,} \\ 0 & \text{elsewhere.} \end{cases} $$

*They are projections.* The operator $X = s \pm \sqrt{1-s^2}\,M$ is selfadjoint, because the mirror does not change $\sqrt{1-s^2}$. As it changes the sign of $s$, the mixed terms in $X^2$ cancel, and $X^2 = s^2 + (1-s^2) = 1$. So $\tfrac12(1+X)$ is a projection. The same holds for $s'$ and $M'$.

*Their sum is $\alpha$.* We have $P_1 + P_2 = 1 + s$ and $P_3 + P_4 = 1 + s'$. By (1) all five add up to $2 + t$, on the arc and off it.

*Two players.* Let $H$ consist of the functions $F(x, y)$ of two places, where $y$ can be reached from $x$ with the two mirrors, such that $\int \sum_y |F(x,y)|^2\,dx$ is finite. Alice applies the five operators to the place $x$, and Bob applies the same five to $y$. A mirror keeps lengths on the circle and only permutes the places that can be reached. So the mirrors act on $H$ without changing the norm, and the two calculations above hold there as well, for $x$ and for $y$. What Alice does to $x$ commutes with what Bob does to $y$. Let $\psi(x,y) = 1$ if $x = y$, and 0 otherwise: both players are at the same random place. On $\psi$ it makes no difference whether one multiplies by a function of $x$ or of $y$, or whether one reflects $x$ or $y$. And $\sqrt{1-s^2}$ has the same value at $x$ and $-x$, and $\sqrt{1-s'^2}$ at $x$ and $2t-x$. So $P_i\psi = Q_i\psi$ and $D = 0$. The sum is $\alpha$ on both sides, so $u = v = 0$. Hence $L = 0$. ∎

## How close do finite teams come?

As close as one likes. The game stays the same, but in the team we replace $t$ by a fraction $m/n$, and the circle by the $n$ places $\tfrac{1}{2n}, \tfrac{3}{2n}, \dots, \tfrac{2n-1}{2n}$, all equally likely. Both mirrors map these places to each other, and everything still works, but the sum of the projections is $2 + m/n$. So $D = 0$, $u = v = (m/n - t)\psi$, and $L = (m/n - t)^2$. The best fractions for the golden ratio are quotients of Fibonacci numbers:

| places $n$ | 1 (no entanglement) | 2 | 3 | 5 | 8 | 13 |
|---|---|---|---|---|---|---|
| $L$, the loss in 25 rounds on average | 0.146 | 0.014 | 0.0024 | 0.00033 | 0.000049 | 0.0000070 |

For these teams the loss is about $0.2/n^4$ when $n$ is large. (We do not claim that they are the best of their size.)

## What was known, and what "infinite" means

- *Such games are not new.* Slofstra found the first ones, in [2016](https://arxiv.org/abs/1606.03140) with one shared space against two separate ones, and in [2017](https://arxiv.org/abs/1703.08618) with finite teams that come as close as they like **[published]**. That five yes/no questions suffice is a theorem of [Dykema, Paulsen and Prakash](https://arxiv.org/abs/1709.05032) **[published]**, with a shorter proof by [Musat and Rørdam](https://arxiv.org/abs/1806.10242) **[published]**. Their key is a theorem of Kruglyak, Rabanovich and Samoilenko from 2002: the sum of five projections can be an irrational multiple of the identity. The argument with the trace is the usual one. The payments and the two mirrors we worked out ourselves. A short search did not find them in print, but we have not read the paper of 2002.
- *One shared space is needed.* Let $H$ be the product of a space for Alice and one for Bob, both infinite if you like. Then the team loses, too. What Alice sees alone is described by a positive operator $\rho$ with trace 1. If the team broke even, then $P_i\psi = Q_i\psi$, and for every operator $A$ of Alice $\langle P_iA\psi, \psi\rangle = \langle A\,Q_i\psi, \psi\rangle = \langle AP_i\psi, \psi\rangle$. So $\rho$ commutes with the $P_i$. It has a positive eigenvalue, whose eigenspace has finite dimension, and there the $P_i$ have the sum $\alpha$. That is impossible, as before. The team above shares one space that cannot be cut in two.
- *A clear margin is harder.* Here finite teams come as close as they like. In other games every finite team stays behind by a fixed amount. That is the story of Section 7.4: such games exist, eight yes/no questions are enough **[preprint]**, and nobody knows for certain whether five are. More about this is in [How many yes/no questions does infinity need?](new-branches/small-quantum-games.md)
