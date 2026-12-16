# Bread on a street

*A puzzle that an endless street solves exactly, and a street with finitely many houses only nearly. You need fractions and the fact that $\sqrt2$ is not one. A page beside [Chapter 7](book/07-laws-of-finiteness.md) of the book. One AI reader has checked an earlier version, and its corrections are in. No human expert has read the page.*

On a street all plots are equally wide, with a fence between neighbours. In the morning some houses find a loaf of bread at the door, one each, and the others find nothing. During the day each house may cut pieces from its loaf and hand them over the fence to the house next door. In the evening every house wants to have exactly

$$ \frac1{\sqrt2} = 0.7071\dots \quad\text{of a loaf.} $$

**Which houses should find a loaf in the morning, so that this works?**

## Finitely many houses cannot do it

Let the street have $n$ houses, and let $m$ of them find a loaf. No bread is lost. So if all houses have the same in the evening, each has $m/n$ of a loaf. This is a fraction, and $1/\sqrt2$ is not. It does not help to hand bread farther, or to bend the street into a ring. ∎

Finitely many houses can come close. With 17 houses and 12 loaves everybody can have $12/17 = 0.7059$, which misses by 0.0012. We show below how.

## An endless street can do it

![The first eight houses to the right of the starting fence, with loaves that are √2 plots long laid end to end below them](bread-on-a-street.svg)

Let the street be endless in both directions. Imagine long loaves, each as long as $\sqrt2 = 1.414\dots$ plots are wide. In thought, lay them end to end along the street, beginning at some fence and going on in both directions. **A house finds a loaf in the morning if the middle of a loaf lies on its plot.** In the evening each house has the bread that lies on its plot.

*Everybody gets the right amount.* The bread on a plot is one plot long, and a loaf is $\sqrt2$ plots long. So it is $1/\sqrt2$ of a loaf.

*Nobody finds two loaves.* The middles are $\sqrt2$ plots apart, which is more than one plot. No middle lies on a fence: the middles are at the distances $\tfrac12\sqrt2, \tfrac32\sqrt2, \tfrac52\sqrt2, \dots$ from the starting fence, and these are not whole numbers.

*Next door is far enough.* From its middle a loaf reaches $\tfrac12\sqrt2 = 0.707\dots$ plots to each side. This is less than one plot. So each piece goes at most to the house next door. Nobody has to wait for bread, and nobody has to pass it on.

*Less than half a loaf goes over each fence.* Nothing goes over the starting fence. At any other fence one loaf lies across. It is cut there, and the part without the middle is handed over. ∎

To the right of the starting fence the houses find

1 0 1 1 1 0 1 1 0 1 1 0 1 1 1 0 1 1 ...

loaves. It looks nearly regular, but we shall see that it never repeats.

## No bread comes from infinity

Endless worlds are good at tricks. In a hotel with infinitely many rooms, all full, there is always room for one more guest. With bread the trick would be this. Give a loaf to every second house, the houses $0, 2, 4, \dots$ and $-2, -4, \dots$. Then carry the loaf of house $2k$ to house $k$. Now every house has a whole loaf, although there was only half a loaf for each. But the loaves travel farther and farther, and over far fences more and more of them must pass.

Our street does not cheat like this. **From now on at most half a loaf may go over each fence.** (If bread goes over a fence in both directions, we count the difference.)

**The count is right.** *If every house of an endless street ends with exactly $t = 1/\sqrt2$ of a loaf, then any $N$ houses in a row found at least $Nt - 1$ and at most $Nt + 1$ loaves.* For in the evening they have $Nt$ loaves, and bread came in or went out only over the two fences at the ends of the row. ∎

Divide by $N$: in a row of $N$ houses the share of houses with a loaf differs from $1/\sqrt2$ by at most $1/N$. So in the long run the share is $1/\sqrt2$ itself, which it can never be among finitely many houses.

**The pattern never repeats.** *Under the same conditions there is no whole number $p \ge 1$ such that the house $p$ places farther always found as many loaves as the house here.* Otherwise all rows of $p$ houses found the same number $m$ of loaves, and a row of $kp$ houses found $km$. By the count, $km$ and $kpt$ differ by at most 1, for every $k$. So $m = pt$, and $t = m/p$ would be a fraction. ∎

This holds for every solution that keeps the limit of half a loaf, not only for ours. Ours even follows an exact rule, and still it never repeats.

**Half a loaf is the best limit.** *If at most $h$ may go over each fence, and $h < \tfrac12$, then the endless street cannot do it either.* (This proof is a little harder. One can skip it.)

1. Let $f_j$ be the bread that goes to the left over the fence between the houses $j - 1$ and $j$, with a minus sign if it goes to the right. House $j$ gets $f_{j+1}$ and gives away $f_j$. So $f_{j+1} - f_j$ is $t$ if the house found no loaf, and $t - 1$ if it found one.
2. Think of a circle of length 1, on which numbers that differ by a whole number are the same place. There $f_0, f_1, f_2, \dots$ is a walk with steps of length $t$. It never comes back to a place, because $t$ is not a fraction.
3. Cut the circle into finitely many arcs shorter than $1 - 2h$. Two places of the walk lie in the same arc. So some number $k$ of steps moves every place by less than $1 - 2h$, but not by 0.
4. Take $k$ steps at a time. This goes around the circle in one direction, in equal strides shorter than $1 - 2h$. The places between $h$ and $1 - h$ form a gap of length $1 - 2h$. No stride can jump over it, so some $f_j$ lies in the gap. It is farther than $h$ from every whole number, also from 0. So more than $h$ goes over this fence. ∎

## How close can finitely many houses come?

*Some house of a street with $n$ houses misses $1/\sqrt2$ by at least $1/(4n^2)$. And for infinitely many $n$ all houses can miss it by less than $1/(2n^2)$.*

If the houses found $m$ loaves, the average in the evening is $m/n$. So some house misses by at least

$$ \left|\frac mn - \frac1{\sqrt2}\right| = \frac{|2m^2 - n^2|}{2n^2\left(\frac mn + \frac1{\sqrt2}\right)} . $$

The whole number $2m^2 - n^2$ is not 0, because $\sqrt2$ is not a fraction. As $m \le n$, the bracket is less than 2. So this is more than $1/(4n^2)$.

For the second part we look for $m$ and $n$ with $2m^2 - n^2 = 1$ or $-1$. Begin with $m = n = 1$, and replace $m, n$ by $m + n, 2m + n$ again and again. Then $2m^2 - n^2$ only changes its sign, since $2(m+n)^2 - (2m+n)^2 = n^2 - 2m^2$. And $m/n$ always lies between $\tfrac12$ and 1, because $m + n$ is less than $2m + n$ and more than half of it. So the bracket is more than 1, and the miss is less than $1/(2n^2)$:

| houses $n$ | 1 | 3 | 7 | 17 | 41 | 99 |
|---|---|---|---|---|---|---|
| loaves $m$ | 1 | 2 | 5 | 12 | 29 | 70 |
| each house misses by | 0.29 | 0.040 | 0.0072 | 0.0012 | 0.00021 | 0.000036 |

To share $m$ loaves equally among these $n$ houses, lay loaves of length $n/m$ end to end along the whole street. They fit exactly. Their length is at least 1 and less than 2, so again nobody finds two loaves, and next door is far enough. No middle lies on a fence: the middles are at the places $kn/(2m)$ with $k$ odd. As $n^2$ is $2m^2 + 1$ or $2m^2 - 1$, $n$ is odd, too. So $kn$ is odd and never a multiple of $2m$. ∎

## What a finite world does not know

Among finitely many houses every equal share is a count divided by a count, so it is a fraction. In an endless street there is no final count, and an equal share can be any number between $\tfrac12$ and 1: lay loaves of length $1/t$ for the share $t$. (If a middle lies on a fence, the house on the left finds the loaf. Then at most half a loaf goes over each fence.) Streets with finitely many houses can reach exactly the fractions among these numbers.

**What was known.** The pattern of loaves is a classical one. Such patterns are called Beatty sequences or Sturmian sequences, and the facts used here about multiples of $\sqrt2$ are standard. We did not find the puzzle with the street in a short search, and we do not claim that it is new.

**Try it yourself.** Which houses find a loaf if everybody should have $2/3$? Can a street do the $1/\sqrt2$ that has a first house but no last one? And why is next door no longer far enough if everybody should have only $1/4$ of a loaf?
