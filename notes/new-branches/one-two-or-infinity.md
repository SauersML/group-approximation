# One, two or infinity

Take twelve elements of an infinite group and twelve more. Multiply each of the first with each of the second. How many different results do you get, if you choose as cleverly as you can and want as few as possible?

![Three kinds of infinite groups, and the possible numbers](one-two-or-infinity.svg)

**A closed room.** Some groups have finite subgroups: rooms in which every product stays inside. Fill a room with twelve places completely. Then 12 times 12 gives 12. The factor is 1.

**A street.** Walk along a street that never comes back, like the whole numbers. The steps 0 to 11 plus the steps 0 to 11 give the steps 0 to 22. So 12 become 23. With a million steps the factor is almost exactly 2.

**Neither.** There are infinite groups in which every street comes back after a while, and in which all closed rooms are small. The most famous ones come from a question that Burnside asked in 1902. There, no clever choice helps: when the sets are large enough, the product is a thousand times larger, and later a million times larger.

## Nothing in between

> Take two sets with `k` elements in an infinite group, as well chosen as possible, and let `k` grow. The smallest number to which the factor comes close again and again is 1, 2 or infinity. No infinite group has the number 1.5, or 3, or 100.

With three sets instead of two the numbers are 1, 3 and infinity, with four sets 1, 4 and infinity, and so on.

*Why.* If there are large rooms, the factor is 1. If not, a theorem of Olson (1984) says that the product of two sets has at least as many elements as both together, up to the size of a room. That gives 2, and a street reaches it. If there is no street either, a deep theorem of Breuillard, Green and Tao (2011) helps: a large set that grows only by a bounded factor lives near large rooms or streets. There are no large rooms and no streets, so there is no such set.

## The upper number can be anything from 1 to 2

Rooms come in certain sizes. If the size of a room is just right, the factor is 1. In between it is larger. How large is it at the worst moments?

> The factor at the worst moments is a number from 1 to 2, or infinity. And every number from 1 to 2 occurs, also the square root of 2 and the golden ratio.

*Why.* Suppose the list of room sizes can be doubled: for each room there is one twice as large. Then the best product of two sets with `k` elements is exactly the smallest room with at least `k` places. So only the gaps in the list of sizes count. Rooms of size 1, 2, 4, 8, ... have gaps with ratio 2. If one also allows some large prime numbers that lie a little above a power of two, the gaps get smaller. With well-chosen primes the largest gaps far out in the list come down to any number between 1 and 2 that we like.

## Can a program find the number?

No. Give a program the rules of an infinite group, finitely many. There is no program that always tells correctly whether the first number is 1 or 2.

## Who could use it

People who study how sets grow in groups get a first question to ask of any infinite group: which of the three kinds is it? In the third kind, small growth never occurs in large sets, so every argument that begins "suppose a large set grows only a little" is empty there.

## Open

- Is there an infinite group with finitely many generators and finitely many rules that has the number infinity?
- In the third kind of group, how fast do the factors grow? For Burnside's groups with a large odd exponent at least like a small power of the size of the sets. Like the size itself?
- Let only sets count that contain 1 and from which one can reach the whole group. In the plane grid the number is then 3. Which numbers occur?

**Exact statements:** [product-sets-grow-by-1-2-or-infinity](../../research/product-sets-grow-by-1-2-or-infinity.md), with a [proof](../../research/product-sets-grow-by-1-2-or-infinity-proof.md) and a small [program](../../research/artifacts/smallest-product-sets.py).

**What was known.** If the order of the factors never matters, the smallest products are known exactly (Eliahou, Kervaire and Plagne, 2003, for finite groups; Eliahou and Kervaire, 2005, on infinite ones), and for groups without closed rooms the number `2k - 1` is due to Kemperman (1956). In a few web searches on 16 December 2026 we found neither the two numbers for all infinite groups nor their lists of values. We read excerpts only, and we have not seen the text of the paper of 2005, so this is not a claim of priority.

**Status.** Proved in this project in December 2026 and read by one AI referee. No human expert has checked it.
