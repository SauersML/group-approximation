---
rg: 2
id: gem-cheap-copies-look-commutative-proof
kind: route
title: Two moves that do not commute make room for a second parent, and a list that is its own offspring would be higher than itself
target: gem-cheap-copies-look-commutative
requires: []
---
The complete proof is the section "Proof" of `gem-cheap-copies-look-commutative`. Its steps:

1. **Switch and check.** If two moves `a, b` of `A` do not commute in the limit, their copies in room `0` give matrices `w` and `x`. The part of `x` that `w` reverses has a size that does not depend on the number of rooms.
2. **Copies are free.** One short move does the same job in `N` rooms. After averaging away what the other rooms do, the copies in single rooms are perpendicular parts of this one move, so together they cost no more than it does.
3. **A list that is its own offspring.** Finite size enters once, through Brouwer's theorem. As copies are free, this list is hardly disturbed by `A`. Its members have two parents where `a` and `b` do not commute, and one parent elsewhere.
4. **Heights.** The projections to what `w` keeps and what it reverses pay exactly for the second parent. So every family tree ends, and each member has a height, one more than its parents.
5. **More often up than down.** Compare two members of the list. By symmetry the first is higher at most half of the time. As an offspring it is higher more than half of the time. This is a contradiction.
