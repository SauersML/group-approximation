# What can a group remember?

**The question.** We usually ask which finite things imitate an infinite group. Turn it around: which finite things does an
infinite group contain, and how far must you walk in it to find them?

![Walking distance to a stored finite group against its size, on a logarithmic scale. Simple and abelian groups are nearest, the typical finite group needs the square, all finite groups together lie between square and cube, and in the shift group the distance grows like the size itself](how-far-to-a-stored-group.svg)

**The picture.** Think of an infinite group as a memory that you walk through. You start at 1, and every step is one of
finitely many generators. Some infinite groups contain every finite group. So somewhere in such a memory there is a copy of
the finite group `F`. Its *distance* is the number of steps that you need to reach all its elements.

How small can the distance be? Within `R` steps there are only about `e^(const R)` elements. So a memory cannot store many
different things close to the start. This is a law of information, and it holds in every group.

## The theorem

([statement](../../research/remembering-a-finite-group-costs-its-information.md),
[proof](../../research/remembering-a-finite-group-costs-its-information-proof.md))

There is one finitely presented group that stores every finite group, and most of them as close as the law of information allows:

| What is stored | Distance in the best memory | Can another group do better? |
|---|---|---|
| Simple and abelian groups with `N` elements | about `log N` | no |
| The typical finite group with `N` elements | about `(log N)^2` | no |
| All groups with `N` elements and at most `k` generators | at most `K k (log N)^2` | not in the worst case, for fixed `k >= 2` |
| All finite groups with `N` elements | at most `K (log N)^3` | **open**: the exponent is between 2 and 3 |
| Everything that three elements of any group can do within radius `r` | exponential in `r` | no, except for the base |

"No" means: up to a constant factor. The line on the typical group uses a recent theorem of Su and Xia
([arXiv:2610.11092](https://arxiv.org/abs/2610.11092)): counted up to any large size, almost all finite groups have `2^m`
elements for some `m` and class two, which means that all commutators commute with everything.

**Why it works.** *Short addresses.* Any list of elements can be stored so that number `i` has an address of length about
`log i`. So one lists what is to be stored, the simplest things first. *Shared storage.* There are far more groups of class two
with `N` elements than there are elements within distance `(log N)^2`. They fit in all the same, because they overlap: a group
is spread over several generators, and each generator serves in very many groups.

**The first idea is a bad memory.** Take the shift of the integers together with the exchange of 0 and 1. These two moves
generate a group that contains every finite group. But for a cycle of prime length `p` you have to walk at least `p/2` steps,
and not `log p`.

**There is no smallest memory.** A group that sits inside every finitely generated group that contains all finite groups is
itself finite. So such memories have nothing infinite in common.

## An open question

How far away must the most distant group with `N` elements be, in the best memory: `(log N)^2`, `(log N)^3`, or something in
between? A finite version was asked before ([arXiv:2311.15652](https://arxiv.org/abs/2311.15652), Question 6.10): how large must
a finite group be that contains all groups with `p^n` elements? One group with `p^(n^2+3n)` elements
contains almost all of them, for fixed `p` and large `n`.

**Known before.** The page of the theorem says what we searched and what we found (16 December 2026). One AI reader has checked
the proof, no human expert has.
