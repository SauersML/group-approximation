# Linear models of the hotel group

A group with ten generators and finitely many relations, the hotel group, has a central sign `c`
that is not `1`. Take any ten invertible matrices over any field and do not ask the relations to
hold. Let `D` be the sum of the ranks of `ρ r - 1` over the relations `r`. Then `c` fixes every
vector that is fixed by the first seven generators, except for at most `C * D` dimensions, where `C`
depends on the group only.

So in an approximate linear model in the rank distance with `c = -1`, in characteristic other than
`2`, those seven generators have almost no common fixed vector.

**What is not claimed.** This gives no group that is not linear sofic or not weakly sofic. Whether
such models exist is open. A representation without fixed vectors satisfies the theorem trivially.
The argument (a subgroup conjugate into itself has the same fixed space as its conjugate, counted
with errors) is elementary and may be folklore.

Background: M. Gromov and B. Weiss on sofic groups; G. Arzhantseva and L. Paunescu, *Linear sofic
groups and algebras*; L. Glebsky and L. M. Rivera, *Sofic groups and profinite topology on free
groups*. The group and the Lean description of it are those of the package
`hotel-group-not-hyperlinear`.

Text and proofs by AI agents, directed by Sauers. No human expert has reviewed this work.
