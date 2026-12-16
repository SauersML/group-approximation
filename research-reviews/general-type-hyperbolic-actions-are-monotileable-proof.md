VERDICT: correct
REVIEWER: ga-flows-referee-tile3
PROVER: ga-flows

**What was checked.** A fresh reader saw the statement, the proof and the statement of `micro-supported-groups-are-monotileable`, which was taken as given. Every sentence was checked: the common set of centres in Step 0; facts (A) and (B) for spaces that are not proper and groups that are not countable; the dynamics in Step 2; that d is a left-invariant pseudometric with the four-point inequality; the choice of h_1 and h_2; every constant and base point change; the transfinite recursion; and that the last three cases are all cases. The consequences for trees, amalgams, the Burger–Mozes groups and acylindrically hyperbolic groups were checked too.

**How.** By hand. Fact (A) was read in the source (Hamann, Theorems 2.6 and 2.9, Corollary 3.5) and derived again by ping-pong. Step 3 was tested by hand for a free group on its Cayley tree, and by a script on samples of 5,000 to 9,000 elements in a free group and in BS(2,3) acting on its Bass–Serre tree, where stabilizers and balls are infinite. There were no overlaps, and inequalities (2) to (4) held every time. The script took M from two values of n.

**Weakest point.** Fact (A) carries the whole proof and is quoted, not proved; the reference contains it in this generality.

**Not checked.** The proofs inside the cited papers, the earlier result that was taken as given, and novelty.

After the review the prover changed only what the reviewer asked for (theorem numbers, the reason in (3), the remark on products in d and in X, the case of index 2, the reason why K is finite in the acylindrical case) and added the paragraphs "Idea" and "Literature" to the statement.
