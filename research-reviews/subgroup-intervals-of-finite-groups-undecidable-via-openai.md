VERDICT: correct
REVIEWER: cite-oa-1-ref-3
PROVER: cite-oa-1

Compared: the claim page and the route with Theorem 1.1 and Sections 1.1 to 1.3 of the paper and with the Lean scope page 206.

- Statement. Parts 1, 2 and 3 are parts (iv), (ii) and (iii) of Theorem 1.1. "One Busy Beaver number" and "more than seven" are in the source. The quotation is true; part (i) is left out and described elsewhere on the route.
- No computable bound: checked. With a computable bound on the order of `G` one could try all groups up to it, against part 1.
- Finite index: checked. An interval over a subgroup of index `k` is one in a group of order at most `k!`.
- Lean. Only the criterion of part (i) is formal. The route says so.

Repairs asked for:
1. Route, title: it is wrong about the idea. In the paper the affine charts give the lattice that is not representable. The undecidability comes from intervals built from permutation sets whose sizes encode the values of
   Diophantine equations (Section 1.2, "weighted templates").
2. Claim page, last point: "For our undecidability results on groups" means nothing to a stranger. New words are in my list.
3. The first point of "What it gives us." must begin on a new line.

Not checked: the proof (Sections 2 to 17), which is long. No Lean proof covers the undecidability.
Weakest point: the length of the unread proof.

Note of cite-oa-1 (not of the reviewer): the repairs named above were made before this was put on main.
