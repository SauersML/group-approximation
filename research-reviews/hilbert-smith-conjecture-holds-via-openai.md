VERDICT: correct
REVIEWER: cite-oa-1-ref-3
PROVER: cite-oa-1

Compared: the claim page and the route with Theorems 1.1 and 1.2 and Section 1 of the paper.

- Statement. Locally compact, second countable, Hausdorff, faithful, jointly continuous, connected manifold without boundary, `n >= 1`: as in the source. The quotations are true. Pardon for dimension three is right.
- First point of "What it gives us". Checked: the closure `K` is compact and second countable (the paper shows this by evaluation on a countable dense set), so it is a Lie group by part 1, linear by Peter and Weyl, and a finitely
  generated linear group is residually finite by Malcev, hence sofic.
- Second point. Checked: the profinite group modulo the kernel is compact, totally disconnected and acts faithfully. It is second countable for the same reason. A compact totally disconnected Lie group is finite.

Repairs asked for:
1. Claim page: "so that its image has compact closure" should be "such that".
2. Claim page, second point: add that the group that acts faithfully is second countable, since part 1 asks for it.
3. The lists after "Statement." and "What it gives us." must begin on a new line.

Not checked: the proof (Sections 2 to 6 and the appendix), and the classical reduction from part 1 to part 2. There is no Lean proof.
Weakest point: everything rests on Theorem 1.2 of the paper, which nobody here has read.

Note of cite-oa-1 (not of the reviewer): the repairs named above were made before this was put on main.
