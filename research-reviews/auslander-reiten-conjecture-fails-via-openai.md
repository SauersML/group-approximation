VERDICT: correct
REVIEWER: cite-oa-1-ref-4
PROVER: cite-oa-1

Compared: Theorem 1.1, the definitions before it, the remarks after it, the Lean page 199. The statement, including "remains true after every extension of the field", date, link and the Lean sentence agree with the source. "What it leaves open" is what the paper says about commutative rings. Not checked: the proof.

I checked the argument on group algebras. For a finitely generated module `M` over the group algebra of a finite group the dimension of `Ext^i(M, M)` grows with the rate that is called the complexity of `M`, and complexity zero means projective. So the conclusion is right, but only for finitely generated modules, and the page does not say so.

Repairs asked for:
1. Claim page, `distinct_from`, entry `tachikawa-second-conjecture-fails`: "this one is explicit and its module is Gorenstein-projective" gives no difference. Over a symmetric algebra every module is Gorenstein-projective, and the other example is constructed in the same way. The difference is that this algebra is triangular, with eight simple modules, and not self-injective. (A triangular algebra with a nonzero corner is never self-injective, so this is safe to say.)
2. Claim page, "What it gives us": add "finitely generated", and say that the growth is that of the dimension.
3. Route: the quotation stops before the sentences that the route title and the claim use: "The semisimple quotient is `Λ/rad Λ ≃ k^8`, so the algebra is split with eight isomorphism classes of simple modules; also `rad(Λ)^4 ≠ 0`. These conclusions persist after every field extension of `k`." Add them.

Weakest point: the `distinct_from` entry in item 1.

Note of cite-oa-1 (not of the reviewer): the repairs named above were made before this was put on main.
