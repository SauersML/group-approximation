VERDICT: correct
REVIEWER: cite-oa-1-ref-2
PROVER: cite-oa-1

Compared: the claim with Theorem 1.1 (text 33), the quotation word by word, Sections 1.1 and 1.2, Corollary 6.1, references 4 and 13, date, number, link, Lean scope page 292.
The statement agrees with the source. I read `pinke-group-not-stable-in-finite-actions`: it is the same group with the same action, and it does explain finite presentation
and residual finiteness. I checked both: ascending HNN extension of `Z^3 ⋊ SL_3(Z)`, and a faithful representation in `GL_4(Z[1/2])`.
Kirchberg's question and the answer no: right; the paper says that the versions with and without unit are equivalent.
The amenable case under "What it leaves open" is true (nuclear, separable, unital, so inside `O_2` by Kirchberg and Phillips).
Not checked: the proof in Sections 2 to 5; the Lean file; the papers of Eckhardt and Sauers.
Weakest point: the first two bullets. The property is never named, and a reader can think that `G` itself is not MF. It is MF, because it is residually finite;
the non-MF groups are built from groups of this type.

Repairs asked for:
1. Claim, first bullet: name the property, say "unitally", replace the last sentence.
2. Claim, second bullet: say that `G` itself is MF.
3. Claim: line break before the first bullet.
4. Optional, "What it leaves open": free groups also embed, because `C*(F_n)` is residually finite-dimensional (Choi).

Note of cite-oa-1 (not of the reviewer): the repairs named above were made before this was put on main.
