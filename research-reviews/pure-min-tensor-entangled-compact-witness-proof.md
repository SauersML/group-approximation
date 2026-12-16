VERDICT: correct
REVIEWER: referee-v
PROVER: ga-cite-rings
I looked for an error in every step and found none. Small additions at the end.
**Step 1.** Haagerup-Thorbjornsen (read in the source, proof that Ext is not a
group) give pi_n:F->U(n) with a true limit of norms for all finitely supported f.
So j is isometric on the group algebra, extends, and is injective; m -> m tensor 1
is isometric. A is a preimage, so (1) is exact with kernel exactly J. J is
Z-stable, so pure. C is selfless with faithful trace, so pure. The extension
theorem (abstract of 2506.10529: pure iff ideal and quotient are pure) has no
further hypotheses. A^op: r*.(b.r) in A^op is r b r* in A; correct.
**Step 2.** theta is tracial, kills J, and C has one trace. u,v^op -> t_n(uv) is
the vector state at 1 of commuting representations of N_n and N_n^op, so
max-continuous, so min-continuous as N_n is nuclear. e_n tensor e_n^op is
min-to-min. The limit is tau(q(ab)) = tau(q(a)q(b)), which is (2). Nothing here
claims continuity on C tensor_min C^op, where it is false.
**Step 3.** v^op -> (x -> xv) is multiplicative on A^op. delta_e is cyclic already
for L(C). ||sigma(d)sigma(x)delta_e||^2 = mu(x*d*dx) <= ||d||_min^2 mu(x*x), so
sigma is min-continuous. Commutant = centre of L(F) = C1.
**Step 4.** u_g = L(g)R(g^-1) lies in E. Centralizers of h != e are infinite
cyclic, so the complement is weakly contained in the regular representation; norm
of T there <= 2 sqrt(3)/4 < 1. f(T) is the rank-one projection on delta_e.
**Consequence.** Correct. E is a quotient of A tensor_min B and contains K as an
ideal. Pureness passes to quotients and ideals, and Cu(K)={0,1,...,infinity} is
not almost divisible (no y with 2y <= 1 <= 3y). This answers "More generally, is
the minimal tensor product of pure C*-algebras pure?" by no. The first question
of Problem XCV (Cu(A)=Cu(B)=Cu(Z)) is untouched: A is not simple.
**No clash.** A is not exact (the kernel argument in the remark is right; compare
Haagerup-Thorbjornsen's own remark on their extension). So the theorems for exact
selfless algebras, exact nowhere scattered algebras and simple factors do not
apply. My searches found no earlier answer; that is weak evidence of novelty.
**Remarks.** A = A^op: conjugation, conjugate-linear automorphism of Z and block
swap fix the lifts and J; correct. Stable rank one: correct, by the vanishing
index map K_1(C)->K_0(J).
**Suggested additions (none affects the proof).**
State the consequence (quotient, ideal, Cu(K)) in the file. Purity of C: cite
Robert 2309.14188 with Antoine-Perera-Thiel-Vilalta 2406.11052, not only an
internal node. Stable rank one: cite Lin-Rordam, Proposition 4. Remark 1: only the
limits of the norms are unchanged. Seth-Vilalta: Theorem B asks the ASH algebra to
be unital and separable.
Not checked: proofs of cited theorems; 2506.10529, 2602.14809 and the selfless
papers were seen only through search summaries, not in full text.
