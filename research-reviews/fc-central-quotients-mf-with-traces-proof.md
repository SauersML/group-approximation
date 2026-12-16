VERDICT: correct
REVIEWER: ga-cite-rings-referee-a
PROVER: ga-cite-rings

I re-derived steps 0 to 6 by hand and found no mathematical error. The wording points below do not affect the theorem.
Step 0: local residual finiteness and finite conjugacy classes pass to E_1. Only values on F and FF matter.
Steps 1, 2: S is finite, symmetric and invariant. P has a center of finite index, so growth is polynomial and r exists. (1) is inclusion-exclusion.
Step 3: finitely many nontrivial elements are to be separated; s(g)b^-1 is nontrivial because S^(2r) lies in N.
Step 4: phi is a coefficient of the regular representation, and a class function because B is invariant and q is onto.
Step 5: T_rho is central in rho(C[Q]) by invariance of the whole set S. The sum of squares is exactly 2 c_rho. Markov gives kappa.
Step 6: (4) is right, since each of the two sums equals kappa. Total trace error is below eps/2. Integer multiplicities exist.
Order of constants: s and S from F, delta from eps, eta from S, delta and eps, r from S and eta, Q from r and F. There is no circularity.
Centrality is never used secretly. N enters only through invariance of S and B, and through t = s(g)s(h)s(gh)^-1 being on the left.
Remarks: hyperlinear and weak MF (Definition 2.7 of arXiv:1210.4050) follow. The C*(G) form agrees with Definition 3.1(2) and
Proposition 3.3(1) of Rainone and Schafhauser. I compared the central case with the printed proof of Theorem 2.17: the traces are as stated.
Computation (exact formulas, pure Python): Heis(Z[1/2]) modulo z(Z), eps 0.6, and (Heis(Z[1/2]) x| C2) x S3 modulo z(Z) x S3, where N
is neither central nor abelian, eps 0.95. Weights sum to 1, (3) held for every irreducible, and defects and traces were within the bounds.

Wording to improve:
1. Route title: the model is not the regular representation cut down. The weights are those of phi, not the Plancherel weights.
   Better: "Weight the irreducibles of a finite quotient by an almost invariant class function and drop those where the defects act badly".
2. Line 88: in the paper the final pi_n maps to a direct sum of quotients and need not be onto. Say "a homomorphism pi_n to a finite group E_n".
3. Line 91: "within 1/n" holds once x lies in the finite set F_n, so add "for large n".
4. Line 83: say "a sequence of maps u_n along an exhaustion", and that unitaries of the ultraproduct lift to unitaries for the converse.
5. Step 0: s may have to be chosen again, with values in E_1, on the image of E_1 outside F and FF.
6. Statement, Jacobi example: add that the group is linear over Q, so its finitely generated subgroups are residually finite (Malcev).

Not checked, because they rest on other nodes: that weak MF does not imply MF with traces, the reduced C*-algebra comparison as proved
there, the credit to that proof, and the literature search.
Weakest point: step 5 with (3). Everything depends on one scalar c_rho controlling all defects at once, which needs the full
E-invariance of S. It holds. In the text around the proof, the weakest part is the unproved converse remark in the statement.
