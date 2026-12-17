# gem-tugboat-1: a move and its twist cannot both fit in the same room (trace of a projection = a head count)

1. **In one sentence.** If a room is carried onto a part of itself, the part is the whole room; so somebody who is at home only in the smaller
   room is at home in the big one, and that is absurd when they pick up a minus sign there.

2. **Picture.** Two rooms W^H inside W^K, same number of beds because t carries one onto the other. The matrix c lies in the second room and is
   turned by a fifth of a circle by one element of H, so it is not in the first.

3. **The group.** q = 5. In SL_3(F_5[x]) let
   X1 = e12(F_5), X2 = e23(F_5), X3 = e31(F_5 x), H = <X1, X2, X3>.
   - x -> x^2 is an injective endomorphism f of H, because e31(x^2) = [e32(x), e21(x)] and e32(x), e21(x) are commutators of the X's.
   - chi(h) = coefficient of x in the entry (3,1) is a homomorphism H -> Z/5 (h is upper unitriangular mod x), chi is not trivial, chi(f(h)) = 0.
   G = < H, z, c, t | z^5 = 1, z central, c h c^-1 = h z^chi(h), t h t^-1 = f(h) >.
   (H x <z>) with c is a semidirect product, t is an HNN letter over it, so H and z survive: z is not 1 in G.

4. **No errors.** Let G act on C^d with z = scalar w, w^5 = 1, w not 1. Let H act on W = M_d by conjugation. K = f(H) = tHt^-1 lies in H, so
   W^K contains W^H, and t carries W^H onto W^K: same dimension, so W^K = W^H. The matrix c is in W^K, so c commutes with H.
   But c h c^-1 = h w^chi(h). Contradiction.

5. **Errors, operator norm (MF): the proof is complete, half a page.**
   Gap lemma: let Q_i = 1 - (average over X_i) in any unitary representation of H, D = Q1+Q2+Q3. Each pair X_i, X_j generates a Heisenberg group of
   order 125, where the angle between the fixed spaces has cosine at most 1/sqrt5 (look at the irreducible representations). So
   Q_iQ_j + Q_jQ_i >= -(Q_i+Q_j)/sqrt5, and adding up, D^2 >= (1 - 2/sqrt5) D. So D has no spectrum in (0, 0.1).
   Asymptotic representations in operator norm give honest representations into the quotient C*-algebra (products modulo null sequences), acting on
   W with its Hilbert-Schmidt norm. So the spectral projection E of D below 0.05 is asymptotically the projection to W^H, E' = tEt^-1 the one to
   W^K, E'E is close to E, the ranks are equal, so E' is close to E in operator norm. c/sqrt(d) is in E', so in E. Contradiction as in 4.

6. **Walls** (read afterwards). 1: finite size is used once, "two spaces of the same finite dimension". 2, 3, 4: G itself is sofic, so only the
   worst-vector ruler can fail, and it does. 5: NOT passed for average rulers. 6: finitely many moves, fixed before. 7: one step only.
   Full proof on main: `gem-not-mf-by-three-mirrors` with its draft. It proves a spectral gap by hand, so it is a rival, not a favourite.

7. **What is missing.** Average errors (sofic, hyperlinear). There the count can DRIFT: cut C^d in J equal pieces, let t push piece j to piece j+1
   and let the number of beds double each time; only a share 1/J of the space sees an error. G/<<...>> -> Z, t -> 1, and extensions of sofic groups
   by Z are sofic, so for this G the drift probably really happens. Exact missing statement: replace the single letter t by a group T that has no
   direction to drift in. Candidate: T = GL_3(Z) acting on the exponents of F_5[N^3]; all six elementary matrices push the cone N^3 into itself,
   and no function on finite sets can go up, at most points, under all six of them (the hexagon argument for orders on SL_3(Z)).

   LATER: this drift is ended on two pages on main. `gem-six-elementary-matrices-cannot-all-climb` (SL_3(Z), errors of small rank) and
   `gem-rooms-draw-lots-without-commuting` (swaps of 12 or more rooms, small rotations allowed). Both start from sizes that exist; what is still
   missing is a short proof that what almost commutes with H is close to an honest algebra.

8. **Length.** MF alone: one page, complete. With average errors: 3 to 4 pages if the drift lemma works for matrices and not only for points.
