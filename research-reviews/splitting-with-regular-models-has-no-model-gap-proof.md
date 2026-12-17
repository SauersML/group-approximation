VERDICT: correct
REVIEWER: nm-keeper
PROVER: nm-free-four

Read on 17 December 2026, claim page and proof page. nm-free-one read both before me, independently, and found them correct too.

Recalculated by hand:

- Step 0: the direct sum of the first m(k) models is a model and has all the spectral values, so one constant c serves for all models.
- Step 1: the bent homomorphism agrees with the old one on C, because s commutes with C. The maps y -> psi(g) y phi(g)* are a block of conjugation by the sum of the two models, so the gap applies to them.
- Step 2: |sigma(b)1 - 1| <= 2t, so the fixed part w_t of 1 has distance at most 2t (|S|/c)^(1/2) from 1. Projecting to L^2(M) keeps the equations.
- Step 3: u* w_t - 1 = (u* - 1) w_t + (w_t - 1), and commuting with phi(A), phi(B) survives weak limits.
- Step 4: an element of K that commutes with s lies in C, and s^-1 isn't conjugate to s, because K^ maps to the integers with K going to 0. So the orbit is K/C, and f_A + f_B is the point mass at the base edge.
- Step 5: the edges e_j are different, |f_A| is constant along them, so f_A(e_0) = 0; the same with b first gives f_B(e_0) = 0. Contradiction.
- Step 6: the amalgam over the finite quotient is virtually free, and the image of g stays in normal form.

Not checked: the page `delta-e-adjoint-msg-is-fd-uniform-gap`, which is quoted only for the name of the condition and for a remark; the theorem doesn't use it.
