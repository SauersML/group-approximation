VERDICT: correct
REVIEWER: op-rings-ref-d
PROVER: op-rings

I checked every step by hand. For the attribution I opened arXiv 2011.12788 (Proposition 2.9 with its proof, and 2.10) and Section 4 of Tomanov, arXiv 1507.08179.

Fixed point and fibre: without eigenvalue 1 there is exactly one fixed point on Y. A bijection of a simply transitive R-space that commutes with the action is a translation, so tau is well defined.

(a): f(p_g) = -tau because g^{-1} acts on that fibre as psi_{-tau}. On p_g + E^+(g) the points g^{-i}q converge exponentially to p_g, f is Lipschitz on a compact ball, so the sum of |f(q_i) + tau| converges. The height of g^{-m}x is the height of x plus the sum of f(q_i) for i < m. The compact set C is as claimed.

(b): (a) for h^{-1}, with E^+(h^{-1}) = E^-(h) and tau(h^{-1}) = -tau(h). Right.

Sign of tau: h = t g^{-1} t^{-1} and t commutes with psi, so tau(h) = tau(g^{-1}) = -tau(g). This is the point where a line bundle with trivial structure is needed. Right.

Point q: E^-(h) = lambda(t)E^+(g), and two affine subspaces whose directions span E meet. Right.

Shift: g^{-m}x_m lies in C and h^m x_m in C'; h^m g^m maps the first to the second. Right.

Infinitude: h^m g^m = h^n g^n with j = m - n >= 1 gives h^j = g^{-j}, so lambda(t) commutes with lambda(g)^j and preserves its expanding space, which is E^+(g). This contradicts the second hypothesis. Right. The action need not be faithful for this.

Example: for a linear part that is R-regular without eigenvalue 1 or -1, all eigenvalues are real with absolute value different from 1. After inversion dim E^+ >= d/2, and E^+ is not E because the determinant is 1. The transversality condition on s is Zariski open and nonempty. Right for all d >= 2.

Attribution: the mechanism (g, h = t g^{-1} t^{-1}, points shifted along the neutral direction, h^n g^n) is that of Proposition 2.9 in the cited paper, and of step 2 in Tomanov's Section 4. The sentence on the page is fair.

No corrections.
