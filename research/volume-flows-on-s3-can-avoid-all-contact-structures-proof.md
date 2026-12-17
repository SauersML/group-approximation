---
rg: 2
id: volume-flows-on-s3-can-avoid-all-contact-structures-proof
kind: route
title: "Cut a closed symplectic four-manifold along the three-sphere: a contact structure of either sign would make one of the two pieces look like a ball, and the Chern number of the core sphere forbids it"
target: volume-flows-on-s3-can-avoid-all-contact-structures
requires: []
---

**Quoted,** with the places where the author and a reader found the statements on 17 December 2026:

- A contact structure with a symplectic filling is tight: Y. Eliashberg, *Contact 3-manifolds twenty years since J. Martinet's work*, Ann. Inst. Fourier 42 (1992), Section 1.5, with reference to Gromov; also H. Geiges, *Contact geometry*, arXiv:math/0307242, Theorem 3.23.
- `S^3` has exactly one tight positive contact structure up to isotopy: Eliashberg, same paper, Theorem 2.1.1; Geiges, Theorem 3.28.
- `c1^2 = 2 chi + 3 sigma` for closed almost complex four-manifolds (Wu), as quoted by Etnyre and Ghrist, (5). That the number `T` below depends only on the homotopy class of the planes on the boundary: R. Gompf, *Handlebody construction of Stein surfaces*, arXiv:math/9803019, Definition 4.2 and Theorem 4.5, where it is called `theta`.

Not opened: Gromov 1985 and Eliashberg, *Filling by holomorphic discs and its applications*, where the first theorem is proved.

Notation as in the claim: `Y`, `A`, `w = i_X vol = dl`.

Let F be the neighbourhood of A and C = Y - F. Suppose X is transverse to ker a, with a(X) > 0.

**Positive: a ^ da > 0.** On [0,R] x S^3 the form O = d(l + ta) satisfies O ^ O = 2 dt ^ (a(X) vol + t a ^ da) > 0. Glue it to F at t = 0. For large R the upper end is convex with contact form l + Ra, whose planes are isotopic to ker a. So ker a is fillable, tight, and standard. X is transverse to it, so the planes TS^3/X are in the class of the standard structure of S^3.

**Negative: a ^ da < 0.** On [-R,0] x S^3 the same formula is positive because t <= 0. Glue it to C at t = 0. The end t = -R has the orientation -vol, and l - Ra is a positive contact form for it when R is large. So ker a is fillable and tight on -S^3, and TS^3/X is in the class of the standard structure of -S^3.

**Counting.** For a compact almost complex 4-manifold with boundary S^3 put T = c1^2 - 2 chi - 3 sigma. It adds up under gluing along S^3 when the planes on the boundary are homotopic, and it is 0 for closed manifolds. The projective plane minus a ball has T = 9 - 4 - 3 = 2, with the standard planes on its boundary.
- In the positive case F can be closed up by this piece, so T(F) = -2.
- In the negative case C can be closed up by it, so T(C) = -2. As F and C together are Y, T(F) = 2.
- But c1(F)^2 = -c1(A)^2, chi(F) = 2, sigma(F) = -1, so T(F) = -c1(A)^2 - 1. This is -2 only for c1(A) = 1 or -1, and it is never 2.
Both cases are impossible. QED

A has odd c1, as A.A is odd; so |c1(A)| > 1 means at least 3.

## Remarks from the second reading

- *Gluing* uses the neighbourhood theorem for hypersurfaces in symplectic four-manifolds.
- *The complex tangent planes* along `S^3` are in the class of `TS^3/X` because `JX` is normal to `S^3` if `J` is compatible with the symplectic form.
- *The negative half* needs no condition on `c1(A)`.
- *A shorter way.* Eliashberg calls a contact structure fillable already if the symplectic form of a compact filling vanishes nowhere on its planes, and such structures are tight. Here that holds for `F` in the positive case and for `C` in the negative case, because `ker w` is transverse to the planes. So the collars are not needed.
