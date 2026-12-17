---
rg: 2
id: volume-flows-on-s3-can-avoid-all-contact-structures-proof
kind: route
title: "A contact structure transverse to the flow would be filled by the symplectic manifold on one side of the three-sphere, so it would be the standard one; the Chern number of the core sphere forbids it"
target: volume-flows-on-s3-can-avoid-all-contact-structures
requires: []
---

Notation as in the claim. `F` is the tubular neighbourhood of `A`, and `C = Y - F` is the other side.

## The reason

A plane field is transverse to X exactly if w is nowhere zero on it. So a contact structure transverse to X is filled by the symplectic manifold on one side of S^3: by F if it is positive, by C = Y - F if it is negative. On S^3 only one structure has a filling, the standard one. So X would lie in the class of the Hopf field or of its mirror image, and c1(A) says that it doesn't.

## Proof of the theorem

Let Z be a contact structure transverse to X.
1. If Z is positive, it is positive for S^3 as the boundary of F. The symplectic form is nowhere zero on Z. So (F, Z) is a filling in the sense of (S1), and Z is isotopic to the standard structure of S^3 by (S1) and (S2).
2. If Z is negative, it is positive for -S^3, which is the boundary of C. In the same way Z is isotopic to the standard structure of -S^3.
3. For an oriented plane field on S^3 let T be the number of (S3): T = c1^2 - 2 chi - 3 sigma of any compact almost complex manifold with boundary S^3 whose complex tangent lines there form the plane field. The ball gives T = 0 - 2 - 0 = -2 for the standard structure. Reversing the orientation of S^3 changes the sign, so T(Z) = -2 in case 1 and T(Z) = +2 in case 2. This count and its use against a field are Etnyre and Ghrist's (*Tight contact structures and Anosov flows*, Example 3.2, Lemma 4.1, Theorem 4.2).
4. Take an almost complex structure on F that is compatible with the symplectic form. The form is positive on its complex tangent lines along S^3, so these planes are transverse to X too, and homotopic to Z. So T(Z) = c1(F)^2 - 2 chi(F) - 3 sigma(F) = -c1(A)^2 - 4 + 3 = -c1(A)^2 - 1. This is -2 only for c1(A) = 1 or -1, and never +2. QED

The negative half needs no condition on c1(A).

## Proof of the corollary

*Proof.* Let X be tangent to the contact structure ker n, so n(X) = 0 and n ^ dn has no zeros. Take a 1-form a with a(X) = 1 and put b = a + A n. Then b(X) = 1 and b ^ db = A^2 n ^ dn + A (a ^ dn + n ^ da) + a ^ da has no zeros for large A. So X is transverse to the contact structure ker b, against the theorem. QED

## The quoted theorems, with sources opened on 17 December 2026

| Used | Statement in the source | Hypotheses here |
|---|---|---|
| (S1) fillable implies tight | Y. Eliashberg, *Contact 3-manifolds twenty years since J. Martinet's work*, Ann. Inst. Fourier 42 (1992), Section 1.5, pages 168-169. Fillable means: M bounds a symplectic W, the form is nowhere zero on the planes, and the two orientations of M agree. Also H. Geiges, *Contact geometry*, arXiv math/0307242, Theorem 3.23, with W compact | F and C are compact. No collar and no convex boundary is needed |
| (S2) S^3 has one tight structure | Eliashberg, same paper, Theorem 2.1.1: for positive structures, up to isotopy. Geiges, Theorem 3.28 | used for S^3 and for -S^3, each with its own orientation |
| (S3) T depends only on the homotopy class | R. Gompf, *Handlebody construction of Stein surfaces*, arXiv math/9803019, Definition 4.2 and Theorem 4.5. T is his theta. It doesn't depend on the orientation of the planes, and changes sign with the orientation of M | c1 of the planes is torsion, because H^2(S^3) = 0. Etnyre and Ghrist use the same number in the same way (Theorem 3.1, Example 3.2: -2 and +2) to show that S^3 has no Anosov flow; Geiges and Zehmisch use a quarter of it |

**Not opened:** the proofs behind (S1), Gromov 1985, 2.4.D2', and Eliashberg, *Filling by holomorphic discs and its applications*, Theorem 3.2.1 (numbers as Geiges cites them); and Hirzebruch-Hopf, on which Gompf's theorem rests.

**Volume and smoothness.** That X preserves volume isn't used beyond "X spans ker w". The symplectic form, S^3 and w are smooth. The quoted theorems are for smooth contact structures. If Z is the kernel of a form that is only C^1, a smooth form close to it in C^1 is still contact and still transverse to X, so the theorem holds for it too.
