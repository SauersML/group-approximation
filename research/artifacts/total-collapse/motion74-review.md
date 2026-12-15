# Uniform multiplicity one by a common polynomial annihilator

**Pass.** In the setup of `rank74-review`, every nontrivial homomorphism has maximal simultaneous activity h=1, regardless of primes. The proposed full-rank proof also works, but the first proof needs no rank at all.

Use `rank74-review` to get a finite maximum h≥1. Fix a level and h ancestors attaining it; write P for their product of binary activity idempotents. At k additional levels, letting q=N_b^k and d=2h, P splits into nonzero pairwise orthogonal idempotents P_a indexed by a∈(ℤ/q)^d, choosing one descendant per ancestor. Indeed maximality forces exactly one active descendant in each packet and none outside.

In each ancestor copy of E₅(R_b) take the two commuting matrices diag(u,u,u,u⁻³,1) for the two coordinate translation units u. These lie in E₅ by multiplying three elementary-group diagonals with u at one of the first three coordinates and u⁻¹ at the fourth (the two-by-two Weyl identity). Insert by the fixed ancestor corner maps. Different packets commute as their corners are disjoint. Conjugation fixes the coarse 3-cycle and translates its fine 3-cycles by a coordinate step: on the first three coordinates this is scalar translation of the phase indicator, and on the other two the cycle is identity. The subdivision within the ancestor is the ordinary phase partition of its copy of R_b, by the iterated corner construction. Index phases by their offsets modulo q, choosing the sign to match the crossed-product convention. Thus the d commuting target images T_i commute with P and satisfy

    T^v P_a T^(−v) = P_(a+v)   (v∈ℤ^d).

In particular **no** nonzero Laurent polynomial f over F₂ satisfies f(T)P=0: choose q large enough to separate all exponents in its finite support modulo q. Multiply on the right by P_0 and on the left by P_v to isolate a single nonzero term T^v P_0.

Suppose h>1. For every x∈X_c use the regular orbit representation on finitely supported F₂^s-valued functions on ℤ². For each standard column δ_{0,j}, the vectors

    T^v P δ_{0,j},   v∈{0,…,n}^d,

are supported in a square of radius H(1+dn), with H fixed by the finite propagations of P and T_i, uniformly in x. Their number (n+1)^d eventually exceeds s(2H(1+dn)+1)². Fix one such n. For each x and j a nonzero polynomial f with support in that box therefore annihilates the column. **Take the product F of all nonzero polynomials over F₂ supported in that box.** There are finitely many; F≠0 by the integral domain property. Commutativity makes F(T)P annihilate every origin column for every x. Thus F(T)P=0 in the target ring: those columns as x varies detect every displacement coefficient. This contradicts separation. Hence h=1.

Equivalently, even over an infinite scalar field, each individual relation holds on a clopen neighborhood by finite propagation and local constancy; compactness and the finite number of columns give a finite product.

## Verification of the stronger proposed rank argument

For every nonzero f, put A=f(T)P=PAP. Use the orbit matrix rank on **all** matrices, not merely the K₀ state on idempotents. This rank obeys the Sylvester inequalities by finite box approximation modulo boundary rank; in particular rk(BC)≥rk(B)+rk(C)−rk(P) if B=BP,C=PC (apply ordinary Sylvester to B+(1−P) and C when B=PBP, as used below: the first factor has rank rk(B)+rk(1−P) by orthogonal block additivity; in general use the block matrix [[B,BC],[P,C]]=[B;P][P,C], whose rank is at most rk(P), then subtract its upper-right block at rank cost rk(BC) to leave a triangular matrix of rank at least rk(B)+rk(C)). It is faithful on all matrices since simplicity writes 1 as a finite sum of left-right multiples of any nonzero element.

Take R bounding the sup norms of the exponents, w their lexicographic maximum, I={R,…,q−1−R}^d and Q=Σ_{a∈I}P_a. Then D=QT^(−w)AQ in QMQ has diagonal Q and strictly triangular remainder in lexicographic order: a term from a to b requires b+w=a+v modulo q, hence literally since both sides lie in the box, and b<a for v≠w. Consequently D is invertible in QMQ by nilpotence. Thus rk(P)≥rk(A)≥rk(Q)=(1−2R/q)^d rk(P), proving equality as q grows.

If a nonzero finite vector ξ=Pξ on an orbit satisfies Aξ=0, represent ξ as the origin column of a matrix V of constant-coefficient translations. The identities (1−P)Vδ=AVδ=0 persist on a clopen neighborhood U of that orbit basepoint, for the chosen column δ. Right multiplying V by the diagonal origin-test coefficient 1_U E_jj (a multiplication operator at every site) gives a nonzero matrix C with PC=C and AC=0, by translation covariance. The corner inequality forces rk(C)=0, impossible. Thus **every** nonzero finite vector in the P image has linearly independent Laurent translates. Applying the same volume bound to one such vector also yields h=1.

## Failed shortcuts and scope

Transporting a vector after applying a fine P_0 yields independent translates in distinct fibers, but its initial support need not be controlled uniformly. Transporting an unprojected vector and applying the corresponding projections afterward need not detect independence of the inputs, since those projections differ. Using only linear independence of T^v P as algebra elements and the quartic growth bound gives merely h≤2. The common annihilator argument uses commutativity and all column tests; a relation on one chosen orbit vector alone does not immediately give an operator relation. The result controls maximal activity for this family of cycles; it does not by itself classify the representation or construct an embedding.
