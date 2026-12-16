# Finitely generated group in C_reg, not acylindrically hyperbolic: amalgams only (fm-bele, 16 Dec 2026)

Status: unchecked idea, worked through once by its author, read by nobody, not continued. Nothing here is a claim.

Data at level n: group M_n, cocycle c_n bounded by B, a set S_n of "flat" elements, exponents v (powers of 2, so all
differences are different).
L = M_n * C * <h>, C of order 3. E = < h^(-v(x)) x h^(v(x)) : x in S_n >, free. M_(n+1) = L *_E (E x <t>).
So ONE letter t commutes with a conjugate of EVERY element of S_n. The edge group E is free, not amenable. The cocycle
still extends with the SAME bound, because E is flat: c = 0 on E, and leaving E costs only B/2.

Flat x: c(x^i,x^j,x^k) = 0, and for all n, f: c(x^k,x^n,f) = 0 for all k >= n, or for all k <= n, or norm <= B/2 for all k.
Flat E: c extends to L + L/E with bound B; c(E,e,e') = 0 = c(e,e',e''); |c(E,e,f)| <= B/2.
Why B: three cosets of E are three subtrees; two of them share at most one M-vertex (differences of v). Either one vertex
counts (B), or two vertices where a path leaves the same subtree (B/2 + B/2).
New elements of M_(n+1): cyclically reduced in L -> flat; t^j l_1 t^k1 ... l_r t^j' with l_i not in E, k_i, j, j', j+j' not 0 -> flat
(base point beside the axis, at a vertex of E x <t>, where nothing is counted); elements of E x <t> commute with a Z^2.

Finitely generated: shift tau: M_n -> M_(n+1), (a,h,t)_k -> (a,h,t)_(k+1), M_0 = <z>, z -> h_1; tau keeps types and exponents.
G = ascending HNN extension of the union by tau; generators a_1, h_1, t_1, s. N = normal closure: every element has a power
conjugate to an element in some E, so it commutes with a Z^2, so it is never loxodromic in an acylindrical action.
N infinite and normal with bounded orbits -> G has bounded orbits.
Cocycle on G: mean over L of s^(-L) c(s^L . s^(-L)); on <a_1, h_1> it is the old cocycle of C * Z, not a coboundary.
