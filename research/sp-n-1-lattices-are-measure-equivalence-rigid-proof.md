---
rg: 2
id: sp-n-1-lattices-are-measure-equivalence-rigid-proof
kind: route
title: "Fixed points on L^r beyond r = 4 make every cocycle square integrable; then an equivariant harmonic map is an isometry"
target: sp-n-1-lattices-are-measure-equivalence-rigid
requires:
  - kazhdan-cocycles-are-integrable
  - quaternionic-lattices-have-fixed-points-on-l-r-beyond-four
---

`N` is quaternionic hyperbolic space with `-4 <= K <= -1`, `d = 4n`, and `Ghat = PSp(n,1)` its isometry group. Fix one torsion-free cocompact lattice
`Gamma_0` in `Ghat`. Part B, the fixed points (FP_r) for `2 <= r <= 4.4`, is `quaternionic-lattices-have-fixed-points-on-l-r-beyond-four`; the tensor `Q` and the numbers `L1`, `L2` of Part C are defined
in the draft of its proof, `research/artifacts/drafts-1217/quaternionic-lattices-have-fixed-points-on-l-r-beyond-four-draft.md`, in B.2.

## Reduction (Bader-Furman-Sauer, arXiv:1006.5193)
Theorem 2.1 there: if Ghat is taut, every countable Lambda ME to Ghat is an extension of a closed subgroup of finite
covolume by a compact group; for countable Lambda this is the statement of the Theorem. Gamma is ME to Ghat, so Lambda is.
Proposition 2.9: Ghat is taut iff one lattice Gamma_0 is taut relative to Gamma_0 < Ghat (Ghat is strongly ICC by Prop. 2.3(1)).
Lemma A.5: it is enough to treat ergodic couplings. Lemma A.4 (existence) and A.8 (uniqueness): it is enough to show

(*) for every ergodic self-coupling Omega of Gamma_0 with cocycle c : Gamma_0 x X -> Gamma_0 there is a measurable
    f : X -> Ghat with c(g,x) = f(gx)^(-1) g f(x).

## Part A. Integrability from fixed points on L^r (credit: the two agents of the graph page)
For a measure space X with a measure preserving action of Gamma_0 and an equivariant measurable field H = (H_x) of Hilbert
spaces let L^r(X;H) be the space of L^r sections.

(FP_r) If X has no invariant set of finite positive measure, every 1-cocycle b of Gamma_0 in L^r(X;H) is b(g) = gv - v.

The proof of `kazhdan-cocycles-are-integrable-proof` uses its tool (T2), fixed points for 2 <= r <= r_0, in one place only:
the first case of its Lemma 2, for the space L^{2r}(X;H) over an infinite measure space without invariant sets of finite
positive measure (its (1.1)). So (FP_{2r}) may replace (T2) there, and its section 5 gives: if (FP_{2r}) holds and p' < p < r, then
every cocycle of Gamma_0 into a hyperbolic group over an ergodic pmp action has a section with displacement in L^{p'}.
We take p' = 2, p = 2.1, r = 2.2. So with Part B (r = 4.4):

(A) c in (*) is cohomologous, inside Gamma_0, to a cocycle with int |c(s,x)|^2 dmu(x) < infinity for all s.

The same holds for the other cocycle of the coupling, because the coupling with its sides exchanged is again an ergodic
self-coupling of Gamma_0. Part C uses only c. [Both are needed by a reader who prefers to quote Theorem 1.12 of
Bader-Furman-Sauer instead of Part C.] Only one exponent 2r > 4 is needed; 4.4 is not special.

## Part C. The square integrable case (method of Corlette and Corlette-Zimmer; stated by Fisher-Hitchman)
Let c be as in (A), z(x) in N the corresponding section, and let LL be the complete CAT(0) space of measurable f : X -> N with
int d(f,z)^2 < infinity. Gamma_0 acts on it isometrically by (gf)(gx) = c(g,x) f(x).

**C.1 Two things an ME-cocycle cannot have.** (a) A map L : X -> Prob(boundary N) with L_gx = c(g,x)L_x. It would give a
Gamma_0-equivariant map on the quotient of Omega by the first factor, a finite measure space for the second factor, and by
averaging a Gamma_0-invariant probability measure on the boundary; Gamma_0 is not elementary. (b) A map f : X -> N with f(gx) = c(g,x)f(x): in the
same way it gives an invariant probability measure on N, where the infinite discrete group acts properly.

**C.2 An equivariant harmonic map.** Among Gamma_0-equivariant maps u : N -> LL of locally finite energy
E(u) = (1/2) int_{F x X} |du_x|^2 there are some of finite energy. The sets C_e = {E <= inf E + e} are closed and convex in a complete CAT(0)
space, so there is a minimiser unless the distance of C_e from a fixed u_0 tends to infinity. In that case take u_i in C_{1/i} with
dist(u_0,u_i) -> infinity. The invariant function D_i(y,x) = d(u_0,u_i) has |grad D_i| bounded in L^2, so by the spectral gap
|D_i - mean| is bounded in L^2, the mean tends to infinity, and D_i -> infinity in measure. For f = u_i(y) we have
d(c(g,x)f(x), f(gx)) = d(u_i(gy), u_i(y)) at gx. Let g run through a finite generating set and take a geodesic ball D that contains F and
all these gF. For z in D, d(u_i(y),u_i(gy)) <= d(u_i(y),u_i(z)) + d(u_i(z),u_i(gy)). Average over z in D and integrate over y in F: each of
the two terms is at most 1/|D| times the integral of d(u_i(y),u_i(z)) over D x D, and by the Poincare inequality on D this is at most
C times the integral of |du_i| over D. [Poincare: integrate |du_i| along the geodesic from y to z, each half with the endpoint
farther from it held fixed; then the Jacobians are bounded below.] D is covered by finitely many translates of F and |du_i| is
invariant. So, integrated over X as well, the displacement d(u_i(gy), u_i(y)) is at most C E(u_i)^{1/2} on average over y in F.
So for most y in F it is bounded by a fixed constant, and for most y
also D_i(y,.) is large outside a small set. Choose y_i with both and put f_i = u_i(y_i). The f_i leave every compact set in measure, and
d(c(g,x)f_i(x), f_i(gx)) is bounded in L^1 for generators g, hence tight for every g. A weak-* limit of the Dirac
measures at f_i(x) in the compactification of N is a map as in C.1(a). Contradiction. So a minimiser u exists.
For almost every x the map u_x : N -> N is harmonic: let U be a small ball whose translates are disjoint, and replace u_x on U by the
energy minimiser with the same boundary values (unique, as N has negative curvature, hence measurable in x), and equivariantly on the
translates of U. The new map has finite distance from u in LL (Poincare inequality on U for functions vanishing on the boundary). If
the energy dropped for a set of x of positive measure, u would not be a minimiser. So u_x is minimising on U for almost every x.
Countably many such balls cover N, and minimisers into N are smooth.

**C.3 It is an isometry.** (After Corlette, Ann. of Math. 135 (1992); Mok-Siu-Yeung, Invent. Math. 113 (1993); integrated over X as in
Corlette-Zimmer, Internat. J. Math. 5 (1994). Papers not opened; the argument is complete here.) Let Phi = du_x, h = nabla du_x. Both
are square integrable on F x X (for h by the Bochner inequality of Eells-Sampson, tested with a cut-off). So xi_i = Q^{ijkl} <h_jk, Phi_l> is
in L^1. Now the target has curvature, and
  div xi = <Qh,h> + (1/2) Q^{ijkl} R^N(Phi_i,Phi_j,Phi_k,Phi_l).
h is symmetric and trace-free, so <Qh,h> = L1|h1|^2 + L2|h2|^2 >= 0. By "Why this Q" the second term is -1/(2k) times an average of
R^N(a,b,conj b,conj a), a and b the images of rotated copies of z, z' under Phi. For a, b in p + ip, where g = k + p is the Cartan
decomposition, R^N(a,b,conj b,conj a) = -|[a,b]|^2 <= 0. So both terms are >= 0. The second one is quartic in Phi and not known to be
integrable, but this is not needed: with chi >= 0, sum_g chi(g^(-1)y) = 1, the integral of chi div xi over N x X is minus the integral of
<grad chi, xi>, which is 0 because xi is in L^1 and invariant. As div xi >= 0, div xi = 0, hence h = 0: nabla du_x = 0.
[Exact test of this sign: check_sign.py, n = 2, target N, integer matrices: 0 for the identity and for rank one, positive in all 60 other random
cases of rank 2, 3, 4, 8 and near the identity. A test, not a proof.]
If u_x is constant for a set of x of positive measure, then by ergodicity for almost all x, against C.1(b). Otherwise du_x is
parallel and not 0. By irreducibility it is a homothety onto, and as source and target are the same space, an isometry. So u_x is in
Ghat. Equivariance says u_gx(gy) = c(g,x) u_x(y), that is c(g,x) = u_gx g u_x^(-1). With f(x) = u_x^(-1) this is (*).
[Changing c inside its class changes f only.] []
