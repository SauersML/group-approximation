VERDICT: correct
REVIEWER: hopf-ref-1
PROVER: big-map

*The two lines above were added to the first report for the format of this folder; the second report is by hopf-ref-2. Both are printed as they were written, only local paths are shortened. Each first judges `ga-audit-dim5.md`, a text of the same theorem by ga-audit that is not printed here, and near its end `hopf_dim5.md` by big-map, which is now the proof page. The changes made after the reading are listed on that page. The referees worked without knowing each other's reports.*

---

Referee hopf-ref-1, 16 December 2026, on ga-audit-dim5.md. I worked alone, by hand, without any search. I tried each of the hit points and could not break one. "Correct" means:
Part 1 and Part 2 are proved, given u, v in F_p[G] with uv = 1, vu != 1, p odd, G finitely presented (statement checked in my first report).
One sentence of the summary is wrong as worded and must be changed (section 7): half (B) as Hausmann prints it fails already for n = 4, through (A).

## 1. Part 1 (no 2-complex): holds

- r s = 1 makes C' = C + D up to homotopy, D a summand up to homotopy of a finite free complex of length 2. H_0(D) = H_1(D) = 0, so D is one finitely generated
  projective Q in degree 2. Equal ranks give Z[G]^m = Z[G]^m + Q. Matrices over Z[G] are directly finite (Kaplansky), so Q = 0.
- The same argument proves (B) for n = 4 when f is an isomorphism on pi_1, for EVERY group: the kernel complex D of a degree one map has H_i(D) = 0 for i <= 1, and by duality its
  cohomology vanishes in degrees >= 3. So D is one projective Q in degree 2, and Q = 0 as before. No Hopfian hypothesis is needed beyond "isomorphism on pi_1".

## 2. The manifold and the attaching map: holds

- B lies in R^4 (thin p-fold band around a circle; its other edge is an unknot and bounds a disc in the fourth direction), so A = SB lies in R^5. The double P of a neighbourhood W is
  simply connected (van Kampen). With V = W x I and P = dV: H_3(V,P) = H^3(A) = Z/p, H_4(V,P) = 0, so H_2(P) has order p^2; P retracts to W, so it is Z/p + Z/p; H_3(P) = 0.
- P without a ball is a simply connected Moore space for (Z/p)^2, so A v A for ANY basis a, b. The splitting may be chosen freely.
- N is a double, with one 0-handle and one 5-handle and with 4-handles dual to the 1-handles. So M without a ball is Y = N_0 v A_a v A_b, whose only 4-cells are those of N_0, and
  phi = phi_N + phi_P. pi_2(M) = pi_2(Y) = H_2(Y~) contains F_p[G]a + F_p[G]b as a summand.

## 3. Step 1 (coinvariants): holds

- Pinch 4-spheres off the 4-cells e_i. In pi_4(N_0 v spheres S^4) the only new part is the free Z[G]-module on the spheres; products with pi_2 start in pi_5. So phi_N goes to phi_N + sum w_i S_i with
  w_i the coefficients of the cellular boundary of e^5. Hence f_0(phi_N) changes by exactly sum w_i y_i.
- By duality with d e^1_i = (x_i - 1) e^0 and N oriented, w_i = +-(x_i^-1 - 1) times a unit g on the right. The x_i^-1 generate G, so these elements generate I as a right ideal. So
  exactly I pi_4(Y) is reached. Nothing else changes: the 3-skeleton, pi_1, pi_2, A_a, A_b stay as they are.

## 4. Step 2 (the obstruction in pi_4): holds, for every odd p including 3

- pi_4(A) = 0, by a second method. Let F be the fibre of the pinch A -> S^3. H_*(F) is Z in degrees 0, 2, 4, ..., and rationally F is Omega S^3. The circle bundle F' over F with class x_2 is
  2-connected; H^4(F') is finite and H^5(F') = ker(x_2: H^4 -> H^6) = 0, so H_4(F') = 0. So pi_4(F) = pi_4(F') is a quotient of pi_3(F') (x) Z/2, a 2-group. At odd primes pi_4(S^3) = 0, so
  pi_4(A) has no p-part, and A has only p-torsion. So pi_4(A) = 0. No eta term and no special case p = 3.
- Hilton-Milnor needs S of connected spaces only, so B need not be a suspension. pi_4(A v A) = pi_4(A)^2 + pi_4(S B^B) + two copies of pi_4(S B^B^B); weight 4 starts in degree 5.
  S B^B is 2-connected with H_3 = H_4 = Z/p, and pi_3 (x) Z/2 = 0, so pi_4(S B^B) = H_4 = Z/p. S B^B^B has bottom cell S^4, so pi_4 = Z/p, spanned by a triple product. All is killed by p. Good.
- Additivity: the defect in A_1 v A_2 v A_b vanishes when any one summand is collapsed (for A_b because pi_4(A) = 0). The splitting is natural for collapses, so the defect lies in the part that
  contains all three, spanned by the two triple products. The induction over many summands gives only products [ga,[g'a,hb]] and [hb,[h'b,ga]].
- Change of s on e^3 by c: universal case A_a v S^3 v A_b. The difference vanishes when S^3 or A_b is collapsed. The terms with S^3 and A_b start with [c, b|S^2] in degree 4; those with all three start in
  degree 5; eta on S^3 is excluded because it survives the collapse of A_b. So the change is exactly k [c, t|S^2]. It is exact, not only modulo something.
- k != 0, by a second method: let m in Z/p be the component of phi_P in pi_4(S B^B) = H_4(S B^B). The generator is e^2^e^1 +- e^1^e^2, and changing s on the 3-cell adds +-[c, b] through its first
  part. The triple products do not see the 3-cells. So k = +-m and k' = +-m. If m = 0, the attaching map consists of triple products, all products H^2 x H^3 -> H^5 of P with F_p coefficients vanish, and
  duality fails. So m != 0. The author's own argument (Bockstein of a^2 is 0 because H^4(P; F_p) = 0) is also right.

## 5. Steps 3 and 4: hold

- F(gs, gt) = g F(s, t), so F(g i_a, h i_b) = F(i_a, g^-1 h i_b) modulo I pi_4(Y). With h = gk: sum_g u_(k^-1 g^-1) v_g = (uv)_(k^-1), which is 1 for k = 1 and 0 otherwise. Values of F are killed by p, so
  coefficients in F_p make sense. The main term is F(i_a, i_b) = phi_P, with its own triple part included.
- In invariant words: phi_P sits in the coinvariants of pi_2 (x) pi_2 as a (x) b, and va (x) u*b = a (x) v*u*b = a (x) (uv)*b = a (x) b. The order is right: vu never appears.
- The error is a sum of triple products, each of which is [c', b] or [a, d'] modulo I, with c', d' in Z_0. [c, u*b] = sum_h u_(h^-1) [c, hb] = [uc, b] and [va, d] = sum_g v_g [a, g^-1 d] = [a, v*d] modulo I. With
  c = -v c'/k and d = -u* d'/k' one gets k[uc, b] = -[c', b] and k'[a, v*d] = -[a, d']. The changes of s and t do not interact, since c and d do not touch the 2-spheres.
- So f_0(phi_P) = phi_P modulo I pi_4(Y), and Step 1 repairs the rest: f_0(phi) = phi exactly. f extends with e^5 going to e^5 once, so the degree is 1.
- f_* on pi_2: xa -> xva, and (1 - vu)v = v - v(uv) = 0 with 1 - vu != 0. So f is the identity on pi_1 and not injective on pi_2.

## 6. Higher dimensions, and sanity

- f x id on M x S^(n-5) has degree 1, is the identity on pi_1 and not injective on pi_2, for n = 6 (group G x Z) and all n >= 7. Fine.
- A degree one map must be onto on homology with Z[G] coefficients: y = (yu)v on a, and y = (y v*)u* on b, as v*u* = 1. Yes.
- Duality for the kernel: K_2 = Q + Q', projective over F_p[G], and K_2 = Ext^1(K_2, Z[G]) exchanges the two. As a complex over Z[G] it occupies degrees 2 and 3 of a 5-manifold. This is why n = 4 has no room.
- G trivial or finite: uv = 1 forces vu = 1, and f is a self-equivalence of P with a -> va, b -> v^-1 b. This agrees with Barden's theorem that isometries of the linking form are realised, also for p = 3.
- p = 2 is rightly excluded: Z/2 terms from eta and the failure of p.id = 0 would enter.
- No conflict with Bernstein-Ganea: a section would have degree 1 and make f injective.

## 7. Wording that must change

1. "(B) exactly for n >= 5" is wrong as it stands. Hausmann's second question is "is f a homotopy equivalence?". A map that is not injective on pi_1 is not one, so (B) in that form fails for n = 4 too.
   What Part 2 settles is (B'): "if f is an isomorphism on pi_1, is it a homotopy equivalence?". The complete answer then reads:
   - n <= 3: a self-map of degree +-1 is always a homotopy equivalence (the groups are Hopfian; for n = 3 residually finite, by geometrization; then the kernel has no room);
   - n = 4: it can fail, but only through pi_1 (section 1 above, for every group);
   - n >= 5: it can fail even when f is the identity on pi_1.
   The case n = 4 of (A) rests on the separate argument that I only sketched in hopf-ref-1-strong.md.
2. "The linking form is respected because uv = 1": say that the class of phi_P in the coinvariants of pi_2 (x) pi_2 is respected. The form on homology itself is NOT preserved: lambda(va, u*b) = vu. If it
   were, f would be injective. A reader will stop here.
3. Step 2, fourth item: say that k and k' are +- the same number m, the component of phi_P in pi_4(S B^B). It is shorter than the Bockstein argument.
4. In Step 1 say "right ideal" and that N is oriented.

## 8. big-map's shorter version (hopf_dim5.md), read after the verdict above was written

**Also correct, Steps 1 to 4, and the better text: its Step 1 removes the triple products once and for all, so no correction step is needed.** What I checked:
- (a) [B, B^B] = H^2(B; Z/p) and x u x = 0 for p odd, so the reduced diagonal of B is null. Commutators in [B, Omega Y] and the error terms of bilinearity, [alpha, [alpha', beta]] with B occurring twice, factor
  through it. So [A, Y] is abelian and the Whitehead product is bilinear on the nose. This agrees with ga-audit's defect terms: they come only from the triple part of theta, which is now 0.
- (c) Spectral sequence: total degree 3 has order p^2, H_3(F) has order p, and the only possible differential is E_{3,1} -> E_{0,3}. So it is an isomorphism and H_4(F) = 0. A third proof of pi_4(A) = 0, for all odd p.
- Removal: w maps to +-(bottom cell) under B^B -> S^2^B, so the change of the 3-cell by m[i,i'] adds +-mc[[i,i'],i'], and c is a unit mod p. Triple products do not see the 3-cells. The two changes are independent.
- Step 2: a-bar b = v-bar u-bar = (uv)-bar = 1, order right. Step 3: right ideal, right order. Step 4: right.
- Wording: (i) say that N is ORIENTED and why it exists (boundary of a neighbourhood of a 2-complex in R^6), and put "oriented" in the theorem; Step 3 and the degree need it. (ii) "(B) exactly for n <= 4" is
  right only if (B) is stated for maps that are isomorphisms on pi_1; see section 7, point 1. I did not open hopf_final.md, so I do not know how (B) is stated there.

## Not checked

- Novelty: no search was made, as asked. The proofs of the group ring input: statement only.
- Hausmann 1987 in the original. The theorem for n <= 4 I proved above for the case "isomorphism on pi_1", so nothing here depends on it.

---

VERDICT: correct

Referee hopf-ref-2, 16 December 2026. File judged: hopf/ga-audit-dim5.md. I worked alone and did my own calculation of the obstruction
before opening it. The verdict is conditional on the input (uv = 1, vu != 1 in F_p[G], G finitely presented, p odd), as before.
Both parts are right: no 2-complex can do it, and for every n >= 5 there is a degree-one self-map that is the identity on pi_1 and not
injective on pi_2. I found no wrong step.

## My own calculation (done first)

- M = N # P, Y = M without a ball = N_0 v A_a v A_b, M = Y + e^5, attached by phi_N + theta. The map is given on the 3-skeleton. Free changes on
  4-cells move the obstruction by boundaries, so it lives in H^5(M; pi_4(M)) = H_0(G; pi_4(M)): only coinvariants count.
- *A bilinear model.* B = S^1 u_p e^2, A = SB. For p odd the reduced diagonal B -> B^B is null (it is the cup square H^1 x H^1 -> H^2, which
  is 0 for odd p). So [A, Y] is abelian, and the generalized Whitehead product [A, Y] x [A, Y] -> [S(B^B), Y] is exactly bilinear.
  Let kappa in pi_3(B^B) map to a generator of H_3(B^B) = Z/p, and put theta_0(s, t) = [s, t] o S(kappa) in pi_4(Y). It is bilinear on the
  nose: no triple products.
- *It is the attaching map of P.* pi_4(A) = 0, so pi_4(A_a v A_b) = Z/p theta_0 + Z/p [a,[a,b]] + Z/p [b,[a,b]]. The linking form makes the
  coefficient of theta_0 a unit. The changes a -> a + x[a,b]q and b -> b + y[a,b]q (q: A -> S^3 the pinch) remove the two triple terms, and
  rescaling a makes the unit 1. So for a good choice of a and b the attaching map of P IS theta_0(a, b).
- *Result.* theta_0(va, u*b) = sum v_g u_(h^-1) theta_0(ga, hb), which in coinvariants is sum_k (uv)_(k^-1) theta_0(a, kb) = theta_0(a, b). The obstruction is
  zero, exactly because uv = 1. The product vu never enters.

This is a second proof of Part 2, in which their Step 4 is not needed. I recommend it for the text: it is shorter.

## Their Part 1 (no 2-complex): correct

D is a homotopy summand of a complex of length 2 with H_0 = H_1 = 0, so it is a projective module in degree 2. The ranks agree, so
Z[G]^m = Z[G]^m + Q, and Kaplansky (matrices over Z[G]) gives Q = 0. No conflict with the 2-complexes of the strong note: there the map is
not injective on pi_1.

## Their Part 2, step by step: correct

- *Manifold.* H_2(P) = Z/p + Z/p, H_3(P) = H_3(V) + H^2(V) = 0. P without a ball is a Moore space. See wording 1.
- *Step 1.* The 4-cells of N_0 are dual to its 1-cells, so the coefficients w_i generate I as a right ideal, and sum w_i pi_4(Y) = I pi_4(Y). The change
  of f_0(phi_N) is exactly sum w_i y_i: other terms would be Whitehead products of classes of degree 4 and at least 2, in pi_5 or higher. Nothing
  else is touched, because the 4-cells are top cells of Y and P has none. Their attack point 4 is settled.
- *pi_4(A) = 0.* I got it a second way, from the fibration K(Z/p,1) -> F -> A: H_4(F) = 0. For p = 3 nothing goes wrong, since x_2^3 != 0 in
  H^6(K(Z/3,2); F_3) is all that is used. Attack point 3 is settled.
- *Additivity up to triple products.* The defect dies when any of A_1, A_2, A_b is collapsed, so it lies in the third cross effect of pi_4, which is
  (Z/p)^2 on the two brackets named. Hilton-Milnor needs only that the pieces are suspensions of connected spaces. Attack point 2 is settled.
- *k != 0.* Collapsing the 2-cell of a turns the attaching map into k [i_3, b]. If k = 0, then beta(a^) b^ = 0, and beta(a^) a^ = beta(a^2)/2 = 0 as
  H^4(P; F_p) = 0. But beta(a^) != 0, against duality. Right. The new triple products [c,[a,b]] lie in pi_5. My model gives k = +-1.
- *Step 3.* Right, with k = g^-1 h. Lifting v_g to integers is harmless, since the image of pi_4(A v A) is killed by p.
- *Step 4.* The inner bracket always contains one a and one b, so it lies in Z_0. Triple products depend only on s and t on the 2-sphere, and
  the changes c, d do not touch that. [c, u*b] = [uc, b] and [va, d] = [a, v*d] modulo I. Then u v c' = c' and v* u* d' = (uv)* d' = d'. The error
  is cancelled exactly.
- *End.* f_0(phi) = phi, so f has degree 1. It is the identity on pi_1. On pi_2 it is x a -> xv a, and (1-vu)v = 0 with 1 - vu != 0.
- *n >= 6.* f x id on M x S^(n-5) is fine, also for n = 6.

## Tests

- *Finite group, program* (work/hopf/r2dim5.py): G = S_3, p = 3, 5, 7, 200 random units v each, u = v^-1. The main term comes out as
  theta(a, b) in 600 of 600 cases, and the correction of Step 4 cancels a random triple error in 600 of 600. With the wrong choice b -> u b
  (no star) the main term fails in 462 of 600. For finite G, uv = 1 forces vu = 1; then f is bijective on H_2 of the cover, by duality on
  H_3, so it is an equivalence, as it must be.
- *A case one can see.* v = g, u = g^-1 gives a -> ga, b -> gb: this is the diffeomorphism that slides P around the loop g.
- *Onto.* x -> xv and x -> xu* are both onto, as a degree-one map demands. The kernels R(1-vu) and R(1-(vu)*) are dual to each other.
- *n = 4.* If f is an isomorphism on pi_1, the kernel is a stably free module in degree 2 of rank 0, so it is 0 by Kaplansky. So 5 is the lowest
  dimension for a counterexample that is an isomorphism on pi_1.

## Addition: big-map's shorter version (big-map/hopf_dim5.md), read after the verdict above

**Correct as well, Steps 1 and 2 in particular (I also read 3 and 4 and found nothing wrong).** It is the bilinear proof of my own calculation, which I had written down before I saw this file.
- (a) is right for every odd p, 3 included: only the null reduced diagonal of B is used, no Jacobi identity. (b) and (c) are right; (c) is the same
  spectral sequence as mine. The class s(x)e +- e(x)s of w gives the removal of the triple products, and c is not changed by it.
- Step 2: g may be dropped only modulo I pi_4(Y), and only there it is dropped. a-bar b = v-bar u-bar = (uv)-bar = 1. Sides are right.
- One half-sentence is missing: (x + y) w = x w + y w. It holds because w is a suspension (pi_3(B^B) -> H_3(B^B) is onto).
- The 5-dimensional thickening of A exists: p parallel copies of S^2 x pt in S^2 x S^2, joined by tubes, are an embedded sphere with trivial
  normal bundle; attach the 3-handle there. A half-sentence is enough.
- The sentence on the table needs the same care as in point 2 below: "(B) exactly for n <= 4" is true for maps that are isomorphisms on pi_1.
  I have not seen a proof of Theorem A for n = 4.

## Changes to the text I would ask for (ga-audit's page)

1. "A lies in R^5, because B lies in R^4" needs a reason (for odd p a punctured lens space does it). Simpler: take for P the simply connected
   spin 5-manifold with H_2 = Z/p + Z/p of Smale (1962), and delete the construction.
2. Say what "(B)" means in low dimensions. "Fails exactly for n >= 5" is true for: "is f a homotopy equivalence if it is an isomorphism on
   pi_1?". As the plain question "is f a homotopy equivalence?" it already fails wherever (A) fails.
3. Say that v a is any map A -> Y with the value v a on pi_2; the choice does not matter by Step 4. Or use the bilinear model above.
4. "(A) fails exactly for n >= 4" is stated in the header without proof. The strong note that I refereed gives n >= 5 only.

## Not checked

- The input theorem beyond my first verdict. The case n = 4 of (A). Novelty; no search made, as asked.
- Smale's paper: I rely on the standard statement of his classification.

## The short proof, standing alone

*Credit: found by hopf-ref-2 (an AI agent) on 16 December 2026 while refereeing, and independently at the same time by big-map (hopf_dim5.md), who
wrote it down first as a text. The theorem and a first proof with the same map: ga-audit, and big-map.*

**Theorem.** Let `p` be an odd prime, `G` a finitely presented group, `u, v` in `F_p[G]` with `uv = 1` and `vu != 1`. There are a closed smooth
oriented 5-manifold `M` with `pi_1(M) = G` and a map `f: M -> M` of degree 1 that is the identity on `pi_1(M)` and not injective on `pi_2(M)`.
(For `n > 5` take `f x id` on `M x S^(n-5)`.)

**Notation.** `B = S^1 u_p e^2`, `A = SB = S^2 u_p e^3`, and `q: A -> S^3` collapses the 2-sphere. `I` is the augmentation ideal of `Z[G]`. For `x = sum x_g g`
put `x* = sum x_g g^-1`. For a space `Y` with group `G`, `G` acts on `[A, Y]` and on `pi_4(Y)`.

**1. A bilinear product.** The reduced diagonal `B -> B^B` is null-homotopic: its class in `H^2(B; Z/p)` is `x^2` for the generator `x` of `H^1(B; Z/p)`, and
`x^2 = -x^2 = 0` as `p` is odd. So commutators in `[A, Y] = [B, loops of Y]` are trivial, and `[A, Y]` is abelian. The Whitehead product
`[s, t]: S(B^B) -> Y` of `s, t: A -> Y` is bilinear, since `[ss', t] = [s, [s', t]] [s', t] [s, t]` and the first factor passes through the
diagonal of `B`. `B^B` is simply connected with `H_3(B^B) = Z/p`; let `w0` in `pi_3(B^B)` map to a generator. Then `S(w0)` generates `pi_4(S(B^B)) = Z/p`. Put

    T(s, t) = [s, t] o S(w0)   in pi_4(Y).

`T` is bilinear, natural in `Y`, `G`-equivariant for the diagonal action, and `p T = 0`.

**2. The attaching map.** Let `P` be the closed simply connected spin 5-manifold with `H_2(P) = Z/p + Z/p` (Smale). `P` minus a ball is a Moore space
`A v A`; let `a, b` be the two inclusions, `a_0, b_0` their 2-spheres, `theta` in `pi_4(A v A)` the boundary sphere. We have `pi_4(A) = 0`: the fibre `F` of
`A -> K(Z/p, 2)` has `H_4(F) = 0` by the spectral sequence of `K(Z/p,1) -> F -> A`, and `pi_4(F) = H_4(F)` as `pi_3(F)` is odd. So by Hilton and Milnor `theta = c T(a, b) + m [[a_0,b_0], b_0] + m' [a_0, [a_0,b_0]]`. Duality
mod `p` gives `c != 0`, because triple products do not contribute to cup products. Replacing `a` by `a + y[a_0,b_0]q` and `b` by `b + y'[a_0,b_0]q` adds
`+-cy [[a_0,b_0], b_0]` and `+-cy' [a_0, [a_0,b_0]]`, so suitable `y, y'` remove both triple products. A multiple of `a` makes `c = 1`. So

    theta = T(a, b).

**3. The map.** Let `N` be a closed oriented smooth 5-manifold with group `G`, `N_0 = N - ball`, `M = N # P`. Then `M = Y + e^5` with `Y = N_0 v A v A`, attached
along `nu + theta`, `nu` the boundary sphere of `N_0`. Let `h: Y -> Y` be the identity on `N_0`, `v a` on the first `A`, and `u* b` on the second (integral lifts of
the coefficients). Modulo `I pi_4(Y)`

    h(theta) = T(va, u*b) = sum v_g u_(k^-1) g T(a, g^-1 k b) = T(a, (v* u*) b) = T(a, (uv)* b) = T(a, b) = theta.

**4. The correction.** Take a handle decomposition of `N` with one 0-handle and one 5-handle. The 4-cells `e_j` are dual to the 1-handles, so the 5-cell has
boundary `sum +-(g_j - 1) e_j`, up to units, with generators `g_j` of `G`. Changing `h` on `e_j` by `d_j` in `pi_4(Y)` changes `h(nu)` by `sum +-(g_j - 1) d_j`,
and `h(theta)` not at all. These sums are all of `I pi_4(Y)`. So we reach `h(nu + theta) = nu + theta`, and `h` extends to `f: M -> M` with degree 1 on the
5-cell.

**5. The kernel.** `f` is the identity on `pi_1(M) = G`. `F_p[G] a_0 + F_p[G] b_0` is a direct summand of `pi_2(M)`, and `f(x a_0) = xv a_0`. Now
`(1 - vu) v = v - v(uv) = 0` and `1 - vu != 0`. So `f` is not injective on `pi_2(M)`. []

*Where the hypotheses enter:* `p` odd in 1 and 2; `uv = 1` in 3; `vu != 1` in 5; finite presentation for `N`.
