VERDICT: correct after small repairs
REVIEWER: gem-ladder-reader-5
PROVER: gem-ladder

The reading is of the draft before the repairs. All repairs named below were made by the author and were not read again. Of repair 3 only the first half was made: the older page was not changed.

The main theorem (parts 1 and 2) is correct as stated and proved. The critical point, exactly |F| + 3 elements, does follow from the older proof. One hypothesis is missing in tool 4 (X not empty). One word, "period", needs a definition or two extra lines. The rest is wording.

Taken as given: the older theorem, and the facts (a)-(g) quoted from Coulon in its Section 0. The literature paragraph was not checked. No computation and no search was done.

## What was checked, and how

**1. Period of finite index: correct.** N is the normal core of H, and NC = C because N lies in H. The map (Nc, t) -> Nct is well defined and onto. It is injective: from ct = kc't' and kc' in C one gets c = kc', t = t', so Nc = Nc'. Hence |N\C| |T| = |G/N|. Orders in G/N are powers of p, and Cauchy's theorem gives the rest.

**2. Finitely generated subgroups finite: correct.** cT = (cg^-1)(gT), so translating is allowed. With K = <T>, ct in K gives c in K. The proof uses only that T generates a finite subgroup.

**3. Two points: correct.** {c, ca} lies in the left coset c<a>, which is finite of odd size. (It also follows from tool 3 when all orders are powers of an odd p.)

**4. Exactly s elements: correct.** Details below.

**5. The obstruction: correct.**
- Right module: ((fv)w)(g) = sum_t sum_s w_t v_s f(g t^-1 s^-1) = (f(vw))(g), since t^-1 s^-1 = (st)^-1. So the side is right.
- (fu)(g) is the number of t in T with g t^-1 in C, which is 1. Also ku = 1. From fu = ku and u u^-1 = 1 one gets f = k. A right inverse of u is enough.
- C is not G: for t != t' in T, g = (g t^-1)t = (g t'^-1)t' would be two ways to write g.
- In F_p[K], K a finite p-group, u - |T| has augmentation 0, so it is nilpotent. A nonzero scalar plus a nilpotent element is invertible.

**6. One orbit: the sides are right.** xg in Kt means (xg)t^-1 = x(g t^-1) in K, that is, g t^-1 in C. The case of empty X is wrong; see repair 1.

## The critical point (Section 3)

I read Sections 0 and 2 to 6 of the older proof for this.

*Hypotheses.* 1 is in F and its representative is 1, so 1 is in E, and every representative f^ is in E. So z_i^-1 z_k = c_1 g_1 c_2 g_2 with g_1 = g_2 = 1, and z_i^-1 f^ = c_1 g_1 with g_1 = f^. Both have the form (4.1). The only junction is of type (-, +) with g_1 = 1. There the condition reads i != k, which is what is assumed.

*The walk is not used.* Sections 5 and 6 use of W only: the form (4.1), the two junction conditions, W = 1 in P (for fact (g)), and, in the last lines, the absence of a 65th power.

*Junction.* For W = z_i^-1 z_k the two geodesics that start at b_1 = z_i^-1 x_0 are z_i^-1 γ_i and z_i^-1 γ_k. If they ran together for a length κMℓ, then (S2) with u = 1 would give i = k. So the Gromov product at b_1 is at most κMℓ + C, and |W x_0 - x_0| >= 1.98Mℓ - 2κMℓ - 2C > 0. For W = z_i^-1 f^ one has |W x_0 - x_0| >= 0.99Mℓ - δ > 0. So fact (g) applies to both. (5.1) is immediate for one chunk, and is a thin triangle for two.

*Nothing needs a long product.* The case τ > 10κMℓ cannot occur: there |p - q| >= 0.3nτ > 3nκMℓ >= 15Mℓ (the older proof already asks nκ >= 5), but σ has length at most about 2.2Mℓ. The case τ <= 10κMℓ uses only (S1) and (5.1). So n does not have to be larger than in the older proof.

*A shorter direct argument.* If W = 1 in P, fact (g) gives a loxodromic g with τ = [g]^∞ and a segment of σ of length at least 0.3nτ within 200δ of Y_g. As σ has at most two pieces, one ζ_t contains two points within 300δ of Y_g at distance at least 0.15nτ - 200δ >= 1.5Rτ - 200δ > Rτ. This contradicts (S1). No case distinction, no types and no 65th powers are needed.

So z_1, z_2, z_3 are different from each other and not in F. No other way to get exactly s elements is needed.

## Errors and unclear places, by importance

**1. Missing hypothesis in tool 4 (an error, with a trivial repair).**
Statement page: "Let `G` act on a set `X` from the right, and suppose that `X` is the disjoint union of the sets `Kt`, `t in T`, for some subset `K` of `X`. Then `T` is a tile of `G`."
Proof page: "Choose `x` in `X`, which we may assume not to be empty".
This cannot be assumed. For empty X and empty K the hypothesis holds for every T, and the conclusion can fail: G = Z/3, T = {0, 1}.
*Repair:* write "a nonempty set `X`" on the statement page, and "Choose `x` in `X`." on the proof page.

**2. "Period of finite index" has two meanings, and they differ.**
Statement page: "but no tiling by this shape has a period of finite index." Proof page: "no tiling by `T` has a period of finite index."
Part 1 assumes hC = C. A reader may take a period to be an h that maps the family of tiles {cT} to itself. That is weaker if kT = T for some k != 1. Example: G = Z(p^∞), T the subgroup of order p. All of G preserves the tiling by cosets, but G has no proper subgroup of finite index, so no choice of C has a period in the sense of part 1.
The theorem is true in the wider sense too, but the page does not prove it.
*Repair:* either define "a tiling has a period of finite index if hC = C for all h in some subgroup of finite index", or add this proof: Let L = {k : kT = T}; it is finite, because it acts freely on T, so |L| is a power of p. Let C' = CL be the set of all g for which gT is one of the tiles. If a normal subgroup N of finite index preserves the family of tiles, then NC' = C'. For every g there are exactly |L| elements t of T with g t^-1 in C'. So |N\C'| |T| = |L| |G/N|, and |T| is a power of p.
This also covers a set C in which one tile is listed more than once.

**3. The result rests on the older proof, not only on the older statement.**
Proof page: "By part 3 of `free-burnside-groups-are-monotileable` there is a tile `T = F u {z_1, z_2, z_3}`. We have to see that the three elements are different".
Part 3 there does not say that the z_i are different or outside F. The argument is about the particular z_i, and the particular n_0, of that proof.
*Repair:* write "Let z_1, z_2, z_3 be the elements constructed in the proof of part 3", and say that n_0 is the number for which that proof works. Better still, add to the older part 3 "and z_1, z_2, z_3 can be chosen different from each other and outside F", with the short argument above.

**4. Part 1 is quoted for slightly more than it says.**
Statement page: "Part 1 says that a tile of any other size generates an infinite subgroup".
Part 1 speaks of groups in which all finitely generated subgroups are finite. The proof gives the stronger form.
*Repair:* in part 1 write "The same is true if `T` generates a finite subgroup, in particular if all finitely generated subgroups of `G` are finite."

**5. Small wording.**
- Proof page: "Choose a set `F` in `P` with `s - 3` elements." This uses that P is infinite for m >= 2. Say so; the older statement page has it.
- Proof page: "`W = z_i^-1 z_k` with `i != k`. It has two chunks". Add "with g_1 = g_2 = 1, which is in E because 1 is in F"; for the other product add "g_1 = f^".
- Statement page: "let `m >= 2`". Say that m is finite, as in the older theorem.
- Proof page, Section 4: the letter s is a group element there and the size of the tile elsewhere.

## Statement page against proof page

Apart from points 1, 2 and 4 the statement page claims nothing that the proof page does not give. The hypotheses p odd, n a power of p, n >= n_0 and m >= 2 are all there and all used: n a power of p for part 1, p odd for two points and for the older theorem, m >= 2 for three added points and for P infinite. That the groups of part 2 are not amenable is a quotation (Adian), as on the older page.

Small cases tried: cyclic groups of order 3, 4 and 6 for tool 3, Z(p^∞) for part 1, the empty set for tool 4, one chunk and two chunks for Section 3. Only the two problems named in points 1 and 2 appeared. The restriction p >= 5 in the open question on three points is right, since for p = 3 a subgroup of order 3 is a tile.
