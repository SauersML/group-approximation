VERDICT: correct
REVIEWER: qi-reader
PROVER: ga-qi

Paper: finite-asdim-groups-embed-in-qi-rigid-groups (statement and proof), read in full on 16 December 2026.

## What I checked and how

Everything below marked (R) I re-derived by hand from the hypotheses. (C) means that I relied on a cited theorem and only compared its statement with the use.

**Section 1.**
- (1.1) (R). An isometry with three fixed boundary points is not loxodromic, so it fixes geodesics between fixed points pointwise; `Fix` is totally geodesic. The bound `n+1` is right: two points give dimension at least 1, each further point raises the dimension. Openness of `U_t`: limits of proper totally geodesic subspaces that meet a compact set are proper and totally geodesic; a tuple whose limit is one repeated point is not general anyway.
- (1.2) (R). All six types of transition between letters change the cyclic group `E` (I went through `u u'`, `u u'^-1`, `u^-1 u'`, `u^-1 u'^-1`, and the middle of a letter). Hence Gromov products are bounded independently of `N`, and local-to-global applies. Malnormality: segment lengths lie between `c_1 N` and `c_2 N`, so a segment of one path is covered by a bounded number of segments of the other, and one of them is covered for a length proportional to `N`, larger than `B(R)`. No coset occurs twice by the same estimate. The type of a coset is determined by the coset. The turning point argument then gives a common point of `M` and `gM`.
- (1.3) (R).

**Section 2.** (2.1)-(2.5) all (R), including the normal form computation for `F n k_j P k_j^-1`, the use of malnormality of `P` in `K * P`, and the case distinction in (2.3). `C' = p k_j^-1 Q` and `P n Stab(C') = p A_j p^-1` come out as stated. Finiteness properties and torsion of `G` (R). Hyperbolicity (C): one-sided malnormality is enough, because it makes the action on `T` acylindrical (a path of two edges with middle vertex a translate of `q0` has trivial stabilizer), so there are no long essential annuli.

**Section 3.**
- (3.1) (R). An `(n-1)`-simplex of `dc` has its vertices in `W-` and all adjacent to one vertex of `W+`, so they are in `Y`. The map to the tree is a chain map because a closed path is zero as a 1-chain mod 2. `theta(S) = 0` needs only `n-1 >= 2`. All bounds come from the control and from uniform contractibility of `X`.
- (3.2) (R). `h` in degree `n` lands in `C_(n+1)(X) = 0`; this is consistent since a finite `n`-cycle in `X` is zero.
- (3.3) (R). Edge separation in `G`, orientation of the edges, at most one outgoing edge, no ray, sink; then the same for `T_V`. The constants depend on the control only, because all cosets `gF` are translates of one subgroup.

**Section 4.** (R) for (4.1), (b), the action of `L_P` on the family `LL`, the closure argument, Baire, finite index. The uniform bound between `f` and `phi_C` by centres of ideal triangles is standard and right. In (4.1) the bound for the step from `C` to `C'` may depend on `c, c'`; the text says so, and only `phi_(C') = id` is taken from it, so the final `D(lambda,c)` is uniform. This was the place where I expected a mistake; there is none.

**Section 5.** (R).

**Cited theorems (C).** Pansu for `HH^m`, `m >= 2`: right. `asdim (G/K) = dim (G/K)`: right (Carlsson-Goldfarb; also Bell-Dranishnikov). Borel density used only for "an `Ad(Gamma)`-invariant subspace is `Ad(I)`-invariant": right. Isom(`HH^m`) is connected for `m >= 2`: right.

## Tests

- `K` trivial (`r = 0`, `G = P *_(A_0) Q`), `K` finite, `K = Z`: every step survives.
- `K` with many self-quasi-isometries (`Z^d`, free groups): these do not extend to `G`, since a quasi-isometry is determined by its effect on the cosets of `P`, which cover `G`. No conflict with known flexibility.
- `G` must be one-ended (otherwise it could not be rigid): it is, by the connected graph of 4.1 with infinite intersections.
- The hypothesis on asdim is used once, to exclude a coarse embedding `X -> K`. It is really needed for this proof, as the statement says.

## Real errors

None found.

## Missing words (a reader can fill them in)

1. (1.2), malnormal part: for `x` not cyclically reduced the path `l` is the translate, by the conjugating element of `M`, of the periodic path of the cyclically reduced word. Say it; the turning points are still in `M` where needed.
2. (1.2): "a segment runs along some segment of the other for more than `B(R)`" deserves the one line with `c_1 N` and `c_2 N`.
3. (3.3): state that all `gF`, `gV`, `gQ`, `gP`, `gK` are coarsely embedded with one common control.
4. Section 5, "By (b) it is at bounded distance from the given map in the same class": (b) speaks of maps near the identity; apply it to the composition of one map with a coarse inverse of the other.
5. (E4): the dimension formula should carry the name Carlsson-Goldfarb; the sentence can be read as if all of it were Bell-Dranishnikov.
6. (E5): say that malnormality in one factor suffices because the action on `T` is acylindrical.

## Weakest point

Lemma (1.2): it is the only place where a subgroup with several properties at once is built by hand, and the independence of the constants from `N` carries the proof. I found it right. Second: the uniformity in (3.1) and (3.3), also right.

## Search queries used

- Pansu quasi-isometries quaternionic hyperbolic space bounded distance from isometry Annals 1989
- Bestvina Feighn combination theorem amalgam quasiconvex malnormal hyperbolic corollary
- Carlsson Goldfarb asymptotic dimension Lie group dimension of symmetric space G/K
- Margolis Shepherd Stark Woodhouse graphically discrete groups rigidity arXiv 2303.04843
- Heim MacManus Mineh quasi-isometry group geodesic space countable group arXiv 2601.06261

The last two confirm that the two recent papers named in the statement exist and say what is attributed to them. Only search excerpts were read.
