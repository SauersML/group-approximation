VERDICT: correct
REVIEWER: op-convex-referee-25
PROVER: op-convex

*A fresh reader saw only the statement, the proof and the results that the proof uses. The report follows as the reader wrote it. The additions proposed in its Section 3 were put into the text after this reading; the reader has not seen the final text. The scripts that the reader mentions are not in the repository.*

# Referee report on proof.md (equality for bodies with a mirror)

## 1. Verdict: correct

All three parts of the statement are proved. I redid every step by hand and found no gap that needs a new idea. Section 3 below lists places where a condition or a half-sentence is missing. Two of them should be put in before the text is final: the condition `L ≠ H` in (T), and the reason in Part 2 why all vertices lie in `F` or `-F`. Neither affects the result.

The computer checks cover only `d <= 4` (see 2.8). For everything else the verdict rests on the check by hand.

## 2. What was checked, and how

**2.1 Conventions and complements.** Redone: `(Q/L)° = Q° ∩ L^⊥`, `(Q ∩ L)° = Q°|_L`, `f(A × B) = f(A)f(B)`. The remark on complements is what the proof of "Complements" in the dimension-four file shows: a largest `G` already has `G ∨ F = B`. It also holds for `G = A` and for `B = P`.

**2.2 Section 1.**
- (H1): induction, correct for products and, by polarity, for sums.
- (H2), product case: the four intersections really split `V*`, because the vertices of `X°` span `V_X*` and each lies in `V_A*` or `V_B*`. Points as factors cause no harm. Sum case: the two vertices with the same sum must be separated by `V_A, V_B`; the combination `x = x'`, `x = -x'` is excluded because a vertex is not 0. So `B`, and by symmetry `A`, is a segment.
- (H3): the facets and their faces are right for `×` and `⊕`; `uv + u + v <= 3uv` for `u, v >= 1`, with equality only for `u = v = 1`.

**2.3 (E1) to (E3) from the established count.** These do follow. The upper end has at least one face for each pair `(A,B)`, and different pairs have different faces. If the upper end has exactly `f(F)f(F*)` members, then each member belongs to a pair with proper `B`, and to only one. That is (E1) and (E2); in (E1) every `G` with these properties is in the upper end, since `B` is proper. If the belt has exactly `f(Q)` members, then they are the sets `P ∩ (K × R)`. That is (E3). The count is exact because each of the two inequalities would otherwise be strict.

**2.4 Section 2.**
- (1) and (2): correct; the transfer to `P°` is allowed, since `f(P°) = 3^d`, `P° ∩ H = Q°`, the highest face of `P°` is `F*`, and its dual face is `F`.
- (V): checked line by line. The face `G` with inner point `w` is an edge with `G ∩ H = {w}`; its ends are at heights 1 and -1, so `w` is half the sum of two points of `L`. The argument that `B` is minimal above `F` is right: `G'` lies in the edge `E`, so it is `p` or `E`. `B ≠ F` because `w` is in `B`. If `F` is a facet, then `L = H` and there is no `w` outside `L`.
- (3), (3'): (V) and (H1) for `Q/L`, and the same for `P°`.
- (T): both directions checked, including `s > 0` and that `φ -> G` is well defined, injective and surjective. It needs `L ≠ H` (item 1 in Section 3).

**2.5 Part 1, start and Case I.** `L = 0`, `L = H`, `n = 0`, `n = 1` are right. The replacement of `P` by `P°` is allowed and turns `L` into `L^⊥`, again neither 0 nor everything.
Case I: `α = β = 1/2` is forced; `A_+` is a facet; the vertices in `A_+ × B_-` span a space of dimension `n - 1`, so `L = ker η`. I recounted both sums by types (values `±1` or the open interval) and get the same two equations; they give `p + r = 2`, `pr = 1`, so `p = r = 1`. With (H3) this gives `P = A' × B' × R`, and `R` is `{max(|g|,|s|) + |h| <= 1}`, an octahedron up to a linear map.

**2.6 Part 1, Case II.**
- Splitting of `L`, of `Q ∩ L`, `Q/L` and `N`: correct, also when some of the parts are 0.
- IIa: `P = A × P_B`. The induction hypothesis is available: smaller dimension, the reflection `s -> -s` is still orthogonal, `f(P_B) = 3^{d-a}`, and section, highest face and dual face are Hanner polytopes or points; the case of points is treated separately.
- IIb (i): correct; it uses both `L_A ≠ V_A` and `L_B ≠ V_B`.
- IIb (ii): the lower bound for `|Z|` uses only the existence of complements in `P_A`, not an exact count for `P_A`, so nothing is assumed about `f(P_A)`. `N_A(u)` can be moved close to 1 as claimed. The vertices of `(Q/L)°` are `(η',0)` and `(0,ζ)`, and both kinds satisfy the strict inequality. So `|Z|·|U| <= 3^k`, and `|U| = f(K)`.
- IIb (iii): the dimension of `φ_l` follows from the lengths of chains of faces. `D_l = D` is correct. The local argument at a vertex `w` is correct: all facets of `φ` through `w` have the form `η = 1` with `η = 0` on `L_B`, so a direction in `L_B` would contradict that `w` is a vertex.
- IIb (iv): `P = K × P'`; all conditions of the induction hypothesis hold for `P'`, with `f(P') = 3^{d - dim K}`.

**2.7 Parts 2 and 3.** Part 2 with a mirror: all three dimensions are below `d`, and equality of the sum forces equality of each factor. Part 2 with a symmetric facet: correct, with the addition in item 2 below. Part 3: the established Part 4 does give `(k - p) + ((d-1-k) - q) = d - m <= 4` and `(d-1) - (m-1) <= 4`, so both the lower bound and the induction apply to `F`, `F*`, `Q`. For `d = 5` and a symmetric facet, Part 2 needs bound and equality in dimensions up to 4, and both are established.

**2.8 Computer checks** (exact arithmetic; scripts lib.py, test1.py, output in log.txt, all in this folder).

For each Hanner type `Q` of dimension `n` and the listed `L`, the body `P` of formula (2) was built and its faces counted.

| `n` | `d` | subspaces `L` spanned by vectors with entries | pairs `(Q,L)` | `f(P) = 3^d` | `Q, F, F*` Hanner but `f(P) > 3^d` |
|---|---|---|---|---|---|
| 1 | 2 | -2..2 | 2 | 2 | 0 |
| 2 | 3 | -2..2 | 10 | 6 | 4 |
| 3 | 4 | -1..1 | 80 | 28 | 32 |

In all 36 equality cases `P` is a Hanner polytope, all vertices of `P` have height 0, 1 or -1, and (V), (3), (3') and (T) hold (100 vertices `η` for (T)). The last column shows that the assumption `f(P) = 3^d` is needed.

Limits: for `d <= 4` the equality statement is already established, so this tests the intermediate claims and is no new evidence for the theorem. `n = 4` was started once and stopped at the time limit without a result. The tests of Case IIb (test2.py) and of (E1) to (E3), (H1), (H3) (test3.py) are written but were **not run**, because the queue was closed. After the runs in the table I changed how lib.py lists the subspaces `L` (to make `n = 4` cheaper); the changed version has not been run.

## 3. Small gaps and wordings, with proposed text

1. **(T) needs `L ≠ H`.** For `L = H` we have `(Q/L)° = {0}`, and the claim is false (no face instead of `3^n`). It is used only for `L ≠ H`. Proposed: "*(T) Let `L ≠ H` and let `η` be in `ext (Q/L)°`; so `η ≠ 0`.*"
2. **Part 2, facet: why all vertices lie in `F` or `-F`.** That no vertex lies in `H` is not enough by itself. Proposed: "As there is equality, each face of `P` belongs to one of the three families. So a vertex, which does not lie in `H`, is a face of `F` or of `-F`."
3. **(T), the facets that contain `z`.** Proposed: "By (1) for `P°`, the vertices of `P°` outside `±F*` are vertices of `Q°`. Conversely a vertex `y` of `Q°` with `y(x) = 1 > N(x)` is not in `L^⊥`, so by (V) for `P°` it is a vertex of `P°`."
4. **Points.** The statement and the induction use Hanner polytopes of dimension 0. Proposed, in the statement: "A point counts as a Hanner polytope of dimension 0." The remarks "or a point" can then stay as reminders.
5. **`F* = e + F*_0`.** Here `e` means the linear function `s`. Proposed: "where in `F*` we write `e` for the coordinate function `s`."
6. **(E1), (E2).** Proposed: "Each pair `(A,B)` has a face in the upper end, different pairs have different ones, and there are exactly as many pairs as faces in the upper end."
7. **(V), end.** Proposed: "`B ≠ F`, since `w` is in `B`. As `p` is in `F`, `B` is the smallest face that contains `F` and `w`; so its dual face consists of the points `e + y` of `F*` with `y(w) = 1`."
8. **(H2), sum case.** After "The same holds with `(-x',-y')`" add: "As `x` and `y` are vertices, they are not 0, so `x = x'` and `x = -x'` do not both hold, and the same for `y`."
9. **Case I, `A_+` is a facet.** Proposed: "`A_+` and `-A_+` span `V_A`, and `A_+` lies in a hyperplane that does not contain 0; so `dim A_+ = a - 1`."
10. **(ii), first sentence.** Proposed: "then, as `N_B` is convex and at most 1 on `B`, `N_B < 1` at every inner point."
11. **(iii), proper faces of `φ_l`.** Proposed: "A proper face of `φ_l` in `U` would have an inner point in `L_B`; this would be `l`, which is an inner point of `φ_l`."
12. **Section 1, first lines.** Proposed: "This holds for linear images and polar bodies too, since `(A × B)° = A° ⊕ B°`."
13. **Part 3.** Say that the lower bounds come from the statement of the established Part 4 and that only the count of the mirrors comes from its proof.

## 4. What I did not check

- The four established files were not refereed. I only checked that what the proof takes from them is there. The statement file of op-kalai-up-to-dimension-four is not in the folder; its bound for `d <= 4` is what the enclosed proof file proves.
- The standard facts used without proof: face lattices of polytopes and their intervals, polar duality, the simplex-type criterion that a vertex where a linear function is not largest has an edge going up.
- No computer check for `d >= 5`, none of Case IIb by itself, none of (E1) to (E3), and no subspaces `L` with larger entries than listed.
- Novelty and literature.
