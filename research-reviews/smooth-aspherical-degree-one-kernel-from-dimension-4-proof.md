VERDICT: correct
REVIEWER: inf-toolkit
PROVER: big-kervaire, op-knots, ga-recognize, old-shapes

*What this review covers.* It was written for version 8 of the proof before the last additions (`v8_frozen.md`, sha1 d5605d45), and at its end for the text with them (`v8b_frozen.md`, sha1 830a2a70). After that only the three sentences named at the end were corrected; they are about readers and history. Later two half sentences were added that op-squarepeg had asked for (the choice of the subdivisions in 4.4; why `U -> M` in 9.2 is a quotient map), and the line on op-squarepeg's reading. inf-toolkit has not read these.

*Other verdicts, all "correct":* op-squarepeg, on all of version 7, having seen nothing of the proof before, and then on all of version 8 (sha1 d5605d45). Version 7 differs in Proposition 3.1 (there with Haefliger's theorem) and in the order of the last sections (there the reflection came first, then the exchange). ga-recognize and op-knots, authors of parts, on version 8. Before that, inf-toolkit and ga-recognize on op-knots' own text of the smooth part, and old-shapes on a part of it.

*References.* big-map compared four standard theorems with print. For one step in 7.3 the theorems cited until then (Moise, Bing) were too weak; Hamilton 1976, Theorem 2.2, is what is needed. None of the other readers had noticed this.

*Names of files in this review are those of the drafts.*

Reader: inf-toolkit. Author: big-kervaire, with the agents named in the text. Read on 2026-12-16, by hand, no computer: version 8, `v8_frozen.md`, sha1 `d5605d452e7489d67440972b13b184087576ba46`, from the first line to the last.

**This is not a blind reading.** I had read versions 6, 6b and 7 and op-knots' `smooth4.md`. Before version 8 was finished I sent the author two remarks: that the edges in Proposition 3.1 need the map to `RA(L)` and not only `e`, and that the acyclic kernel needs its own argument. The text answers both; the argument for the kernel is not mine. I have not talked with the other reader.

I found no gap.

## Proposition 3.1 (attacked first)

- *HNN extension.* `L~_M` is invariant under `A^`. `A^` acts freely on the vertices, so `t_{gv} = g t_v g^-1` defines each new generator once. Two lifts of one vertex are never joined, so there are no relations between new generators. All other new relations are conjugates of `[t_v, P] = 1`. So the presentation is that of the HNN extension.
- *Vertices.* `h(C_M) = Z` already for empty `M`, because `h(s) = 1`. So `N_{M+y}` is transitive with stabilizer `N_M`.
- *Edges.* `L` is flag, so `Lk y` is full in `L`, and `r` is injective on `P` and on its conjugates. `r` is 1 on all conjugates of `Q_M`. So they meet only in 1. With `e` instead of `r` this would fail, since `P` need not be abelian.
- *Quotient.* Both maps of each edge group to `N_M/Q_M` are injective, because `Q_M` is normal in `N_M`. So the vertex group embeds, and `Q_{M+y} n N_M = Q_M`.
- *Acyclic.* By transitivity the stabilizers of vertices in `Q_{M+y}` are the conjugates of `Q_M`; an edge stabilizer lies in one of them and in a conjugate of `P`, so it is trivial. With (T) this gives the free product.
- *Start and end.* `M` empty is 2.3 with `N_M = A_0`; `M = V(L)` gives `<<R>>_N = Q_0`.

**3.2.** Right, also for negative `k`: `s` normalizes `N` and `A_0`, and `s^{k+1}` carries `R n A(-1) = A(-1)'` to `Q_1 n A(k) = A(k)'`.

## 4.1 (read again in full, after the first sending of this verdict)

- *(a)* If `a` of the at most 6 vertices lie in `L_1`, their `V_y` span dimension at most `min(a, 4)`; the other `6 - a` generic vectors have room modulo that span. What is left lies over two simplices of `L_1`, and the last coordinate makes it an equation between points of `L_1` up to one common factor. For `S = S'` this also gives that the `V_y` are independent.
- *(b)* `|S u S'| <= 6 - |F|`, and no `V_z` lies in `R^5 x 0`, so (G) holds for generic `q_y`; the condition `<q_y, e> > 0` is open and does not disturb this. `P` does not depend on `eps`, and (*) is homogeneous, so compactness gives one `eps` for all pairs. From `t_y = 0` follows `a_y = a'_y = 0`, because both are `>= 0`. As the coefficients agree, all faces meet in common faces too.
- *(c)* The starring is the derived subdivision that leaves `L<2>` alone. A set of pairwise joined vertices of `D` consists of vertices of `L<2>` that are pairwise joined in `L<2>`, so of a simplex `s`, and of a chain whose members all contain `s`. So `D` is flag and `L<2>` is full.
- *Lemma 4.1.* `d_y < 1/2` puts both `y` and `y'` in the support, and fullness makes `S` a simplex of `L`. The link of `S<2>` has dimension `5 - 2|S|`, so `B_S` has dimension `6 - 2|S|` and `Theta` dimension 5, also for `|S| = 3`.

## Section 8 (attacked first)

- *`p`.* The class of `dBk -> Bk'` in `H^1(dBk)` is the restriction of a class of `Bk`, by 7.3. So the map extends over `Bk`.
- *8.1.* (a) The two pushouts differ exactly by `A(k)'`. (b) Both covers with group `Z` are acyclic, so all coefficients from `Z` are covered; then the five lemma. (c) `p` is onto on `pi_1`, so the left side is the homology of one connected cover, a `K(Q_1,1)`.
- *8.2.* `T` sends a conjugate of `A(k)` in `N` to a conjugate of `A(k+1)` in `N`, which lies in `Q_1`. So `p beta` is trivial on `pi_1(Bk)` and homotopic to a constant there, as `W'` is aspherical. The extension over `Bk'` changes nothing on `W_0`. As `p` is the identity on `dW`, `f_W = beta` there exactly, not only up to homotopy.
- *8.3.* (a) `pi_1(dBk) -> pi_1(Bk') = Z` is onto, so both maps lift to `W'~`. The lifts can be chosen equal at one point of `dBk`, so on all of it, as `dBk` is connected. (b) Apply 8.1(b) to the system `f_W^*B`. (c) `H_4(W') = 0`, so the boundary decides the degree. (d) Right.
- *Cross-check.* `f_W` on `N/T^{k+1}(Q_0)` has kernel `T^k(Q_0)/T^{k+1}(Q_0)`. It is acyclic, as a quotient of an acyclic group by an acyclic one, and it contains the infinite cyclic image of `A(k)`. This agrees with the text.

## Section 9

- *Mirrors in `W'`.* `e` is defined on `N'` because `e(Q_1) = 0`, and it is injective on the mirrors. So Lemma 9.2 holds for `W'~` as it did for `W~`.
- *Davis' theorem and the covering.* Right. `E` meets each `Cox_x` trivially because different lifts over the same `r` are disjoint. The argument with `O` is complete.
- *`f`.* Well defined, because `f_W` keeps every `F'_r`. Each chamber goes to itself with degree 1.
- *Not injective.* The retraction to one chamber makes `N' -> pi_1(M)` injective.
- *Onto, kernel acyclic.* The intersections of chambers are as stated, and `f` is a homeomorphism on each. So `f` is an isomorphism on homology with all local coefficients. With the group ring, degree 0 gives one coset, and the rest gives `H_*(K) = 0`. No statement on the kernel upstairs is needed, so the old Lemma 6.2 is not missed.

## The rest

A diff by words against version 7 shows that Sections 1, 2, 4, 5.1, 5.2, 6 and 7 changed only in numbers of references, in the sentence on `T^-1`, which moved, and in sentences that belonged to the old order. Nothing in 6 or 7 refers to a removed statement. I read these parts again, but mainly rely on my check of version 7 (`f34f3823`).

## Not checked

The theorems used without proof, in print, except Rohrer's Corollary 5.4, which I read for version 7. The two numbers quoted from Davis' book. No search for earlier answers.

## Wording (no effect on the verdict)

1. **Section 6, "If there is a boundary, apply this to the double":** still without the reason why the link of a boundary vertex is a ball. It is cut off from a 3-sphere by a 2-sphere (Alexander).
2. **Section 9, "we get a triangulated topological 4-manifold":** the copies of `W_0` form a simplicial complex after one barycentric subdivision. Say so.
3. **Section 8:** say that `W_0` is connected, because `W` and `dBk` are. It is used for van Kampen in 8.1(a) and for the orientation in 8.3(c).
4. **Section 9:** say that `M` is connected: every `F'_r` is nonempty.
5. **Proposition 3.1:** say that `Lk y` is full because `L` is flag.
6. **Letters with two meanings:** `M` (set of vertices in 3.1, manifold), `y` (element of `A`, vertex), `B` (ball, coefficients), `J` (link component, flag complex, index set), `p` (point, map). Most confusing is `y`, which has both meanings inside Section 3; I would rename the vertex and the set `M` in 3.1.

## Version 8b

**correct**: `v8b_frozen.md`, sha1 `830a2a70c330c515cf835bc1b6602053479dc6c0`, and `claim8.md`, sha1 `84a7b872a9ba09fea2ab7a7bbcb4d0654743a535`. I read every line that differs from `d5605d45`, and the claim page in full. All six notes above are in. The renaming to `a`, `Phi` and `nu` is complete.

- *3.1, "perhaps infinitely many loops":* right. The loops are the classes `Z/h(P)`, so infinitely many for `P = 1` and one otherwise.
- *Lemma 4.7, Section 6 (boundary case), 7.3, 8.1(a), 8.3(a), 9 (connected, one subdivision):* right.
- *7.3:* I had listed Moise and Bing as not checked and did not see that the old citation was too weak. The new one is what the step needs; I did not look up Hamilton's text.

Three sentences to correct, none of them mathematics:
1. "This was the first example in dimension 4." Read: "This was our first example in dimension 4."
2. Readers: I had also sent two remarks before version 8 was finished (the map `r` in 3.1, the kernel).
3. "The additions ... are half sentences": there is also another citation in 7.3, and new letters in 4.1.
