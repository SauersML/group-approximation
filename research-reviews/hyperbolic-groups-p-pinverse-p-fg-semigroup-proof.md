VERDICT: correct
REVIEWER: fresh-reader-7
PROVER: ga-lists-dyn

The verdict is about the two files as they stand after the repairs. I read them twice on 16 December 2026. The first version got the word "correct after repairs"; the sections "What I checked" and "Errors, gaps, and unclear or too strong sentences" below were written about that first version. The section "Second look" says for each item whether the repair is good. In the second look I checked the changed places, and I was no longer a fresh reader then.

About the first version: the proof of the theorem and the proof of the equivalence are correct; I found no mathematical error in the proof file. The repairs concern sentences on the claim page (one of them is false if read literally) and a few small unsaid things in the proof. Everything was read by hand. Calculations and programs: not run.

## What I checked (first version)

### Section 0, the standard facts

- Setting. For a non-elementary hyperbolic group the boundary `M` is compact, metrizable, infinite and perfect. A finite normal subgroup only makes the action on `M` non-faithful; it changes none of these statements. A bi-infinite geodesic in a graph runs through whole edges, so the parameters can be chosen with vertices at the integers.
- (F1) is true. On a compact set of pairs off the diagonal the Gromov product `(ξ|η)_1` is bounded, and it equals the distance from `1` to any line from `ξ` to `η` up to a bounded error. Conversely, a line through `1` has `(ξ|η)_1` bounded by a constant, and the pairs with bounded product stay away from the diagonal.
- (F2) is true. Multiplying by `h_n^{-1}` gives `(h_n z|h_n)_1 = (z|1)_{h_n^{-1}}`. The sum formula `(z|1)_w + (z|w)_1 = |w|` follows from the definition. `|h_n|` tends to infinity because `h_n` tends to a boundary point. `(z|h_n^{-1})_1` is bounded on a compact set without `v` because `h_n^{-1} -> v`. The case `u = v` is allowed and makes no trouble. Torsion plays no role.
- (F3) is true for all non-elementary hyperbolic groups. `G` acts on `M` as a non-elementary convergence group with limit set `M`, possibly with finite kernel, and density of the pairs of loxodromic fixed points is standard in that generality. I know the statement, but I did not look up the places cited.

### Section 1

- The choice of `I`, `J` with `M \ (I ∪ J)` nonempty is possible because `M` has a third point. This is exactly where the argument fails for virtually cyclic groups, as it must, since the infinite dihedral group is a counterexample.
- The interiors of the products cover the compact set `K`, so finitely many are enough.
- (F3) is applied to the nonempty open set `(M \ (I_j ∪ J_j)) x int A_j`. The set `I_j ∪ J_j` is compact and misses the repelling point, so a high power maps it into `A_j`.
- `V_0` and `U_0` are finite unions of compact sets, so they are closed. For `i != j` the pieces lie in the disjoint sets `A_i`, `A_j`. For `i = j` they are images of disjoint sets under one bijection. Both miss `A_0`. Both are infinite because `M` is perfect.
- The constant is uniform. The compact set `K` depends only on lines through `1`, and every vertex of every line is moved to `1` by a group element. With `x = y γ_j^{-1}` one gets `x^{-1}ξ = γ_j y^{-1}ξ in γ_j I_j`, and `d(x,y) = |γ_j|`. There are only finitely many `γ_j`.

### Section 2

- `P_0` is a semigroup because `U` lies in `M \ V`. It does not contain `1`, because `a_0` lies in `M \ V` and not in `U`. If it contained `g` and `g^{-1}` it would contain `1`.
- `V_1 x U_1` is compact and off the diagonal, so `D_2` exists. Going from a point of the line to a vertex costs at most 1.
- Lemma 2. I checked the directions. The translation by `x^{-1}` makes the first frame `1` and the second `h_n = x^{-1}x'`. The points `1`, `h_n`, `η_n` come in this order along the line, so `(h_n|η_n)_1` is at least `s_n' - s_n - const`, and `h_n -> u = lim η_n in U_1`. The points `h_n`, `1`, `ξ_n` come in this order in the backward direction, so `(1|ξ_n)_{h_n}` is as large, and after multiplication by `h_n^{-1}` one gets `h_n^{-1} -> v = lim h_n^{-1}ξ_n in V_1`. The compact set `M \ V` misses `v`, and `U` is an open neighbourhood of `u`. So (F2) gives `h_n in P_0` for large `n`. The argument is complete. It uses that `ξ_n`, `η_n` and `h_n^{-1}ξ_n` lie in fixed compact sets, and this is what "frame" says.

### Section 3

- `|r_k - (s+kN)| = d(ℓ(r_k), ℓ(s+kN)) <= D_2 + D_1 = E`, because `ℓ` is a geodesic.
- First difference: between `N - E` and `N + E`. Middle differences: between `N - 2E = L` and `N + 2E <= 2N`. Last difference: `s' - s - (m-1)N` lies in `[N, 2N)`, so with the error between `N - E` and `2N + E`. For `m = 2` there are only the first and the last. All are at least `L` and at most `2N + E`.
- Each step `z_{k-1}^{-1}z_k` has length at most `2N + E + 2D_2 = R` and lies in `P_0` by Lemma 2, applied to two frames of the same pair on the same line. So each step is a generator. In the case `s' - s < 2N` the element itself is a generator.

### Section 4

- `ξ != η_0` because `U_0` and `V_0` are disjoint, and `ξ != gη_0` by choice. So all three lines exist.
- `x_j -> ξ`, and `ξ` is different from `η_0` and from `gη_0`, so `(η_0|gη_0)_{x_j} -> ∞` (if `gη_0 = η_0` there is nothing to show). Hence `x_j^{-1}η_0` comes close to `x_j^{-1}gη_0 in U_0`. `U_1` contains a uniform neighbourhood of the compact set `U_0`. So `x_j` is a frame for `(ξ,η_0)`. Its place on `ℓ_1` tends to `-∞` because `x_j -> ξ`. Lemma 3 with first frame `x_j` and second frame `1` gives `x_j^{-1} in P`.
- The same argument at the other end, with `x_j' -> gη_0`, `ξ != gη_0` and `gξ != gη_0`, shows that `x_j'` is a frame for `(gξ,gη_0)`, late on `ℓ_2`. Lemma 3 with first frame `g` and second frame `x_j'` gives `g^{-1}x_j' in P`.
- In between, the places on `ℓ` differ by at least `2j - 2E`.
- `g = x_j · x_j^{-1}x_j' · x_j'^{-1}g = a^{-1} b c^{-1}` is right, and `g^{-1} = c b^{-1} a`. As `g` runs through `G`, so does `g^{-1}`. So `G = P P^{-1} P`.
- Adding `1`: `ab = 1` with `a, b in P` would give `1 in P`. So the intersection is `{1}`, and `P ∪ {1}` is proper.

### Section 5

- Finite groups: the inverse of an element is one of its positive powers, so a nonempty `P` is a subgroup, and it generates `G`.
- Trivial group: only the empty semigroup is proper. The proof excludes it by a convention, the claim page does not say so (item 2 below).
- Virtually cyclic groups with quotient `Z`: the preimage of the numbers `>= 0` is `{t^n k : n >= 0, k in K}`, finitely generated and proper, it contains `1`, and `G = P ∪ P^{-1}`.
- Quotient infinite dihedral: `Q` generates `D`, so it contains a reflection, and `rtr = t^{-1}`. So `Q` is closed under inverses and `Q = D`. The lifting argument with `(pp')^m = 1` is right, and `p'(pp')^{m-1}` is a word in `P`. This part uses only that `P` generates `G`.

### Attempts to break it

- Free group of rank 2: the products are pairs of cylinders `[s] x [t]` with different first letters, 12 of them, and the complement of `[s] ∪ [t]` is not empty. Every step can be followed directly. No contradiction.
- Surface group: `M` is a circle, the `I_j`, `J_j` are arcs, `V_0` and `U_0` are finite unions of arcs. The proof never needs them to be connected.
- `Z/2 * Z/3`: `M` is a Cantor set. An element of finite order may reverse a line, but frames are attached to ordered pairs, so nothing goes wrong.
- Finite group `K` times a free group: `K` acts trivially on `M`, `P_0` is invariant under `K` and does not meet `K`. The finite set of generators is still a set of group elements of bounded length. The factorization is an identity in `G`, not only modulo `K`.

### Claim page outside the theorem

- The order: reflexive, antisymmetric because `P ∩ P^{-1}` is empty, transitive, invariant from the left. The zigzag with `u = xa`, `v = ub^{-1}`, `y = vc` is right.
- Every `k >= 3`: right, even without adding `1`, because `G P^{-1} = G` and `G P = G`.
- Infinitely many ends: the statement is Kielak's theorem as I know it. The version `P^{-1} P` follows by replacing `P` by `P^{-1}`.
- "It gives at once three factors for a semigroup of contracting elements": true. For `g` take `f_2` a high power of an element with repelling point in `V` and attracting point `u'` in `U`, and `f_1` a high power of one with attracting point in `U` and repelling point in `V` different from `gu'`. Then `f_1 g f_2 in P_0`.
- Fibred 3-manifolds and extensions: see items 1 and 3.

## Errors, gaps, and unclear or too strong sentences (this list refers to the first version)

1. Claim page, "Extensions", "namely the preimage of a semigroup for `G/N`". This is false if read literally with the semigroup `Q` of the theorem, which does not contain `1`, when `N` is infinite. Reason: the finitely many generators of `Q` have a minimal element `s` for the order given by `Q`, and `s` is not a product of two elements of `Q`. Then no element of the coset `sN` is a product of two elements of the preimage of `Q`. So each generating set of the preimage contains all of `sN`, and the preimage is not finitely generated. The neighbour page does it correctly, with `1` added. Repair: "namely the preimage of `Q ∪ {1}`, where `Q` is a semigroup for `G/N`". One should also say that this `P` contains `N`, so `P ∩ P^{-1}` is not trivial.

2. Claim page, "All hyperbolic groups", statement (b). If the empty set counts as a subsemigroup, the trivial group satisfies (b) with empty `P` and does not satisfy (a) or (c). The proof (Section 5) excludes the empty semigroup, the statement does not. Repair: write "nonempty" in (b), or say once that semigroups are nonempty.

3. Claim page, "Is three the best number?", second bullet. The semigroup there has `P ∩ P^{-1} = N`, which is not trivial. So two factors are enough for a proper `P`, but not for a `P` as in the theorem, with `P ∩ P^{-1}` empty or `{1}`; the page does not show that. The text before it speaks of a partial order, and here one gets only a preorder. Repair: add "here `P` is proper, but `P ∩ P^{-1} = N`; we do not know whether two factors can be enough with `P ∩ P^{-1} = {1}`", or say at the start of the section that only "proper" is asked.

4. Proof, Section 3, definition of the constants. `ℓ(s+kN)` must be a vertex, so `N` must be an integer, and `N + 2E <= 2N` needs `L >= 0`. Both are true: `D_1` is a maximum of word lengths, `D_2` and `L` are taken to be integers, and `L >= 1` is forced, because `x = x'`, `s = s'` would otherwise give `1 in P_0`. But it is not said. Repair: "`D_1` is an integer; we take `L` to be a positive integer".

5. Proof, Section 3, "(It is not empty, by Lemma 3.)". Lemma 3 comes later and speaks about two given frames. Repair: "It is not empty: by Lemma 1 each line has two good frames that are far apart, and Lemma 3 applies to them." Nothing is circular, because the proof of Lemma 3 does not use that the set is nonempty.

6. Proof, Section 5, (c) implies (a), "this is the theorem". Statement (a) asks that `P` contains `1`, and the semigroup of the theorem does not. Repair: "this is the theorem, with `1` added to `P`".

7. Proof, Section 5, (c) implies (a). The structure of infinite virtually cyclic groups (a finite normal subgroup with quotient `Z` or infinite dihedral) is standard, but it is not among the listed facts, while the claim page says that the facts used are listed. Repair: add it to Section 0 as (F4), with a reference.

8. Proof, Section 4, first paragraph. That `ℓ_1` exists needs `ξ != η_0`. This is clear, since `U_0` and `V_0` are disjoint, but it should be said, because the condition `ξ != gη_0` is discussed. In "Far back" the case `gη_0 = η_0` should be mentioned in half a sentence, since then the Gromov product is infinite from the start.

9. Claim page, "The idea". A frame is defined there with `V_0`, `U_0`; in the proof this is a "good frame", and "frame" uses the larger sets `V_1`, `U_1`. The difference matters in Section 4. Also, the paragraph explains finite generation but not where the three factors come from. Repair: add "up to a small enlargement of the two sets", and one sentence such as "For three factors, compare the way from `ξ` to `gη_0` with a way through `1` at its beginning and with a way through `g` at its end."

10. Claim page, "The idea", "into a small disc", "a different disc". The boundary need not be a sphere or a circle; it may be a Cantor set or a Menger curve. Repair: "a small set", "a different small set".

11. Claim page, "What is known nearby", last sentence. As I remember the paper of Alonso, Antolín, Brum and Rivas, its results on positive cones are for free products and for limit groups, which include free groups and surface groups, not for hyperbolic groups in general. If so, "on hyperbolic groups" is too broad. Repair: check the abstract and write "on free groups, surface groups and other limit groups".

12. Claim page, after the theorem, "it is as far from being a group as possible". This is a picture and not a statement. Repair: "it contains no element together with its inverse".

## Second look: the repairs

1. Extensions: good. The preimage of `Q ∪ {1}` contains `N`, and it is generated by `N` and one lift of each generator of `Q`. The page now says that `P` contains `N`.
2. Statement (b): good. With "nonempty" all three statements are false for the trivial group.
3. "Is three the best number?": good. The section now says at its start that only "finitely generated and proper" is asked, and the second bullet says that `P` contains `N`. The new sentence in the third bullet is right in its logic: if `P` is a positive cone, then `G` is the union of `P`, `P^{-1}` and `{1}`, and this gives `G = P P^{-1}`. That surface groups have no finitely generated positive cone agrees with what I remember of the paper; I did not look it up.
4. Constants: good. `D_1` is said to be an integer and `L` a positive integer. `L` may be enlarged freely, so this is allowed.
5. The generating set is not empty: good, and the arithmetic is right. The two good frames are at places `r`, `r'` with `|r| <= E` and `|r' - N| <= E`. So `r' - r` lies between `N - 2E = L` and `N + 2E`, and `N + 2E <= 2N` because `N = L + 2E`. Lemma 2 gives `x^{-1}x' in P_0`. The length is at most `2N + 2D_2`, and this is at most `R`. The text does not write out this last bound; it is the same one as in the first line of the proof of Lemma 3.
6. (c) implies (a): good.
7. (F4): good. Both sentences are true. The theorem on groups with two ends is in the place cited, as far as I remember; I did not look it up. In Section 5 it is applied to an infinite elementary `G`, as it should be.
8. Section 4: good. Both additions are right.
9. "The idea": good. The three ways are described correctly: they are `ℓ`, `ℓ_1` and `ℓ_2` of Section 4.
10. "Small set": good.
11. "What is known nearby": good, and it agrees with what I remember of the paper. Not looked up.
12. "It contains no element together with its inverse": good.

Nothing is open. Two remarks on wording, which are optional:

- Claim page, "The idea". The new sentences stand between "each pair has a frame near each point of the way" and "Such sets exist for a simple reason". So "Such sets" now points back too far. The sentence on the three ways could go to the end of the paragraph.
- Claim page, surface groups. "Closed surface of genus at least 2" is best read as "closed orientable surface"; one word would settle it. (With the count for non-orientable surfaces, genus 2 is the Klein bottle, whose group is not hyperbolic and has a finitely generated positive cone.)

## What I did not check

- The cited sources: Gromov 8.2, Tukia 1994, Scott and Wall Section 5, Kielak Theorem 2.3, Deroin, Navas and Rivas Question 2.2.45, Abels, Margulis and Soifer, and Alonso and others (also not the introduction of arXiv:2001.10286, which the prover reports to have read). I judged the statements from what I know, and I did not check the numbers of theorems and questions.
- Whether the result is new, and the paragraph "Search".
- The proof of the theorem on `Z/2 wr F_2` on the neighbour page. The sentence "Without finite generation of `N` this is false" depends on it. I checked only the paragraph on finitely generated `N` there, and it is correct.
- The page on free groups.
- The remark on relatively hyperbolic groups, beyond finding it plausible.
