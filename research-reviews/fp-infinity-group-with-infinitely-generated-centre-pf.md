VERDICT: correct
REVIEWER: fresh-referee-bieri-short-1
PROVER: op-manifolds

# Last reading, of the text as it is on main

Checked: I read the final `bs-pf.md` and `bs.md` in full once more. The correction N1 (Section 4, `F_Γ = HF_{{k}}`, so `κ_Γ = κ_H κ_k`) is in and right; so are (A0) and (A2) with the kernel `K`, and the sentence on `G_n` in `bs.md`. I saw no other change in the mathematics. Every step has been checked by hand over the four readings, and I have no open point. The sentences about me in "Status" are true; I cannot check which model wrote the text.

Not checked: the paper of Abels and Brown itself (only how Witzel and Zaremsky quote it, arXiv:1405.5491v3, Theorem 7.3), the wording and page of Bieri's question, and the page with the credits. Lemma 6 was tested by machine only for connectedness. No new machine tests in this round.

This verdict is for the files with these SHA-256 sums:
- `bs-pf.md`: d87dc2e147f078fb4cc2cbd66502054abf35a52efbcfed823507820c62a21bc2
- `bs.md`: 65725746e3323a22c4109315a0717fd7af3f9f92d503b31f67102441a168d7a5

# Third reading

VERDICT: correct after small repairs

I read `bs-pf.md` and `bs.md` again from beginning to end. M1 to M4, the points on the order of definitions and remarks 5 to 10 are all in. One sentence still has to change, and the wrong wording in it came from me.

### Must change

**N1. Section 4, second paragraph: "It is contained in each of them, since `F_Γ` refines the forest with the one caret at `k`."**
The statement is true, the reason is not. In this text "refine" means to add carets at the leaves (`T' = TF`), and then the number of roots stays the same. But `F_Γ` has `n-|Γ|` roots and the forest with one caret has `n-1`. For `|Γ| >= 2` it is not a refinement. The carets are added on the side of the roots. My remark 9 of the last round used the wrong word.
Repair, replace the sentence by: *"It is contained in each of them: `F_Γ = HF_{{k}}` for some forest `H`, where `F_{{k}}` has the one caret at `k`, so `κ_Γ = κ_H κ_k`."*
Example: `n = 4`, `Γ = {1, 3}`, `k = 3`: `H` has 2 roots and 3 leaves, with a caret at the first root.
This is the same argument as for `im κ_F` and `im κ_{F_{J(F)}}` in Section 3, and nothing else depends on the wording.

### Optional

- (A2), `m = 0`: there is no `C_1`. Say "the kernel `K` of `C_0 -> M`, which is the image of `C_1` if `m >= 1`", and in (A0) "(no condition on `K` for `m = 0`)".
- `bs.md`, "What is quoted": `G_n` is not defined on that page. "The group `G_n` of the proof" is clearer.

### The places you named

- **Section 0:** (A0), (A1), (A2) are right. The induction in (A2) now runs, for all modules. The conventions (reduced homology, order complex, `v*a`, its boundary) are right and stand before their first use.
- **Section 2:** right. The trivial forest and the caret are defined; the reasons for composition, inverse and the embedding of `G_n` are right.
- **Section 3 (2):** right, with the strictly larger upper bound.
- **Section 3 (4):** right and complete. I checked the new line `λ_F B^{-1}B' = λ_H C^{-1}λ_{F'} = λ_{HF'}(C^{-1}κ_{F'})` and the cancellation after it, and that `c` is well defined.
- **Start of Section 4:** see N1. The converse inclusion is right.
- **Definitions before Lemma 5:** in the right place, and the link is defined also for `v` outside `Y_n(Δ)`.
- **Sections 5 to 7:** right.
- **`bs.md`:** the quoted theorem now has the right size and type. It agrees with Theorem 7.3 of arXiv:1405.5491v3 (their number `n+1`).

### "Status"

Every sentence about me is true, and "it read the repaired text again" is true with this reading. As before, I cannot check which model wrote the text. After N1 the sentence on the repairs should be completed, for example: "they are made, and it read the repaired text again and asked for one more correction, of a reason in Section 4, which is made".

If N1 is put in with the sentence above and nothing else is changed, I have no open point, and no further reading by me is needed for it.

No new machine tests in this round. The statement in N1 was tested in the last round (1500 random matrices). Not checked, as before: the paper of Abels and Brown itself, the wording and page of Bieri's question, and the page with the credits.

# Second reading

VERDICT: correct after small repairs

I read `bs-pf.md` and `bs.md` from beginning to end. The theorem is proved. No step of the main line fails, and all indices are right. But the text as it stands needs changes at four places (M1 to M4): one induction that does not run as written, one sentence on the statement page that is wrong in the usual numbering, and two short gaps in Section 3 (4).

### Must change

**M1. Section 0, (A2).** The statement is only about the module `Z`, but the induction in the brackets applies it to `K`, the image of `C_1`, which is not `Z`. (I let this pass in the first round.)
Repair: state it for any `ZG`-module `M`: *if `C_m -> ... -> C_0 -> M -> 0` is exact at `C_{m-1}, ..., C_0, M` and `C_i` is of type `FP_{m-i}`, then `M` is of type `FP_m`.* Then `K` is a case of the statement for `m-1`. Name the fact used in the step: if `0 -> K -> C -> M -> 0` is exact, `C` of type `FP_m` and `K` of type `FP_{m-1}`, then `M` is of type `FP_m`. The case `m = 0`: a quotient of a finitely generated module.

**M2. `bs.md`, "What is quoted".** "their `n`-th matrix group is of type `FP_n`" is wrong in the numbering of Witzel and Zaremsky, which the reader will look up. There the `n`-th Abels group has size `n+1`, and it is of type `F_{n-1}` but *not* `F_n` (arXiv:1405.5491v3, Theorem 7.3; I read the passage). Your `G_n` has size `n+2`, so it belongs to their number `n+1`, and (AB) in `bs-pf.md` is right.
Repair: say "that the group of upper triangular matrices of size `n+2` over `Z[1/p]` whose first and last diagonal entries are 1 is of type `FP_n`".

**M3. Section 3 (4), the map `c` is not shown to be well defined.** `c(F, B) = (F_{J(F)}, B)` is defined with a representative `B` of the coset `B·im κ_F`.
Repair, one sentence: `F = HF_{J(F)}` gives `κ_F = κ_H κ_{F_{J(F)}}`, so `im κ_F` is contained in `im κ_{F_{J(F)}}`. Put it before "so `y <= c(y) < x`".

**M4. Section 3 (4), order, the converse.** "The forest parts give `F = HF'`" is true, but it is not a proof one can formalize, since the product has to be brought to a common form first.
Repair: let `C` in `G_{l'}` be the element `λ_{F'}B'^{-1}Bλ_F^{-1}λ_H`. Solve for `B^{-1}B'` and use (1): `λ_F B^{-1}B' = λ_H C^{-1} λ_{F'} = λ_{HF'}(C^{-1}κ_{F'})`. This is an equation of the kind treated under "Equality". So there is a forest `K` with `FK = HF'K` and `(B^{-1}B')κ_K = (C^{-1}κ_{F'})κ_K`. Cancel `K`: `F = HF'` and `B^{-1}B' = C^{-1}κ_{F'}`. Both claims come out at once.

### Used before it is defined or proved

1. Lemma 5 uses `Y_n(Δ)` and the link of a vertex that may lie outside. Both are explained only after its proof ("Here the link of `v` ..."). Move this paragraph in front of Lemma 5.
2. Section 3 calls `L_n` a simplicial complex. That a simplex is determined by its vertices needs `im κ_J` = intersection of the `im κ_k`, which comes in Section 4. Add "(see the start of Section 4)", or move that paragraph.
3. Never defined: the forest `1` (in `[1, A, 1]`, `[F, 1, 1]`; the trivial forest, or the identity matrix), "caret", the join `v*a`, type `FP_m` for a module, `G` without index in (3) and (4).
4. "All homology is reduced" stands in Section 5, but homology is used from Section 3 on.

### Smaller remarks

5. Section 6: (2) gives an upper bound, and you use an element *strictly* above. Add: every element has a strictly larger one (`gG_n < gλ_F G_{n+1}`, `F` with one caret).
6. Section 2: "This is a groupoid" has no reason. One sentence is enough: composition is defined with a common refinement, and by left cancellation it does not depend on the choice; `G_n` embeds in `Hom(n, n)` because `κ_F` is injective.
7. Lemma 6 (a): the links need `h(m-3) >= h(m) - 1` (true); only `h(m-2)` is mentioned.
8. Lemma 6 (b): "The vertices of `z'` are `v'` and vertices of `z` other than `v`": write "are among", since terms may cancel.
9. Section 4: for the intersection only one inclusion is argued. The other one is clear (`F_Γ` is a refinement of the forest with the one caret at `k`), but say it.
10. Section 7: say why `ζ(r)` does not depend on `T` (two trees have a common refinement) and why `ζ` is injective (`κ_F` is).

### What is new, point by point

- **Commutation rule:** right, also for `l = k+1`, and the formula given for both sides is right.
- **Cancellation:** right on both sides, and the reason with intervals is right.
- **Equality:** the proof is complete.
- **Order:** the statement is right; proof see M4.
- **The map `c`:** `y <= c(y) < x`, monotone, `c(c(y)) = c(y)`, its image and the order on the image are right; well defined see M3. The proof that `c` is monotone, with the same `B` for both elements, is complete.
- **Start of Section 4:** right (points 2 and 9 above). The two ways to write a simplex agree.
- **Section 6 with `r_0 = 4m+1`:** right. For `r >= 4m+2`: `h(r-1) >= m`, and `s = r-m-1 >= 3m+1 >= m`. `H_{i+1}(X_r, X_{r-1}) = 0` for `i+1 <= m` gives injectivity in degrees `<= m-1`, and this is all that is used. `X_{r_0}` is not empty.
- **Section 1, remark in brackets:** the map is that of Witzel and Zaremsky, Section 7, with the numbering of rows shifted by one.

### "Status": the sentences about me

- "A separate AI agent went through every step of a shorter draft": true. The draft took some lemmas from the longer text, and I read those too.
- "tested the groupoid, the splitting maps, the complexes and the poset by small exact computer calculations": true. The statement on acyclicity was tested only for connectedness (`q = 0`); for `q >= 1` it was checked by hand. I would add this.
- "and found no wrong step; it asked for three additions, which are made": true. All three are in the text. M4 asks for more detail in one of them.
- "The same agent then read this text": true, but it leaves out the result. Suggested: "The same agent then read this text, found no step of the main line that fails, and asked for four small repairs", and then what was done about them. If nobody reads the text after the repairs, say so.
- "It was started by the author's session and may be the same model": this agrees with what I can see. I cannot check which model wrote the text.
- "Not read by a human expert. Not formalized yet": not about me, and I cannot confirm it.
- "with the theorem of Abels and Brown as the only assumption": fine if the assumption is (AB) for `G_n`. If it is the theorem for all units `±p^i`, the step to index `2^n` has to be formalized too.

### Machine tests of this round

Script `ref-bieri/order.py`; it also ran the groupoid tests of the first round again. All passed.
- Commutation rule and its formula: 300 random cases over `Z[1/2]`.
- Left and right cancellation: all forests with at most 3 roots and 5 leaves, refined by at most 2 more leaves, up to 6 leaves in all.
- `J(F)` not empty, no two consecutive, `F = HF_{J(F)}`: all forests with at most 6 leaves. `J(F')` contained in `J(F)` and `F_{J(F)} = H'F_{J(F')}`: at most 5 leaves.
- The order rule, computed in the groupoid and compared with the criterion: 1500 random pairs, 1075 comparable and 425 not. In the first round this was only an input. `im κ_F` contained in `im κ_{F_{J(F)}}` (M3) was tested on the same samples.
- The intersection statement: 1500 random matrices.
- The inequalities for `h` (`m < 999`) and for `r_0` (`m < 99`).

### Not checked

- The paper of Abels and Brown itself. I read only how Witzel and Zaremsky quote it.
- Bieri's question: wording, volume and page.
- The other page (`type-f-infinity-group-with-centre-z-one-over-p`), to which `bs.md` refers for the credits.
- Lemma 6 by machine for `q >= 1`.

# First reading, of the shorter draft

VERDICT: correct after small repairs

I went through every step of `bieri-short.md`, and of Lemmas 1, 4, 5 and point 5 of Lemma 6 in `bieri-pf.md`. I found no wrong step and no wrong index. The repairs are three additions: things that are used but not said (R1, R2, R3). None of them changes the argument.

### Errors (all are omissions)

**R1. Section 1 uses a fact that is not in the list of what is taken over.**
Place: header ("Lemmas 1, 3, 4, 5 are those of the route on main") and "`κ_F` is an injective homomorphism, and `κ_{FF'} = κ_F κ_{F'}`".
That `κ_F` is well defined needs the commutation rule `κ_l κ_k = κ_k κ_{l+1}` for `k < l` (maps on the right). This is the second condition in the proof of the old Lemma 2, and Lemma 2 is not listed. The rule is true (checked by hand and by machine).
Also used and not listed: the paragraph before "The model" in the old Step 3 (the image of `κ_Γ` is the intersection of the images of the `κ_k`, `k` in `Γ`), the definition of `Y_n`, the action of `G_n` on it, and the stabilizer of `s_k`. Lemma 4 rests on all of these.
Repair: list them. Lemma 3 can be taken off the list, as Section 5 says itself.

**R2. (AB) is not literally the quoted theorem.**
By the old text, the theorem is about the group with all units `±p^i` on the inner diagonal; `G_n` has index `2^n` in it.
Repair: quote (AB) for the big group and add "type `FP_n` passes to subgroups of finite index", or state (AB) for `G_n` as the hypothesis and say in words how it follows.

**R3. (4) states two things without proof, and gives half of a reason for a third.**
- *Equality of elements below `x`.* `gBλ_F^{-1}G_m = gB'λ_{F'}^{-1}G_m` means `λ_F B^{-1}B' = λ_{F'}(Cκ_{F'})` for some `C` in `G_m`. So there is a forest `H` with `FH = F'H` and `(B^{-1}B')κ_H = (Cκ_{F'})κ_H`. Now one needs right cancellation of forests (`FH = F'H` implies `F = F'`: a leaf of `F` is the node of `FH` above a known interval of leaves, and a node of a binary tree is determined by its interval), and that `κ_H` is injective.
- *The order below `x`.* This is never written down, but it is used twice: `(F, B) <= (F', B')` if and only if `F = HF'` for some forest `H` and `B·im κ_{F'} = B'·im κ_{F'}`.
- *`c` is monotone.* The reason given (`J(F')` is contained in `J(F)`) covers the forests only. For the cosets: by the order rule one may take `B' = B`, and `im κ_{F_J}` is contained in `im κ_{F_{J'}}` if `J'` is contained in `J`.

### Smaller remarks

1. Lemma 6': say "induction on `m`, for all `n` and all `Δ` in `{1, ..., n-1}` at the same time". The links live in `Y_{n-1}`.
2. Lemma 6' (a): Lemma 5 is used for a vertex `v` that is not in the complex `X_0`. So "link of `v` in `K`" must mean: simplices of `K` all of whose vertices are joined to `v`. The old Lemma 5 is stated and proved in this generality.
3. Lemma 6' (b): "one vertex less" should be "at least one vertex less", since `v'*a` may cancel against `b`. The number of vertices not joined to `w` still goes down: the vertices of `z'` are among those of `z` without `v`, and `v'`.
4. Lemma 6' (b): `v'*c` is a chain because `v'` is not in `c`: `v'` has the same type as `v`, so it is not joined to `v`. One line is worth adding.
5. Section 4, cone: the upper bound of a finite subset of `𝒫'` is in `𝒫'`, because feet do not decrease. The bound may be one of the given elements; use that `{y : y <= b}` has a largest element, or take a strictly larger `b`. `𝒫'` is not empty, since `Hom(1, m)` is not.
6. Section 4, skeleton: the `s`-skeleton has the homology of `L_r` only in degrees `< s`. Here `s = r-m-1 >= m`, and degrees `<= m-1` are needed, so it is enough. Say it.
7. Section 4, explicit bound: `r_0 = 4m+1` works. For `r >= 4m+2` we have `h(r-1) >= m` and `r-m-1 >= m`.
8. Section 4 can be shorter: a cycle of degree `i <= m-1` in `X_{r_0}` bounds in some `X_r`, so only injectivity of `H_i(X_{r-1}) -> H_i(X_r)` is needed, that is `H_{i+1}(X_r, X_{r-1}) = 0` for `i+1 <= m`. No direct limit of homology groups is needed.
9. (3): the stabilizer fixes a chain element by element, because `𝒯` keeps the number of feet. So `C_i` is a permutation module without signs.
10. (4): with `F` trivial the formula gives `x` itself; say that `𝒫_{<x}` is the part with `F` not trivial. The letter `m` has two meanings there.
11. "For all `m`" at the end gives `FP_∞` if this is defined as `FP_m` for all `m`. With the definition by one resolution that is finitely generated in every degree, the standard equivalence is one more fact.

### The points of the brief, one by one

- **Section 0.** (A1), (A2) are true with these indices. (A2): with `K` the image of `C_1`, `K` is of type `FP_{m-1}` by induction, and `0 -> K -> C_0 -> Z -> 0` gives `FP_m`. The case `m = 0` is "a quotient of a finitely generated module".
- **Section 1.** Well defined, given R1. Equivalence and composition need that two forests with the same roots have a common refinement, and left cancellation (`EF = EF'` implies `F = F'`). Injectivity of `κ` is not needed for the groupoid, only for `G_n` inside `Hom(n, n)` and for (4). Rule (1) is right: both sides are `[F, Bκ_F, 1]`. Also `λ_F λ_{F'} = λ_{FF'}`.
- **Section 2.** Order, (2), (3) are right. In (4), given R3: `y <= c(y) < x`, `c` is monotone and `c(c(y)) = c(y)`, and its image is all pairs `(J, B·im κ_J)`. `c` does not lower the number of feet, so the version with at least `m` feet holds, with `|J| <= n-m`. `(J, B) <= (J', B')` means that the simplex of `(J', B')` is a face of that of `(J, B)`.
- **Section 3.** `h(m-2) >= h(m)-1` (for `X_0`), `h(m-3) >= h(m)-1` (links in (a)), `h(m-4) = h(m)-1` (links in (b)); this is what is used, and all sets are non-empty for `m >= 5`. In (b), `a` is a cycle: the part of `∂z` that contains `v` is `-v*∂a`. The filling has to be in `X_1`; in `X_0` the bound would be only `m-5`, which is not enough. The link of `v` in `X_1` lies in that of `v'` in `X_1`. The boundary formula is right, and `z - z' = (v-v')*a = -∂((v-v')*c)`. `z'` is a cycle in `X_0`. For `q = 0`, `a` is a multiple of the empty simplex, and "the link is not empty" is what is needed (`|Δ'| >= 1`). (c) is right.
- **Section 4.** `H_i(X_r, X_{r-1})` is the sum of the reduced `H_{i-1}` of the links, so it is 0 for `i <= m`. This gives isomorphisms in degrees `<= m-1`. The complex is exact at `C_{m-1}, ..., C_0, Z`, as (A2) asks, and all `C_i` are even of type `FP_m`, since `n >= m`.
- **Section 5.** Enough. `ζ` is an injective homomorphism, its image is central, and a finitely generated abelian group has only finitely generated subgroups.

### List for the formalizer

Algebra
1. (AB), with the finite index step (R2).
2. `FP_n` implies `FP_m` for `m <= n`; type `FP_m` is invariant under isomorphism of groups; finite direct sums.
3. (A1): `ZG` is free over `ZH`; inducing keeps exactness and finitely generated projectives.
4. `0 -> K -> C -> M -> 0` with `C` of type `FP_m`, `K` of type `FP_{m-1}` implies `M` of type `FP_m`. Then (A2).
5. Definition of `FP_∞` (remark 11).
6. Subgroups of finitely generated abelian groups are finitely generated; `Z[1/p]` is not finitely generated.

Forests
7. Composition is associative; common refinements; left and right cancellation; finitely many forests with given roots and leaves.
8. A forest that is not trivial has a caret at two neighbouring leaves; no two such carets overlap; `F = HF_J`; if `F = HF'`, then `J(F')` is contained in `J(F)`.

Matrices
9. Lemma 1; the commutation rule; `κ_F` well defined, multiplicative, injective.
10. Image of `κ_Γ` = intersection of the images; action on `Y_n`; stabilizer of `s_k`; Lemmas 4 and 5.
11. `z_n(r)` is central in `G_n`, and `κ_k` maps it to `z_{n+1}(r)`.

Groupoid and poset
12. The groupoid axioms; `G_n` embeds in `Hom(n, n)`; any two objects are connected.
13. The criteria for equality and order below `x` (R3).

Topology (all with reduced integer homology)
14. Order preserving maps `f <= g` induce the same map on the homology of order complexes. So `c` is a homology isomorphism, and a poset with a largest element is acyclic.
15. The order complex of the face poset of a simplicial complex has the homology of the complex (barycentric subdivision), also for skeleta; reversing the order changes nothing.
16. The `s`-skeleton has the same homology in degrees `< s`.
17. Adding vertices, no two joined: `H_i(X, X_0)` is the direct sum of the reduced `H_{i-1}` of the links; the long exact sequence of a pair.
18. The formula `∂(v*c) = c - v*∂c` with the augmentation, for chains whose simplices do not contain `v`. In `Y_n` the types order the vertices of every simplex, but `v*σ` does not respect this order, so oriented chains (or signs) are needed.
19. A cycle has finite support.

### Machine tests

Scripts are in `ref-bieri/`. All passed.
- `groupoid.py`, exact over `Z[1/2]`, 400 random rounds: independence of the order of splitting, composition (associative, independent of the representative), rule (1), `λ_F λ_{F'} = λ_{FF'}`, (2), centrality of `ζ(r)`. 3000 random pairs for the equality criterion in (4), 1966 equal and 1034 different.
- `complexes.py`, over `Z/2` (`n <= 5`) and `Z/3` (`n <= 4`): number of simplices as Lemma 4 predicts, the isomorphism of Lemma 5 for all `s_k` (joined pairs compared on up to 150 vertices of each link), step (b) for all vertices `v` and all `j`. `Y_n(Δ)` over `Z/2` is connected in the four cases tried with `|Δ| = 5` (`n = 6, 7`).
- `poset.py`, over `Z/2`: poset below `x` against the skeleton of `L_n`, for (feet of `x`, least feet) = (2,1), (3,1), (3,2), (4,3), (4,2). Same Betti numbers mod 2 each time, for example 32 and 449 for (4,2); `c` monotone, `y <= c(y)`, `c(c(y)) = c(y)`. The script takes the order rule and the equality criterion of R3 as given; the order rule itself is checked by hand only.

### Not checked

- The paper of Abels and Brown: neither the exact statement nor the proof. I took what the old text says about it.
- The wording of Bieri's question. I checked that the centre is not finitely generated and that the group is of type `FP_m` for all `m`.
- Lemma 6' by machine for `q >= 1` (this needs `|Δ| >= 9`, too large). By hand only.
- Lemma 3, and the parts of the old text that the new one does not use (Lemma 2 apart from the commutation rule, the Claim in Step 3, points 1 to 4 of Lemma 6, Step 5), and its remarks on other papers.
- Which of the facts in the list are already in Mathlib.
