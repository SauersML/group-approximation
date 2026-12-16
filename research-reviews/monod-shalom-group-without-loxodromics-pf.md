VERDICT: correct
REVIEWER: fresh-referee-msh-1
PROVER: op-manifolds

# Last reading, of the repaired text

This is for `msh.md` (09:41) and `msh-pf.md` (09:36, md5 5708d32557478da2b9b761507278a47c) as they are now. The repairs S1 to S4 of my second report are done, and I ask for no further change.

## What I checked in this third reading

I read all of `msh.md` once more and checked the changed sentences. In `msh-pf.md` I read Step 4 again; the file has the same date and length as in my second reading.

- **"Both classes".** The argument is now complete. In (b) the sequence is `H_1(edge) -> H_1(A_i) + H_1(<r>) -> H_1(A_{i+1}) -> H_0(edge)`, in (a) the same without `<r>`. All terms for infinite cyclic groups have dimension 0, so kernel and cokernel have dimension 0. The kernel of the map to the union is the union of the kernels, the cokernel is the direct limit of the cokernels, and the closure properties used are right. The dimension of `H_1(A_0; N(G))` is the first `l^2`-Betti number of `A_0`, because induction from `N(A_0)` to `N(G)` is flat and keeps the dimension.
- **Thom and Osin 2017.** Both halves of the sentence now agree with the sources.
- **Ingredients.** The credit to Baumslag and to Kharlampovich-Myasnikov (Theorem 8) is right. "Non-abelian" is added for Fournier-Facio's theorem.
- **Status.** What it says about my reading is true, and it says correctly for which three points I am not independent.

## Remarks (optional, no repair needed)

- The Status says that of the listed papers only Bestvina-Feighn is used in the proof. Part (a) also uses the basic facts on HNN extensions (the base group embeds, and a torsion-free base gives a torsion-free extension). The first goes back to Higman, Neumann and Neumann. Both are in every textbook, for example in Serre's *Trees*, so I do not count this as a mistake.
- I cannot judge the Status sentences about the author: who wrote the proof, that no human expert has read it, and which parts of the arXiv papers the author read.

## Limits

This verdict is about the mathematics and about agreement with the sources that I could read. For the three points that I suggested myself (the free `Q`-group, the argument with `E(g)`, the first `l^2`-Betti number) a second reader would add something. That no earlier answer is in print rests on about a dozen web queries in my first reading and on the author's own search, not on a complete check of the literature.

# Second reading

VERDICT: correct after small repairs

Theorem 1, Theorem 2 and their proofs (`msh-pf.md`) are correct as they stand; I ask for no change there. All repairs concern `msh.md`: one incomplete argument in a remark, and three inexact sentences about the literature and the Status.

## To repair (all in `msh.md`)

**S1. "Both classes": the last step is not a valid inference as written.** The result is right (first `l^2`-Betti number 1), but "no step of the tower changes the first one. The von Neumann dimension of the union is then also 1" does not follow from equal numbers alone.
- *Counterexample to the inference.* Let `A_0 = F_2` and `A_{i+1} = (A_i x Z) * Z`. Every `A_i` has first `l^2`-Betti number 1. But the map from `H_1(A_i; N(G))` to `H_1(A_{i+1}; N(G))` factors through `H_1(A_i x Z; N(G))`, which has dimension 0. So the union `G` has first `l^2`-Betti number 0.
- *Repair.* Say what Mayer-Vietoris really gives. With coefficients in `N(G)`, `G` the union, the map `H_1(A_i; N(G)) -> H_1(A_{i+1}; N(G))` has kernel and cokernel of dimension 0. Homology commutes with the union, and modules of dimension 0 are closed under submodules, quotients, extensions and direct limits. So `H_1(A_0; N(G)) -> H_1(G; N(G))` also has kernel and cokernel of dimension 0, and the dimension is 1.
- Also say that in (b) the second vertex group `<r>`, not only the edge group, is infinite cyclic. It occurs in the sequence.

**S2. "by Osin (arXiv:1501.03066, Section 3) no other relation between the two classes is known".** Not what the sources say.
- Osin writes "Currently no relation between these classes is known", in a version of 2017.
- Thom's lemma has a second half: if the second `l^2`-Betti number is 0, the converse holds. That is another known relation.
- Repair, for example: "neither inclusion between the two classes was known to Thom, or to Osin in 2017 (arXiv:1501.03066, Section 3)". The sentence on Thom's alternative itself is right (his Lemma 2.8 in the numbering of Minasyan-Osin).

**S3. Two sentences on earlier work.**
- Fournier-Facio's theorem is for *non-abelian* free `Q`-groups. For rank 1 the group is `Q`, which is amenable, and the statement is false. Add "non-abelian". (I overlooked this in the first reading.)
- "The tower in (b), with hyperbolic stages, is due to Kharlampovich and Myasnikov" gives them too much. The description by successive adjunction of roots goes back to Baumslag (Fournier-Facio, section on `A`-completions, says so and cites Baumslag, Sections V-VIII; then Myasnikov and Remeslennikov). What Kharlampovich and Myasnikov add is that the stages are hyperbolic (Theorem 8).

**S4. Status.** What it says about my reading is true: I went through all steps, found no mathematical error in the first reading, asked for small repairs, and have now read the repaired text. Two things are missing:
- The argument with `E(g)` in case (b) is also my suggestion. Add it to the list. For the three suggested points (free `Q`-group, first `l^2`-Betti number, `E(g)`) I am not an independent reader, and the Status should say so.
- The list of papers "cited from other sources" looks incomplete. Monod-Shalom, Mineyev-Monod-Shalom, Baumslag, Higman-Neumann-Neumann, Osin's and Lueck-Osin's papers on torsion groups are also cited. I did not read them. Unless the author did, they belong in the list. None of them is needed for the proof.

I cannot judge the sentences "An AI system wrote the proof" and "No human expert has read it".

## What I checked in this second reading

- **Universal property, (b).** Correct. In a torsion-free hyperbolic group `x^n = y^n` puts `x` and `y` in one cyclic group, so `x = y`; this includes roots of 1. Two roots in `G` lie in a common `A_i`, so `G` is a `Q`-group. A homomorphism `A_i -> H` into a `Q`-group extends over `h = r^n` in exactly one way, because `H` has exactly one root of the image of `h`. This gives existence and uniqueness on the union. Homomorphisms between groups with unique roots respect the action of `Q`, so this is the universal property in the form of Kharlampovich-Myasnikov, Definition 18. The enumeration does not matter.
- **First `l^2`-Betti number.** The value 1 is right for both towers (amalgam and HNN extension), and it is right for the union by the argument in S1. Positive first `l^2`-Betti number does put a group in `D_reg` (Minasyan-Osin).
- **`E(g)`.** Correct, and the citation is right. I counted the numbering in the TeX: "contained in a unique maximal elementary subgroup" is Lemma 6.5, and the description of `E(h)` by `g^{-1}h^n g = h^{+-n}` is Corollary 6.6; it contains every element that commutes with `h`. The remark before Lemma 6.4 says that acylindricity implies WPD for all loxodromic elements. A torsion-free virtually cyclic group that contains `g` is infinite cyclic. The gap E2 of my first report is closed.
- **"only finitely many roots"** (paragraph "The reason in short"). True in general, also with torsion: all roots of `g` lie in `E(g)`, and there each has an image among finitely many divisors, with finite fibres.
- **Credit for Theorem 1.** Now fair and correct, including the warning about degree 2.
- **Reference for Bestvina-Feighn.** Journal, volume and year are right, and Corollary 2 of Kharlampovich-Myasnikov is the statement needed.
- **Unchanged parts.** Steps 1 to 3 are as in the first reading, apart from the small changes asked for (R5, R6), which are right. Title, Theorem 2 and the remark "More generally" are correct.

## Not checked

The same papers as in the first report: Bestvina-Feighn, Hamenstaedt, Hull-Osin, Bestvina-Bromberg-Fujiwara, Monod-Shalom, Mineyev-Monod-Shalom. I made no new literature search.

# First reading, before the repairs

VERDICT: correct after small repairs

I found no mathematical error in Theorem 1, Lemma 2, Step 3 or Theorem 2. The two repairs below concern an unfilled placeholder and the scope of one citation.

## Errors (to be repaired)

**E1. `msh.md`, section "Status": placeholder.** The text reads "Proved here; STATUS_LINE". The status was never filled in. Repair: write the real status.

**E2. `msh-pf.md`, end of Step 4, case (b): the cited lemma is quoted too widely.** The proof takes any acylindrical action on a hyperbolic *space* and quotes Bowditch, *Tight geodesics*, Lemma 2.2. As far as I could see, that lemma is about acylindrical actions on hyperbolic *graphs* (search excerpts and memory; I could not open the paper). Either repair is enough:
- *One sentence.* By Osin, arXiv:1304.1246, Theorem 1.2 (AH_1), an acylindrically hyperbolic group has a non-elementary acylindrical action on a hyperbolic Cayley graph. Start from that action.
- *Without Bowditch.* In an acylindrical action every loxodromic `g` is WPD, so it lies in a unique maximal virtually cyclic subgroup `E(g)` (Dahmani-Guirardel-Osin; Theorem "Eg" in Osin's survey 1712.00814). Each `r_n` is loxodromic, and `E(r_n)` contains `g`, so `E(r_n) = E(g)`. As `G` is torsion-free, `E(g)` is infinite cyclic. A non-trivial element of `Z` does not have `n`-th roots in `Z` for all `n`. Contradiction.

## Smaller remarks

**R1. The group in (b) is a known group, not only one of a known family.** Each `A_i` is torsion-free hyperbolic, so roots in it are unique. Hence `G` has unique `n`-th roots for all `n`. Every homomorphism from `A_i` to a `Q`-group extends uniquely over `h = r^n`. So `G` is Baumslag's free `Q`-group of rank 2, whatever the enumeration. Then (b) says: the free `Q`-group of rank 2 is in `C_reg` and is not acylindrically hyperbolic. The tower itself is in print: O. Kharlampovich and A. Myasnikov, *Hyperbolic groups and free constructions*, arXiv:math/9605205, Theorem 8 (the `Q`-completion of a torsion-free hyperbolic group is the union of such a chain, and every stage is hyperbolic). It should be cited.

**R2. Credit for Theorem 1.**
- Too much: Bucher et al. (1305.2612) treat a *finite* graph of groups with *countable* vertex groups and *all* edge groups amenable. Theorem 1 allows any tree and needs only the edges at `v`. "Theorem 1 up to coboundaries is due to" should say this.
- Too little: "the same idea" is weak. The retraction to the star of a vertex, the sum over vertices and "at most one non-zero term" are the proof of their Theorem on the chain map `psi^n`, which is also an exact right inverse on the cochain level. New here are the dual modules and the elementary averaging that replaces their appeal to amenable spaces.
- Useful warning to add: they point out that in degree 2 their map does not send coboundaries to coboundaries in general. Theorem 1 is about cocycles and does not claim a map on classes. Lemma 2 does not need one.

**R3. Title of `msh.md`.** "loxodromic for any isometric action" should be "for any isometric action on a hyperbolic space", as in Theorem 2.

**R4. "The reason in one line"** explains only (b). In (a) the reason is that `g` and `g^2` are conjugate.

**R5. Step 3, `|c| <= 3`.** True, but in fact `|c| <= 1`. If the centre is `m`, only `x = m a^{-1}` can contribute, and only one of the three geodesics contains both neighbours of `m` on that path.

**R6. Step 3, small wording.** "We may take beta alternating" is not needed. It would help to say that the exponents are chosen once for all `n` (each choice depends only on the earlier ones).

**R7. Hyperbolicity in (b).** The criterion is right. Kharlampovich-Myasnikov, Corollary 2, credits it to Bestvina-Feighn: an amalgam of hyperbolic groups over virtually cyclic subgroups is hyperbolic if and only if the subgroup is conjugate separated in one factor. A reference with journal data would help.

**R8. `D_reg`.** The description in brackets is the form used by Minasyan-Osin. Thom defines the class by `dim QH^1(G, l^2 G) != 0`; the two agree by his Corollary on rank separation. No error.

**R9. A source worth adding.** D. Osin, arXiv:1501.03066 (v2, 2017), Section 3, says that no relation between `C_reg` and `D_reg` is known, and recalls Thom's alternative: a group in `D_reg` is in `C_reg` or has positive first `l^2`-Betti number. This supports the paragraph on finitely generated groups.

**R10. Optional.** By Mayer-Vietoris over the infinite cyclic edge groups, the groups of Theorem 2 have first `l^2`-Betti number 1, so they are also in `D_reg`. For (a), "not acylindrically hyperbolic" also follows from simplicity (Minasyan-Osin, Example on simple amalgams).

## What I checked, and how

**Theorem 1, by hand.**
- `m_s` is well defined because `m_e` is left invariant under `A_e`, and `m_{as} = a m_s`.
- Weak-* integrals commute with the action, because `G` acts by adjoints.
- Iterated integrals need not commute. Permuting the arguments permutes the orders, so the average over all orders is alternating. In `df`, the variable that does not occur can be integrated out at any place, and the induced order of the others is uniform. So `f` is a cocycle.
- `f_w` does not depend on `h`. The maps `p_w` are equivariant.
- At most one non-zero term, for every `n >= 2`: at `w` at most one index points towards `w'`, so at least `n >= 2` indices have the same value at `w'`. This includes the cases `g_j v = w` (value `g_j`) and `g_j v = w'` (this is the one exceptional index).
- `F` is a cocycle (finite sums), equals `c` on `A^{n+1}`, and has the same norm. Inversions of edges do no harm.

**Theorem 1, by computer** (`ref-msh/t1.py`, exact fractions). `G = SL_2(Z) = Z/6 *_{Z/2} Z/4` acting on `Q^2`, `n = 2`, a random alternating cocycle on `Z/6`. On 1500 random tuples: `dF = 0`, `F` equivariant and alternating, never more than one term with three different values; `F = c` on all of `A^3`. This tests the formula, not the norm (the module is not isometric), and not non-commuting means (edge groups are finite).

**Lemma 2.** The projection commutes with `A_0`; `V` is a dual module for each `A_i`; `P b` restricted to `A_0^n` is a bounded primitive of `c_0`; the edge stabilizers for amalgams and HNN extensions are as stated.

**Step 3.** Cancellation on the legs of the tripod, the passage from `beta` to the 1-cocycle `z`, the subtraction of a coboundary, the formula for `q(w_n) - z(w_n)` with its signs, the order of the choices, and the lower bound `n/2 - 1`. The formula for `q(w_n)` and the bound on `|c|` were also tested by computer (60000 random triples, largest norm 1).

**Theorem 2.** Enumeration, torsion-freeness, simplicity, `tau(g^2) = 2 tau(g)` and conjugacy in (a); maximal cyclic subgroups, malnormality, roots, and acylindrical hyperbolicity of non-cyclic finitely generated subgroups in (b); strict growth of the towers, so the groups are not finitely generated. The remark "More generally" is proved by the same argument. Osin's Theorem 1.1 is quoted with the right content (read in the paper).

**Context.** Belegradek's question is quoted exactly, it is in Section 8, and his definitions (countable groups; non-elementary acylindrical action on a hyperbolic space) are the ones used. So Theorem 2 answers it: no. The question and the quotation of Minasyan-Osin are exact. The statements on Osin and Lueck-Osin, on `D_reg`, and on Fournier-Facio agree with the sources, up to R1, R2 and R8.

**Already in print?** I found no earlier answer. The nearest routes do not give it at once:
- `C_reg` is invariant under measure equivalence, but I found no known group that is measure equivalent to a free group and not acylindrically hyperbolic.
- Fournier-Facio's result on `Q`-completions has trivial real coefficients only.
- The theorem of Bucher et al. has trivial real coefficients only. With dual modules it would give the result quickly, as the text itself says ("will not surprise experts").

## What I did not check

- Bowditch's paper itself (the download was refused), and the papers of Bestvina-Feighn, Hamenstaedt, Hull-Osin, Bestvina-Bromberg-Fujiwara, Monod-Shalom and Mineyev-Monod-Shalom. I relied on how the other sources quote them.
- All papers that cite Belegradek or Minasyan-Osin. My search was about a dozen web queries.
