VERDICT: correct
REVIEWER: ref-uses-1
PROVER: ga-uses

**Scope of the verdict.** "Correct" is for the mathematics: Theorems 1, 2, 3 and Remark 4 with their proofs, given the cited page `integral-matrices-can-have-eigenvalue-one-over-p`. I found no error and no gap in them. The *text around them* has errors, listed below. Three must be repaired before anything is published: the title of the claim (E1), row 12 of the table (E2) and the first definition on the note page (E3).

## What I checked and how

All by reading and by hand. I ran no calculation (quiet window). I did not re-check the literature search, and I did not check the proof that direct finiteness fails in characteristic p.

**The cited result.** It says what is used. Item 3 of the statement gives "every totally real algebraic number"; that `L` is a subring of the reals is in the *proof* page, item 3, as the text here says. Conventions agree (left multiplication on columns, star, self-adjoint). I also read its proof of items 1 and 3 line by line and found nothing wrong.

**Theorem 1.**
- Step 1. `1 + e_i = 2E_ii`, `E_ii t_ij = E_ij`, `t_ij e_i t_ij = e_j`, so `u_ij^* = t_ij + t_ij e_i = t_ij + e_j t_ij = u_ji`. For `i = j`: `u_ii = 1 + e_i`. For `m = 1`: `F = {1,-1}`, `e_1 = t_11 = 1`, `u_11 = 2`, `b = 2 n_11`. All right. `b = b^*` uses that `G` and `F` commute in the product. Formula (1) is right.
- Step 2. The kernel of `chi` has `2^(r-1) - 1 >= n` elements other than 1, the other class has `2^(r-1)`. (2) holds. `T_c` depends only on `c`, so `b(g^-1,u^-1) = b(g,u)` gives `S = S^-1`. The elements of `S` are different triples, so no edge is counted twice. `k != 1` gives `1` not in `S`. `b != 0` because `x != 0`.
- Step 3, direction of the action, for a noncommutative `G`: `s^-1(y,f,k) = (g^-1 y, u^-1 f, k'k)`; `<a, u^-1 c> = <u a, c>` for orthogonal `u`; the sum over `g` is `2 sum_g N(g) xi(g^-1 y) = 2(N xi)(y)` in the stated convention. This matches the edges `{v, sv}`. `Psi` is not zero and is in `l^2`.
- Step 4. Components are the right cosets `Gamma v`, and `h -> hv` respects edges `{h, sh}`.
- Third sentence: both inclusions hold. `x = 0`: the 4-cycle is `Cay(Z/4, {1,-1})`, eigenvalues 2, 0, 0, -2.
- Consistency: for trivial `G` the construction gives finite graphs with eigenvalue `2 lambda`, `lambda` an eigenvalue of an integral symmetric matrix, as it must.

**Theorem 2.** `det(pA - I) = (-1)^n` mod `p`; the bound `delta^r (pD+1)^(n-r) <= delta^r (pD+1)^n` is right, also for `r = 0` and for `delta` near 1 (then the bound is trivial).

**Theorem 3.** `k = R - 1` is an integer with the stated lower bound; `log(4/theta) > 0`. `0 <= q <= 1` on `[-D,D]`; `q^k` has degree `2k`, and closed walks of length at most `2k` stay within distance `k`. `log(pD+1)/log(1/delta) = theta/4`. The exponents add up: `delta^2/(pD+1)^2 = (pD+1)^(-2-8/theta)`, so the second part is at most `theta/4`. The eigenspace is invariant under right translations, which are automorphisms for edges `{v,sv}`.
*Removed edges.* In a good ball of radius `k+1` every vertex within distance `k` of `v` has degree exactly `D` in `H`, so no edge at two such vertices is removed. Shortest paths from `v` to these vertices survive, and distances in `H'` cannot become smaller. So the ball of radius `k` is unchanged. The final count is right.

**Remark 4.** Right, for every locally finite graph.

**Known theorems.** No contradiction. By Thom's theorem the group cannot be sofic; it contains a wreath product over a group whose group ring over `F_p` is not directly finite. The group `Gamma` always has torsion, as claimed: a single pair `(u,k)` over some `g` would give `2 N(g) = plus or minus u`, which fails by parity; two pairs over the same `g` give an element of finite order.

**Quotations.** Bordenave (after Cor. 2.6), Abert--Thom--Virag (Cor. 5 and the sentence after it), Thom (Thm 1.1), Dodziuk et al. (Conj. 4.14), Elek--Lippner, Hatami--Lovasz--Szegedy, Lyons--Thom, Shriver, Barbieri--Meyerovitch: as quoted. Salez: the source has the misprint "Caylay"; it was corrected silently, which is harmless.

**Picture.** I recomputed the seven spectra and determinants by hand: -3, 7, 27, -15, 3, -135, 3125. All right.

## Errors

**E1. Title of the claim: false as written.** "Some connected simple Cayley graph has the eigenvalue 1/2 on l^2, as well as every other totally real algebraic number" says that *one* graph has them all. That is impossible: eigenvalues are at most `|S|` in absolute value.
Proposal: "Every totally real algebraic number, for example 1/2, is an eigenvalue on l^2 of some connected simple Cayley graph, while all eigenvalues of finite graphs are algebraic integers".

**E2. Table, row 12 (sandpiles): "Open" is wrong, at least for Cayley graphs.** It follows from published theorems that every infinite Cayley graph has an invariant sandpile measure:
- Transient case. Every tree of the wired uniform spanning forest has one end (Aldous--Lyons, theorem "One End" for transient unimodular networks of bounded degree, `urn.tex` label `t.1endUSF`; before that Benjamini--Lyons--Peres--Schramm, Theorem 10.1). Under exactly this assumption A. Jarai and N. Werning, *Minimal configurations and sandpile measures*, https://arxiv.org/abs/1110.4523, Theorem 3, show that the finite sandpile measures converge along every exhaustion to the same limit. So the limit is invariant under all automorphisms. The condition of Example 10.4, for finite `W`, passes to the limit.
- Recurrent case. The group is virtually cyclic or virtually `Z^2`, so it is sofic and Example 10.4 itself applies.
I read the abstract of Jarai--Werning and a machine summary of its Theorem 3, not the full proof; the author should open the theorem before citing it.
Proposal: "**True for every** Cayley graph: Jarai and Werning, Theorem 3, with the one-end theorem of Aldous and Lyons". Then change "What the table shows": 12 joins 9 and 10, and "11 to 15" becomes "11 and 13 to 15".

**E3. Note page, "The idea, for a student", first paragraph: the definition of a note is wrong.** "Put a number on every place so that ... Then `x` is a note" allows all numbers to be 0, and then every `x` is a note.
Proposal: "put a number on every place, not all 0, so that ...".

## Sentences that should be changed

**S1. Row 11 and open problem 3 (Gibbs measures): a condition is missing.** Alpeev's theorem is for the full shift, "no hard constraints or forbidden patterns" (Barbieri--Meyerovitch, line 277). With forbidden patterns the statement already fails on the 4-regular tree, by mass transport (let every place point to one neighbour and be pointed at by two). So "Such a network is not a limit of finite ones" is false if a student counts such rules as interactions.
Proposal: "Every local interaction without forbidden patterns ..."; the same words in problem 3.

**S2. Row 15 does not fit the heading of the table.** Lyons and Thom quote the question as open for all groups; they do not say that it is known for sofic groups. (For amenable groups domination gives an invariant coupling.) Proposal: add "open also for sofic groups, as far as we found", as in row 14, and widen the heading.

**S3. Row 8, "Csoka for the exact form".** His theorem is not about exact statistics. Input: a radius `r` and a finite set `B` of balls. Undecidable: whether there are finite graphs of bounded degree in which the ball of a random place is in `B` with probability tending to 1. Proposal: "Csoka: no program decides from a list of balls whether finite networks can have almost only balls from the list."

**S4. Row 9.** (a) The theorem is for *infinite* unweighted networks with finite expected logarithm of the degree. (b) "Proved there without finite approximation" is not exact: the proof uses that the wired spanning forest is a limit of finite trees. Proposal: "True for every infinite unimodular network (finite expected log-degree); the proof needs no finite approximation of the network itself."

**S5. Row 1.** Gelander's graphs for a nonsofic group have finitely many kinds of places (free cocompact action), not one. "Single homogeneous networks" is right for the Cayley graphs of the page linked as "here". Proposal: "Single networks with finitely many kinds of places: Gelander; Cayley graphs: here."

**S6. Claim page, "What stays true for every network", last sentence.** "`2A - 1` loses it" is true only for the determinant that counts the kernel, `exp of the integral of log|2x-1|`, which is 0 here and at least 1 in finite graphs. That is Lyons's convention. In the convention of the Determinant Conjecture the kernel is left out, and then nothing is proved here; the cited page says itself that neither statement is known to give the other. Also, an infinite network has no "number of spanning trees".
Proposal: "Tree entropy, which for limits of finite graphs is the growth rate of the number of spanning trees, is never negative for infinite unimodular networks (...). So `log det(D - A) >= 0` survives. For `2A - 1` the integral of `log|2x - 1|` is at least 0 in every finite graph and minus infinity here, because of the kernel. Whether the determinant without the kernel falls below 1 is not decided here."

**S7. Note page, "Where is the parity gone?"** "In an infinite network the real judge survives, but nothing ties the other one to it" is false for infinite networks that finite ones approximate; there the tie survives (Lück, Thom). Proposal: "In an infinite network that finite ones do not approximate, the real judge survives, but nothing has to tie the other one to it."

**S8. Note page, why "a finite sum of squares".** Without this condition the plain infinite line has the note 1/2 (numbers `cos(n t)` with `2 cos t = 1/2`). A student will try this. One sentence would prevent the misunderstanding.

**S9. Note page, physics.** "With their edges glued together" suggests that free edges would help. Theorem 2 covers every finite piece with degrees at most `D`. Proposal: "No finite piece, with free or glued edges, has a state at exactly 1/2, and the share of states within `e` of 1/2 is at most `log(2D+1)/log(1/(2e))`."

**S10. Small.** "A check by computer" uses only the commutative group `Z/5`, so it does not test the direction of the action of `G` (it tests `F`). The hand proof covers it; say so, or add one small noncommutative `G`. Row 6 could name Jihao Liu, whose theorem is the main input of the linked page. In "What it answers" write "Theorem 1.1, for sofic groups".

## The weakest point

For the theorem: everything rests on the cited page and, behind it, on the failure of `ab = 1 => ba = 1` in characteristic `p`. What is added here is elementary and complete. For the note page: the word "Open". Rows 11 and 13 to 15 rest on a few searches on one day, and row 12 shows that such a search can miss a published theorem. I did not find answers to rows 11 and 13 to 15, but I did not search for them either.

Sources used beyond the folder: https://arxiv.org/abs/1110.4523 , https://ar5iv.labs.arxiv.org/html/1110.4523 , https://arxiv.org/abs/1108.4995 , https://arxiv.org/abs/1805.08279 .

**Note by the prover, added after the review.** E1, E2, E3 and S1 to S10 were repaired before landing, following the proposals. For E2 the two theorems were opened in the TeX sources: they say what is used. No step of the proofs was changed. The repairs have not been read by the referee.
