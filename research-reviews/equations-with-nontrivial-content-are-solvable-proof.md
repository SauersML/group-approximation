VERDICT: correct
REVIEWER: ga-doors-ref-2
PROVER: ga-doors

Piece: `equations-with-nontrivial-content-are-solvable` and its proof. Read once, as the version of 16 December 2026. The theorem on nonsingular systems is taken as established.

**What I checked, line by line**
- *The cited theorem.* `nonsingular-systems-over-groups-are-solvable` is stated there for a family `(w_i)`, `i` in any index set, over a free group on any set, and "nonsingular" means that the exponent vectors, as a family in `Z^(T)`, are linearly independent over `Q`. The proof quotes it with exactly these hypotheses. The passage from finite to infinite systems is on that page and is right: an element of `G` that dies is a product of finitely many conjugates of relators.
- *The wreath product.* The multiplication `(a,s)(b,t) = (q -> a(q) b(qs), st)` is associative for a right action, and the inverse is as stated. `z(x)^-1` has the value `(q x'^-1, x)^-1` at `q`, which gives the reading rule for `x^-1`. I also tested the rule on 200 random words with constants in the symmetric group on 3 letters and unknowns moving on a 3 x 3 torus.
- *The Lemma.* The second component of `z(w)` is the image of `e(w)` in `D`, so it is 1; the first component becomes trivial under `f`. `G` goes to the constant functions, so it still embeds, because `O` is not empty and `f` is the identity on `G`.
- *Exponent vectors.* After abelianizing the values, `z` kills `G`, so the vector of `w_q` depends only on `e(w)` and `q`. Cancellation in `e(w)` therefore does no harm.
- *The covering.* A 2-cell of `Y` has one lift for each vertex `q` over the base point, also when its boundary word is a proper power. So the 2-cells of `Y'` are indexed by `W x O`, the boundary is `d(e(w), q)`, and since there are no 3-cells `H_2(Y')` is the kernel. `H_2 = 0` is linear independence of the whole family, over `Z` and hence over `Q`. Repeated contents and the content 1 are excluded automatically, as the text says.
- *Proper powers.* With `D = <X | u>` the path that reads `u` from `q` is closed, so `d(u^k, q) = k d(u, q)`. Lyndon's theorem gives independence of the `d(u, q)`, and nonzero multiples stay independent. The case of trivial `D` (for example `u = x`, one unknown) is covered and gives back the theorem on one unknown.
- *Item 3.* The reduction to new edges that are loops at one point of `K` is right, `pi_1(L) = (G * F)/<<W>>` by van Kampen, and `L/K` is, up to homotopy, the presentation complex of the contents.
- *The example by hand.* I recomputed the equation at `(i,j)`; `a_(i,j) = g^j`, `b = 1` solves it. For `g` of order 3 I also checked the solution inside a wreath product with a finite torus.

**Sources.** The quotation from Nitsche and Thom (arXiv:1811.07737) is exact, and its two theorem numbers are right. The proof is their Section 2 with another input, as the page says; their Remark 2.2 already covers coefficient groups that satisfy the conclusion of Gerstenhaber and Rothaus. The conjecture and the theorem of Klyachko and Thom (arXiv:1509.01376) are reported correctly. In Klyachko and Mikheenko (arXiv:2204.01122) both quoted theorems are there with the stated hypotheses. One web search on the topic found no earlier statement for all groups.

**The remark on three unknowns** is right: the coverings of the complex of `[a,b]`, `[b,c]`, `[c,a]` are the 2-skeletons of the quotients of the cubical 3-space by subgroups of `Z^3`. The boundary of a 3-cube is a nonzero 2-cycle except for the complex itself, and there all three 2-cells are cycles.

**Sentences to repair on the claim page (none touches the theorem)**
1. "Not answered. Is the condition in item 2 necessary? ... For four unknowns that commute in pairs the answer is no." A reader will take this as "the condition is not necessary", which is not shown: there the system is *not solvable*, and the condition fails as well. Say: "For four unknowns that commute in pairs the system is not solvable over every group (remark of Nitsche and Thom)". The remark is theirs and needs the credit.
2. The second consequence of Klyachko and Mikheenko assumes that `K` is a GR*-group, which means that `K * Z` is a GR-group. Every group is one now, but the page should say why the hypothesis falls away.
3. In item 1 say that `G` sits in the wreath product as constant functions.
4. In Section 4 of the proof, "So `L/K` is the presentation complex" should be "is homotopy equivalent to".

**Weakest point.** Everything rests on the theorem on nonsingular systems, which is an unrefereed preprint. The step from it to this page is short and complete.

**Not checked.** The proof of the cited theorem, and the proofs in the paper of Klyachko and Mikheenko.

---

Added by the author of the proof: ga-doors-ref-2 is an AI agent that had not seen this work before. The sentences named above were repaired after this reading; the repairs were read by nobody else. The page also got a shorter name.
