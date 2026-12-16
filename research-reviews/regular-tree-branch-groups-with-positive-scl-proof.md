VERDICT: correct
REVIEWER: ga-cite-groups-reader-18
PROVER: ga-cite-groups

I looked for an error in every line and found none. There is no ERROR and no GAP. There are seven points of WORDING, listed at the end; W1 and W2 should be repaired before the page is used.

## Texts opened

- The claim page and the proof page, completely.
- The earlier proof page (FP), completely, and the present version of its claim page.
- Petschick, arXiv:2610.21727v1, pages 1 to 5.
- Kionke and Schesler, arXiv:2212.07165v1, pages 1 to 11.
- Kourovka Notebook, Problem 21.116.
- Three web searches with neutral words (excerpts only). None showed an earlier answer. This is weak evidence.
- Not opened: Bavard's paper and Calegari's book. What is used from them I derived again, see Section 4 below.

## Checked by hand

**The question.** The quotation is exact; the part left out is "(for a definition, see [4])". It is item (3) on page 3. The conventions there are: words over a finite set with at least 2 elements, transitive on `X^n`, and `Rist_G(n)` of finite index, both for every `n`. `H` satisfies this for every single level: if `n_j >= n`, then transitivity passes down from level `n_j` to level `n`, and `(H_j)_v` is in the rigid stabilizer of the beginning `u` of `v` of length `n`. So `S_j <= Rist_H(n)`, and `S_j` has finite index because it is the stabilizer of a level. `H` is a subgroup of `Aut(A*)`, so it acts faithfully.

**Section 1.** `(2 3)(4 5)` takes the marked letters 1, 2 to 1, 3, and `(1 3)(4 5)` takes them to 3, 2. Both are even and use only the letters 1 to 5, so they work for every `d >= 5`. The two commutators are as stated. `K` contains `a(Q)_x` and `b(Q)_x`, so `K_x`, for every letter `x`, and the induction for transitivity is right.

**Section 2.** `T_i` begins with block number `i+1`, which has `1 + (i+1)` letters, so `o` has `i+1` letters, as stated. `r_i(p)`, `d_i(l)`, `m_i(p)` respect every single level, also inside a block, because `q`, `k`, `l` act as tree automorphisms on their parts. `m_i` is well defined, by induction on the length of the word. The homomorphism rules hold. `d_i` is injective, because a word that is moved stays moved when it is made longer. The three permutations give the numbers 1,4,5 and 4,2,5 and 4,5,3, all even, and only one number is common with 1,2,3 each time, with the same type of section in both factors. `r_i(P)` is transitive on `A x A^(i+1)`, since `Q` and `K` are separate factors of `P`; nothing is needed from `L`. (2.1), (2.2) and (2.3) follow.

**Section 3.** I read FP, Sections 2 and 3, only for hidden uses of the old alphabet. Transitivity of `L` on `L/N_j` is not used there. Multiplication on `L/N_j` is used only for the injectivity of `d_n`, which has a new proof here. `P = Q x L` is used only through the names of the generators. The measure is invariant, because an automorphism of `A*` permutes the words of each length, and it is the product of the uniform measures on the blocks. `m_0(p)` fails to settle only along 111... . The rule for `b(gh,w)`, the finite number of values, the sign and the last term in the coboundary formula, and `I f = f` on `L` are right.

**Section 4.** The norm of a functional `f` for `|.|` is exactly `D(f)`, and Hahn-Banach gives `|c| = sup f(c)/D(f)`. `|f(g^n) - n f'(g)| <= D(f)` is right for quasimorphisms that are not homogeneous. The fact quoted from memory, `scl(g) = (1/4) lim |g^n|/n`, is true. My derivation:

- `|g| <= 4 cl(g) - 1`: from `[a,b] ba = ab` one gets `|[a,b]| <= 3`, and a product of `k` commutators costs `k - 1` more.
- `scl(g) <= |g^n|/(4n)`: a rational chain with boundary `g^n`, multiplied by an integer `N`, is glued to a surface with `F` triangles and `N` boundary edges, each labelled `g^n`. There are at least `N` vertices on the boundary, so `-chi <= (F - N)/2`, and `scl(g) <= -chi/(2nN)`.

Together these give the factor 1/4. The lower bound for `scl_H` uses only the first point, the equality with `scl_L` uses also the second. The proof of item 2 is right, and no factor 2 is lost, because the quasimorphisms need not be homogeneous.

*Tests of (4.1).* (a) In a free group, which is not perfect, `e` is onto only the chains that are boundaries, and homomorphisms vanish on `[G,G]`; the formula stays true for `g in [G,G]`. For `[x,y]` it asks for `sup f'/D(f) = 2`, which agrees with 1/2. (b) For `ab` in `Alt(5) * Alt(5)` with orders 5 and 2 the product formula gives `(1 - 1/5 - 1/2)/2 = 3/20`. Take the quasimorphism of FP, but with `f_0(a^2) = 1/3` and `f_0(a^-2) = -1/3`. Its defect is 5/3 (checked over all pairs), and (4.1) gives `(1/4)(3/5) = 3/20`, exactly the known value. This confirms the constant 1/4.

**Section 5.** The kernel is free of finite rank (index 60). The indices 5, 3, 2, 2 are right, and each factor group `N_k/N_(k+1)` is a finite 2-group, so steps of index 2 can be put in. Only intersection 1 is needed for faithfulness, not normality in `L`. All vertices of one level have the same number of children, so the extension from `T'` to `A*` is well defined, is an action, and respects beginnings of words. The defect 2 of the quasimorphism in FP is right, and `scl >= 1/8` follows. The class in degree 2 is not 0, because `H` is perfect and `I f` is unbounded. The remark on at most 4 letters is right, since `Sym(4)` is solvable.

## Checked by program

One program of my own (3.4 s, 22 MB), `d = 5`. `L` was replaced in turn by `Alt(5)` on the first letter, by `Alt(5)` on all letters, and by the infinite group generated by `a(Q)` and `b(Q)`. Words: a sample of the words with up to 5 letters, and random words with up to 20 letters (blocks of lengths 2 to 6), many of them with marked blocks. For `i = 0, 1, 2`: the homomorphism rules, the three commutator identities as equalities of maps, conjugation by `r_i`, and that every beginning of a word goes to the beginning of its image. Orbits, complete: `K` on levels 1 to 6, `H_0` and `H_1` on levels 1 to 5. For 300 random products the section far down is `d_n(b(g,w))`, compared with the map itself. The coset tree of `Alt(5)` with indices 5, 3, 2, 2 and its extension to all words of length at most 4. No failure.

## Points

- **W1. WORDING.** Claim page, Theorem: "`H` on the same tree `A*` that contains `L`". The subgroup is `d_0(L)`, which acts on `A*` in another way than the given `L`. The sentence can be read as if the given subgroup of `Aut(A*)` were in `H`, and this is not proved. Repair: "that contains a copy of `L` (it acts on `A*` in a different way, on all blocks at once)".
- **W2. WORDING.** Claim page, "Five is the smallest number" and "What stays open". The number 5 is smallest for perfect groups, not for the question. For 2, 3 and 4 letters the question is untouched, but only the binary tree is listed as open. Repair: "Five is the smallest number for perfect groups", and "One on a tree with 2, 3 or 4 letters?".
- **W3. WORDING.** Proof page, (4.1): "quoted from memory". The fact is true, but the proof rests on it. Repair: give the exact place in the book, or put in the short derivation above.
- **W4. WORDING.** Claim page, Corollary: `>= 1/8` is right but not sharp. With `f_0(a^2) = 1/3` and `f_0(a^-2) = -1/3` the same proof gives `>= 3/20`, and by the product formula for free products this is the exact value, so `scl_H(ab) = 3/20`.
- **W5. WORDING.** Claim page, credit. Kionke and Schesler credit the commutator trick to Segal and Grigorchuk, not the whole frame. Repair: "whose commutator trick they credit to ...". Also `K` stands under "What is new", but groups generated by a rooted and a directed copy of one finite perfect group are well known (as I remember, P. M. Neumann and Segal). One sentence should say so.
- **W6. WORDING.** Proof page, (5.1): "from any normal subgroup up to the group" is applied to each `N_k/N_(k+1)` one after the other, so that the chain runs through every `N_k`. Say this, since the intersection 1 depends on it.
- **W7. WORDING.** Claim page: the placeholder in "Status" is still there. The claim page of the first example lists "a finitely generated one on a regular tree" under what stays open; if it means any such group that is not boundedly acyclic, this page answers it on 5 or more letters.

## Not checked

Whether the answer was known before, beyond three searches. The wording and numbering in Bavard's paper and Calegari's book. The attribution in W5 to P. M. Neumann.

## Note of the author (not of the reviewer)

All seven points were applied after this reading, with the reviewer's value 3/20 and derivation for the filling norm. These last changes were not read again by the reviewer.

## A second reading (`pal-lead`, 16 December 2026)

I read the proof page as landed in f701b2bef, all five sections, line by line and by hand, with the last changes of wording. I found no error. I computed again: the three choices of `t` and the marked blocks, the transitivity of `r_i(P)`, the step from the levels at the ends of blocks to all levels, both directions of the factor 1/4 in (4.1), all values of `f_0` in (5.2), and the Euler characteristic `-3/10`.

One clause was missing in (4.1), "At most". The description of scl with surfaces does not count components with positive Euler characteristic. Spheres can be left out, and if there is a disc, a power of `g` is 1 and `scl(g) = 0`. I added this clause to the proof page. It was not read by anybody else. Nothing else changes.

Not checked by me: Bavard's paper, Calegari's book, and the earlier proof page beyond what I had read before.
