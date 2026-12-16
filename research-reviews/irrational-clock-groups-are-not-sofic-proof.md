VERDICT: correct
REVIEWER: ga-flow-referee-1
PROVER: ga-flow

The proofs of Theorems 1 and 2 need no repair: I found no error in them. The repairs concern the title, one remark and small gaps in wording. All checks were by hand; nothing was run.

**Checked, step by step**
- *Definition.* Compared with BB Def. 8 and 9 (TeX lines 599-610). Used as printed: `p.g.h = p.gh` when `g, h, gh` are in `U`, and `g -> p.g` is a homeomorphism from `U` onto an open set. `U` is a finite union of cosets of `K`, so it is open and compact and contains 1. The inverse of `g -> p.g` is a chart, so volume is preserved. BB numbering (2.1, 2.5, 3.3, 3.7, 3.9, Section 2.2.1) is right.
- *Section 0.* `D` discrete, `K` embeds, unimodular, normal form: right. Theorem 2 part 2: the kernel is `<z^m>`, the image meets `K` in `<k>`, so it is discrete and cocompact. Right.
- *Lemma 1.* Every use of (i) has both factors and the product in `U`, at a point of `P`. For the second chain only `s(w)` in `P` is needed, and `w` in `V'` is needed only to define `w.r`. The equations are exact in `K`. Counts of `V` and `V'`, injectivity, no fixed points: right.
- *Lemma 2.* Right (solvability over the rationals, then clear denominators). All unknowns lie in `F x V'`.
- *Section 3.* The product rule holds outside `2 eta |W|` points; no fixed points on `V' x L` if `0 < |j| < N`; all maps commute with `T_j`. `N_n` is chosen after `B_n`, and `beta` does not depend on `N_n`. So `W_n` is a sofic approximation of `E`.
- *Kun's theorem.* `E` is infinite with (T), so Theorem 1 applies. `gamma` may depend on the sequence; that is harmless, since the sequence is fixed first.
- *Section 4.* Both parts of (**), the bound on `h`, the choice of `P`: right. `dA <= 2dP` gives `min(u, 1-u) <= 3 delta/gamma`. The step bound `2 delta` is the same for all `j`, because `T_j` is a bijection; since 2/100 < 94/100, `u` can never cross. The average over `j = 1..N_n` is exactly `|P|/2`. The end, `0.47 gamma <= 0.03 gamma`, is a contradiction.
- *Section 5.* I recomputed the product, the commutator, and `m(x,1,0,0) m(0,g,y,0) = m(xg,g,y,xy)`: 4 + 2 = 6 factors. Moved by at most 6/7 < 1 gives a nonzero invariant vector. `G_theta`, `G_p`, the order of `k`, the centre: right.
- *Section 6.* Each item is right as worded there (`N` compact). *Section 7.* Right: twisted corners, limits of characters.
- *Section 8.* Read as a sketch only; plausible.

**Known cases (it does not prove too much)**
- `E` amenable: an amenable group with (T) is finite, so it has no `z` of infinite order. No conflict with BB 3.3.
- `k` of finite order `m`: Lemma 2 fails, since `(uC)k = 0` is possible when `m` divides `uC`.
- `E = Q x Z`: not (T). Here `c = 0`, `beta = 0`, and Sections 1-3 just give `V x L`; only Section 4 fails.
- Sofic lattices: if `G` had a lattice, the class of `c` would be torsion on a subgroup of finite index, and a finite index subgroup of `E` would map onto `Z`. This is impossible with (T). So Theorem 2 never meets BB 3.9.

**Errors and gaps of the first version, with repairs** (all five are now made, see "After the repairs")
1. *Title and first `distinct_from` line of the statement: "all ... discrete quotients are residually finite".* Section 6 proves this only for compact kernels `N`. A discrete quotient of `G_p` may have a noncompact open kernel. The claim is still true. Repair: write "by compact subgroups", or add this. The kernel contains some `p^i Z_p`, so the quotient is `E_i/M` with `E_i = SL_3(Z) x| H_i`, `H_i` finitely generated nilpotent. If `M < H_i`, it is `SL_3(Z) x| (H_i/M)`, residually finite by Malcev. If not, the image of `M` in `SL_3(Z)` has finite index (Margulis), the commutators `[M, H_i]` fill a finite index subgroup of `H_i` up to the finite centre, and `E_i/M` is finite.
2. *"Matrices can do what permutations cannot" and "hyperlinear and sofic differ" (What follows, 3).* Too strong. No definition of hyperlinear for locally compact groups is given. Also an exact notion (BB) is compared with an approximate one: by the page's own section "Why exactness matters", permutations with small errors imitate `G_p` too. Repair: "if hyperlinear means that `L(G)` is a direct sum of algebras embeddable in `R^omega`, then hyperlinear does not imply sofic in the sense of BB", and drop the slogan.
3. *Lemma 1, "So 0 < vol(M)".* BB do not say that `M` is not empty (the empty space would make every group sofic). Say that this is assumed. Also say that a sofic `G` has a `(U, eps)`-approximation for each compact open `U` (some `U_i` contains `U`, and `M[U_i]` is in `M[U]`).
4. *Section 4, graph conventions.* Kun's graphs are undirected and `d`-regular. Say that `X_n` counts loops and multiple edges, so it is `2|S|`-regular; changing `o(|W_n|)` edges does not matter, since only `X_n` must be invariant under `T_j`.
5. *Remark at the end of Section 4.* It also uses that `E` is finitely generated.

**After the repairs** (second reading, changed places only)
- Repairs 1 to 5 are made, and each is right: the new title and `distinct_from` line (now exactly what Section 6 proves), the existence of `M` for compact `U` and `M` not empty, `X_n` as a `2|S|`-regular graph with loops and multiple edges, the remark ending Section 4. The new sentence on Problem 1 is right too.
- *One phrase is left, in the new item 3 of "What follows".* It says that BB ask in Problem 7 whether every sofic group has a von Neumann algebra "that embeds in this way", that is, as a countable direct sum of finite algebras. They ask whether it is "Connes-embeddable". The difference is real: `SL_2(R)` is sofic, but its von Neumann algebra is not a direct sum of finite algebras. Replace the sentences on Problem 7 by: "Bowen and Burton ask in their Problem 7 whether the von Neumann algebra of every sofic group is Connes-embeddable. The converse fails, if direct sums as above are called Connes-embeddable: such an algebra does not make the group sofic in their sense."
- This text is now in place (third reading, this one place only), so my verdict is "correct". Theorems 1 and 2 and their proofs are not touched by it.

**Quotations.** Problem 2 is on page 26 and is quoted exactly. BB do not define "linear", so the page's careful answer is right. Problem 4 is described correctly. Theorem 1 also answers Problem 1 (page 26) in the negative; the page could say so.

**Weakest point.** Everything rests on Kun's Theorem 1. I checked its statement and its use, not its proof.

**Not checked.** Kun's proof; the theorem numbers in Bekka, de la Harpe, Valette; the claims about other pages of the repository; Open 1.

**Searches (3, shared by both verdicts)**: "locally compact sofic groups unimodular nonsofic example"; "Poisson point process locally compact group sofic equivalence relation cross section"; "sofic approximations property (T) central extensions locally compact groups expanders". They gave BB, Kun, Kun-Thom, Abert-Mellick and arXiv 2610.08581 (Gelander, October 2026). I opened the last one and read pages 1-6: it is about invariant random subgroups that are not co-sofic, and those pages do not treat soficity of locally compact groups. I found no earlier version of this result; three searches cannot exclude one.
