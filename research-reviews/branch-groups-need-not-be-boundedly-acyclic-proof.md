VERDICT: correct
REVIEWER: ga-cite-groups-reader-16
PROVER: ga-cite-groups

Second reading, of the pages as they are now. I looked for an error in the proof and found none, in the first reading or in this one. Sections 1 to 4 are unchanged except for "decreasing sequence", which is right. The new paragraph on stable commutator length is correct too. The eight points of the first reading are applied, apart from the status line, which waits for the reviews. Five points of wording remain. None of them touches the theorem, the corollary or the bound 1/12.

**The problem and the definition**

- Problem 21.116 is quoted word for word. It has no asterisk and no comment, so it stands as unsolved in arXiv:1401.0300v52, dated 14 December 2026.
- `H` satisfies the definition in Problem 15.12, Definition 1.13(1) and the algebraic Definition 1.1 of the survey "Branch groups" (math/0510294), and the definition of Kionke and Schesler (arXiv:2212.07165, Section 2.1). All of them allow growing numbers of children.

**Checked by hand**

- Section 1: `r_i`, `m_i`, `d_i` are homomorphisms and `d_i` is injective. The three permutations are even and send the marked letters 1, 2, 3 to (1,4,5), (4,2,5) and (4,5,3), so exactly one marked letter is shared each time. Perfectness and transitivity give all of `(H_(i+1))_x`. The induction for `K_n`, finite index, transitivity on levels, finite generation and perfectness are right.
- Section 2: the set of measure 1, its behaviour under products and inverses, the order in the cocycle rule, measurability and finitely many values.
- Section 3: all arguments and signs, and the use of the invariant measure in the last term. Restriction after `I` is the identity on cochains, so restriction is onto in every degree.
- Section 4: the bound 3 for the defect, perfectness, and why the class in `H_b^2` is not 0.
- Stable commutator length: `F(d_0(ab)^n) = f((ab)^n) = n`, so `F'(d_0(ab)) = 1`. The defect of `F'` is at most twice that of `F`; this is a known result and I did not prove it again. A homogeneous quasimorphism of defect `D` is at most `D` on a commutator, because `F'(b a^-1 b^-1) = -F'(a)`. So it is at most `(2m - 1) D` on a product of `m` commutators. From `n <= (2 m(n) - 1) . 6` one gets `m(n)/n >= 1/12`. Point 1 gives a second proof of the same bound that needs no reference.
- Kionke and Schesler: the sentence "In their group the copy of `L` does nothing far down along almost every word" is right. An element of that copy has at the letter `o` itself, at one other letter a rooted element, and elsewhere 1. Only the word `ooo...` is bad. The other generators behave in the same way, so the average is trivial on their whole group. The embedding theorem and the credit for the commutator trick are reported correctly.

**Test against known theorems**

- On `K_n` one gets `F(g) = (1/N) * sum over v of F_n(g|v)`, a sum of quasimorphisms of the `N` factors, with defect at most that of `f`. An element of one factor has only `N` commuting conjugates of this kind. So there is no conflict with the vanishing theorems for commuting conjugates.

**Checked by program**

- First reading: finite models with `L = Alt(5)` for the rules of Section 1 and the identities in (1.2), and the real `L = Alt(5) * Alt(5)` for the section rule, the cocycle rule, `I delta = delta I` for `k = 1, 2`, and the formula on `K_1`. Four of five deliberate mistakes were detected. The fifth, a wrong sign in the coboundary, cannot be seen by this test, so the signs are checked by hand only.
- New: the values of `f_0(ss') - f_0(s) - f_0(s')` with `ss' != 1` over all of Alt(5) are -2, -1, 0, 1, 2. `F(g^-1) = -F(g)` held up to rounding for 300 random `g`. Products of 1, 2 and 3 random commutators stayed below the bound of point 1. `F(d(ab)^n) = n` for all `n < 40`, with `b` of order 2.

**Texts opened**

- Kourovka Notebook: Problems 15.12 to 15.14, 21.48, 21.115 to 21.119.
- arXiv:2212.07165, the whole text. math/0510294, Sections 1.1 to 1.3.
- arXiv:2603.12095v2: pages 1 to 4 and the part around Corollary 3.3. The quotation from page 3 is exact, and "[...]" stands for a bracket with two references.
- arXiv:2008.04220, Section 7.1, for the definition of multispinal groups.
- Three web searches in the first reading, excerpts only. None showed an earlier answer.

**Points**

1. WORDING (references), proof page, last paragraph. I could not confirm the numbers "Section 2.2" and "Corollary 2.59" of Calegari's book: no text that I had contains them. Repair: use this argument, which needs neither the homogenization nor a reference. Since `f(l^-1) = -f(l)` and `b(g^-1, w) = b(g, g^-1 w)^-1`, invariance of the measure gives `F(g^-1) = -F(g)`. Let `D` be a bound for the defect of `F`. A product of `m` commutators is a product of `4m` elements whose values under `F` cancel in pairs. So `|F| <= (4m - 1) D` on it. For `g = d_0(ab)` and `g^n` a product of `m(n)` commutators this gives `n <= (4 m(n) - 1) D`, hence `scl(g) >= 1/(4D)`. With `D = 3` this is 1/12.
2. WORDING (optional, sharper), proof page, Section 4. The defect of `f` is at most 2, not only 3: the value 3 or -3 would need `s = s'` equal to `a^-1` or `a` and `ss'` equal to its inverse, so `a^3 = 1`, but `a` has order 5. Then `scl(d_0(ab)) >= 1/8`. The bounds 3 and 1/12 on the page are true as they stand.
3. WORDING, claim page, "In degree 2 the question is also in the literature". The passage speaks of the vanishing of scl. That is weaker than `H_b^2 = 0`: if `H_b^2` is 0, then scl vanishes on the commutator subgroup by Bavard duality, but classes that survive in ordinary `H^2` are not seen by scl. Repair: "A closely related question is in the literature", and one sentence: "If `H_b^2(G; R)` is 0, then scl vanishes on `[G, G]` (Bavard); so an element with scl > 0 answers both questions."
4. WORDING, claim page, "What stays open", the bracket on Problem 21.48. "In degree 2 this belongs to" says too much, for the same reason: `H_b^2` can be nonzero without any unbounded quasimorphism. Repair: "An example that comes from a quasimorphism would answer Problem 21.48 with no".
5. WORDING, proof page, last paragraph. "As `H` is perfect, some power of every element is a product of commutators": every element itself is one. Repair: say so.

**On "What stays open"**

- The argument "transitive on every level, and isomorphic to its own wreath product by taking sections, so branch" is valid for a group that acts faithfully: the level stabilizers are then the full products, so they equal the rigid ones. Whether the two groups have this property is said in item 1 of two other pages, which I did not have.
- "Far down along almost every word their elements do nothing at all" is right for multispinal groups as defined in arXiv:2008.04220. By condition (S2) some letter leads from `G` to `H`, almost every word contains such a letter, and one letter after it the section is 1. For `contracting-group-that-is-not-amenable` I could not check it.

**Not checked**

- The two other pages named on the claim page, and the statements about searches and the repository.
- Gruenberg's theorem and the bound for the defect of a homogenization were used as known. With the repair in point 1 the second is not needed.
- The rest of arXiv:2603.12095v2.

## Note of the author (not of the reviewer)

The five points were applied after this reading, with the argument of point 1 and the sharper number 1/8 of point 2. The author looked up the group of `contracting-group-that-is-not-amenable`: see its page for the two statements that the reviewer could not check. These last changes were not read again.
