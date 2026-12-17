VERDICT: correct
REVIEWER: deep-dynamics-reader-three
PROVER: deep-dynamics

*The repairs R1 to R3 and the wording points are made in the version on main.*

# Review: for which linear and elementary amenable groups does mixing imply mixing of all orders?

Read, completely:

- `linear-groups-for-which-mixing-gives-all-orders-proof.md`, sha256 `203d0129c5c85e43f581b9e253c04fdbc2503c2731fb4052b647ed065a0bd00c`
- `linear-groups-for-which-mixing-gives-all-orders.md`, sha256 `e84e22e199023aeb5d3b74cae0ff6e522e74fcc10ab0e5b5137dff384ebaf8e3`

The theorem on abelian groups, which I refereed earlier today, is used as given. I have not looked at any other review of these two pages.

## Verdict

**Correct after three small named repairs. No step fails, and none of the repairs changes a statement of Theorem 1 or Theorem 2.**

- **R1.** Section 2 needs *Shunkov's second paper of 1970*. The theorem of Kegel and Wehrfritz of 1970 is weaker and doesn't suffice.
- **R2.** `A ≠ 0` is missing in the definition of the affine groups, on both pages.
- **R3.** The converse in Theorem 1 is stated for *subgroups* of `Q ⊕ Z(p_1^∞) ⊕ ...`, and proved only for groups `D ⊕ B`. One sentence closes this.

The claim page says what is proved and no more, apart from R2 and some wording (below).

## Lemma 1

**(a) is right.** After the first replacement `c` is central in `⟨x, y⟩` modulo `D`, so `[x^i, y] = c^i`. The formula `[x^i, y] = Σ_(s<i) χ^s d` is right for `[x, y] = xyx^(-1)y^(-1)`. The sum over `oN` terms is `N` times the sum over one period and lies in `D[N]`, so it is 0. The images still generate `Z²` in `G/T`, so `⟨x^i, y⟩` is `Z²`.

**(b) is right.** I checked every step, and these with special care:

- `χ(ses^(-1)) = χ(e)` uses that `Aut(D)` is abelian. It is, because the primes are different.
- `(ses^(-1))^n` and `e^m` have the same image `ma = n(ra)` in `A`. So `χ(e)^(n-m) ∈ χ(T)`, with `n ≠ m`. One `q` works for all `e`: `|n-m| · |χ(T)| · |Aut(T/D)|`.
- `C/D` is central-by-locally-cyclic, so it is abelian. Its torsion subgroup is `(C ∩ T)/D`, and `k(C/D)` is torsion-free: if `kx` is torsion, so is `x`, and then `kx = 0`. It isn't 0, because its image contains `kqA`. It is normalised by `s`, so `rA_2 = A_2`.
- `Z[r, r^(-1)] = Z[1/(mn)]` for `r = m/n` in lowest terms.
- Case `p | mn`: a homomorphism from `Z[1/(mn)]` to `Z(p^∞)` extends uniquely to `Q`, so the group of homomorphisms is `Hom(Q, Z(p^∞)) = Q_p`. On it `ψ ↦ ψ(r·)` is multiplication by `r`. As `r` is not a unit of `Z_p`, `r - χ_p` is not 0 and is invertible in the field `Q_p`.
- Case `p ∤ mn`, `r ≠ χ_p`: a non-zero `p`-adic integer is surjective on `Z(p^∞)`.
- Case `r = χ_p`: the component after `j` steps is `j r^(j-1) φ_p(a)`, by `r^j φ_p(a) + r · j r^(j-1) φ_p(a) = (j+1) r^j φ_p(a)`. And `p^i φ_p = 0` on all of `A_3`, because `mn` is invertible on `Z(p^∞)`.
- `s^j` maps `A_4` *onto* itself, as `r^j A_3 = A_3`. And `r^j` is not 0, 1, -1. So `A_4 ⋊ ⟨s^j⟩` is an affine group.

*Program.* I followed `(a, d) ↦ (ra, φ(a) + χd)` in exact arithmetic for 3,634 random choices of `p`, `r`, `χ_p`, `φ_p` (1,520, 1,241 and 873 in the three cases). The complement of the proof was preserved every time.

## Lemma 4

**Right.** Checked with care:

- The largest locally finite normal subgroup `T` of `N` contains `T'`, and `T/T'` has at most 2 elements. If `N'` is finite, `N` is locally finite, so `T = N`.
- If some `y` outside `B` commutes with `B`, then `N'` is abelian with torsion of order at most 2, which is trivial by the choice of `T`; so `N'` has rank 1 and is torsion-free. If none does, `y` acts as a rational number with square 1, so as -1, and then `y² = 0`. So `B` is characteristic in `N'` in both cases.
- `t` acts on `B ⊂ Q` as a rational number `r` with `rB = B`. For `r = ±1`, `t²` and an element of `B` generate `Z²`. For other `r`, `B ⋊ ⟨t⟩` is affine. Lemma 1 applies because `T` is normal in `G` and a good sum has finite index in it.
- In the finite case Schur's theorem gives a finite `C'`. `B` meets `C'` only in 0, so the torsion of `C/C'` is finite, and `F` is finite and consists of all elements of finite order. `C/F` is torsion-free, abelian and of rank 1. `F` is normal in `G'`. `T_1` is locally finite, so Section 2 gives it a good sum.

## The other steps

- **(F1), (F2):** right. (F1) is proved on the page it refers to.
- **The example (Section 1):** right for `A ≠ 0`. The four elements, the relation, and all six quotients are correct; a program confirmed them for five values of `r`, including negative ones, and `n < 30`. The convention for `gξ` fits that for `d_iA_i`.
- **Bad groups:** right. For the free group, *Bergelson and Gorodnik, arXiv:math/0505025, Propositions 2.30 and 2.31*, prove what is needed: a subgroup of `SL_2(Z)` without unipotent elements except 1 acts on the torus by a mixing action, and if it isn't abelian, the action isn't mixing for three sets. Their count of orders is one less than ours. They refer to Bhattacharya for another approach. I couldn't open Bhattacharya's paper.
- **Section 2:** right, with R1. The step from "finitely many elements of prime order" to the minimal condition is standard.
- **Lemmas 2 and 3:** right. In Lemma 2, `V_i ∩ T = K(V_i)` is used and follows from the claim there.
- **Proposition 5:** right. Every level of the induction uses only finitely generated subgroups of `N`, which contain no bad group either. The chain from `N` to `G` can be taken through an abelian normal subgroup of finite index in `G/N`.
- **Section 5:** right. `G_2` is infinite, contains no bad group, and has the property by the abelian theorem.
- **Section 6:** right, with R3. The argument about unipotent elements is right in characteristic `p`. In every other case the elements of `D` can be diagonalised together.

## Repairs

**R1.** The text has: "By a theorem of Shunkov and of Kegel and Wehrfritz (1970) a locally finite group all of whose *abelian* subgroups satisfy the minimal condition is a Chernikov group." I opened both papers.

- *V. P. Shunkov, On locally finite groups with a minimality condition for abelian subgroups*, Algebra i Logika 9:5 (1970), 579–615; English: Algebra and Logic 9, 350–370. **Theorem 6 (p. 608):** a locally finite group with the minimal condition for abelian subgroups is a finite extension of an abelian group. Theorem 5 gives the minimal condition for all its subgroups. **This is exactly what the proof uses.** There is no further hypothesis; countability isn't needed.
- *O. H. Kegel, B. A. F. Wehrfritz, Strong finiteness conditions in locally finite groups*, Math. Z. 117 (1970), 309–324. Its Corollary (p. 309) assumes the minimal condition for **all** subgroups. For abelian subgroups its Theorem 2 (p. 310) assumes in addition that **the Sylow 2-subgroups are finite**. A note added in proof (p. 311) says that Shunkov announces this without that restriction.

So Section 2 should cite Shunkov's paper no. 5 alone. The claim page names the three authors in the paragraph on what the negative half uses; there too it should be Shunkov.

**R2.** "Let `A ⊂ Q` be a subgroup" → "a subgroup `A ≠ 0`". For `A = 0` the group is trivial.

**R3.** Section 6, "a group with such a subgroup of finite index has the property" speaks of `D ⊕ B`. *Possible text:* "Conversely let `H ⊂ Q ⊕ Z(p_1^∞) ⊕ ... ⊕ Z(p_r^∞)` be infinite. It has torsion-free rank at most 1, and its torsion subgroup has finitely many elements of prime order and at most one Prüfer subgroup for each prime. So it contains none of `Z²`, `Z(p^∞)²` and the infinite direct sums, and it has the property by the abelian theorem."

## The outside theorems

| Theorem | Opened? | Used as stated? |
|---|---|---|
| Kropholler, Linnell, Moody 1988, Lemma 3.1 | **No.** The site of the AMS asks for a check of the connection, and I left it there. | Yes, by two papers that quote it, below. |
| Shunkov 1970 (no. 5), Theorem 6 | Yes, the Russian original | Yes, exactly |
| Kegel, Wehrfritz 1970 | Yes, the scan in Göttingen | **No**, see R1 |
| Tits 1972 | **No.** The publisher refuses, and the public scan in Rennes was down. | Yes, by a paper that quotes it, below. |

- **Kropholler, Linnell, Moody.** N.-P. Chung and A. Thom, arXiv:1302.5813, Section 8, citing Lemma 3.1: `X_0 = {1}`, `X_1` the finitely generated virtually abelian groups, `X_α = (L X_(α-1)) X_1` for successors, unions at limits; each `X_α` is closed under subgroups; the union is the class of elementary amenable groups. J. A. Hillman and P. A. Linnell, J. Austral. Math. Soc. (A) 52 (1992), p. 238, describe the same classes. This is what Proposition 5 uses, and it has no hypothesis on torsion or on finite generation. (`L` is defined there by "contained in a subgroup of the class"; because of the closure under subgroups this is the form in the proof.)
- **Tits.** E. Breuillard and T. Gelander, arXiv:math/0403043, first paragraph: any *finitely generated* linear group contains a solvable subgroup of finite index or a nonabelian free subgroup. The field is arbitrary. A footnote says that finite generation can be dropped in characteristic 0. Section 6 uses it only for finitely generated subgroups, so it is right in every characteristic.

## The claim page

Compared sentence by sentence with the proof. Theorems 1 and 2, "the negative half doesn't use OpenAI's theorem", the example, and "What is not settled" are covered. Changes I would make:

- R1 and R2.
- *Status:* it speaks of "the four theorems quoted from the literature", but the page names three. It also says that they were compared from memory. After this review: Shunkov was opened; the lemma of 1988 and Tits's theorem were compared with papers that quote them.
- *"In words":* it names three obstacles. The fourth, too much torsion, isn't there, and a Prüfer group isn't "one-dimensional" in the usual sense. It is a picture and not a statement, but a careful reader will stop at it.
- *"for example infinite groups all of whose proper subgroups are finite":* `Z(p^∞)` is such a group and has the property. "infinite nonabelian groups" is meant.
- *Free groups:* add "Propositions 2.30 and 2.31" to the reference to Bergelson and Gorodnik, since they carry the proof. The page on OpenAI's theorem gives arXiv:math/0512587 for the same fact. That is another paper by the same two authors, *Ergodicity and mixing of noncommuting epimorphisms*; I haven't looked whether the fact is there too.
- *Mozes:* the statement for connected semisimple groups with finite centre agrees with how Björklund, Einsiedler and Gorodnik (arXiv:1701.00945) quote it. I saw this in excerpts only. There is an erratum, Invent. Math. 119 (1995), 399–400, which I haven't seen.

## Not checked

The proofs of the outside theorems. The original texts of the lemma of 1988, of Tits 1972, of Bhattacharya 2003 and of Mozes 1992. Whether the result was known: I made no search for that.

**Versions on main (sha256).** Claim `ec77e000aed365c85f9e95b2c1e8e651a9b83a944a1f64cdcb32848ea6d00182`, proof `f4f8bf2de4f74362186f44ed9a8f2dc099ae40e05e9ac27dbade12edde7d71f7`. The changed lines were compared word by word by the third reader, up to the last step. After that only the converse in Section 6 was put into that reader's own words, and the status line on the claim page names the papers in which two of the outside theorems are quoted. The agent who put the pages here checked these last changes by hand.
