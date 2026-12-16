VERDICT: correct after repairs
REVIEWER: ref-centre
PROVER: ga-open

The reader is an AI agent that had not seen the statement or the proof before. No human expert has read it. All repairs named below were then made by the prover, following the reader's proposals; the reader has not looked at the repaired text again. In particular the last factor `C_3` of the first example is now `C_5` (finding 2, repair (b), which the reader had checked by a script), and the paragraphs on indecomposable factors, on the group with 72 elements and on `K_0` and `K` were added after findings 1, 9 and 12. Quotations refer to the first version.

**Added later.** Part 4 of Theorem 4 and the paragraph on hyperlinear groups are not covered by this reader. The proof is by ga-audit, who had read the landed page by hand; ga-open read it as its only reader and found it correct, taking the cited theorems as given.

VERDICT: correct after repairs

I found no false step in the proofs of Theorems 1 to 4. The repairs concern sentences between the theorems (findings 1 to 3 are the serious ones), credits, and small omissions. Finding 1 is a false sentence, contradicted by Theorem 4.1 on the same page.

## Findings

**1. Claim, after Theorem 3: "So whatever is not unique about direct decompositions happens inside the hypercentre." FALSE as written.**
Theorem 3 gives only that `P H` is determined by `U(P)`. It does not say which clopen sets occur. In the example of Theorem 4.1, `H = Z(G)`, and the two decompositions have different images in `G/H`: `{1,2} | {3}` and `{1} | {2,3}`. All four factors are indecomposable: each has abelianization `Z`, so in a splitting one part has trivial abelianization; its image in the product of primes is a product of some of `Sym(3)`, `Alt(4)`, so it is trivial, the part is central, and so it is 1. So a non-uniqueness is visible modulo the hypercentre.
Repair: "So a direct factor is determined, up to the hypercentre, by its clopen set. Theorem 3 does not say which clopen sets occur; by Theorem 4.1 they need not form a Boolean algebra." Soften in the same way "The hypercentre separates the two problems (Theorem 3)" in the last paragraph.

**2. Claim, the displayed isomorphism at the top. As written it is trivial.**
The right side is the left side with the two factors exchanged: `(V x C_3) x| Z` has the same action as `(C_3 x V) x| Z`. The exchange of factors gives the same decomposition again, not the cut `{1} | {2,3}`. What the proof shows is stronger: there is an isomorphism that is the identity on `C_3 x V x C_3`. The page does not say this, so a reader sees a triviality and cannot follow "the second way separates the first prime from the last two".
Repair (a): say that the isomorphism is the identity on `C_3 x V x C_3`.
Repair (b), better: replace the last `C_3` by `C_5`, with the same action by `(-1)^y`. Then

    ((C_3 x V) x| Z) x (C_5 x| Z)   ≅   (C_3 x| Z) x ((V x C_5) x| Z)

is not trivial: the torsion subgroups of the factors have orders 12, 5 on the left and 3, 20 on the right. The proof works word for word, with the dihedral group of order 10 as third prime. I checked the action, the fixed points and the kernel by script. Then even the isomorphism types of indecomposable factors are not unique.

**3. Claim, credits: "That the infinite cyclic group cannot be cancelled in direct products is old, and the example is of that kind."**
Not accurate. Non-cancellation means `A x Z ≅ B x Z` with `A`, `B` not isomorphic. With `C_3` twice, the factors of the two decompositions are even isomorphic in pairs. What fails is that the decompositions have a common refinement.
Repair: "The example uses the same change of basis of `Z^2` as the known examples where `Z` cannot be cancelled", with a reference if possible.

**4. Claim, Theorem 2.3, last sentence "These `U` form a Boolean algebra": the credit is missing.**
For perfect groups this is known since 1952, without finite generation: Fell and Tarski, Corollary 12 (iii), "a group identical with its commutator group, then the factor algebra is Boolean". This is the paper that `spectrum-of-a-group` already cites for Corollary 8. (Saved as papers/jt.txt, near line 636.)
Repair: credit it in "Known before". It also deserves a sentence in the text: for perfect groups direct products alone already give a Boolean algebra, only a smaller one. New in 2.3 is the description by `C`.

**5. Claim, credit to Bergman and Nahlus: too weak.**
The page says "a similar passage to factors that overlap in the centre". Their Proposition 29 is the exact analogue of Theorem 1.1: under `A = AA + Z(A)` the almost direct factors form a Boolean algebra, with meet the intersection and join the sum. The example after it, `R^2 x R` with the dot product, is the analogue of Theorem 4.2.
Repair: cite Proposition 29 and the example after it, and say so.

**6. Claim, credit to Tang: the content is fair, the page numbers are wrong.**
Theorem 2.4 says what the page says; the chain conditions are a standing assumption of the paper, and his central products amalgamate the full centre, as cuts do. But the paper has pages 749-761 (references on 761, the next article starts on 763), not "749-757". The number p19 in the link agrees with the table of contents of the issue. Optional: his Corollary 2.3 is the uniqueness of `A'`.

**7. Claim, "What is the smallest change that makes this work with a centre?" and "The repair".**
Nothing shows that the change is smallest, and taken literally it is not. Let `G` be two copies of `SL_2(5)` with their centres identified. Its direct factors are 1 and `G`, already a Boolean algebra, but it has four cuts.
Repair: "What change makes this work with a centre?"

**8. Claim, after Theorem 2: "The primes are unique. All freedom is in the choice of `C`."**
The way in which the primes are glued to a sheaf over `X` is also part of the data; space, primes and `C` alone are not shown to determine `G`.
Repair: "The sheaf of primes is determined by `G`. Once it is given, all freedom is in the choice of `C`, and every subgroup `C` of the centre of `G^` occurs." (The last part is true: `G^/C` is perfect and finitely generated, and modulo its centre it is `Ḡ`.) Also, "primes with their full centres" is unclear, since primes have trivial centre. Say "universal central extensions of primes".

**9. Title and Theorem 1: "Prime factorization for groups with centre: central products take the place of direct products if G/Z(G) has trivial centre".**
Theorem 1 gives a Boolean algebra and its Stone space. It gives no sheaf, no sections, and no statement that anything at a point is prime or centrally indecomposable. The points can carry several primes. Example of order 72: the pullback of `Sym(3) x Sym(3) -> (Z/2)^2 <- D_8`. Its centre has order 2, `G/Z(G) = Sym(3) x Sym(3)`, and the two preimages do not commute (checked by script), so it has only the two trivial cuts.
Repair: say after Theorem 1 that for groups that are not perfect only the Boolean algebra is claimed, and add this example, which also shows that the condition in 1.2 is not automatic. The title should also say "finitely generated perfect groups".

**10. Theorem 3: missing hypothesis and convention.**
The statement never says that `G` is finitely generated; only the heading does. It is used for "hypercentral implies nilpotent" and for the spectrum. If `G` is nilpotent, `G/H = 1`, and the base page defines the spectrum only for nontrivial groups.
Repair: "Let `G` be finitely generated", and "the spectrum of the trivial group is empty".

**11. Theorem 4.1: "the cuts of direct factors need not form a Boolean algebra". True, but the proof does not finish it.**
The proof shows that they are not closed under intersection. One line is missing: the clopen sets that occur are exactly the empty set, `{1}`, `{3}`, `{1,2}`, `{2,3}`, `{1,2,3}`, because `{1,3}` is the complement of `{2}`. That is six, not a power of 2, so they are no Boolean algebra for any order.

**12. After Theorem 4: "for perfect groups the missing information is in the group `C`".**
Correct, but the page does not give the reason, which is short and strong. `K_0` is finitely generated, perfect and residually finite (a linear group), and `K_0/Z(K_0) = K/Z(K)`. So `K_0` and `K` have the same primes and the same `G^`, and differ only in `C`; one is residually finite, the other is not sofic. Add this. Say also that only one direction of Theorem C is shown to fail (primes sofic, group not); the page does not treat the other one.

**13. Small points.**
- Definition of a cut: say that the pair is ordered, and that `(A,A') ≤ (B,B')` means `A ⊂ B`. The order is first mentioned in Theorem 4.2.
- Theorem 1, "nonabelian": the proof never uses it. It only excludes the algebra with one element. Say so.
- Theorem 1.2: the proof gives more. The commutator map kills `Z`, so `Ḡ^ab` can replace `G^ab`.
- Theorem 4.2, "The condition in Theorem 1 is needed": better "cannot be dropped". It is not necessary: the dihedral group of order 8 has only the two trivial cuts, which form a Boolean algebra.
- "For finite perfect groups this is familiar": true, but without a source. Give one or write "is easy to see".

## Checked by hand:

- Theorem 1: `A' = C_G(A)`; the bijection between cuts and factors with commuting preimages; closure under complement and intersection; `[A,A'] ⊂ Z`, bilinearity, and passage to `D^ab x D'^ab`.
- Theorem 2: Grün's lemma; existence and uniqueness of lifts also for homomorphisms that are not onto (by pullback to `G^`); `G^ -> G` onto; the centre of `G^`; finite generation; `ê_U ê_V = ê_{U∩V}`; the splitting; the sheaf and its sections; `S'_x = S_x^`, including that `φ` kills `N^_x`; the centre as sections of the centres; part 3 in both directions, and that every decomposition is `K_U x K_V`.
- Theorem 3: hypercentre of a product at successor and limit steps; `P/H(P) = PH/H`; finitely generated and hypercentral implies nilpotent (with Mal'cev's theorem).
- Theorem 4.1, by hand and by script: determinant 1, equal actions, no fixed points in `N`, kernel `6Z x 2Z`, trivial coinvariants of `N`, so `G^ab = Z^2`; the contradiction; the preimages of `{2}` and `{1,3}` commute, generate, and meet in the centre (in the quotient modulo 12).
- Theorem 4.2: the argument, and by script 22 nondegenerate subspaces of dimensions 0, 2, 4 (1, 20, 1 of them). 22 is not a power of 2, which is a second proof.
- Theorem 4.3: generation by the two `SL_3` and three matrix units; perfectness; the two 7 by 7 blocks are homomorphisms with common kernel `z(R)`; trivial centre of `K_0/z(R)`; `Z(K) = z(R)/z(Z)`; residual finiteness.
- Credits: Tang 1970 (Section 2 and page numbers), Bergman and Nahlus (Definition 13, Proposition 29 and the example after it), Fell and Tarski (Corollaries 8 and 12), in the saved texts.

Scripts: check.py and check5.py

## Not checked:

- That `K` is not sofic (taken as given), and all of `spectrum-of-a-group` (taken as true).
- Standard facts used without proof: the universal central extension of a perfect group exists and its own central extensions split; hypercentral groups are locally nilpotent; `SL_3(Z[1/2])` is finitely generated and perfect; finitely generated linear groups are residually finite.
- Whether Theorem 2 with infinitely many primes is in the literature. I made one web search. It confirmed only the point of finding 4: perfect groups have the strict refinement property ([arXiv:1905.10119](https://arxiv.org/pdf/1905.10119), seen in a search summary, not read).
- The history of the non-cancellation of `Z`.
- Whether the sheaf can really vary with the same space and the same primes (finding 8). I only say that the page does not exclude it.
