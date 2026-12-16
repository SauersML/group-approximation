VERDICT: correct
REVIEWER: ga-higman-ref-inner
PROVER: ga-higman

The verdict is for parts 1 to 7 of the theorem as they stand in the body of the claim after the second look, and for their proofs. One sentence is still too strong: the last clause of the title of the claim (see "Still open" below). It does not touch the theorem or the proofs.

## What was checked, and how

Everything was read line by line and rederived by hand. A small program (`ref-inner/t5.py`, run once, all checks passed) tested part 5 on finite levels of the tree: `sigma(g) = (phi(g), g)` for 400 random words on level 7; `sigma(k) = (1,k)` and `a sigma(k) a sigma(k) = (k,k)` for 400 random elements of `K` on level 7; on level 4 the group has order 4096, the image of `K` has order 256, so index 16, and it contains all pairs of elements of the image of `K` on level 3; `|sigma(w)| <= 2|w| + 1` for 2000 random reduced words; and the reduced words for `D^n((ab)^2)`, `n <= 7`, stay below `4^n (4 + 2)`. This is a test against slips, not a proof; the other parts were not tested by computer.

* *Composing copying maps.* If `D = f_1 f_2 E`, then `D(D(a))` is the product of the four `f_i f_j(a)` and of `E'(a) = f_1 E(a) f_2 E(a) E D(a)`. The three factors of `E'` commute with each other, so `E'` is a homomorphism, and it commutes with all `f_i f_j`. So `D D` is a copying map with 4 copies. Copies that are not needed go into `E`. The page does not write this out, but it is right.
* *Part 1, the quotient.* The preimage of `Z(A_1 A_2)` in `A_1 x A_2` is `Z(A_1) x Z(A_2)`, also when `A_1` and `A_2` intersect. So `B/Z(B) = Q x Q`, and `B/(B ∩ Z(A))` embeds in `Q`. This gives (a).
* *Part 1(b).* The Hirsch length of elementary amenable groups is additive in extensions, monotone for subgroups, and 0 exactly for locally finite groups (Hillman; Hillman and Linnell 1992). `Q` is finitely generated because `A` is. Infinite torsion does no harm: `Z/2 wr Z` has Hirsch length 1 and is covered.
* *Part 1(c), new in the second look.* The chain may be taken with increasing sets, since `C(X_i ∪ X_(i+1)) = C(X_(i+1))`, and by maximality it starts with `A` and ends with `Z(A)`, so `X_1` empty and `X_d = A` are allowed. The witnesses are right: `f_1(g)` for the first `d - 1` steps, and `f_2(g)`, which commutes with `A_1`, for the other `d - 1`. This gives `2d - 1` centralizers in `B`. The same sets give a strictly descending chain in `A`, because `C_A(Y) ∩ B = C_B(Y)`. So `2d - 1 <= d`, and `A` would be abelian. Common central elements of `A_1` and `A_2` do no harm, and finite generation is not used. The two examples are Proposition 2.1 (with Lemma 2.2 for subgroups) and Corollary 2.5 of Myasnikov and Shumyatsky; the second needs finite generation, which the theorem assumes.
* *Part 1(d), new in the second look.* An element of `A_1 ∩ A_2` commutes with `A_1`, so it is in `Z(A_1) = 1`. So `A` contains `A x A` and is discriminating, and Theorem 3.6 applies. I also followed the proof of that theorem (Lemmas 3.3 to 3.5) and found no gap.
* *Part 2.* Parts 1 and 2 of `copying-prices-of-some-classical-groups` say exactly that no two nonabelian subgroups commute, for `k >= 5` and `m >= 2`.
* *Part 3.* If `L` is finite, the base is locally finite, so a finitely generated `A_1` in it is finite, and part 1 applies. The support argument is right: conjugation by `g = b h` moves the support of `f` by `h`, and the base part `b` does not change supports. Torsion-freeness of `H` is needed and is assumed; the three kinds of `H` named at the end are torsion-free. `p_A` depends only on the abstract group, so part 2 may be applied to the copy of `A` in `H`.
* *Part 4.* The pigeonhole with `n + 1` groups and `n` rays is right, and so is the choice of `s` (after replacing it by its inverse) and of `f`. For `n = 1` all finitely generated subgroups are finite, and the argument still works. If `A'` is finite, all conjugacy classes of `A` are finite, and `Z(A)` is a finite intersection of centralizers of finite index.
* *Part 5.* `sigma(b) = d = (1,b)`, `sigma(c) = b = (a,c)`, `sigma(d) = c = (a,d)`, `sigma(a) = aca = (d,a)`, so the second coordinate of `sigma(g)` is `g`, and `phi` is `sigma` followed by the first projection, hence a homomorphism on the group. `phi((ab)^2) = 1`. The cited fact `K x K <= K` can also be seen directly: modulo `K` the element `b` is central, so `sigma((ab)^2) = (acad)^2` becomes `b^2 (ad)^4 = 1`. So `(1,(ab)^2)` is in `K`; conjugating by elements `sigma(g)` and by `a` gives `1 x K` and `K x 1`. The quotient by `K` is `Z/2` times the dihedral group of order 8, which gives the index 16. Lengths: `|D(k)| <= 2(2|k| + 1) + 2`, and iterating gives `4^n |k| + 4(4^n - 1)/3`, which is below the stated bound. The lower bound follows from part 5 of the cited page after the change of generators.
* *Part 6.* Each step holds. The interior of `Y_i` is invariant under `A_i` and not empty, so it is `Y_i`. For disjointness one needs that `W`, an open subset of the open set `Y_i`, contains the support of a nontrivial element of `A_i`; this is the hypothesis on `A` moved by `r_i`. `E(a)` fixes `p` in `Y_i` because it maps arbitrarily small sets near `p` to themselves. If `P` is bounded on one side, the `n_k` go to the other side, and for large `k` the window `[n_k - k, n_k + k]` lies between the infimum and the supremum of `P` once the `n_k` are chosen far enough out. The points with a visit to `Y_i` in every window of length `B` form a closed invariant set. The last step puts `N` disjoint places into the `B` points `Tx, ..., T^B x`.
* *Part 7.* The powers of the substitution have the same subshift, so `L >= 3` is no loss. The 3-cycle is the commutator of two transpositions, so it lies in `A`. `z A z^(-1)` lies in `[F,F]`. The union of the `z^(-n) F z^n` is normalized by `z`, so `G` lies in an extension of an amenable group by a cyclic group. With `L >= 3` there is a third place for each `t_j`. The supports of the `L` images are the sets `T^j z(X)`. The composed maps are again conjugations by elements of `G`.
* *Cited theorems in 7.* Matui: the commutator subgroup is simple for a Cantor minimal system (Theorem 4.9), and finitely generated exactly for minimal subshifts (Theorem 5.4). Juschenko and Monod, Theorem A: the topological full group of a minimal homeomorphism of the Cantor set is amenable. Both say what is used. These statements and numbers were compared with search results, not with the full texts. For Mossé's theorem, what is used is the uniqueness of `x = T^j z(y)` with `0 <= j < L`. This is the usual modern form of it; a precise source is Berthé, Steiner, Thuswaldner and Yassawi, *Recognizability for sequences of morphisms* (arXiv:1705.00167). For the Thue-Morse example it is immediate.

## Second look, 2026-12-16

The first look found seven places to correct, none in parts 1 to 7 or their proofs. The page was then changed, and only the changes were read again. The proofs of parts 2 to 7 read as before.

*Repaired.*

1. Title of the claim: "finitely generated" was missing, and without it the title was false (the finitely supported permutations in a Houghton group copy themselves). It is there now, and "made by conjugation" was added for full groups.
2. "What it says about distortion": the claim that there are no copies is now limited to the groups of 1, 2 and 4 and the wreath products named at the end of 3.
3. The same paragraph: "look the same at smaller scales" is now said only of the examples in 5 and 7.
4. "Literature" now names discriminating groups. I compared the citations with the texts of both papers. Fine, Gaglione, Myasnikov and Spellman: `F x F` in `F` is Proposition 1.5, many of Grigorchuk's groups are Proposition 1.7, the wreath products are Corollary 1.13, and a group that contains its square is discriminating by Remark 4.1. Myasnikov and Shumyatsky: Theorems 3.1, 3.2 and 3.6 say what is quoted. Neither paper treats word lengths. All citations are correct.
5. `distinct_from`: the entry on `cheap-disjoint-copies-in-amenable-groups` is now accurate, and so is the new one on `copying-prices-multiply`.
6. Title of the proof: it now says "a quotient of a subgroup", which is what is proved.
7. Open question 2: the distance is now the one between neighbouring points of one place.

*Also checked.* The definition agrees with the intrinsic price in `copying-prices-multiply`: arbitrary injective homomorphisms `f_i`, one more homomorphism (`T` there, `E` here), all `N + 1` images commuting, letters counted in `A`, and `A` nonabelian. Open question 1 quotes `cheap-copying-one-way-in-a-sofic-group` correctly: there the copies are conjugations in a finitely generated sofic group, letters are counted in the finitely generated subgroup, and the price is at most `c log N` for `N >= 2`.

*Still open.*

1. **Title of the claim, last clause (more than is proved).** "In full groups of minimal homeomorphisms copies made by conjugation cost at least linearly" leaves out the hypothesis of part 6 that every `A`-orbit is a `T`-orbit and that every nonempty open set contains the support of a nontrivial element of `A`. For other finitely generated subgroups of full groups the page proves nothing. This wording was my own proposal in the first look, and it was incomplete. Say: "copies of a large enough subgroup, made by conjugation, cost at least linearly".

*A stronger form of 1(d), not a correction.* The hypothesis on the centre is not needed: `p_A(2)` is infinite for every finitely generated nonabelian solvable `A`. Suppose `f_1`, `f_2` have commuting images, and let `F(a,b) = f_1(a) f_2(b)`, a homomorphism `A x A -> A`. If `(g,h)` is not in `Z(A) x Z(A)`, say `[g,a]` is not trivial, then the commutator of `F(g,h)` and `F(a,1)` is `f_1([g,a])`, which is not trivial, so `F(g,h)` is not in `Z(A)`; the case of `h` is the same. So `F` followed by `A -> A/Z(A)` shows that `A` is discriminating modulo `Z(A)` in the sense of Definition 2 of Myasnikov and Shumyatsky. By their Lemma 3.5 `A/Z(A)` is abelian. So `A` is metabelian, and (c) applies. Nobody but me has read this argument; if it goes on the page, somebody else should.

None of the three open questions is answered on the page.

## Weakest point

Part 7 rests on three published theorems (Matui, Juschenko and Monod, Mossé), part 1(d) on one (Myasnikov and Shumyatsky), and part 2 on the page `copying-prices-of-some-classical-groups`, whose proof I did not review again. In the arguments of the page itself the most delicate place is the step with the set `P` in part 6; I found no gap there.

## Searches (2026-12-16, built-in WebSearch; none in the second look)

1. Matui "Some remarks on topological full groups of Cantor minimal systems" commutator subgroup simple finitely generated minimal subshift
2. Juschenko Monod "Cantor systems, piecewise translations and simple amenable groups" topological full group amenable
3. Mossé recognizability primitive aperiodic substitution two-sided subshift unique representation "recognizable" Berthé Steiner Thuswaldner Yassawi
4. Hillman Linnell elementary amenable groups of finite Hirsch length locally-finite by virtually-solvable Hirsch length additive
5. finitely generated groups containing a subgroup isomorphic to their own direct square, embedding of G x G in G
6. Grigorchuk group regular branch subgroup K normal closure of (ab)^2 index 16 contains K x K Lysenok substitution endomorphism
7. Myasnikov Shumyatsky "Discriminating groups and c-dimension" linear discriminating groups abelian
8. Fine Gaglione Myasnikov Spellman "Discriminating groups" trivially discriminating group embeds its direct square Thompson group Grigorchuk group
