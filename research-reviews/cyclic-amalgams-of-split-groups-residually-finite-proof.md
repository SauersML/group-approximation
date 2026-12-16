VERDICT: correct
REVIEWER: ga-higman-ref-split
PROVER: ga-higman

The three mathematical statements (Theorem 1, Corollary 2, Proposition 3) and their proofs are correct. I found no gap. The
paragraph "Credit and literature check" is not correct as it stands: it misses a literature in which special cases are already in print, and
one attribution is imprecise. That should be repaired before publication (section 5 below).

Everything was checked by hand. No computer algebra was run.

## 1. Comparison with the source (kkr.txt)

* **Quotation.** Exact. The sentence is on page 10 of the arXiv version, in Section 4, directly after the proof of Theorem 1.1. The quotation stops in
  mid-sentence; the original goes on "and the given theorem suffices for our application".
* **Notation.** The text file loses the overline. I checked it in the ar5iv version: the cyclic amalgam `<G_1,...,G_k | b_i = phi_i(b_i)>` carries the overline, and the
  semidirect product `<G,t | t^k = 1, b^t = phi(b)>` does not. So `Hbar_k` and `Hig_k` are used as in the source. Index `k` is right.
* **Hypotheses.** Same as in their Theorem 1.1: `phi : B -> A` an isomorphism, `pi : G -> A x B` with `pi(a) = (a,1)`, `pi(b) = (1,b)`, `k >= 4`.
* The last lines of their proof say that the cyclic amalgam "is residually finite by a final application of Corollary 4.3". This is a slip for "residually solvable";
  Corollary 4.3 is only about "residually solvable". It is not a prior claim of the present result.

## 2. The proof, step by step

**Closure properties.** All four classes are closed under subgroups, quotients and finite direct products. One `N` for finitely many elements: right. If the word
has no letter in `V` (possible only for `s = 1`), take `N = V`; the trivial group is in each class.

**Lemma 1, Step 1.**
* `W -> E` is defined, since `rho` and `rho'` are both the identity on `E`. The case `w` in `E` is right.
* `m_j != 1` because `g_j = rho(g_j)` would put `g_j` in `E`.
* `R` is normal in `E`, as the intersection of `N ∩ E` and `N' ∩ E`. `E/R` embeds in `V/N x V'/N'`.
* `rho^(-1)(R)` is normal in `V`, as the preimage of a normal subgroup of `E`. `V/rho^(-1)(R) = E/R`, so `V/N_1` embeds in `V/N x E/R`.
* **The edge group embeds on both sides with the same kernel.** `N_1 ∩ E = N ∩ R = R` because `R <= N`; `N_1' ∩ E = N' ∩ R = R` because `R <= N'`. So `E/R` embeds in both quotients,
  and `V -> V/N_1`, `V' -> V'/N_1'` agree on `E`. `W -> W_1` is defined.
* The induced retraction exists because `rho(N_1) <= R`.
* **Reduced words stay reduced.** If `g_j = e n`, then `m_j = e n rho(n)^(-1) e^(-1)` lies in `N`, since `n` is in `N`, `rho(n)` is in `R <= N`, and `N` is normal. Contradiction. So
  each letter stays outside the edge group, and the normal form theorem applies for every `s >= 1`.
* Nothing here uses finite generation. For infinitely generated `V` and `E` the quotients `V/N_1` and `E/R` are still in `C`.

**Lemma 1, Step 2.**
* `x -> (x, q(x))` lands in `S` since `q'(q(x)) = q(x)`; the same for `P'`. Both maps send `f` in `F` to `(f,f)`. So `sigma` is defined and injective on `P` and `P'`.
* `D` meets all vertex stabilizers trivially, and `W_1` acts without inversions, so `D` is free. `W_1/D` embeds in `S`, so it is in `C`.
* **Solvable and amenable.** `D` may have infinite rank; free groups of every rank are residually solvable. `D^(n)` is characteristic. An extension of a solvable
  (amenable) group by a solvable group is solvable (amenable).
* **Finite.** `P`, `P'` are finite, so `W_1` is finitely generated and `D` has finite index, hence finite rank. There are finitely many subgroups of index `d`; the intersection is
  characteristic and of finite index.
* **Finite `p`.** `S` is a finite `p`-group, so `W_1/D` is. `D` has finite rank and is residually a finite `p`-group. The intersection of the finitely many normal subgroups of index `p^e` is
  characteristic with `p`-group quotient. `W_1/D_1` is an extension of a finite `p`-group by a finite `p`-group.
* `D_1` characteristic in `D` and `D` normal in `W_1` give `D_1` normal in `W_1`. Right.

**Lemma 2.** On `B_(l-1) = A_l` the map to `B_l` is trivial from both sides. The induction uses that `B_(l-1)` is a retract of `V_(l-1)`, which was shown for every length. `tau` is trivial on every
glued subgroup, also for `l = 2`, where `alpha_1` kills `B_1` and `beta_2` kills `A_2`. The composition `A_1 * B_l -> V_l -> A_1 * B_l` is the identity, so the first map is injective with
a retract as image.

**Theorem 1.** `E = A_1 * B_2` goes to `A_3 * B_k` by the isomorphism `phi_k^(-1) * phi_2`. Each of the `k` families of relators is used once.
* `k = 4`: chains `G_1, G_2` and `G_3, G_4`; `phi_1` and `phi_3` inside, `phi_2` and `phi_4` in `E`.
* `k >= 5`: `V'` has `k - 2 >= 3` groups, and `tau` is trivial on the middle ones. Nothing changes.
* `k = 3` is excluded for a reason: `V'` would be one group, and `A * B -> G` need not be injective.

**Corollary 2.** `Gamma` normalizes `M`, so `M` has at most `k` conjugates in `H`, and `Gamma/M_1` embeds in a finite product of groups in `C`. The extension by the cyclic group of order `k` stays in
`C` in the cases named. In the `p`-case the first sentence ("it survives in the cyclic group") also needs `k` to be a power of `p`; that is assumed there.

**Proposition 3.** The map to `C_1 * C_2` kills all `A_i` and `B_i`, so it respects the relators. It splits `C_1 * C_2 -> Gamma`. `[u,v] != 1` in the free product. In a nilpotent group `<u,v>` is
finitely generated by torsion elements, hence finite and the product of its Sylow subgroups, so `u` and `v` commute. The argument passes to every group containing `Gamma`.

## 3. Tests on examples

* **`A_i = B_i = 1`.** `Gamma` is the free product of the `G_i`, and `Hig_k = G * C_k`. The theorem gives the known results for free products. `G * C_k` has an element of order `k`, so it is not
  residually a finite `p`-group unless `k` is a power of `p`. With `G = Z/6` this is already Proposition 3.
* **`G = Z^2`, `k = 4`.** `V = F(x_1,x_3) x <x_2>`, `V' = F(x_3,x_1) x <x_4>`, `Gamma = F_2 x F_2`. Right.
* **`G = Z^2`, `k = 5`.** The right-angled Artin group of the pentagon, cut along the free group on the two non-adjacent vertices `x_1`, `x_3`. Right.
* **Heisenberg group, `k = 4`.** `tau` sends `x_1 -> x_1`, `x_3 -> x_3`, `x_2 -> 1`; every relator `[x_i,[x_i,x_(i+1)]]`, `[x_(i+1),[x_i,x_(i+1)]]` contains a killed letter. For
  `g_1 = [x_1,x_2]`, `g_2 = [x_3,x_4]` the retractions give `1`, so `[g_1,g_2]` is a reduced word of length 4, nontrivial. Under `sigma` the images are `(g_1,1)` and `(1,g_2)`, which commute, so
  this word lies in `D` and is detected only by the second half of Step 2. Consistent.
* **Heisenberg group, `k = 5`.** `V'` is on `x_3, x_4, x_5, x_1`; the middle group `<x_4,x_5>` is killed. Consistent.
* **`G = (Z/2)^2`, `k = 4`.** `Gamma` is a product of two infinite dihedral groups: residually a finite 2-group, not residually a finite `p`-group for odd `p` (nor is `G`). Consistent.

**Attack with published counterexamples.** Four examples in print show that cyclic amalgams of four groups with trivially intersecting cyclic edge groups can be bad. Each would refute Theorem 1 if `pi` existed. It does not exist in any of them.
1. Allenby and Tang 1989, Example 3.1: class-2 nilpotent groups, not residually finite. The edge groups are `<a>` and `<b^(-1) a^2 b>`. In the abelian group `A x B` both have commensurable images, but `pi` would
   send them to different factors.
2. Allenby and Tang 1989, Example 4.1: four dihedral groups of order 8, not residually nilpotent. One edge group is `<[a,b]>`; `pi` would have to be injective on it, but `A x B` is abelian.
3. Allenby 1994, first example: class-2 nilpotent groups with maximal cyclic edge groups, not residually finite. Both generators have the form (power of `a`)(power of `[a,b]`). Same obstruction as in 1.
4. Allenby 1994, second example: `Z^2` with maximal cyclic edge groups, not residually a finite `p`-group for any `p`. The two edge groups generate a proper subgroup of finite index in `Z^2`; a map from `Z^2` to it that is the identity on it cannot exist.

Examples 3 and 4 show that `A ∩ B = 1` cannot replace the hypothesis on `pi`, for residual finiteness and for the `p`-version. This would be a good remark for the page.

## 4. Weakest point

In the mathematics: Step 1 of Lemma 1, where one must have the same kernel `R` on `E` from both sides and keep all letters outside the edge group. I checked it twice; it holds. The rest is standard.

In the text: the claim about the literature. See the next section.

## 5. Prior work

Theorem 1 for general `G_i` with the hypothesis on `pi`, for all four classes, was not found in print. But these cyclic amalgams have an older name, **polygonal products**, and the statement does not mention it.

* R. B. J. T. Allenby and C. Y. Tang, Canad. Math. Bull. 32 (1989), 11--17. Theorem 3.4: four free abelian groups, cyclic edge groups with trivial intersections: residually finite. (Read.)
* G. Kim, Bull. Austral. Math. Soc. 45 (1992), 453--462. Theorems 2.11, 2.12: four or more polycyclic-by-finite groups with central edge groups, in particular finitely generated abelian groups, trivial intersections: cyclic subgroup separable, so
  residually finite. (Read.) **This contains residual finiteness of `Hbar_k(Z^2)` for all `k >= 4`.** It also applies to the group in Proposition 3.
* G. Kim and C. Y. Tang, Canad. Math. Bull. 35 (1992), 390--399: four finitely generated torsion-free nilpotent groups, maximal cyclic edge groups that generate an isolated subgroup in each vertex group: residually finite. (Read only as quoted, as
  Theorem 2, by Allenby 1994.) **This contains residual finiteness of `Hbar_4` of the Heisenberg group.**
* R. B. J. T. Allenby, Canad. Math. Bull. 37 (1994), 433--436: two counterexamples, see above. (Read.)
* R. B. J. T. Allenby, Bull. Austral. Math. Soc. 54 (1996), 369--372: polycyclic-by-finite groups with normal edge groups. (Abstract only.)
* G. Kim and C. Y. Tang, *Polygonal products which are residually finite p-groups*, in: Group Theory (Ohio State--Denison), World Scientific 1993, 275--287. **I could not get this text.** It may contain part of the `p`-version for cyclic edge
  groups. Someone should read it, or the page should say that it was not read.

So for two of the examples of Kassabov, Kuperberg and Riley the answer for "residually finite" was in print before their paper. The step `Gamma = V *_E V'` along a free product of two edge groups is also standard there.

On amalgams over retracts:
* Boler and Evans, Proc. Amer. Math. Soc. 37 (1973), 50--52: reference right.
* Sokolov and Tumanova, Siberian Math. J. 57 (2016), 135--144: the DOI is right, but by its abstract this paper treats a retract of *one* factor (with the other factor in the class, or under an extra condition). The case of a retract of *both* factors, for root
  classes, is E. A. Tumanova, Model. Anal. Inform. Sist. 20:1 (2013), 133--137. Tree products with amalgamated retracts, which contain the first statement of Lemma 2, are in E. A. Tumanova, Siberian Math. J. 60 (2019), 699--708. (Abstracts only.)
* For finite `p`-groups: Bobrovskii and Sokolov, arXiv:1308.3500, Corollary. (Read.)
* **Amenable groups are not a root class**, so the root-class theorems do not cover that case. A root class is closed under Cartesian powers `X^Y` with `X`, `Y` in the class. The direct sum `X` of all finite symmetric groups is amenable, but `X^Z` contains the
  product of all finite symmetric groups, hence a free group of rank 2. The self-contained proof is really needed there.
* Leoni, Martínez Pérez and Weigel, arXiv:2606.27528, Theorem 6.3: the retract lemma for "residually torsion-free nilpotent". (Read.) The description in the statement is right.
* E. V. Sokolov, J. Algebra 657 (2024), 292--326, treats residual nilpotence of amalgams, also over retracts of one factor. (Abstract only.) Worth citing next to Proposition 3.

Papers citing arXiv:1712.07191: OpenAlex lists two, Horbez--Huang (J. Eur. Math. Soc.) and Chapman--Lubotzky (Adv. Math.). The first cites it only for related examples. I did not read the second; its subject is stability. Semantic Scholar and zbMATH refused my requests.

**Search queries used** (topic words, authors and titles only):
"polygonal products of groups residually finite"; "free product with amalgamated retract root class residuality Sokolov Tumanova"; "Kassabov Kuperberg Riley 'Soficity and variations on Higman's group'"; "Tumanova 'root class residuality' tree product of groups with
amalgamated retracts"; "polygonal products residually p-finite amalgamated retracts Allenby Kim Tang"; "Kim Tang 'Polygonal products which are residually finite p-groups'"; "Higman group variations residually finite residually nilpotent cyclic amalgam arXiv 1712.07191
cited"; "Sokolov 'residual nilpotence of generalized free products' retract Journal of Algebra 2024"; "Boler Evans 'free product of residually finite groups amalgamated along retracts is residually finite'"; "Kim Tang residual finiteness polygonal products
nilpotent groups maximal cyclic isolated subgroup theorem four vertex groups pdf"; "Chapman Lubotzky 'Stability of homomorphisms, coverings and cocycles II' arXiv"; OpenAlex: "polygonal products groups residually" and the list of citing works.
One of them ("Higman group variations residually finite residually nilpotent cyclic amalgam ...") is closer to the question than I would like. It names the question printed in arXiv:1712.07191, not our answer.

## 6. Corrections of wording

1. **Statement, "Credit and literature check"** (needed). Replace "and found no paper that draws the conclusion for cyclic amalgams" by, for example: "These cyclic amalgams are called polygonal products in the literature. Residual finiteness was known for finitely generated
   abelian `G_i` (Allenby--Tang 1989, Kim 1992) and for some finitely generated torsion-free nilpotent `G_i` (Kim--Tang 1992); this includes `Hbar_k(Z^2)` and `Hbar_4` of the Heisenberg group. We found no paper with Theorem 1 under the hypothesis on `pi`. We have not seen Kim and Tang,
   *Polygonal products which are residually finite p-groups* (1993)."
2. **Statement, same paragraph** (needed). For root classes cite Tumanova 2013 (retract of both factors) and Tumanova 2019 (tree products), with Sokolov--Tumanova 2016 as related. Add: "Amenable groups are not a root class; that case is proved here."
3. **Statement, "What this answers"** (should change). "the right replacement is 'residually a finite `p`-group'" claims too much. Write "a replacement that works is ...", and add that "residually torsion-free nilpotent" works too: Theorem 6.3 of arXiv:2606.27528 can take the place of Lemma 1, and
   Lemma 2 and Section 3 use nothing else about `C`. I checked this. So `Hbar_k` is residually torsion-free nilpotent for `G = Z^2` and for the Heisenberg group.
4. **Statement, the quotation.** Add an ellipsis after "further ideas". Cite the journal version: J. Comb. Algebra 3 (2019), 41--70. I did not compare the page number or the remark with that version.
5. **Corollary 2** (optional, stronger). For `G` residually a finite `p`-group, `Hig_k(G,phi)` is residually a finite `p`-group *if and only if* `k` is a power of `p`, because `t` has order `k`.
6. **Proposition 3** (optional). Say that the obstruction is torsion of two coprime orders, and that it occurs already for `A = B = 1`, `G = Z/6`.
7. **Proof, Lemma 1, Step 1** (optional). After the choice of `N`, `N'` add "(`N = V` or `N' = V'` if there are no such letters)".
8. **Proof, Section 4** (optional). After "it survives in the cyclic group `H/Gamma`" add "which is in `C` in each case considered".

## Second look at the corrected text

I read both edited files again, against the texts and notes from the first look. No new searches. Theorem 1, Corollary 2, Proposition 3 and their proofs are unchanged apart from the two additions, and the verdict stays "correct".
**One passage must be changed (item 1). It follows a wording that I proposed in section 6, item 3; that proposal was too broad.**

1. **"What this answers"** (needed). Theorem 1.1 of Kassabov, Kuperberg and Riley is about both `Hbar_k` and `Hig_k`. The two replacements named do not work for `Hig_k` in general: it has the element `t` of order `k`. So `Hig_k` is never residually torsion-free
   nilpotent, and it is residually a finite `p`-group only if `k` is a power of `p`.
   * Replace `a replacement that works is "residually a finite `p`-group" for one fixed prime `p`.` by
     `a replacement that works for `Hbar_k` is "residually a finite `p`-group" for one fixed prime `p`; for `Hig_k` it works exactly when `k` is a power of `p`, since `t` has order `k`.`
   * Replace `"Residually torsion-free nilpotent" also works:` by
     `For `Hbar_k`, but not for `Hig_k`, "residually torsion-free nilpotent" also works:`
2. **"Known before", first citation** (small; also my wording). The proof in Allenby and Tang 1989 that I read (Theorem 3.4) is for four free abelian groups of finite rank with cyclic edge groups; the abstract announces finitely generated abelian groups. The general case is Kim 1992, Theorem 2.12. Replace
   `(Allenby and Tang, Canad. Math. Bull. 32 (1989), 11--17; Kim, Bull. Austral. Math. Soc. 45 (1992), 453--462)` by
   `(Kim, Bull. Austral. Math. Soc. 45 (1992), 453--462; before that Allenby and Tang, Canad. Math. Bull. 32 (1989), 11--17, for four free abelian groups and cyclic edge groups)`.
3. **"Known before", Tumanova** (small). I saw only the abstracts of both papers. Add `(abstracts seen)` after `699--708`, unless the author has read the papers.
4. **"Literature check"** (small). I did not read Chapman and Lubotzky, one of the two citing papers listed by OpenAlex. Keep `the papers citing arXiv:1712.07191` only if the author looked at it.

**Checked and right.**
* **The paragraph on published counterexamples.** The three examples it uses are as described: four groups, cyclic edge groups, trivial intersections. No `pi_i` exists. The scan garbles exponents, so I recomputed them from the arguments in the papers.
  * 1989, Example 3.1: edge generators `a` and `b^(-1) a^2 b`. In `A x B`, which is abelian, `pi(b^(-1) a^2 b) = pi(a)^2` lies in `A`, but it should be a nontrivial element of `B`.
  * 1994, first example: `h = a^2 c^7`, `k = a^3 c^7` with `c = [a,b]` (this fits the relation `c^7 = h^3 k^(-2)` and the number `65 = 81 - 16` in the paper). `pi(c) = 1` gives `pi(h)^3 = pi(k)^2`, so `h^3 = 1` in `A`; but `A` is infinite cyclic.
  * 1994, second example: `h = a b`, `k = a^3 b` in `Z^2` (this fits `a^2 = h^(-1) k`, `b^2 = h^3 k^(-1)`). They generate a subgroup of index 2. A homomorphism from `Z^2` to this subgroup that is the identity on it is injective, so it would embed `Z^2` in the subgroup and be the identity on
    `Z^2` after tensoring with the rationals. Impossible.
* **`Hbar_4` of the Heisenberg group is covered by Kim and Tang 1992.** As quoted by Allenby, the condition is that each edge group is maximal cyclic in the whole product, not only in the vertex group. It holds: the abelianization of `Hbar_4` is `Z^4` with the four edge generators as a basis, so none is a proper power. The
  two edge groups generate the whole vertex group, so the subgroup is isolated.
* **`Hbar_k(Z^2)` for all `k >= 4`:** Kim 1992, Theorem 2.12.
* **Amenable groups are not a root class.** Also directly from Gruenberg's condition: let `S` be the direct sum of all finite symmetric groups, `Y = S^Z` the full Cartesian power, `X` the extension of `Y` by the shift, and `Z_0` the kernel of one coordinate map `Y -> S`. `X/Y` and `Y/Z_0` are amenable, but the only normal
  subgroup of `X` inside `Z_0` is trivial, and `X` contains a free group of rank 2.
* The ellipsis in the quotation, the journal reference, and the sentence on Kim and Tang 1993 are right.
* **The two additions to the proof** ("(the whole group, if there are none)" and "which is in `C` in each case considered") are right.
