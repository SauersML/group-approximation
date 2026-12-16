VERDICT: correct
REVIEWER: ref-20
PROVER: ga-inclusions

SHA-256, first 16 digits, of the files read:

- statement `finite-changes-touch-finitely-many-primes`: `a997bfb3550243b2`
- proof `characters-count-the-touched-primes`: `39e756b8d25ca80b`
- source `spectrum-of-a-group`: `0756f7d9ef0e642d`
- source `spectrum-of-a-group-proof`: `1221a461674995da`

Both theorems are proved, in the sharper form of the present text. This is the second round. The first round was on the versions `0451e98a59bb5346` (statement) and `1d8cbfcace92e596` (proof). I compared both pairs of files line by line; all changes that I asked for are now in the text (see the end), and nothing is left to change.

# What was checked, and how

Everything was checked by hand, line by line. I first assumed an error and tried trivial and finite groups, subgroups and quotients with a centre, and sets `E` and `F` that are empty.

## The quoted facts

- (F0) is Fact 0 of the source.
- (F1) is the definition of `N_x`, the local rule and item 3.
- (F2) is item 4. Theorem A of the source is stated for nontrivial groups; for `Y = ∅` the group of sections is trivial and `X(1) = ∅` is the convention of the statement. The centre of a group of sections of prime groups is trivial, because every germ map is onto. So nothing is missing in (F2).
- (F3) is not stated in the source in this form, but it follows: `G_U'` lies in `N_x`, so `G_U -> S_x` is onto, with kernel `G_U ∩ N_x`, the union of the `G_(U ∩ V)` with `x` not in `V`. The direct factors of `G_U` are the direct factors of `G` that lie in `G_U`.

## Theorem 1

- *The groups `Q_x`.* `Q_V` shrinks with `V` and `Q` is finite, so the smallest value is reached and is then constant. `Q_x` lies in `Q_V` for every clopen `V` that contains `x`. This is used later for `Q_(W_i) != 1`.
- *`G_U` in `K`.* Correct, by compactness and a disjoint refinement.
- *"If and only if".* Correct. A direct factor `G_U` is normal in `G`, so if it lies in `H`, it lies in all conjugates of `H`, that is, in `K`. Then `Q_V = 1` for all `V` in `U`, and no point of `U` is in `E`. As `E` is finite, it is determined by this property. So "the touched primes" is well defined.
- *`E` finite, with the bound.* Correct. `f_i` is not trivial on `G_(W_i)`, and the other `f_j` are, so the `f_i` are different and not trivial. There are at most `|Q|^d` homomorphisms from `G` to `Q`, and one of them is trivial. So `|E| < |Q|^d`. For `H = G` we have `Q = 1` and `|E| < 1`, so `E` is empty, as it should be. The trivial group `G` (`d = 0`) gives the same.
- *`E` closed.* The text no longer says this separately. It is needed only later, for the covering of `X \ E` by clopen sets, and a finite set is closed. The step "`G_U` is in `K`", which comes before the finiteness, does not use it.
- *The ideal in `X(H)`.* `G_U` is a direct factor of `H` by the modular law. A direct factor of `H` inside `G_U` is a direct factor of `G_U`, so the image of `t` is closed downwards. It is closed under unions, because joins are products of subgroups in both groups. As `E` is closed, the clopen sets that miss `E` cover `X \ E`. So the homeomorphism onto an open set is right, and by (F3) the primes are the same.
- *`H_E`.* `M` is the set of elements that are 1 on `E`, also when `E` is empty (then `M = G`). `M` lies in `H`. The second description of `M`, by the values on `F`, is correct: a clopen subset of `O` is compact, so it lies in one `t(U)` and is itself of this form. Sections over the closed set `F` extend, because a finite clopen partition of `F` is induced by one of `X(H)`. `H_E` is a quotient of `H`, so it is finitely generated, and (F2) applies.
- *`H_E` trivial.* This is allowed and does no harm. It happens for `E = ∅`, and also for `G = Alt(5)`, `H = 1`, where `E` is one point and `F` is empty.

## Theorem 2

- *Step 1.* `J` is an ideal. For `U` not in `J` the group `e_U(N)` is not trivial, so it is not central in the group `G_U`, which has trivial centre. So `[N, G_U]` is a nontrivial subgroup of `N ∩ G_U`, and `2^m <= |N|`. The map from `J` to direct factors of `B` keeps inclusions in both directions, because `q` is injective on `G_(U ∪ V)` for `U, V` in `J`. The image is closed downwards.
- *Good sets.* They form an ideal: clopen subsets are clear, and for disjoint good sets `T_1` and `T_2` are disjoint, so `D_1 x D_2` is a direct factor and `q` is injective on it.
- *`C`, `Z`, `C^U`.* `C` is normal of finite index and `C ∩ N = Z(N)`. Theorem 1 is applied to `B` and `q(C)`. Only its first half is used, so it does not matter that `q(C)` may have a centre; the text now says so. `G^U = N C^U`, and the kernel of `C^U -> B_U` is `C^U ∩ N = Z`.
- *(i)* `[c_1 c_2, c'] = c_1 [c_2,c'] c_1^-1 [c_1,c']` is right for the convention `[a,b] = a b a^-1 b^-1`. The values are in `C ∩ N = Z`, which commutes with `C`. So the map is a homomorphism in the first variable. It is trivial on `Z`, because `c'` is in `C`.
- *(ii)* The value is in `N`, because `B_(U_i)` and `B_W` commute, and in `C`, because `C` is normal. The map is a homomorphism, in general not trivial on `Z`. The quotient `f(C_i)/f(Z)` is a quotient of the finitely generated group `B_(U_i)` and has an exponent dividing `|Z|`. If it is not trivial, it has a quotient `Z/p` with `p` dividing `|Z|`.
- *(iii)* `C_i = Z D` follows from `f(C_i) = f(Z)`. `D` commutes with `G^W` by definition of `f`, with the `C_j` because (i) gives only trivial maps, and with `N`. `G^V` is generated by `G^W` and the `C_j`, because `N` lies in `G^W`. `G = N C_i G^V = N Z D G^V = D G^V`, because `D` commutes with `N`. So (F0) gives `G = D x G^V`, `D ∩ N = 1`, and `q(D) = q(Z D) = B_(U_i)`. Correct.
- *`E'` finite.* Lemma 1 is applied to `B`, once for each prime divisor of `|Z|`. If `Z = 1`, there are no such primes, cases (i) and (ii) cannot occur, and `E'` lies in `E_1`. The neighbourhoods of the points are chosen away from `E_1`; this is possible, because `E_1` is finite. This is now the only place where Lemma 1 is used, and it does not depend on the new proof in Theorem 1.
- *Step 3.* Both homeomorphisms take a clopen subset `T_0` of `T` to the clopen set that belongs to `q(G_(T_0))`, so they agree on `T`. The count is right. Together: `|F| <= |E| + |E'|`.

## Examples and the centre

- *Equal parity.* `P` has index 2 in `F x F`, and `F_0 x F_0` has index 2 in `P`. The proof that `P` is prime is complete. `F_0` is free and not cyclic, so it is prime.
- *`Sym(5)`.* The three projections are onto, `Sym(5)` is prime, and three coordinates divided between two nontrivial factors leave one factor with exactly one coordinate. The product of the signs then gives the contradiction. The kernel is `Alt(5)`, and the projection to `F x F` is onto.
- *The centre.* Both directions are right, for every group.

## Title, statements, "What this means"

- The title does not say that `H` and `G/N` should have trivial centre. It is still true as a sentence about the primes of `G`. `G_U` is a direct factor of `H` in every case. In Step 1, `N` lies in `G_U'`, so `G_U N ∩ G_U' = N (G_U ∩ G_U') = N`, and `q(G_U)` is a direct factor of `G/N` even if `G/N` has a centre. The theorems themselves state all assumptions.
- First point: follows from Theorem 1.
- Second point: the statement it cites was not given to me. The word "nonempty" is needed and is now there: `X(1) = ∅`, and a group in which the trivial subgroup has index 2 is `Z/2`, which is not prime.
- Third point: follows from Theorem 2.
- The new title of the proof, "infinitely many homomorphisms to one finite group", is right. In Theorem 1 the finite group is `Q`. In Step 2 of Theorem 2 it is `Z/p` for one of the finitely many primes `p` dividing `|Z|`. The set `E` of Theorem 2 is bounded in another way, by `|N|`; the title does not deny this.
- The attribution is right as far as I can check it: the sentence about the referee, and the sentence about the papers on Boolean powers, which agrees with the excerpts that I saw.

# The shorter proof that `E` is finite

The first version used a limit point of `E`, abelian subgroups of `Q` and Lemma 1. That proof was correct too. The shorter one, which counts homomorphisms from `G` to `Q`, was proposed in the first round of this review and is now in the text. The idea appeared in a comment that the search tool added to its results; I checked it myself.

# Earlier source

Nine web searches on 16 December 2026: six on the topics below, and three later ones on the papers about Boolean powers. I read only result lists, excerpts and summaries, and opened no paper. The topics were:

1. direct factors of a group without centre inside a subgroup of finite index;
2. direct decompositions up to finite index or finite normal subgroups;
3. Pierce sheaves, groups with trivial centre and subgroups of finite index;
4. the local decomposition lattice and virtual direct factors;
5. lifting direct factors from `G/N` to `G` for a finite kernel;
6. subgroups of finite index in Boolean powers and in groups of sections over a Boolean space.

None of the results stated Theorem 1 or Theorem 2. The nearest ones:

- Caprace, Reid, Willis, [arXiv:1304.5144](https://arxiv.org/abs/1304.5144): direct factors of subgroups of finite index, up to commensurability, form a Boolean algebra under a condition on the quasi-centre. That is a neighbour of Theorem 1, not the finiteness.
- Cornulier, de la Harpe, [arXiv:math/0507366](https://arxiv.org/abs/math/0507366): uniqueness of decompositions, and bounds for linear groups.
- J. B. Wilson, [arXiv:1005.0548](https://arxiv.org/abs/1005.0548): when a decomposition of `G/N` lifts to `G`, for finite groups.
- Neumann, Yamamuro, [Boolean powers of simple groups](https://doi.org/10.1017/S1446788700027749) (1965): normal subgroups of the Boolean power correspond to ideals of the Boolean ring. Mayr, Ruskuc, [arXiv:2404.17322](https://arxiv.org/abs/2404.17322): congruences of filtered Boolean powers of finite simple non-abelian Mal'cev algebras. Apps, [Boolean powers of groups](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/boolean-powers-of-groups/EB5C626905146CCFA94790C2EDCEE982) (1982): isomorphisms, automorphisms and characteristic subgroups. A special case of Theorem 1 could be in one of them; I saw only excerpts. (Correction: the first version of this review said that Apps treats normal subgroups. The excerpts do not say so.)

The proof of the finiteness in Theorem 1 is short, so it may be known without a clear reference. The words "we found no earlier source, in a short search" are fair.

# Not checked

- The cited statement `every-space-of-primes-lies-below-one-prime`. It was not among the files.
- The source page beyond its definitions, Section 1 and items 1 to 4 of Theorem A. Those parts I read and found correct. Theorems B and C there are not used here.
- The full texts of the papers above, and the author's own searches.

# Changes asked for in the first round

All of them are now in the text.

- Required, in the statement: "any nonempty spectrum" in place of "any spectrum".
- Optional, in the proof: the neighbourhoods in Step 2 do not meet `E_1`; only the first part of Theorem 1 is used for `q(C)`; `K` is the intersection of the conjugates of `H`; the shorter proof that `E` is finite.
- In the attribution: the papers on Boolean powers are described by what the excerpts say.

No further changes are asked for.
