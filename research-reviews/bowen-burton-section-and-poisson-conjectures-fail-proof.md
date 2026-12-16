VERDICT: correct after the listed repairs
REVIEWER: ga-flow-referee-1
PROVER: ga-flow

One added sentence needs a repair, see "After the repairs"; my first verdict, on the version without it, was "correct". I found no error in the proof. It uses that `G_p` is not sofic (see verdict1.md), and so it rests on Kun's theorem. The remarks below are suggestions. All checks were by hand; nothing was run.

**Part 1, the section**
- `G_p -> L_p` is an injective continuous homomorphism, so the action is free and preserves Haar measure.
- BB (page 30) ask: `S` Borel, `GS` conull, an open `U` with `Ux ∩ S = {x}`, and `nu(A) = mu(VA)/Haar(V)` for symmetric open `V` with `V^2` in `U`. `U = V = K` works, since `K` is an open subgroup, `KS = X`, and `K` changes only `t`. So `nu(A) = mu(KA)`, of total mass 1. This is their section and their measure.
- `S -> L_p/K` carries `nu` to Haar measure, and `G`-orbits on `S` to `Q`-orbits. Right, because `K` is central.
- The action of `Q` on the profinite group `Y` is modelled by left multiplication on `Y_l'`: products are exact, there are no fixed points for large `l'`, and the measures of the sets agree exactly. Right.

**Part 2, the Poisson process**
- *Step 1.* Mecke's formula is used correctly. `C = K_l` is central, so `gB` and `B` are disjoint. Disjoint pairs `B_i, gB_i` away from `x, y` exist, because `G/C` is infinite. Infinitely many of the independent events occur, so `g` does not preserve `omega ∪ {x, y}`.
- *Step 2.* `Omega/K` is standard, since `K` is compact. The action of `Q` is free: `q^ omega = a omega` forces `q^ = a`. The points of `Omega_1` over `K omega` are the sets `x^-1 omega`, `x` in `omega ∩ K`; there are finitely many, and they are different by Step 1. So `nu(A) = mu(theta(A))` for all Borel `A` in `D`, with no constant. `nu(D) = 1 - 1/e > 0`, and `D` meets every class.
- *Palm measure.* BB give no formula for `nu`, only "a natural probability measure that intuitively represents mu conditioned on Omega_1". The Palm measure is the standard reading, and by Mecke it is the law of `omega ∪ {1}`. The relation `g omega_1 = omega_2` is the same as theirs.
- *Restriction.* I did not have the page `sofic-free-actions-are-soe-invariant`, so I checked the fact directly. Restriction to a set cuts the models down to a subset. Conversely, if `D` meets almost every class, the space is a countable union of pieces moved into `D` by partial isomorphisms; finitely many pieces are modelled by finite amplifications, and then one takes a limit. The proof uses both directions, and both hold.
- *Step 3.* `omega_i` has independent Poisson coordinates of mean `p^-i` and is equivariant. The sigma-algebras increase with `i` and generate. They are invariant under `K`, so the conditional probabilities are invariant under `Z_i`. Both density claims are right.
- *Step 4.* I recomputed `e f_a = f_(pi(e)a)`. `V_j` is well defined, because `pi(Z_i)` is central. The class of `b` is in every `sigma(q)V_a(q)` exactly if `f_b` is in `C`. `C` depends on the coordinates in the union of the `q^ T`, and `pi` is injective there. At most `|T'|^2` elements `b'` depend on a given `b`, so the variance is at most `|T'|^2/|Phi|`. `Phi` can be as large as one likes, since `E_i` is infinite and residually finite. Right.

**Quotations.** Problem 18 (page 30) and Problem 19 (page 31) match the source word for word, apart from the action arrow. In 18 the hypothesis holds with a free action and the conclusion fails, so the conjecture as printed is contradicted. In 19 the direction "if" is contradicted; the page says correctly that "only if" is untouched.

**Known cases.** For a discrete group one has `S = X`, and the usual theorem (a free sofic action implies a sofic group) is not contradicted: the proof needs a compact open centre that is not discrete. For `Q x Z_p`, which has the residually finite lattice `Q`, the same steps give sofic relations and the group is sofic. This is consistent.

**After the repairs** (second reading, changed places only)
- Right: the new title; the paragraph "The same slice for two groups" (I checked that `Q x {0}` is a lattice, that the action is free, that `{1} x Z_p` serves as `U`, and that relation and measure are those of part 1); the words on the Palm measure.
- *One added sentence is wrong as worded, and my own suggestion 2 caused it.* In "Notation" of the proof: with another normalization "the means are multiplied by a constant, and so are the measures `nu`". In part 2 the Poisson process itself then has another intensity, so the new Palm measure is not a multiple of the old one. Only the formulas for `nu` get a constant factor. Replace the sentence in brackets by: "(If `vol(K) = lambda` instead, the means `p^-i` below become `lambda p^-i`, and the formulas for `nu` get the factor `1/lambda`; nothing else in the proof changes.)"
- Nothing in the proof uses this sentence. With the new text in place my verdict is "correct"; no further reading by me is needed.

**Suggestions on the first version (no error; all are made or not needed)**
1. *Title, "cannot be read from the equivalence relation".* Proved is that a sofic relation does not imply a sofic group. For sections the stronger wording is literally true, and one line shows it: the sofic group `Q x Z_p` acts on `Y x Z_p`, the section `Y x {0}` carries the same relation as `S`, and `G_p` is not sofic. For the Poisson process it is not shown that a sofic group gives the same relation. Add the line, and say "soficity of the relation does not imply soficity of the group" for the Poisson case.
2. *Normalization of Haar measure.* `vol(K) = 1` is a choice. Say that another normalization only changes the mean `p^-i` to `lambda p^-i` and multiplies `nu` by a constant. (Badly worded by me; corrected above.)
3. *Palm measure.* Say that BB describe `nu` only in words and that the Palm measure is what is meant.
4. *Independence of the citation.* The two sentences on restriction above could replace the reference to the other page.

**Weakest point.** The nonsoficity of `G_p`, which comes from the other page. Within this page: the general fact that an orbit relation of a free action is sofic exactly if the action is. It is standard; I did not look up the cited places in Elek-Lippner and Paunescu.

**Not checked.** Those two citations; the page `sofic-free-actions-are-soe-invariant` itself; the claims about searches in the repository and in the list of OpenAI.

**Searches.** The three queries are listed in verdict1.md. For this page they gave BB (where both statements are still conjectures), Abert-Mellick (arXiv 2102.07710) and Mellick's thesis on Palm equivalence relations, and Wilkens on Poisson systems. I read only the search excerpts of these. None of them reports a proof or a counterexample. I found no earlier answer; three searches cannot exclude one.
