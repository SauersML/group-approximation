VERDICT: correct after repairs
REVIEWER: ref-hopf
PROVER: ga-open

The reader is an AI agent that had not seen the statement or the proof before. No human expert has read it. The repairs named below were then made by the prover; the reader has not looked at the repaired text again. Quotations refer to the first version.

Both parts of the theorem are proved. I found no gap in Sections 1 to 5. Section 6 is right against the printed paper: `B` there is isomorphic to `S x B`, and Lemma 4.1 and Proposition 4 are false. All repairs below concern sentences, not the mathematics. Findings 1 to 5 are sentences that say more than is proved, or that are not exact about another paper; they should be changed before the page goes up. Findings 6 to 11 are small.

## Findings

**1. Claim page: "It settles, with a complete proof, for which pairs of the simplest kind the Hopf property passes to products."**
Not proved. The theorem gives one sufficient condition (one factor has finitely many primes) and one pair for which the product fails. It does not say which pairs with infinitely many primes on both sides have a Hopf product; the page itself lists the square `A x A` as open. The theorem survives.
Repair: "It gives a complete proof that the Hopf property does not pass to direct products of finitely generated groups with trivial centre, and that it does pass if one factor has only finitely many primes."

**2. Claim page: "it shows what kind of information the space of primes has that the primes alone do not have: in part 1 all isolated primes of `A`, `B` and `A x B` are the same group `S`; only the way in which they accumulate decides whether a group is Hopf."**
Not proved by the example given. The primes that are not isolated differ. The constant sequence `+++...` gives a prime `S_y` of `A` and not of `B`, and `---...` gives `V`, a prime of `B` and not of `A`. So `A` and `A x B` do not have the same primes, and "only" is not justified.
Repair (true, and stronger): compare `A x B` with `A x V`. The groups `S_y`, `y` in `X`, are, up to isomorphism: `S` (all `w^(n)`), one group for `+++...`, `V` for `---...`, one group for all steps from `+` to `-`, one for all steps from `-` to `+` (by `S_(Ty) = S_y`). Both kinds of step occur infinitely often in `X_+` and in `X_-`. So `A x B` and `A x V` have the same primes with the same multiplicities. But `A x V` is Hopf by part 2, and `A x B` is not Hopf. The difference is that `V` is an isolated prime of `A x V` and a limit of isolated primes in `A x B`. This proves the point that the page wants to make.

**3. Claim page, on arXiv:1806.03447: "The proof there begins with the assumption that every factor is a product of finitely many indecomposable groups."**
Not exact. The proof begins: "Without loss of generality we may assume that each of the factors Γi is not decomposable as a direct product, because if some Γi is a direct product, then every factor of Γi is again Hopfian and has trivial center." That is a reduction, not a stated assumption. The reduction is valid if every factor is a finite product of indecomposable groups, and not in general.
Repair: "The proof there begins with a reduction to factors that cannot be decomposed. This is possible if every factor is a product of finitely many indecomposable groups, but not in general."
Two additions would be fair to the author. (a) The main results of that paper, Theorem 1.3 and Corollary 1.4, are not touched either: Theorem 1.3 does not use Theorem 1.7. Corollary 1.4 uses from its proof that surjections permute the factors, but only for groups of closed aspherical manifolds, where the finite decomposition exists. (I read Sections 1 to 3 of the text.) (b) Only version 2 on arXiv was read; the published version is J. Pure Appl. Algebra 224 (2020), 1102-1114. Say so, or look at it.

**4. Claim page, on the 1974 paper: "what has to change is the choice of the two sets."**
More than is proved. The page changes everything: the simple group, the group `G` and the two sets. (In the 1974 paper the set `P_1` also enters the definition of `S`, by the permutations ρ, σ, τ.) It is not shown that Camm's groups with sets that have longer and longer runs give Hopf factors.
Repair: "what we change is the choice of the two sets (runs that get longer and longer), and also the simple group."
Also say what is known about Proposition 3 (`A` is Hopf) of that paper. The page says that Propositions 1 and 2 are not touched and that Theorem B was not checked, and is silent about Proposition 3. The error found does not touch it. I read its printed sketch only lightly.

**5. Claim page, credits.** Two facts are missing.
(a) A. L. S. Corner, *Three examples on hopficity in torsion-free abelian groups*, Acta Math. 16 (1965), 303-310, has Hopf abelian groups with a product that is not Hopf, and a Hopf abelian `A` with `A x A` not Hopf. (I take this from the text of arXiv:1806.03447, page 8; I did not read Corner.) This belongs in "What was known", and next to the open question about squares: without "trivial centre" and "finitely generated" the answer there is no.
(b) The question on `A x Z` needs a reference. Search results point to R. Hirshon, *On hopfian groups*, Pacific J. Math. 32 (1970), which also seems to contain the answer "yes" for periodic, so for trivial, centre. I saw only search summaries. The statement for trivial centre is correct in any case: a surjection of `A x Z` maps the centre `Z` into itself, so it induces a surjection of `A`, which is injective; then the preimage of `Z` is `Z`, so `Z` is mapped onto `Z`.
Before the sentence "We found no correction" stays, somebody should look at R. Hirshon, *Misbehaved direct products*, Expo. Math. 20 (2002), 365 ff. It is listed as citing the 1974 paper. I could not see its text.

**6. Proof page, Step 1 of Proposition 8: "Let `P_y` be the set of points that `(g_i ... g_1)_y` maps to `p` or `p'` for some `i < l`."**
`i = 0` (the empty product) must be included, so that `p` and `p'` are in `P_y`. Otherwise "near every point outside `P_y` the map `g_y` agrees with an element of `V`" is false when `g_1` is some `c_τ`. The proof survives.
Repair: "for some `i` with `0 ≤ i < l`".

**7. Proof page, Step 4: "So `χ` is constant on the set of all large `i` for which these places are all in the same run."**
Can be read as "constant over all runs together", which is false in general (`λ` on `+...+` and on `-...-` can differ, and does). What is used is correct: if the windows of `i` and `i + 1` lie in one and the same run, then `χ(i) = χ(i+1)`.
Repair: "So for each run `R_l`, `χ` is constant on the large `i` for which these places are all in `R_l`."

**8. Proof page, Rubin's theorem.** Correct for `Q`, and it applies: `Q` is compact, Hausdorff and without isolated points, and `V_[a]` has dense orbits in `[a]`. Give the place in the paper. Later papers cite it as Corollary 3.5; the form with exactly one homeomorphism for locally dense groups is stated in M. Brin, *Higher dimensional Thompson groups*. (From search summaries; I did not open Rubin's paper.)

**9. Proof page, Section 5, "The primes", and the claim page, "For finitely generated groups with trivial centre, the condition in 2 says that `A` has only finitely many primes".** Both use the page `spectrum-of-a-group`, which I was not given, while `requires` is empty. So this translation is not checked. The theorem as stated in 1 and 2 does not use it, but the title of the claim ("has only finitely many primes") does. The computation of the direct factors of `G` (`H = G_U`) is correct.

**10. Proof page, Section 6, "Where the proof goes wrong".** Correct. It would be more friendly to a reader, and leave less room for doubt, to print the surjection itself. Let `θ : B -> B` be `θ(g)_t = g_(t+1)` if `t + 1` is in `P_2`, and `g_(t+2)` if `t + 1` is in `P_1`. So `θ` fixes `x_B` and `y_B`, and `θ(z_B)` is `y^20 z y^-20` at the places outside `P'` and `y^40 z y^-40` at the places `t = 2^r - 1`. It maps `B` onto `B` and its kernel is `S_1`.

**11. Tone.** Fair in both cases. The idea of the 1974 paper is credited, and "We have not seen the thesis" is said. One helpful fact is missing: the groups `A` and `B` of the 1974 paper have trivial centre (they are subdirect in powers of a simple group). So Theorem A of 1974 and Theorem 1.7 of arXiv:1806.03447, which cites it, already contradicted each other as printed.

## Does the argument prove too much?

No. For `G` itself take `U = X`. Everything up to Corollary 9 holds, so every surjection of `G` moves places by a bounded amount. The surjection of Lemma 3 is `φ(g)_y = u g_(Ty) u^-1`, with `f = T`, `η_y = u` and `ν(n) = n + 1`, so `C = 1`. The proof stops at exactly one sentence, "The distance from `R_k` to any other `R_(k')` is at least `k`". In `G` all runs are present, neighbours have distance 1, and `ν` carries the last place of `R_k` into `R_(k+1)`. The same happens for the group `B` of 1974: there the gaps between the runs of `P_2` have length 1, and `ν` jumps over them.

Other tests that the theorem passes:
- `S x A` must be Hopf by part 2, although `S x G` is isomorphic to `G`. No conflict, since `A` is not isomorphic to `S x A`.
- Dropping the last place of every run gives a clopen `W` in `X_+`. `G_W` is not isomorphic to `A`, because an isomorphism would give an injection of `R_k` into a set with `k - 1` elements for large `k`. This agrees with the theorem.
- An infinite direct sum of copies of one simple group is not Hopf, so it is not a counterexample to part 2 as a factor `B`.
- Part 1 contradicts Theorem 1.7 of arXiv:1806.03447 as printed, and its proof has the gap named in finding 3. I know of no other theorem that it contradicts.

## Checked in detail

- Section 1: `u` is in `V` and maps `E_m` to `E_(m+1)` for all `m`, across `E_-1 -> E_0` too; `c_σ^y` is a homeomorphism; formula (1) with `(Ty)_m = y_(m+1)`; Lemma 1; joint continuity on `Q x U`; Lemma 2 with both commutators, inside and outside `U`; Lemma 3.
- Section 2: Lemma 4 over `U'` and at a single point; the covering argument; Rubin's hypotheses for `S_y`; Lemma 5, with continuity of `f` and local constancy of `η_y(D)`.
- Section 3: germs of `V` at `p` (exponent of `u` is 1) and at `p'` (exponent -2, and all differences are even); Lemma 6 with a neighbourhood of `p` that is uniform in `y`; Lemma 7 at `p`, at `p'` and elsewhere.
- Section 4, every step. `P_x`, `D`, `v`, `j`, `j'`, `r`, `M`, `M'`, `L` and `C_0` depend only on `φ` and `x`. Only "for all large `k`" in Step 4 depends on `n`, and that is harmless, because `C = C_0 + r + 4` does not. What is taken from the points `w^(n)` near `x` (`η_y(p)` in `P_y`, `η_y(p)` in `Vp`, `j = 0`, `j' = 1`) is a statement about data that are constant near `x`, and such points exist in every neighbourhood of `x`. Corollary 9. The count for odd and for even `k`: the smallest distance between runs of the same sign is exactly `k`.
- Section 5: both cases, for arbitrary `B`. Case 2 does not even use that `A` is Hopf.
- Section 6: relations (5) from the printed ρ_t, σ_t, τ_t and `a^i p^ρ(i) = b^τ(i) q^στ(i)`, by hand; also the other relations in the proofs of Propositions 1 and 2, because `B = S x B` rests on them; the sets `P'`, `P''`, `s^2(P')`, `s(P'')`; `e` is not in `D_2` and `ω(e) = 1`.
- Claim page: the picture; the statement on aspherical manifolds (`Z^(d+1)` has cohomological dimension `d + 1`, and every factor is torsion-free).

Small calculation (`reader/ref_check.py`, my own code, exact; normal forms in the amalgamated product with the paper's ρ, σ, τ, and σ(14) = 13 chosen by me). Results:
- `u` maps `E_m` to `E_(m+1)` for `-8 ≤ m ≤ 8`, and formula (1) holds, on random sequences.
- For all `t < 140`: relations (5), the two other relations on page 178, and `w = (q, 1, 1, ...)` in Proposition 1 hold.
- For `t < 140`, `e` is not 1 exactly at `t = 1, 3, 7, 15, 31, 63, 127`. For `i = 1, ..., 8` and `t` in `P_1`, `t < 140`, the place `i` of `ω(e)` is not 1 only at `t = i + 1`, if that is a power of 2. So it is 1 modulo finite support.

The last lines of the script (the partition of `P_2 \ {1}` into `s^2(P')` and `s(P'')`) stopped at a wrong bound in my own test: 1023 lies outside my list of numbers below 1000. I corrected the bound but did not run it again. I checked this partition by hand: it is the one-line argument on the proof page.

## Checked only lightly

- Pages 6 to 9 and 14 to 20 of the 1974 paper (Propositions 3 and 4, Theorem B): read, not verified. That Camm's group with the paper's extra choices is simple is taken from the paper.
- arXiv:1806.03447: Sections 1 to 3, read once; the proof of Theorem 3.4 in detail.
- The statement of Rubin's theorem: from general knowledge and search summaries.

## Not checked

- `spectrum-of-a-group`; the paper of Dey and Neumann; Camm; Corner; Hirshon; the thesis of J. M. Tyrer; the published version of arXiv:1806.03447.
- The sentence on earlier searches (OpenAI's list, zbMATH, seven web searches).

## My web searches (five)

1. Tyrer Jones "Direct products and the Hopf property" finitely generated Hopfian groups direct product not Hopfian
2. Neofytidis "Anosov diffeomorphisms of products II" Hopfian groups with trivial center product Hopfian corrigendum
3. Hirshon direct product of a Hopfian group with infinite cyclic group Hopfian open question "hopficity" finitely generated trivial center square A x A
4. Rubin theorem 1989 "On the reconstruction of topological spaces from their groups of homeomorphisms" "locally dense" Corollary 3.5 isomorphism induced by unique homeomorphism Brin higher dimensional Thompson groups
5. Hirshon "Misbehaved direct products" Expositiones Mathematicae Hopfian groups finitely generated direct product examples

None showed a correction of either paper, or another pair of finitely generated Hopf groups with a product that is not Hopf. Not opened, but the title is close: *Hopficity of braided and labeled Thompson groups*, arXiv:2610.42050.
