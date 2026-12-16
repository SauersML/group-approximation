VERDICT: correct
REVIEWER: slow-ref-2
PROVER: op-fluids

sha256 of the reviewed files (revised version, checked completely against the first one)

- claim `op-locally-finite-simple-groups-have-slow-generators.md`: `7f8ee2b0ee93ae2e71bd5a72cc698d153a5bbcef367d5cc0bd8909ad7b2b7bf0`
- proof `op-locally-finite-simple-groups-have-slow-generators-proof.md`: `c6cc253dc4e2d796683fb4e6e6126a84ab3688dde333c9558cb76a097bb258d6`

First version, read line by line: claim `2014756bfeede9db3eab38e9ac78e23e714afc3dacb2e28295282157966690d1`, proof `72900fe52172d795fb7c70041005d41e4d3fb3b4a0afd6e851c23d8f41ed35f8`.

Taken as given: part 2 (countable infinite linear groups) of `op-slow-generators-from-equations-or-topology`. Cited theorems used without re-proving them: the classification of finite simple groups, Mal'cev's local theorem, Witt's theorem. Everything else was checked line by line. I found no gap in the mathematics. The corrections that I required in the first version concerned wording and sources; all of them are made.

## Step 1

- *Independence.* The set `{y ∈ K_i^M : y_1…y_M = h}` projects bijectively to any `M − 1` coordinates, since `y_l = (y_1…y_{l−1})^{-1} h (y_{l+1}…y_M)^{-1}` and `h ∈ H ≤ K_i`. The choice made is uniform on this set. So any `M − 1` coordinates are independent and uniform.
- *Short words.* A word with at most `j ≤ k = M − 1` letters contains at most `M − 1` of the `y_l`. Reading the letters from `F ∪ F^{-1}` between them gives an expression; a product of a subsequence of its coefficients is a product of at most `j` letters from `F ∪ F^{-1}`. So `D(W) ⊆ F^{(j)}` and `g_j ∈ H ∖ D(W)`.
- *Finitely many events.* `F ∪ {y_1, …, y_M}` as a formal alphabet and the lengths are finite and do not depend on `i`. A finite sum of probabilities with `lim_U = 0` has limit 0, and `K_i ⊇ H` for all large `i`. So one `i` serves all of them.
- *The union.* An element of `X^{(j)}` lies in `F_k^{(j)}` for some `k ≥ j`, so `g_j ∉ X^{(j)}` for all `j`. The case `k = 0` is covered by the last sentence, which also chooses `g_1`.
- *Contraction.* A subsequence product of the contracted expression is one of the old expression (use both or none of `f_{t−1}, f_{t+1}`, and omit `f_t`). So `D` does not grow.
- *Lemma 2.* `X` is invariant under conjugation and contains `x_0 ≠ 1`; simplicity gives generation; `ℓ ≤ nc` on products of `n` elements; `ℓ` is unbounded. Correct.

## Step 2

- *Lemma 3.* `L ∩ T = 1`: an `x ≠ 1` in it would give `N = ⟨x^{L_2}⟩ ⊆ T`. `T` exists because `N ≠ 1`, and `N/T` is a chief factor of `L_2`, hence a direct product of simple groups. `K` embeds in `N/T`, so some projection is not trivial on `K`. `M'` is the kernel of a homomorphism on `N = K'`, so it is normal in `K'`. As `L ≤ N`, the group `M' ∩ L` is normal in `L`, and the choice of `L` turns one `x ≠ 1` in `K ∩ M'` into `K ⊆ M'`, a contradiction. The iteration starts with any finite `K ≠ 1` and is correct.
- *Abelian factors.* `S` can be abelian only if `K` is. `G` is not abelian, so a finite nonabelian `H` embeds in `Q_i` for large `i`, and these `Q_i` are not abelian.
- *Subsequences.* For `i < j`, `M_j ∩ K_i ⊆ M_j ∩ K_{j−1} = 1`.
- *Classification.* `|Q_i| → ∞` removes the sporadic groups and alternating groups of bounded degree. The rest is exactly (a), (b), (c) after a further subsequence.
- *Case (a).* Matrices commuting with all matrices are scalars, so `Q_i` acts faithfully on `n_i × n_i` matrices. Chevalley groups are by construction groups of automorphisms of a Lie algebra of dimension at most 248, and the twisted groups are subgroups of them. Mal'cev's theorem (ultraproducts of fields) allows different fields and characteristics for different finite subgroups, as long as the degree is bounded.
- *Comparison of probabilities.* `K_i → Q_i` sends the uniform distribution to the uniform one, `H` embeds, and `W(z) = g` in `K_i` implies the same equation in `Q_i`. `D(W)` and `g ∉ D(W)` are not changed by the embedding.

## Step 3

- *Dichotomy.* `α` is subadditive and invariant; its zero set is normal, so it is `G` or `1`.
- *What is known.* At every moment the information is a list of at most `Nr − 1` pairs `(p, z_s p)`. Given it, the `z_s` are independent, each uniform on the even permutations that extend its partial injection. `(m − 2)`-transitivity gives the uniform distribution of a new value on the points that are not yet used. The choice of the next point depends on the past only, so this is legitimate.
- *Event `C`.* There are at most `Nr` steps, each with at most `(N + Nr)|H|` forbidden points among at least `m − Nr`. `C` includes the orbits of all `x^b`, also with `b > a`; this is needed for the first claim and it is there.
- *Fresh after fresh.* After step `t` the known points are those known before, together with `x_t` and `u_t`. Outside `C`, `f_{t−1}u_t` is in the orbit of `u_t`, which meets none of the earlier ones and not the one of `x_t`. So it can only be `u_t` itself, and there the value is known only for the inverse letter. This is a pinch whose middle fixes `u_t`. Correct.
- *The product bound.* Let `B_a` be the event that the path of `x^a` has only fresh steps or that `C` has happened by its end. Given the first `a − 1` paths, `P(B_a) ≥ (β/2)^{r−1} ≥ γ`, by going through the steps. Hence `P(no B_a) ≤ (1 − γ)^N` by successive conditioning, without independence. If `W(z) = g` and `C` does not happen, then no `B_a` happens. So the bound `(1 − γ)^N + c/m` is right.
- *Second case.* If `t` is the largest pinch, the steps `r, …, t + 1` form an expression without pinches, so they are fresh outside `C`; this is where the order matters. The bound `|supp(f_t)|/(m − r) + c/m` does not depend on `x`. The later steps use the same `z_s` in both expressions, so the values agree. The number of contractions and all expressions depend on `W` only, not on `i`. The last constant is in `D(W)`, so it differs from `g` at some point of `Ω`, which may depend on `i`; the uniformity in `x` covers this.
- *Attempts to break it.* `z f z^{-1}`, commutators `f z f^{-1} z^{-1}`, nested pinches with middles that become trivial only after a contraction, supports of size about `√m` (then `α = 0` and the second case applies), elements that move half of the points (first case). In each case the limit is 0 for `g ∉ D(W)`, and in the second case the value at a given point is, with probability near 1, that of the contracted expression.

## Step 4

- *`ρ_i`.* Independent of the preimage, zero only for scalars, invariant; subadditive by the identity in the text. `{ρ < ∞}` is a normal subgroup.
- *The homomorphism `λ`.* Two values `λ ≠ λ'` would give eigenspaces that intersect in 0 and have dimension at least `n − B` each, so `n ≤ 2B`. The same argument with `2B` and `B` gives multiplicativity for `n > 3B`. The kernel of `ĥ ↦ λ(ĥ)^{-1}ĥ` is the group of scalars in `Ĥ`, so `σ` is faithful on `H`.
- *Elementary abelian subgroups.* Even permutation matrices have determinant 1 and preserve the standard hermitian form; a unitary space over a finite field has an orthonormal basis. For `Sp` and `Ω` the totally singular subspace has dimension `e ≥ n/2 − 1`, `Alt(e)` acts on `E ⊕ E^*` and trivially on a complement, and as a perfect group it lies in `Ω`. For `e ≥ 5` it meets the scalars trivially. This is a statement on abstract groups, so it does not matter whether `ℓ` is the characteristic of `Q_j`. The rank is at least `⌊e/3⌋` for `ℓ = 3` and `2⌊e/4⌋` for `ℓ = 2`.
- *`R`.* A Sylow `ℓ`-subgroup of the preimage maps onto the elementary abelian quotient of rank `c_j`, so `R` needs at least `c_j` generators.
- *`c_j ≤ 2D`.* `R` is completely reducible over the algebraic closure since `ℓ` is not the characteristic; it is faithful on the sum of the nontrivial summands; irreducible representations of `ℓ`-groups are monomial; a finite subgroup of the diagonal group has at most `D` generators. For the permutation part I checked a direct proof, since only `ℓ`-groups occur: let `P ≤ Sym(D)` be an `ℓ`-group and `O` an orbit of size `ℓ^s > 1`. There is a system of blocks of size `ℓ` in `O`, the kernel on the blocks acts on every block as a subgroup of `C_ℓ`, so it contributes at most `|O|/ℓ` generators; by induction the image on `O` has a subnormal series with elementary abelian factors of total rank at most `|O|(1/ℓ + 1/ℓ² + …) ≤ |O|`. The kernel of `P → Sym(O)` acts on the other points. So `P` has at most `D` generators.
- *The average.* `Σ_h dim Fix(hc^i) = Σ_h dim Fix(h)` for every `i`, and for fixed `h` the `ℓ` fixed spaces are eigenspaces of `h` for the different eigenvalues `ζ^{−i}`. So the average on `Y` is at most `dim Y/ℓ`, and the average of `rk(σ(h) − 1)` is at least `D(1 − 1/ℓ) ≥ D/2 ≥ c_j/4`.
- *Changing characteristic.* For each `j` one single `i` is used, and `ℓ` is chosen for this `i`. The two possible values of `c_j` both tend to infinity. So nothing is needed on the characteristics.

## Step 5

- *`I = S·I_D`.* `SL` and `Sp` are clear. `SU`: `D^⊥` has radical `D ∩ D^⊥`, so for large `n` it contains an anisotropic vector `w`, and the isometries supported on `kw` have all determinants of norm 1. `Ω`: `I/S` is abelian and generated by images of reflections; this image depends only on `Q(w)` by Witt's theorem; `D^⊥` contains a hyperbolic plane, on which `Q` takes every value; the reflection in `w` fixes `w^⊥ ⊇ D`. In characteristic 2 this works for even `n`, where the polar form is nondegenerate; odd `n` was replaced by `Sp`. The exception `O_4^+(2)` is excluded by `n` large.
- *Uniform extension.* `S` is transitive on the isometric embeddings of `D` and of `D + kx`, so the restriction is uniform, and given `ẑ|_D` the vector `ẑx` is uniform on the admissible extensions.
- *The count.* The coset `u_0 + R^⊥` is not empty and has dimension at least `n − a`. A complement of the radical in `R^⊥` is nondegenerate of dimension at least `n − 2a`; its Witt index is at least `(n − 2a − 2)/2`. The formula for the value at `u_1 + e_1 + e_2` is right, since the form vanishes on `E_1` and on `E_2`. The bad `e_1` is unique by duality. For the others a nonzero linear map to `k`, or a nonzero trace map to the subfield, is onto, so the proportion is at least `1/|k|`. With `|k| ≥ 2` and `1 − |k|^{−e} ≥ 1/2` we get `|k|^{n−a−2}`, and after removing `|k|^a` vectors still `|k|^{n−a−3}` as soon as `n ≥ 2a + 3`. This holds for all fields, also for `F_2, F_3, F_4`.
- *What is known.* Before step `t` each `ẑ_s` is known exactly on the span `D_s` of the points used, and `D_s ⊆ A_t`, also for the image side, since `u_{t'} ∈ A_t` for `t' > t` (here the preimage of 1 is 1). The same variable with the same sign adds only `x_t ∈ A_t` to the domain; the same variable with the opposite sign adds `u_t`. So the two cases in the text are complete.
- *Bad `u_t` at a pinch.* `(f̂ − λ)u_t ∈ A_t` for some `λ ∈ k`. There are `|k|` values `λ`, but only at most `|H|` are eigenvalues, because `f̂^{|H|}` is a scalar. The eigenspaces have dimension at most `n − ρ_i(f)`. The sum in the text is right. The exponents `2a + 4 − n_i` and `2a + 3 − ρ_i(f)` tend to `−∞`, and `|k| ≥ 2`, so the bound tends to 0 uniformly in the field.
- *Projective equality.* `W(z) = g` in `Q_i` implies `Ŵ(ẑ) = cĝ` with a scalar `c`, so `f̂_0u_1` is one of at most `|k|` vectors. The final bound is right.
- *Why finitary examples do no harm.* Transvections and stable classical groups have `ρ < ∞` and are treated in Step 4. Diagonal embeddings give `ρ = ∞`, even if `ρ_i(x)/n_i → 0`, and only `ρ_i → ∞` is used here.

## Computations

Own code, standard library only. They illustrate single steps and prove nothing for general `n`.

- *Orbits of `Ω` on ordered bases of `D`* (`Ω` generated by random products of two reflections of the same value). `Ω_6^±(2)`, `dim D = 2`: 8 orbits, 8 isometry types. `Ω_5(3)`, `dim D = 1`: 3 and 3. `Ω_5(3)`, `dim D = 2`: 28 orbits, but 27 isometry types. The extra orbit comes from totally singular planes: there `D^⊥/D` is a line, `Q` misses a class of values on `D^⊥`, and `I = S·I_D` fails. In dimension 6 over `F_3` totally singular planes give one orbit for both types of forms. So the condition "`n` large compared to `a`" is needed, it is in the text, and with it the step is right.
- *Count of the vectors `u`.* Orthogonal forms over `F_2` (dimension 8) and `F_3` (dimension 7) and unitary forms over `F_4` (dimension 6); random and totally singular `R` for the orthogonal forms, one anisotropic and one singular line `R` for the unitary form: every prescribed set of values occurs, and the smallest count is always at least 5 times the bound `|k|^{n−a−3}`.
- *Permutations.* `W = h z f y h y^{-1} f z^{-1} f` with random `z, y` and products of 3-cycles `f, h`. The contracted value is `hf`. For support 6 of 400 points `W` differs from `hf` at 3.0% of the points, for support about 100 of 10000 at 2.0%, as the sum of the supports of the middles predicts; for half of the points at 74–75%. `W = hf` never happened. This agrees with both cases of Step 3.
- *Average fixed space.* Random monomial 2-groups and 3-groups of degree up to 9: the average on the nontrivial part is at most `1/ℓ` of its dimension, with equality in some cases, as in Step 4.

## The revised version

I compared both files with the first version, sentence by sentence.

- *Step 2, abelian `Q_i`; Step 3, definition of `supp_i(x)`; Step 5, isometric embeddings for `SL(V)`.* Correct.
- *Step 3, product bound.* The event "the path of `x^a` has only fresh steps, or `C` has happened by its end" has conditional probability at least `(β/2)^{r−1} ≥ γ`, whatever the past is: if `C` has already happened it is certain, otherwise go through the steps. If `W(z) = g` and `C` does not happen, it fails for every `a`. Successive conditioning gives `(1 − γ)^N + c/m`. Correct.
- *Step 4, `c_j` and `R`.* Now `c_j` depends on `j` only. `R` maps onto an elementary abelian `ℓ`-group of rank at least `c_j`, for the `ℓ` that belongs to the chosen `i`. The rest of the step uses only that `R` needs at least `c_j` generators, and `B ≥ c_j/4` for all `j` is a contradiction. Correct.
- *Claim, "Idea" and "What is used".* Correct. The elements of length at most `ℓ(x_0)` with `x_0 ≠ 1` are a slow generating set by Lemma 2.
- *Claim, "A second way, from the literature".* Both theorems are quoted correctly. "No mixed identity" in the second paper is for any number of variables and implies the one-variable notion of the first. For `Alt(Ω)` the support, and for the finitary classical groups, which act on spaces of infinite dimension, the rank of `x − 1` is finite, invariant, subadditive and unbounded; the elements of small length generate by simplicity. The groups of Lie type are linear. Correct.
- *Kourovka 16.88.* The quoted question "Does there exist a countably infinite group of finite width?" agrees with a search excerpt of the Notebook. It is equivalent to 18.83, because finitely generated infinite groups are no examples for either.

## Required corrections

None.

## Search (2026-12-16)

Searched with a web search engine, in these combinations: locally finite, countable, simple, with Cayley bounded, Bergman property, infinite width, finite width, infinite diameter; Kourovka 18.83 and 16.88; Khelif and countable groups; Hall's universal group with the same notions; Kegel covers and random elements; small systems of generators (Protasov, Banakh, Dikranjan); mixed identities with Bergman property and Cayley bounded; recent preprints on Kourovka problems. MathSciNet and zbMATH were not searched.

**Result: we found no earlier statement of the theorem, but a short derivation from the literature.**

- **arXiv:2206.10712** (Jarnevic, Osin, Oyakawa; version 2 of 29 April 2023). Read: pages 1–4. Definition 1.4 is the same notion of mixed identity (one variable) as in the companion claim. Corollary 1.6: "Every countable MIF group has an unbounded Cayley graph."
- **arXiv:2608.14537** (Bradford, Ersoy, Schneider, Thom; 14 August 2026). Read: pages 1–7, 21–30, 34–36. Theorem A is the list quoted in the claim. It uses Kegel covers, the classification, Mal'cev's theorem and J. I. Hall's classification of finitary simple groups. On the pages read there is no mention of generating sets, Cayley graphs or the Bergman property, and none of the usual papers on them is in the list of references.
- *The derivation.* If `G` is mixed-identity-free, use Corollary 1.6 (or part 2 of the companion claim). If not, `G` is on the list. For `Alt(Ω)` take the size of the support and for the finitary groups `rk(x − 1)`; both are finite, invariant, subadditive and unbounded, so Lemma 2 applies. The remaining groups are linear, so part 2 of the companion claim applies. I checked this derivation, taking the two cited theorems as stated. It is much shorter than the proof under review, but it rests on more. The proof under review is self-contained apart from the classification and standard theorems, so both are worth recording.
- J. Schneider, arXiv:1811.12154: unbounded Cayley graphs for `GL_n` and `SL_n` over infinite fields (seen in excerpts). This already covers `PSL_n` over infinite locally finite fields, because the image of a slow generating set of `SL_n(K)` in the quotient by the finite centre is slow.
- Another printed place of the general question, which the page of the open question could add: D. Dikranjan and I. Protasov, *Every infinite group can be generated by P-small subset*, Appl. Gen. Topol. 7 (2006) 265–268, Question 3(c): does every infinite group `G` have a system `S` of generators with `G ≠ (S·S^{-1})^n` for every `n` (read).
- arXiv:2612.16894 (centralizers in locally finite simple groups, December 2026): by its abstract not related.

## Optional remarks

- Claim, "A second way": the last case does not follow from the two papers. Better say so: "The groups in the last case are linear, so part 2 of op-slow-generators-from-equations-or-topology applies to them."
- Step 4: say that `ρ_i(x)` for `x ∈ G` is defined through the embedding of `K_{i−1}` in `Q_i`, as in Step 3. The citation of Jerrum can be replaced by the short argument for `ℓ`-groups above.
- Companion claim op-slow-generators-from-equations-or-topology, Priority: a comma is missing between arXiv:math/0411466 and arXiv:2206.10712.
- The letters `D` and `R` are used for several things (`D(W)`, a sum of dimensions, a subspace; a Sylow subgroup, a subspace).
