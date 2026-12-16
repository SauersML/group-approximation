VERDICT: correct
REVIEWER: ga-cite-exist-ref-10
PROVER: ga-cite-exist

I went through the present text of the route `fg-simple-weak-sofic-linear-sofic-via-near-scalar-covering` line by line, together with Section 3 of its artifact and the parts of `simple-group-psl-width-is-finite-field-linear-soficity-proof` that it uses. I found no error and no gap in the argument. It does depend on Theorem 4 of Nikolov--Schneider--Thom as a published theorem, and the text says so. I formed this verdict before looking for any earlier review.

## What I checked

- **Finite case.** In the regular representation a nontrivial `g` of order `o` has `|G|/o` cycles, so `rk(g - 1) = |G|(1 - 1/o) >= |G|/2` over any field. A constant sequence then gives the embedding. This includes cyclic groups of prime order. An infinite simple group is nonabelian, hence perfect. Correct.
- **Step 1 (collapse over a finite relation set).**
  - `R_inf` is countable because `X` is finite.
  - The block `Y` contains all images of `b_x - 1`, so it is invariant and has dimension at least `p_j`. Together with the common fixed space it spans, so every word is the identity on a complement. Its dimension is at most `2|X| p_j`.
  - Relators in `R_j` have normalized rank below `1/j` on `Y`, and one generator has at least `1/(2|X|)`. Every relation lies in `R_j` for large `j`, so the ultraproduct map is a homomorphism. It is injective by simplicity.
  - Fields and dimensions may vary, so the constant is uniform.
- **Step 2 (template).** It is exact in the free group, with `q_x` a word that is trivial in `G`. Correct.
- **Step 3 (weak models).** I opened arXiv:1703.06092v2. Definition 1, the remark after it (one may take lengths at most 1 and `delta = 1`), Example 1 (weakly sofic is the same as **Fin**-approximable) and Theorem 4 say what is used. A fixed relation is evaluated by a bounded number of approximate multiplications, so its length tends to 0.
- **Step 4, covering.** For nontrivial `h` with `l_i(h) <= 1/4`, the covering number is at most `c/l^c(h) + 1`. So `3/4 <= c l_i(h)/l^c(h)`, which gives `l^c(h) <= 4 c l_i(h)`. Correct.
- **Step 4, the new comparison of `l^pr` and `l^c`.**
  - `m = min(rho(h), n/2) >= 1`, because `h` is not a scalar and `n >= 2`.
  - *`n >= 8`.* (2.1) gives `nm log q - 2 log q - log 4 >= (nm - 4) log q`, for every `q >= 2`. Also `nm >= 8`, so `nm - 4 >= nm/2`. Dividing by `n^2 log q` gives `m/(2n)`.
  - *Against `l^pr`.* If `m = rho(h)`, then `m/(2n) = l^pr(h)/2`. If `m = n/2`, then `m/(2n) = 1/4 >= l^pr(h)/4`. So elements near the scalars and elements far from them are both covered.
  - *`n < 8`.* I opened arXiv:1102.3037. Proposition 1.24 says: if `C` is a proper subgroup of `S` then `|S : C| >= |S|^(eps(r))`, where `eps(r) > 0` depends only on `r = rank(S)`. There `S` is a finite nonabelian simple group. For `n < 8` only finitely many ranks occur, also when a small group is read as an alternating group, so one `e > 0` serves. The centralizer of `h != 1` is proper because the centre is trivial. So `l^c(h) >= e >= e l^pr(h)`. The proposition says what is used.
  - *Independent check of `n < 8`.* The smallest index of a proper subgroup of `PSL_n(q)` is `(q^n - 1)/(q - 1)`, up to finitely many exceptions, and `|PSL_n(q)| < q^(n^2)`. That gives such an `e` directly.
  - *Numerical check.* I enumerated all types of conjugacy classes for `(n,q) = (8,2), (9,2), (8,3), (8,4)`. The ratio `l^c/l^pr` was never below 0.48, while the text claims 0.25. For 22 pairs with `n < 8` and `q <= 7` it was never below 0.22.
- **Step 5.** `l^pr(r(a)) -> 0` for every relation, so the map to the projective-rank ultraproduct is a homomorphism. In the injective case, item 3 of `projective-rank-psl-ultraproducts-embed-by-adjoint` applies, since `G` is countable.
- **Step 6 (near-scalar case).**
  - A nontrivial generator has length 1, so it is not central and `P_i >= 1`. Since `P_i = o(n_i)`, `n_i` tends to infinity along the ultrafilter, and `P_i < n_i/(8|X|)` and `n_i >= D` hold for almost all `i`.
  - I reread Sections 5.1 to 5.5 for a group that is not finitely presented. They use the finiteness of `X`, the first inequality of Section 0 (here step 1), the parameter `D`, the centre trick (Z), estimate (2.1) and the theorem of Liebeck and Shalev. None of these needs a finite presentation, (E1), (E2) or the projective collapse. The relator used in 5.3 is in `R'`, so the commutators lie in `Cons_(4 k_2)(R'(a))`.
  - `k_2` depends only on `c`, `|X|` and `delta_0`. The tuple is lifted from `PSL` to `SL`, and the conclusion passes back to `PSL`.
  - The last inequality `1 <= 4 J k_2 max l_i(r(a)) + l_i(q_x(a)) -> 0` is right, and it is a contradiction.
- **Converse.** `GL_n(F_q)` is finite and the normalized rank length is invariant, so linear soficity over finite fields implies weak soficity.

## Remarks (minor, no effect on the verdict)

1. **Artifact, opening sentence of Section 3.** It still says that this proof "avoids the sketched last step of NST". That is not right, and the route now says the opposite. The *statement* of Theorem 4 is proved in the paper through that sketched step. The artifact sentence should be corrected to agree with the route.
2. **Dependency on a proof text.** The route uses Sections 5.1 to 5.5 and estimate (2.1) of another *proof*, and through them (Z) and the parameter `D` of its Section 1. The list `requires` can only name the claim. Whoever edits those sections later must recheck this route.

## Weakest point

Theorem 4 of Nikolov--Schneider--Thom. The last step of its printed proof begins with "Let us briefly sketch the argument for this". Everything here after Theorem 4 is proved or cited to a numbered statement. Both routes to the target claim rest on that theorem or its proof, as the claim states.
