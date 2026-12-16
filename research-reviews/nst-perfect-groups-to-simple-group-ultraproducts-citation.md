VERDICT: correct
REVIEWER: ga-cite-exist-ref-11
PROVER: ga-cite-exist

The proof of Theorem 4 in arXiv:1703.06092v2, up to the words "Let us briefly sketch the argument for this", proves exactly the import. I read that part in the TeX source and in the PDF, and in the published version, and followed every step.

## Hypotheses and conclusion

- **Hypotheses.** The paper assumes: nontrivial, finitely generated, **Fin**-approximable. It treats the non-perfect case in one line and then takes `P = F/N` perfect with `F` free of finite rank. **Fin**-approximable is the same as weakly sofic (their Example 1). The
  import has the same hypotheses.
- **The simple groups are nonabelian.** The paper defines semisimple as "the direct product of finite non-abelian simple groups", and the `S_i` are the simple factors of a semisimple group.
- **The length** is `log|g^S|/log|S|` (their equation (1)). Their definition of a metric ultraproduct is the full product modulo null sequences. The index set is the set of simple factors, and any ultrafilter is allowed. This matches the import.
- **The quotation** in the route is exact. It runs from the end of p. 13 to p. 14. The page range 11--14 is right; the perfect case starts on p. 12.

## The steps, checked

1. *`P` embeds in `F^/M`*, where `F^` is the profinite completion and `M` is the abstract normal closure of `N`. The paper calls its Theorem 2 an adaptation of Glebsky--Rivera, Theorem 4.3, and gives no proof. For all finite groups it is the original theorem: I opened
   arXiv:0709.0026v2, and Theorem 4.3 there says that `F/N` is w-sofic iff the profinite closure of every product `[g_1]^F ... [g_k]^F`, `g_i in N`, lies in `N`. The direction that is used is short: if `x` is in that closure and `phi : F -> H` is an almost-homomorphism model, then
   `l(phi(x)) <= sum l(phi(g_j))`. So nothing is missing.
2. *Claim 1*, `F` is not in `F^_0 M`. Theorem 1.7 of Nikolov--Segal is used with `G = F^` and `H = F^_0`. Its hypotheses hold: `F^` is finitely generated, `F^_0` is closed, the set `Y` is symmetric, and both density conditions follow from the choice of `Y`. If the claim failed, `P` would embed in an abelian group.
3. *Lemma 8*, `F^/F^_0` is semisimple by soluble, and every simple factor is normal. The paper leaves an induction to the reader. I did it: a kernel in the step is normal in an almost simple group, so it is trivial or contains the socle, and the third derived group of the preimage of the
   old socle, together with the new factor, gives the new socle. This uses the Schreier conjecture (derived length at most 3).
4. *`K/L` is a metric ultraproduct of the `S_i` with conjugacy length.* This is Theorem 5.12 of Nikolov--Segal. That theorem assumes that only finitely many of the `S_i` have order at most `n`, for each `n`. The paper does not mention this. It holds: `F^` is finitely
   generated, so it has finitely many homomorphisms to `Aut(S)` for each `S`, and different factors have different kernels, because `S_i` centralizes `S_j` for `j != i` but not itself. The function in Theorem 5.12 is their `lambda(s) = log|s^L|/log|L|`, so it is the conjugacy length.
5. *`L` is normal in `F^`*: conjugation permutes no factors and preserves class sizes. Fine.
6. *Claim 2*, `F` is not in `LM`. `M` meets `K` inside `L`, because `L` contains `K` cut with `F^_0 M`. So `[F, K] <= L` if the claim fails. Then some generator moves at least `|S|^(1/r)` elements of each factor `S`, and Lemma 3.5 of Nikolov--Segal (which I checked by hand) and Liebeck--Shalev,
   Theorem 1.1, give `K <= F^_0 [F, K]` with a bound that does not depend on `S`. Contradiction. The arXiv text writes "`L[M,K] = L(M cap K)`" and "`M, K` normal in `F^_0`"; it should be an inclusion, and "normal in `F^`". The published version has the inclusion. Harmless.
7. *The end.* `P -> F^/LM` is nontrivial and `F^/KM` is soluble, so `P` lands in `KM/LM`. Also `KM/LM = K/(K cap LM) = K/L(K cap M) = K/L`. This gives the isomorphism directly, so the simplicity of `K/L` (Stolz--Thom, Proposition 3.1) is not even needed; it also follows from the maximality of `L`.

**Nothing sketched is used.** The sketch in the paper begins after this point and concerns only the embedding into groups `PSL_n(q)`.

## The changes after the first round

- **Theorem 5.12.** The route now says that this theorem needs that only finitely many of the `S_i` have any given order, that the paper does not say so, and that it holds because the profinite completion of `F` is finitely generated. All three are right. The theorem asks for finitely many `S_i` of order at most `n`, for every
  `n`, which is the same. The reason is given in short form; the full argument is in step 4 above.
- **The list of results.** It now contains Lemma 3.5 of Nikolov--Segal, Stolz--Thom, Proposition 3.1, and the solvability of outer automorphism groups. With these the list has every result beyond textbook facts (Goursat's lemma, inverse limits) that the proof cites. Settled.
- Optional: what is used is that the outer automorphism groups are solvable *of derived length at most 3*. The bound is what makes the quotient `F^/K` solvable and not only prosolvable. It is part of the same published fact.

No point is open.

## Sources opened

arXiv:1703.06092v2 (TeX source and PDF: Introduction, Sections 2.1 to 2.3, 3 and 4); the published version, J. Ec. polytech. Math. 5 (2018), 239--258, pp. 251--253; arXiv:1102.3037 (TeX source: Theorem 1.7, Propositions 1.23 and 1.24, Lemma 3.5, Proposition 5.11, Theorem 5.12 with its proof); arXiv:0709.0026v2 (TeX source, Section 4 and the proof of Theorem 4.3).

## Not verified

The proofs of Theorem 1.7 of Nikolov--Segal and of Theorem 1.1 of Liebeck--Shalev; I took both as published and did not open the second paper. I read the proof of Theorem 5.12 but not that of the facts on simple groups below it.

## Weakest point

Theorem 1.7 of Nikolov--Segal. Claim 1 rests on it completely, and it is a deep theorem that depends on the classification.
