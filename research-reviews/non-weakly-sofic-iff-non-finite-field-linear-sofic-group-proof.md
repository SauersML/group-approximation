VERDICT: gap
REVIEWER: ga-cite-exist-ref-7
PROVER: ex3-weak-sofic-fg-dichotomy

## Summary

I believe the statement is true. The heavy step (finitely generated simple + weakly sofic => linear sofic over finite
fields) survived everything I tried, by both routes. But the written proof of (2) => (3) contains one step that does not
follow as written: the locality step never controls the separation constants, and without that control the diagonal
argument can produce the trivial map. The repair is one line: delete the step, because Schupp's theorem already covers
every countable group. With that repair I would sign "correct", relative to the published theorems listed below.

"LSF" means linear sofic over finite fields.

## Issues

**1. Gap. Locality of LSF, in the route file, step 3, "Locality"; also artifact Section 4, "If", first sentence.**

The text takes, for each finitely generated subgroup `Gamma_j`, an approximation "separating on a finite window" and
diagonalizes. An embedding of `Gamma_j` separates `g` by some `delta_j(g) > 0` that depends on `j`. Nothing stops
`delta_j(g) -> 0`, and then the diagonal map kills `g`.

- *This really happens.* Let `Gamma_j = (1/j!)Z`, with union `Q`. Take a good rank model of `Gamma_j`, and add an
  identity block so that the model fills only a fraction `1/j` of the space. Each is a legitimate separating model of
  `Gamma_j`. The diagonal limit is the trivial homomorphism of `Q`.
- *The literature sees the same problem.* Arzhantseva--Paunescu, proof of Theorem 9.2 (direct limits), say that their
  Proposition 4.4 (constants depending on `g`) "is not sufficient for this result", and use the uniform constant 1/4 of
  Proposition 5.13. Their amplification is written over `C`, and its Theorem 5.7 (tensor products of Jordan blocks) is a
  characteristic-zero statement. So it cannot be quoted word for word over finite fields.
- *Rescaling the length does not help.* That works for weak soficity, where any invariant length is allowed. In LSF the
  length is fixed.

*Repair A (recommended).* Delete the locality step. Schupp's theorem holds for every countable group, so embed the
non-LSF countable group itself in a two-generator simple group `S`. LSF passes to subgroups, so `S` is not LSF.

*Repair B.* Locality is true, and here is a proof valid in every characteristic. For `A` in `GL_n(F)`, over the algebraic
closure, let `p_(mu,j) = (dim ker (A-mu)^j - dim ker (A-mu)^(j-1))/n`. These numbers sum to 1, and their maximum is
`M(A) = max_mu dim ker(A-mu)/n`. The normalized dimension of `ker(A (x) A - nu)` is `sum p_(mu,j) p_(nu/mu,j)`, because
it is a space of `F[t]`-homomorphisms. By Cauchy--Schwarz it is at most `sum p^2`. So `M(A (x) A) <= M(A)`, and
`M(A (x) A) <= M^2 + (1-M)^2` if `M = M(A) >= 1/2`. Start with `phi(g) (+) 1_n`, for which `M = 1 - delta/2`. Repeated
tensor squares bring `M` down to at most `1/2 + small`, so the separation is at least `1/4` after a number of steps that
depends only on `delta`. Multiplicative errors grow by a fixed factor. With the uniform constant the diagonal argument
works.

**2. Minor, wording. The two routes are not independent.** Artifact Section 3 says it "avoids the sketched last step of
NST", and the claim `fg-simple-weakly-sofic-groups-are-finite-field-linear-sofic` says "two independent routes". The second
route uses the statement of NST Theorem 4, and NST prove that statement through the same sketched step. The second route
does protect against a misreading of the length function, but not against an error in the sketch. The sketch can be
completed; see "First route", item 4.

**3. Minor, wording. "The only approximations a counterexample must defeat are normalized-rank models over finite fields"
(statement file).** This is proved for finitely generated simple groups only. The four statements are equivalent as
existence statements, and the witness changes from (2) to (3). For a general group I see no reason for "not LSF" to imply
"not weakly sofic": weak soficity is closed under direct products, but one LSF model uses one field, so models in
characteristics 2 and 3 cannot be added as blocks. If `A` were LSF only in characteristic 2 and `B` only in characteristic
3, then `A x B` would be weakly sofic and not LSF. That would not contradict the theorem (a simple group containing
`A x B` would then not be weakly sofic). The sentence should say "a finitely generated simple counterexample".

**4. Minor, citation. Schupp.** `countable-group-embeds-in-two-generator-simple-group` says that its source was not read.
I read the statement in Sunic's paper (below), which quotes it as Theorem S and Corollary S for every countable group,
"finite or countably infinite". I did not read Schupp's own paper. The claim file should cite this source.

**5. Remark, not used by the target.** The "byproduct" at the end of artifact Section 3 is only sketched, with no word on
bounded `n`. I did not need it and do not certify it.

## What I checked

**The trivial directions.** (4) => (1) is clear. (1) => (2): the rank length is bi-invariant and subadditive on the finite
group `GL_n(q)`. For a finite window, truncating and rescaling the length gives the uniform `alpha` that Glebsky and Rivera
ask for.

**Definition of weakly sofic.** Glebsky--Rivera Definition 4.1: there is one `alpha > 0` such that every finite window and
every `eps` admit an `eps`-multiplicative map to a finite group with a bi-invariant metric, with nontrivial elements at
distance more than `alpha` from the identity. NST Definition 1 allows `delta_g` to depend on `g` and lengths to be
infinite. The two agree after truncation and rescaling, as NST note. Conjecture 4.5 is "There exists a non w-sofic group";
their Corollary 4.4 brings it down to finitely presented groups, so "countable" loses nothing.

**First route, down to published theorems.**
1. *What NST prove.* Theorem 4: "Any non-trivial finitely generated Fin-approximable group has a non-trivial
   PSL-approximable quotient." The proof treats a perfect group `P = F/N` with `F` free of finite rank. Its target is the
   ultraproduct with *conjugacy* length, then the *projective rank* length. The published version (2018) has the same
   theorem and the same proof, including the words "briefly sketch". The use here (finitely generated, perfect, nontrivial
   image) matches. An infinite simple group is nonabelian, hence perfect.
2. *Steps of that proof.* I followed them: Glebsky--Rivera Theorem 4.3; Nikolov--Segal Theorem 1.7 with `H = G_0` (same
   definition of `G_0`), Theorem 5.12 and Lemma 3.5; Liebeck--Shalev Theorem 1.1. The hypothesis of Theorem 5.12 (finitely
   many factors of each bounded order) holds because the profinite completion is finitely generated. NST do not say this.
3. *Nontrivial image.* `K cap M` lies in `L`, so `KM/LM` is isomorphic to `K/L`. The quotient by `KM` is solvable, so the
   perfect group `P` maps into `K/L`, nontrivially by their second claim.
4. *The sketched step.* I completed it instead of trusting it. It is enough that a sequence is null for conjugacy length
   iff it is null for projective rank length.
   - Rank to class size: elements within rank `r` of the scalars number at most `|K|^(2nr+1)`, where `K` is the field of
     the natural module.
   - Class size to rank, for `Sp`, `SU`, `Omega`: let `h` be at rank distance `r` from the scalars, `s = min(r, n/2)`, and
     `k` the minimal number of generators of the natural module over `K[h]`. Then `k <= n - s`. An isometry commuting with
     `h` is determined by the images of `k` independent generators, and the form gives `i` independent linear conditions
     on image `i+1`. So the centralizer has at most `|K|^(nk - k(k-1)/2)` elements, and the class has at least
     `q^((s^2 - 2n)/2 - O(1))`, up to the centre. If `r >= eps n` and `n -> infinity`, the conjugacy length stays bounded
     below.
   - Alternating groups in characteristic `p > n`: projective rank length is `(n - number of cycles)/n`, comparable to
     support and to conjugacy length.
   - Bounded rank: both ultraproducts are the algebraic one, and the groups embed in `PSL_N(q')` with `N` bounded.
5. *Injectivity.* A nontrivial homomorphism from a simple group is injective. Separation by a constant that depends on `g`
   is enough here, because there is one homomorphism into one ultraproduct.
6. *Adjoint step (Lemma 1, Corollary 2).* Correct for every finite field and every `n`.
   - It uses all of `M_n(F)`, of dimension `n^2`, not `sl_n` or a quotient by the centre. So primes dividing `n` cause no
     trouble.
   - Scalars act trivially, so the map is defined on `PSL_n(q)`. Elements near scalars are controlled from both sides,
     with no additive error.
   - The Jordan count and the Frobenius-conjugate argument for eigenvalues outside `F` are right in every characteristic.
   - I tested `min(rho/n, 1/2) <= rk(Ad(h)-1)/n^2 <= 2 rho/n` by computer: all of `GL_2(q)` for `q = 2,3,4,5,7`, all of
     `GL_3(2)`, and samples up to `n = 6` over `F_2, F_3, F_4`. No failure in 5889 matrices.

**Second route.** I checked it line by line.
- 3.0 (compactness) is correct. The localization to a subspace of dimension between `p_j` and `2|X| p_j` works, and the
  fields may vary with `j`, as the definition of LSF allows.
- 3.3 is correct. For `PSL_n(q)` the needed bound `l^pr <= C l^c` follows from the class-size estimate (2.1) in the PSL
  proof when `n` is large, and from minimal class sizes when `n` is bounded.
- 3.5: Sections 5.1 to 5.5 of the PSL proof use only the collapse constant and a finite set of relations. The determinant
  of the displacement, the rank `2t`, the class size, the covering number `k_2` and the determinant correction are right,
  and `k_2` does not depend on the index.
- **No hidden finite presentation.** Sections 0, 3 and 4 of the PSL proof, which use it, are not used. Only `R'` and the
  finitely many `q_x` enter.

**Does the field vary everywhere it must?** Yes. The definition says "for some sequence of finite fields". The adjoint
keeps the field `F_(q_i)`, and 3.0 needs one field for each index only.

**Search for a violating group.** Finite simple groups: LSF by the regular representation. Finitely generated simple sofic
groups: LSF by permutation matrices. Infinite locally finite simple groups are not finitely generated, so the theorem does not
apply. Mixed characteristic: issue 3. None violates an equivalence.

## Sources opened

- Nikolov--Schneider--Thom: https://arxiv.org/abs/1703.06092v2 (TeX source, Sections 1 to 4) and
  https://jep.centre-mersenne.org/item/10.5802/jep.69.pdf (published version, Section 4)
- Glebsky--Rivera: https://arxiv.org/pdf/0709.0026v2 (Definitions 3.1 to 4.1, Theorem 4.3, Corollary 4.4, Conjecture 4.5)
- Nikolov--Segal: https://arxiv.org/pdf/1102.3037 (Theorems 1.7 and 5.12, Lemma 3.5, Proposition 5.11; statements, not
  the proofs of the deep results)
- Sunic, "A pastiche on embeddings into simple groups (following P. E. Schupp)": https://arxiv.org/pdf/0711.0476
  (Theorem S, Corollary S, Theorem A)
- Arzhantseva--Paunescu: https://arxiv.org/pdf/1212.6780 (Sections 4, 5, 8, 9)
- Maroti--Pyber: https://arxiv.org/pdf/2003.14270 (page 1, statement of Liebeck--Shalev Theorem 1.1)

Not opened: Schupp 1976, Liebeck--Shalev 2001 (paper), Stolz--Thom 2014.

## Weakest point

In the proof as written: the locality step (issue 1). After the repair: the whole result rests on Theorem 4 of
Nikolov--Schneider--Thom, both routes included, and so on the deep Nikolov--Segal and Liebeck--Shalev theorems, which I took
as published. The last step of NST's proof is only sketched in print. My completion above is short and should be written
into the graph as its own lemma and checked by someone else.
