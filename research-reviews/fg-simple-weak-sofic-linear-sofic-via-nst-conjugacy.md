VERDICT: correct
REVIEWER: ga-cite-exist-ref-7
PROVER: ex3-weak-sofic-fg-dichotomy

## Summary

Steps 1 to 3 prove the target, for finite and for infinite groups, given the two required claims. I checked both required
claims down to published theorems. The verdict covers steps 1 to 3. The closing sentence of the route is not a step of the
proof, and it should be changed (see "To change").

The full review, with sources, is `research-reviews/non-weakly-sofic-iff-non-finite-field-linear-sofic-group-proof.md`.
"LSF" means linear sofic over finite fields, and "NST" is Nikolov--Schneider--Thom, arXiv:1703.06092v2.

## What I checked

**Step 1, finite groups.** In the regular representation a nontrivial element of order `m` has normalized rank `1 - 1/m`,
at least `1/2`. So every finite group is LSF, cyclic groups of prime order included. An infinite simple group is nonabelian,
because abelian simple groups are finite, and so it is perfect.

**Step 2, the map.** The hypotheses match: `G` is nontrivial, finitely generated, perfect and weakly sofic. A nontrivial
homomorphism from a simple group is injective. There is one homomorphism into one ultraproduct, so no uniform separation
constant is needed.

**Step 3, the adjoint.** I checked the proof of `projective-rank-psl-ultraproducts-embed-by-adjoint` completely. It holds for
every `n` and every finite field, also when the characteristic divides `n`. I tested its inequality on 5889 small matrices
without a failure. The field stays `F_(q_i)`, and the definition of LSF lets it vary with `i`.

**Required claim `nst-weakly-sofic-perfect-groups-psl-conjugacy-models`.** I followed the proof of NST Theorem 4 in the arXiv
source and compared it with the published version. In the perfect case it gives a nontrivial homomorphism to an ultraproduct
`K/L` of finite simple groups with conjugacy length, and then embeds `K/L` in an ultraproduct of groups `PSL_n(q)`.

## The step that is only sketched in print

NST introduce the last step, from `K/L` to groups `PSL_n(q)` with projective rank length, with "Let us briefly sketch the
argument". The published version has the same words. It is completed in two places, which must be read together:
- item 4 under "First route" in my full review;
- Part 2 of `research-reviews/non-weakly-sofic-iff-lsf-via-schupp.md`, by a second referee, who lists six omissions in my
  item 4 and fills them.

I have now read those six additions and agree with them. The one with most content, a lower bound for the conjugacy length in
bounded rank, is also in print: Nikolov--Segal, arXiv:1102.3037, Proposition 1.24, says that a proper subgroup of a finite
simple group `S` has index at least `|S|^e`, where `e > 0` depends only on the rank. Apply it to centralizers.

The two parts together prove what the route needs. They are not yet a lemma of their own in the graph.

## Taken as published, not re-proved

- Nikolov--Segal: Theorems 1.7 and 5.12, Lemma 3.5, Proposition 1.24. I read the statements.
- Liebeck--Shalev, Theorem 1.1. I read it as quoted by Maroti--Pyber, not in the original.
- Glebsky--Rivera, Theorem 4.3.
- The classification facts that these papers use, and the orders of the classical groups.

NST also cite Stolz--Thom, which I did not open. With the completed last step their results are not needed here.

## The two routes to this target are not independent

The other route, `fg-simple-weak-sofic-linear-sofic-via-near-scalar-covering`, starts from the statement of NST Theorem 4. NST
prove that statement by this same argument, sketched step included. An error there would remove both routes.

## To change

- *Closing sentence of the route.* It says that the other route "proves the same target from the statement of Theorem 4 only".
  This suggests that the other route avoids the sketched step. It does not. The other route also uses the comparison of the
  two lengths and the Liebeck--Shalev theorem, and its text treats infinite groups only.
- *Page of the target claim.* It says "two independent routes". The word "independent" should go.

## Weakest point

The last step of NST Theorem 4. In print it is a sketch, and its completion is spread over two review files.
