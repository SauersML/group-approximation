VERDICT: gap
REVIEWER: ga-cite-exist-ref-7
PROVER: ex3-weak-sofic-fg-dichotomy

## Summary

The argument is right for every infinite finitely generated simple group, and I found no false step. The text falls short of its
target in two places, each repaired by a sentence: it leaves out finite groups, and it uses an inequality that none of its
required claims states. With the two sentences below added I would sign it as correct.

My full review, `research-reviews/non-weakly-sofic-iff-non-finite-field-linear-sofic-group-proof.md`, calls this route correct
line by line. I should have reported both omissions there. The first was in front of me in the artifact, whose Section 3 also
starts with "infinite". The second I noticed and filled, without saying that the route does not declare it.

"LSF" means linear sofic over finite fields, and "NST" is Nikolov--Schneider--Thom, arXiv:1703.06092v2.

## The two gaps

**1. Finite groups are missing (first line of the route).** The target is about every finitely generated simple group. The
route assumes that `G` is infinite and does not mention the finite case. The restriction matters: item 2 needs `G` to be
perfect, which fails for cyclic groups of prime order.

*Repair.* Add: "If `G` is finite, the regular representation over `F_2` gives every nontrivial element normalized rank at least
`1/2`, so `G` is LSF. If `G` is infinite and simple, it is nonabelian, hence perfect." The other route has this as its step 1.

**2. An undeclared input (item 4).** "The NST Lipschitz equivalence gives `l^pr <= C l^c`" is not in any of the four required
claims. For its proof NST refer to the end of their Section 4, which is the passage that they only sketch.

*Repair.* Only the groups `PSL_n(q)` are needed, and there a direct proof is short. Let `h` be nontrivial and
`m = min(rho(h), n/2)`, so `m >= 1`.
- For `n >= 8`, estimate (2.1) in `simple-group-psl-width-is-finite-field-linear-soficity-proof` gives
  `log|class of h| >= (nm - 4) log q >= (nm/2) log q`. Since `log|PSL_n(q)| <= n^2 log q`, this gives
  `l^c(h) >= m/(2n) >= l^pr(h)/4`.
- For `n < 8`, a proper subgroup of a finite simple group `S` of bounded rank has index at least `|S|^e` with a fixed `e > 0`
  (Nikolov--Segal, arXiv:1102.3037, Proposition 1.24). Applied to the centralizer of `h`, this gives
  `l^c(h) >= e >= e l^pr(h)`.

## What I checked

- **Item 1, uniform collapse.** Correct. The block `Y` has dimension between `p_j` and `2|X| p_j`, all words act as the identity
  on a complement, and the fields may vary with `j`. The map to the ultraproduct is nontrivial on one fixed generator, so it is
  injective by simplicity.
- **Item 2, template.** Correct for perfect `G`.
- **Item 3, weak models.** Correct. NST remark after their Definition 1 that one may take lengths at most `1` and separation `1`.
- **Item 4, domination.** The covering inequality `l^c <= 4c l_i` is correct. The other inequality is gap 2.
- **Item 5.** Correct. I checked the adjoint claim completely.
- **Item 6, near-scalar case.** Correct. "`P_i = o(n_i)`" and "`n_i -> infinity`" must be read along the ultrafilter.
  - I re-derived Sections 5.1 to 5.5 of the PSL proof, and the two earlier facts that they use: the centre trick (Z) and
    estimate (2.1).
  - None of these uses a finite presentation. They need the collapse constant of item 1 and a finite relation set.
  - The bound `k_2` depends only on `G`.
  - New for this file: a computer test of the displacement step. In 120 random cases over `F_2`, `F_3` and `F_5`, the
    displacement had determinant `1`, the commutator had rank `2t` and rank distance `2t` from the scalars, and the determinant
    correction left the commutators unchanged.
- **Converse.** LSF implies weakly sofic. Correct.

## Required claims, and what I took as given

- `nst-simple-weakly-sofic-groups-are-psl-approximable`: I read the definition and Theorem 4 in the arXiv version, and Theorem 4
  in the published version as well. This route uses the theorem as stated.
- `liebeck-shalev-normal-subset-covering`: taken as published. I read item 1 as quoted by Maroti--Pyber, not in the original.
  Items 2 and 3 are not used.
- `projective-rank-psl-ultraproducts-embed-by-adjoint`: checked completely.
- `simple-group-psl-width-is-finite-field-linear-soficity`: the route uses its definition of LSF and parts of its *proof*, not its
  theorem. I checked those parts: (Z), (2.1), and Sections 5.1 to 5.5. I do not certify the theorem or the other sections. That
  proof had no review file of its own when I wrote this.

## The two routes to this target are not independent

This route starts from the statement of NST Theorem 4. NST prove it by the argument that the other route,
`fg-simple-weak-sofic-linear-sofic-via-nst-conjugacy`, uses directly. The last step of that argument is only sketched in print
("Let us briefly sketch the argument", also in the published version). So this route does not avoid the sketch, although the
artifact says so. What it does show is that the choice of length function in Theorem 4 does not matter for the conclusion.

The sketched step is completed in item 4 under "First route" of my full review, together with the six additions in Part 2 of
`research-reviews/non-weakly-sofic-iff-lsf-via-schupp.md`. I have read those additions and agree with them.

## Weakest point

In the text: the two gaps above. After the repair: NST Theorem 4, whose last step is a sketch in print. Inside the route, the
most delicate part is item 6, which borrows five sections from a proof about finitely presented groups.
