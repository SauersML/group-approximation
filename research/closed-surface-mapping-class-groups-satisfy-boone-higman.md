---
rg: 2
id: closed-surface-mapping-class-groups-satisfy-boone-higman
kind: claim
root: true
title: The mapping class group of every closed surface of genus at least three embeds in a finitely presented simple group
distinct_from:
  boone-higman-conjecture: that quantifies over all finitely generated groups with solvable word problem; this is the special case of closed-surface mapping class groups, the part of item (2) of the survey's Problem 5.3 that BFFHZ left open.
  punctured-surface-mcgs-satisfy-permutational-boone-higman: that is the known case, surfaces with a puncture or boundary and closed surfaces of genus at most two; this is the remaining case, closed surfaces of genus at least three.
  fp-residually-finite-boone-higman: that is item (12), all finitely presented residually finite groups; this is a part of item (2), a single family of such groups.
artifacts:
  - research/artifacts/bh-out-fn-closed-mcg-2026-09-12.md
---

**ESTABLISHED (2026-12-16)** by `closed-surface-mapping-class-groups-satisfy-boone-h-via-bh`, from OpenAI's proof of
the Boone--Higman conjecture
([paper](https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/Finite-algebraic-envelopes-and-the-Boone-Higman-conjecture-September-23-2026),
`boone-higman-conjecture`). The text below was written while this was open. Explicit or smaller hosts are still of
interest.

For every closed orientable surface `Σ` of genus `g ≥ 3`, `Mod(Σ)`
embeds in a finitely presented simple group.

This is the open part of a named problem.
- **Survey.** Belk--Bleak--Matucci--Zaremsky, arXiv:2306.16356v3, Problem
  5.3(2), "Mapping class groups of surfaces", and Remark 5.4: "Item (2) remains
  open for mapping class groups of closed surfaces of genus 3 or greater".
- **BFFHZ.** arXiv:2503.21882v2: "For mapping class groups, the conjecture
  remains open for closed surfaces of genus at least three."

Genus at most two and all surfaces with a puncture or boundary are
`punctured-surface-mcgs-satisfy-permutational-boone-higman`.

## Attempts

1. **The BFFHZ method.** BFFHZ, Section 4: "If a version for Out(Fn) were
   possible, it is likely that a similar argument would also cover the mapping
   class group of a closed surface Σ, since this is an index-2 subgroup of
   Out(π1(Σ))." No such version exists yet (`out-free-groups-satisfy-boone-higman`).
2. **Covering lifts to marked covers.**
   - *Dies* for `g ≥ 4`: the route `closed-mcg-bh-via-covering-lift-to-marked-cover`
     is invalidated by `closed-mcgs-have-no-covering-lift-to-marked-covers`.
   - *Dies* in genus 3 as well, by `genus-three-mcg-has-no-covering-lift-to-marked-covers`.
     Such a lift is a virtual section of the genus-3 Birman sequence
     (`outer-covering-lifts-are-virtual-sections`), and
     `birman-sequence-genus-three-does-not-virtually-split` excludes those.
     - That claim adapts Chen--Salter's argument to genus three, over
       finite-index subgroups of the full mapping class group.
     - It is not independently reviewed (lane `bh-birman-genus3-section`,
       artifact `research/artifacts/bh-birman-genus3-section-2026-09-12.md`).
   - Luo--Watanabe, arXiv:2502.14343v2, Theorem 1 (read from the PDF on MSI),
     already excluded discrete sections in genus `≥ 3` over finite-index
     subgroups containing the Johnson subgroup: "Consequently, the Birman exact
     sequence (4) for Γ does not split for g≥ 3."
3. **A punctured host by other means.** Route `closed-mcg-bh-via-punctured-mcg-host`,
   with open premise `closed-mcgs-virtually-embed-in-punctured-mcgs`. Its
   Attempts record the small-genus exclusion of Aramayona--Souto.
4. **Linear hosts.** BFFHZ: "it is an open problem whether mapping class groups
   of closed surfaces of genus at least three are linear."
5. **PIP homeomorphisms.** Survey Remark 5.5:
   - The mapping class group acts on the Thurston boundary of Teichmüller
     space by piecewise-integral-projective homeomorphisms.
   - Thurston's question whether these groups are finitely generated "remains
     open, but if these groups turn out to be finitely presented simple groups,
     this would yield a natural Boone–Higman embedding for mapping class groups
     of closed surfaces."

   Not pursued here.
6. **Asymptotic mapping class groups as hosts.** The Aramayona--Funar groups
   `B_h` and `H_h` are finitely presented, perfect for `h ≥ 3`, and extensions of
   `V` by `PMod_c(Σ_h)`, by `aramayona-funar-asymptotic-mcgs-are-fp-extensions-of-v`.
   ABFPW proves they are of type `F∞`. They are not simple, and no source read
   states that a closed-surface mapping class group embeds in them.
   - `closed-mcg-finite-index-subgroups-do-not-embed-in-v`: no finite-index
     subgroup of `Mod(Σ)` embeds in `V` itself. The proof combines Koberda with
     Bleak--Salazar-Díaz.
   - `closed-mcg-in-asymptotic-mcg-is-bordered-or-infinite-in-v`: suppose a
     finite-index `L` embeds in `B_h` or `H_h`.
     - If its image in `V` is finite, the embedding gives the premise
       `closed-mcgs-virtually-embed-in-punctured-mcgs`.
     - Otherwise the image in `V` is infinite and the kernel is nontrivial.
       Forgetful sections always fall in this case.
     - A simple quotient containing `L` is generated by the image of `PMod_c`.
   - **Still open.**
     - An injective `L → B_h` or `H_h` with infinite image in `V`.
     - The ABFPW hosts `B_{d,r}(O, Y)` and Funar--Kapoudjian's `B_∞`.
     - Boone--Higman for the hosts themselves.
7. **Twisted Brin--Thompson groups from actions.** Survey Theorem 4.15: "Let G
   be a group acting faithfully on a set S. Suppose that G is finitely
   presented, the stabilizer of each point in S is finitely generated, and the
   action of G on S has finitely many orbits of pairs. Then G embeds as a
   subgroup of a finitely presented simple group, namely the twisted
   Brin–Thompson group SV_G."
   - `closed-mcg-pair-orbit-finite-actions-have-large-stabilizers` applies to
     any action of a finite-index subgroup with finitely many orbits of pairs.
     Its stabilizers on infinite orbits are not finite, not normal, fix no
     multicurve, and are not virtually cyclic.
   - So the actions on curves, multicurves, pants decompositions, and on the
     group by translation all fail.
   - **Still open.**
     - Actions whose stabilizers are large but finitely generated.
     - Actors that properly contain `Mod(Σ)`.
8. **Full Cantor hosts, including Brin--Thompson `nV` (lane bh-mcg, 2026-09-18).**
   Route `closed-mcg-bh-via-full-cantor-host`, with open premise
   `closed-mcg-virtually-embeds-in-fp-full-cantor-group`. A finite-index subgroup
   inside any finitely presented, full, clopen-transitive Cantor group suffices,
   through `fp-clopen-transitive-full-cantor-groups-have-type-a-actions` and the
   finite-index closure of `B_A`.
   - The `V` exclusion of Attempt 6 does not extend to `nV`, `n ≥ 2`: `Z² ∗ Z ≤ 2V`
     (`every-raag-embeds-in-brin-thompson-group-2v`).
   - The Heisenberg obstruction cannot apply, since solvable subgroups of
     `Mod(Σ)` are virtually abelian. The Kazhdan obstruction is open for `nV`, and
     it would need an infinite subgroup of `Mod(Σ)` with (T).
   - No embedding is known. The candidate mechanism, a cylinder coding of `PMF`
     for the PIP action of Remark 5.5, is recorded on the premise.
   - An arXiv re-check on 2026-09-18 found no result on closed surfaces.
9. **Rank-one and Brin--Thompson hosts cannot carry curve data at points (lane
   bh-free-51, 2026-09-18).** See `perfect-subgroups-are-locally-trivial-in-abelian-germ-hosts`.
   - **Setting.** Consider an action of `Mod(Σ)`, `g ≥ 4`, by maps that are locally
     `B` off finite sets, where `B` has torsion-free abelian point germs: `V`,
     `nV`, a germ extension of `V`, or a normal-form boundary host.
   - **Subsurface groups.** Every subsurface group `Mod(Σ ∖ R)` (`R` a one-holed
     torus) is locally trivial at all but finitely many of its fixed points.
   - **Curve points.** Any equivariant injective choice of points `p_d`, fixed by
     `Stab^+(d)`, has `Stab^+(d)`, including `T_d`, acting trivially near `p_d`.
   - **Consequence.** "Exploded" boundary designs with a twist pole per curve are
     excluded in all these hosts, including `nV`.
   - **What survives.** Curve data in fixed-point-free form (odometer-like), at
     finitely many singular points with nonabelian germ groups, or in a host with
     nonabelian point germs such as `𝒯_m`
     (`closed-mcg-embeds-in-rational-projective-full-group`).
   - **In `nV` (Attempt 8).** For an embedding in `nV` it gives a new necessary
     condition: every such subsurface group has clopen fixed set.
