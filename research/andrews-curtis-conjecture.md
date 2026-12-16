---
rg: 2
id: andrews-curtis-conjecture
kind: claim
title: Every balanced presentation of the trivial group is Andrews–Curtis equivalent to the trivial presentation
distinct_from:
  stable-andrews-curtis-conjecture: that allows adding and removing a generator together with a trivial relator; this allows only the moves (AC1)–(AC3) in a fixed number of generators
artifacts:
  - research/artifacts/hl-andrews-curtis-status-2026-09-13.md
---

**OPEN.** Let ⟨x_1, …, x_n | r_1, …, r_n⟩ be a presentation of the trivial group.
The conjecture says it can be transformed into ⟨x_1, …, x_n | x_1, …, x_n⟩ by the
moves:
- (AC1) replace r_i by r_i r_j with i ≠ j;
- (AC2) replace r_i by r_i^{-1};
- (AC3) replace r_i by g r_i g^{-1}, where g is a generator or its inverse.

The move list is the one printed in Shehper et al., arXiv:2408.15332v2,
`sec/conjecture.tex`; see the artifact.

## Frontier (pins in the artifact)

- **Total length at most 13:** by
  `short-balanced-trivial-presentations-are-trivial-or-ak3`,
  every two-generator presentation of total relator length ≤ 13 is AC-trivial or
  AC-equivalent to AK(3) = ⟨x, y | x^3 = y^4, xyx = yxy⟩. So AK(3) is the unique
  minimal potential counterexample in rank 2.
- **Search negatives:** they are reported, but none is an AC-inequivalence
  proof.
  - Panteleev–Ushakov: no trivialization of AK(3) through relators of length up
    to 20, as reported by Shehper et al.
  - Carreras (arXiv:2607.23611) excludes bottleneck-≤26 corridors in the
    GS-substitution graph between AK(3) and two length-14 Miller–Schupp
    holdouts.
- **Stable version:** stable AC-triviality of AK(3) is itself OPEN
  (`ak3-is-stably-ac-trivial`). The 2024 argument rested on a misprinted
  presentation.

## Attempts

1. **Invariants (this lane, 2026-09-13).** Every standard homotopy or K-theoretic
   invariant is constant on balanced presentations of the trivial group. A
   separating invariant must be rank-sensitive, and none is known. This is an
   observation, not a theorem.
2. **Bounded exhaustive search (this lane).** A total-length-capped exhaustive AC
   search adds nothing beyond the per-relator length-20 negative unless the cap is
   around 30 or more. Not run.
3. **Virtually free test quotients (this lane, 2026-09-17). Dead end.** To separate AK(3)
   from the basis inside a quotient G, G must fail the generalized AC conjecture. Finite
   groups satisfy it (Borovik–Lubotzky–Myasnikov, arXiv:1103.1295), and so do soluble
   ones (Guyot). The virtually free groups Z/m ∗ Z/n and Z ∗ Z/n are where the BLM
   argument breaks.
   - A cyclic AC search in G (`experiments/ac-virtually-free-test-quotients-2026-09-17/cyc.py`)
     finds the image of AK(3) AC-trivial in every case tried: (m,m) for m = 2..9;
     (4,6), (3,6), (6,8), (6,9), (8,12), (7,11); Z ∗ Z/5 and Z ∗ Z/6. Maximum word length
     was 14.
   - No separating quotient appears for small torsion.
4. **Thickenable-target orbit search (this lane, 2026-09-17).** By Lackenby
   (arXiv:2606.06122, Thm 1.3, completing Guo), AK(3) is AC-trivial iff its AC orbit
   contains a thickenable presentation. So the search target can be "thickenable", which
   is much larger than the basis.
   - `experiments/ac-thickenable-orbit-2026-09-17/acthick.py` searches the component of
     AK(3) under these moves:
     - r_i ↦ cyclic reduction of (rotation of r_i)·(rotation of r_j^{±1});
     - elementary Nielsen automorphisms;
     - the 8 signed permutations.
   - Every relator stays of length ≤ L. Each state is tested with the C Neuwirth checker
     `thick2.c`, which was cross-checked against the brute-force `verify_thick.py` on
     2629 random presentations. Each state is also tested with the exact torus-meridian
     test of `meridian.py`.
   - **The component is exhausted with no thickenable or meridional state:** 357 states
     at L = 9, 817 at L = 10, 3748 at L = 11 and 7391 at L = 12 (`run_ak3_per_aut.txt`,
     `run_ak3_both.txt`).
   - **Calibration.** The thick target is reached well before the basis target on AK(2)
     (55 vs 339 states) and on Miller–Schupp cases (`calib_ms_out.txt`).
   - This is a negative computation only. It is weaker than the Panteleev–Ushakov
     length-20 basis negative, except that the target is thickenability. That target
     does not need the path back to the basis to stay short.
5. **Meridian obstruction (this lane, 2026-09-17).** See
   `thickenable-balanced-presentations-have-meridional-relators`.
   - In a thickenable balanced trivial presentation, each relator is a knot meridian in
     the group of the other relators.
   - For AK(n), no presentation reached by moves on the second relator alone (up to
     Aut(F_2)) is thickenable, because xyxy^{−1}x^{−1}y^{−1} has syllable length 6 in
     Z/n ∗ Z/(n+1).
   - So any use of Lackenby–Guo on AK(3) must first change the class of the torus
     relator.
6. **Heretic lane: a solid-torus endpoint in rank three (2026-09-17).** The earlier routes
   share three assumptions, and this lane denies each in turn.
   - *Denial 1: the endpoint need not be algebraic* (a basis, or a primitive relator).
     Take a topological endpoint instead: thickenability.
   - *Denial 2: the thickening need not be a ball.* Work with Z-pairs in F_3 under
     relator-pair AC moves and Aut(F_3). Their complexes thicken to solid tori, not to
     balls.
     - `one-stabilization-ac-trivial-from-thickenable-z-pair`, proposed established:
       reaching an orientably thickenable Z-pair certifies AK(3)⁺ AC-trivial. A 2-handle
       along a longitude of the solid torus gives a thickenable trivializing triple, and
       Lackenby Thm 1.3 applies to it.
     - This goal is not Aut-invariant and is strictly larger than the primitive goal. On
       AK(2) at cap 13 the component has 9 thickenable pairs without a primitive entry.
   - *Obstruction.* `thickenable-z-pairs-split-quotient-meridian-obstruction`, proposed
     established: in such a pair, if F/⟨⟨r_i⟩⟩ splits freely (for instance when r_i is
     separable), then r_j is a meridian of a knot-group free factor modulo r_i. This comes
     from Kneser and Jaco's handle addition lemma.
     - The hypothesis is needed. (x^{−1}y^{−1}, x^{−4}y^{−3}z^{−3}) is a thickenable Z-pair
       whose second relator has a 6-cycle Whitehead graph, so it is not separable, and its
       quotient is freely indecomposable (Shenitzer).
     - So the unconditional form "each relator is a meridian" is false, and a
       Stallings/Whitehead-graph filter on thickenable goals is unsound.
     - Consequence: no route from AK(n) that changes only one relator (up to conjugation,
       inversion and Aut(F_3)) reaches the goal.
     - First-relator routes fail because x^n y^{−(n+1)} has syllable length 4n+2 in
       Z/2 ∗ Z/3.
     - The same computation kills first-relator routes in rank 2. Together with Attempt 5,
       both one-relator families are closed.
   - *Search.* `experiments/ak3-thick-z-pair-search-2026-09-17/thzsearch.c` tests the
     primitive, thickenable and projection goals together.
     - Rank 3: the AK(3) component in F_3 with total length ≤ 24 is exhausted. It has
       280213 pairs, and 561002 Neuwirth tests leave none undecided. It contains no goal
       (`ak3-rank3-caps14-22.log`, `ak3-rank3-cap24.log`).
     - Rank 2: the AK(3) component in F_2 with total length ≤ 24 is exhausted. It has
       261720 presentations, none primitive and none thickenable
       (`ak3-rank2-caps14-24.log`). By Lackenby Thm 1.3 a thickenable member would make
       AK(3) AC-trivial.
   - *Denial 3: relator length need not be the search cost.* Guide the search by the genus
     defect of the link-graph surface instead (`thzbest.c`, `thick2g.c`).
   - **What is left.** A certificate must change both relators beyond conjugation, and in
     this move graph it must pass through total length above 24, in rank 2 and in rank 3.
     primitive, thickenable and projection goals together. The AK(3) component in F_3
     (total length ≤ 22, 42161 pairs, 84442 Neuwirth tests, none undecided) contains no
     goal (`ak3-rank3-caps14-22.log`).
   - *Denial 3: relator length need not be the search cost.* Guide the search by the genus
     defect of the link-graph surface instead (`thzbest.c`, `thick2g.c`).
   - **What is left.** A certificate must change both relators beyond conjugation, and in
     this move graph it must pass through total length above 22.
     - Endpoints with no separable relator are the only ones Theorem A′ does not constrain.

7. **Heretic lane, second pass: thickenable pairs versus a meet-in-the-middle (w6-082, 2026-09-18).**
   - *Theorem.* `thickenable-z-pairs-lie-in-the-move-class-of-a-basis-pair`, proposed
     established. It cites Scharlemann–Thompson and uses a disc-slide lemma.
     - Every orientably thickenable Z-pair in F_3 is reached from the basis pair by moves
       (P1)–(P2).
     - So the THICK and PRIM endpoints of Attempt 6 have the same reach. A bidirectional
       search with thickenable Z-pairs as the far side adds nothing below the cap, and a
       meeting with AK(3) needs cap ≥ 25.
   - *Tunnels.* `ak3-aut-tunnel-closed-exhaustion`, proposed established by computation.
     - A tunnel is one AC product of any length, followed by Whitehead reduction back
       under the cap.
     - Rank 2, cap 24: the AK(3) component closed under capped moves and tunnels is
       finite. It has 262642 classes, which is S_24 plus 922. It contains no PRIM or THICK
       state. Over 534.6M tunnels, none ends in an entry of length 1.
     - Rank 3, cap 24: finite with 281927 classes, which is S_24 plus 1714. It contains
       no PRIM, THICK or PROJ state, and none of 810.9M tunnels ends in an entry of length 1.
     - Two AC products per excursion ("2-tunnels") add states: 161 against 150 at cap 16,
       still with no goal.
     - Corollary (Whitehead peak reduction): a path from AK(3) to (x, y) by (M1) moves and
       automorphisms needs an excursion above length 24 that contains two AC products, or
       one that starts with an automorphism.
     - The capped move graph is directed. One tunnel endpoint reaches all of S_24, but
       S_24 does not reach it.
   - **Next.** Search at cap 25–26 with excursions carrying two AC products ("2-tunnels":
     M1, reduce, M1, reduce), seeded from the 922 tunnel-only classes. These are the only
     part of the component that the capped searches never saw.

8. **Heretic lane, third pass: two AC products per excursion (w7-082, 2026-09-18).**
   - `ak3-two-tunnel-excursions-above-cap-24`, proposed established by computation. A
     2-tunnel is one AC product above 24, Whitehead reduction to a minimal pair m with
     24 < |m| ≤ 26, a second AC product, and reduction again.
     - The second level depends only on the class of m, so the 61712 in-range tunnels from
       the 922 seeds need only 4340 runs. The tool `t2m.c` reproduces the 161 states of
       `grow2t` at cap 16.
     - Rank 2: 2-tunnels from the tunnel-only states do land outside T_24 (156 new classes
       in the first round). But the closure is finite: after five rounds it has 263067
       states, 425 more than T_24. No state is PRIM or THICK, none of the 6614 intermediate
       classes m is PRIM or THICK, and none of 15.4M second products ends in a primitive
       entry.
   - **Next.** 2-tunnels whose first product starts inside S_24: about 34M in-range
     tunnels, which may collapse by roughly 14 to 1 into classes. Also the rank-3 seeded
     run, and chains of three or more AC products inside the band (`band.sh`), which keep
     landing new states.

9. **Heretic lane, fourth pass: the capped component at cap 26 (w8-082, 2026-09-18).** See
   `ak3-rank2-capped-component-at-total-length-26`.
   - **Rank 2.** S_26 is finite: 1690039 states, exhausted after 46 levels.
     - No state has a primitive entry, and none is thickenable. The 1428319 states outside
       S_24 took the same number of Neuwirth tests, with 0 undecided.
     - The minimum length is 13, attained only by AK(3) and one other state.
     - So a rank-2 path from AK(3) to a goal must pass through total length at least 27.
     - S_28 is finite, with 11535176 states and no primitive entry. So a rank-2 path to a
       primitive pair must pass through length at least 29. THICK was not run at cap 28.
   - **The cap moves the short part.** S_26 has 4036 states of length ≤ 24 that are not in
     S_24, the shortest of length 19. Each is joined to AK(3) only through length 25 or 26.
     S_28 adds 2261 more such states, again with the shortest of length 19.
   - **Rank 3.** S³_26 is finite: 1914058 states, with no primitive entry.
     - Its z-free part is exactly S_26, and the z-free part of S³_24 is exactly S_24. So,
       at these caps, detours through the third generator reach no new pair in F_2.
     - Every state that uses z and lies outside S³_24 has length 25 or 26. There are
       205526 of them, and they were tested for PRIM only.
   - **Dead end.** The Alexander polynomials of the two one-relator quotients take the value
     (1, 1) of the basis pair on 17 states of S_24. So no move-invariant function of
     {Δ_1, Δ_2} obstructs.
   - **Next.**
     - THICK and PROJ on the 205526 new rank-3 states with z. This costs about 145 s of CPU
       per 1000 states on S³_24 states, almost all in the projected Neuwirth tests. On the
       new states, chunks of 1000 did not finish in 1200 s under load.
     - In rank 3, the 2-tunnels that start inside S³_24.
     - THICK on S_28 minus S_26: 9.8M Neuwirth tests, about 3 CPU-days at the measured
       rate.
     - A proof that the part of length ≤ 24 stabilizes, or that it does not, as the cap
       grows. It changed at both 26 and 28.

10. **Heretic lane, fifth pass: does the short part of S_C stabilise? (w9-082, 2026-09-19).**
    See `ak3-capped-stabilisation-bound-refutes-rank2-ac`.
    - **It always stabilises.** For each L, the part of S_C of length ≤ L grows with C inside
      a finite set. So it is constant from some cap σ(L) on, and σ is non-decreasing. There
      is no infinite family of states of one length whose connection caps grow.
    - **But certifying it is the whole problem.** Fix one cap C at which the basis pair is
      absent (C = 26, L = 24 works). Then a proof that the length-≤L part has stabilised at
      C is a proof that AK(3) is not trivial under (M1) and (M2). The counts 4036 (cap 26)
      and 2261 (cap 28) are no evidence either way.
    - **No tower bound on σ unless AC fails in rank 2.**
      - One move multiplies the area of the generators by at most 3. A shortest path inside
        S_C has fewer than 9^C moves.
      - So joining states of areas A and A′ needs cap at least log_9 (log_3 A − log_3 A′).
      - Lishak's presentations (arXiv:1504.00418, Thm 2.3) give two-generator states P_n of
        length at most 5 + 200·2ⁿ, with area above a tower of height n − 1 divided by
        1 + 100·2ⁿ. So joining P_n to the basis pair, or to AK(3), needs cap at least E_{n−3}/4.
      - Hence if σ(L) ≤ E_k(L) for all large L, then AK(3) or some P_n is not trivial. The
        same argument for AC moves on words gives a rank-2 counterexample to AC.
    - **Dead end.** Proving that the short part of S_C stops growing, and bounding the cap
      needed to join a short state to AK(3) by any fixed tower of its length. Both would
      settle a case of AC.

11. **Word maps into Lie groups, up to homotopy (op-twodim, 2026-12-16). Dead end.**
    - *Idea.* Let `H` be a compact connected Lie group, for example SU(2). A balanced
      presentation of the trivial group with relators `r_1, ..., r_n` gives a map
      `r: H^n -> H^n` by evaluation. Use its homotopy class to separate presentations. (Maps
      of this kind, with their degree, are used in OpenAI's counterexample to
      Eilenberg--Ganea, see `fg-group-of-cd-two-and-gd-three-exists`.)
    - *Why it is blind.*
      - Evaluation gives a homomorphism from `F_n` to the group `[H^n, H]` of homotopy
        classes. This group is nilpotent, by a theorem of G. W. Whitehead (*On mappings into
        group-like spaces*, Comment. Math. Helv. 28 (1954), 320--328; read as quoted in
        arXiv:2607.03484v1, Theorem 8.1: for path-connected group-like `G` the class of
        `[X, G]` is at most `cat(X)`). So the homomorphism kills `gamma_c(F_n)` for large `c`.
      - For every `c` the moves (AC1)--(AC3) bring `(r_1, ..., r_n)` to a tuple with
        `r_i = x_i` modulo `gamma_c(F_n)`. For `c = 2`: the exponent matrix is in `GL_n(Z)`,
        so row moves and signs reduce it to the identity. From `c` to `c + 1`: modulo
        `gamma_(c+1)` the error `r_i x_i^(-1)` is a product of commutators `[y, x_j]` and their
        inverses, with `y` in `gamma_(c-1)`, and `[y, x_j] = [y, r_j]` modulo `gamma_(c+1)`.
        For `j = i` conjugate `r_i` by `y` or its inverse. For `j` different from `i` multiply
        `r_i` by a conjugate of `r_j` and by `r_j^(-1)`, or the same in the other order.
      - So after some moves `r` has the homotopy class of the identity map. Hence every
        function of the homotopy class that is constant under the moves has the same value
        on all balanced presentations of the trivial group. The same holds for every
        invariant that only sees the relators in nilpotent quotients of `F_n`.
    - *What could be left, not proved.* One move changes the distance of the values `r_i(h)`
      from 1 at most by a factor of about 2. So the presence of labels `h` that are far from
      1, with all `r_i(h)` very close to 1, may bound the number of moves from below. This
      would not separate classes.
    - Checked by hand by a second agent (`big-white`); no human expert has read it.

12. **Field theories of 2-complexes (ga-cite-exist, 2026-12-16). Dead end, proved. Not continued.** See `field-theories-of-2-complexes-see-simple-homotopy`.
    - *Idea (Quinn, 1992).* A topological field theory of 2-complexes that vanishes on the 2-sphere could give
      different numbers to simple homotopy equivalent complexes.
    - *Why it is blind.* With values in vector spaces, super vector spaces, or one of the known well-behaved symmetric
      tensor categories, such a theory sees the relators only modulo `[N, N]`, where `N` is their normal closure. Simple
      homotopy equivalent complexes have, after moves, relators that agree modulo `[N, N]`.

13. **Modules and matrices over group rings (ga-cite-rings, 2026-12-16). Dead end.** See
    `derived-layers-are-blind-to-andrews-curtis`.
    - *Idea.* Take a quotient `Q = F/M` with `M` inside `F'`, and look for a trace of the relators in
      their Fox derivatives over `Z[Q]`, or in the number of steps needed in `F/M^(j)` as `j` grows.
      (A step multiplies one relator by any element of the normal closure of the others.)
    - *Why it is blind.* If the relators become a basis in `Q`, they become one in `F/M^(j)` for every
      `j`. For two relators at most 3 further steps are enough, for all `j` at once. So neither the
      matrices nor the number of steps sees more than `Q` itself. For solvable `Q` this was known (Burns and
      Oancea 2012).
    - *What it gives.* Two steps carry every pair that normally generates `F_2` to a pair `(r,s)` for which both
      one-relator groups `<a,b | r>` and `<a,b | s>` have a perfect commutator subgroup. So all Alexander
      polynomials can be made 1 at the start, and only non-solvable information is left.
    - Finite quotients are blind too (Borovik--Lubotzky--Myasnikov, arXiv:1103.1295).
    - Not continued.
