# Where the nonsofic groups of 2026 sit: table of 2026-12-15

Rows are groups, columns are properties. The entries come from claims in this graph and from published theorems named below the table.

- **yes / no**: decided by the source named in the notes. **open**: nothing in this graph or in the sources named here decides it. That is not a prediction, and no
  separate literature search was made for each such entry. **not studied**: left out on purpose.
- **†**: rests on at least one preprint of 2026 that is not refereed as far as we know.
- **°**: established in this graph, but its proof has no separate file in `research-reviews/`.
- "Linear sofic" is meant in the normalized rank metric. The column for finite fields says over which fixed characteristic. MF means the weak norm-corona convention.

| # | Group | Sofic | Linear sofic over C | Linear sofic over finite fields | Weakly sofic | Hyperlinear | MF |
|---|---|---|---|---|---|---|---|
| 1 | Dyadic de Cornulier--Thom group | no † | open | open | yes | yes | yes |
| 2 | Rational Jacobi groups modulo the integers in the center, rank at least 5 | no † | open | open | yes | yes | yes |
| 3 | Kun--Thom coset wreaths with lamps C_2 | no † | not studied | not studied | yes | no † | no † ° |
| 4 | Kun--Thom double D_6 of rank six over F_2 | no † | open | open | yes ° | no † | yes ° |
| 5 | EL_80 over F_(2^20)[D], D a Kun--Thom double | no † | no † | open | yes | no † | no † ° |
| 6 | EL_m(Z[N]), m at least 3, N the sofic group of `linear-sofic-nonsofic-in-every-characteristic` | no † | yes | open | yes | no † | open |
| 7 | EL_m(F_q[N]), q = 2^20, m at least 8d, same N | no † | no † | yes, characteristic 2 | yes | no † | open |
| 8 | The simple group EL_3(R) of `simple-kazhdan-linear-sofic-nonsofic-group` | no † | open | yes, characteristic 2 | yes | no † | open |
| 9 | Unit group of the binary Leavitt algebra over F_2 | no | no † ° | open | open | no † ° | no ° |
| 10 | Torsion-free hyperbolic groups G_p with a one-sided inverse in F_p[G_p] | no † | open | no in characteristic p †, otherwise open | open | open | open |
| 11 | Sandhu--Thom hyperbolic group | no † | open | open | open | open | open |
| 12 | Ersoy's nonsofic Tarski monsters | no † | open | open | open | open | open |
| 13 | Brin groups nV for all large n | no † | open | open | open | no † | no † |
| 14 | The group of `some-group-is-linear-sofic-over-no-field` | no † | no † ° | no in every fixed characteristic † ° | open | no † ° | no ° |
| 15 | For comparison: the sofic group E of `finitely-presented-sofic-non-mf` | yes ° | yes ° | yes, every characteristic ° | yes ° | yes ° | no ° |

| # | Residually finite | Property (T) | Finitely presented | Simple |
|---|---|---|---|---|
| 1 | no | yes | yes | no |
| 2 | no | no | no | no |
| 3 | no † | no | no | no |
| 4 | no † | no | yes ° | no |
| 5 | no † | yes | open | no |
| 6 | no † | yes | open | no |
| 7 | no † | yes | open | no |
| 8 | no | yes | open | yes |
| 9 | no | yes ° | yes † ° | yes ° |
| 10 | no † | open | yes † | no |
| 11 | no † | open | yes † | no |
| 12 | no | yes for the groups of Theorem B †, otherwise open | open | yes |
| 13 | no | yes † | yes | yes |
| 14 | no | no | no | no |
| 15 | no ° | open | yes ° | no ° |

## Sources, row by row

1. `nonsofic-hyperlinear-mf-weakly-sofic-group`; nonsofic by Burton--Juschenko, arXiv:2612.02968, Theorem A. Property (T) and finite presentation: de Cornulier, Proc. Amer.
   Math. Soc. 135 (2007), 951--959, Theorem 1.3 and Proposition 2.7, with block sizes 1, 3, 3, 1 and p = 2. Not residually finite: the center contains `Z[1/2]/Z`, which has no nontrivial
   finite quotient.
2. Nonsofic and hyperlinear: arXiv:2612.02968, Theorem C. Weakly sofic: `central-quotients-of-rf-groups-are-weakly-sofic`. MF: `central-quotients-of-residually-finite-groups-are-mf` for the finitely
   generated subgroups. Not residually finite: the center contains `Q/Z`. Not finitely generated, because finitely many rational matrices have a common denominator; so neither finitely presented nor Kazhdan.
3. `kun-thom-nonsofic-wreath`, `weakly-sofic-not-sofic`, `kun-thom-wreath-family-is-not-hyperlinear`, `kun-thom-wreath-weak-mf` (resolved negatively). No property (T): for `0 < s < 1` the function
   `s^(number of nontrivial lamps)` is positive definite, and it tends to 1 pointwise but not uniformly as `s` tends to 1. Not finitely presented: by de Cornulier, *Finitely presented wreath products and
   double coset decompositions*, Geom. Dedicata 122 (2006), the action on pairs of sites would have finitely many orbits; here `Gamma` lies in a normal subgroup with quotient `SL_d(Z)`, which is infinite.
4. `fp-surjunctive-mf-nonhyperlinear-group`, `residually-finite-doubles-are-weakly-sofic`. No property (T), since it is a nontrivial amalgam. Not simple, since it maps onto one factor.
5. `weakly-sofic-not-c-linear-sofic`, `el80-over-double-ring-is-not-char-zero-linear-sofic`, `residually-p-by-rf-group-ring-units-weakly-sofic`. Not MF: the first attempt in
   `approximation-classes-have-only-known-inclusions`. Not hyperlinear: `D` is perfect, so `g -> diag(g, 1, ..., 1)` embeds it.
6. and 7. `linear-sofic-nonsofic-in-every-characteristic`, `linear-soficity-depends-on-the-characteristic`; `d` is the number of generators of the algebra `F_q[N]` there. For rows 5 to 7: property (T) by
   Ershov--Jaikin-Zapirain, and not simple because of the augmentation of the group ring.
8. `simple-kazhdan-linear-sofic-nonsofic-group`.
9. `openai-leavitt-unit-nonsofic` (Lean), `binary-leavitt-units-not-char-zero-linear-sofic`, `binary-leavitt-is-fp-simple-kazhdan-nonhyperlinear`, `binary-leavitt-all-ranks-full-mf-radical`.
10. `direct-finiteness-fails-in-every-positive-char`, `linear-sofic-group-algebra-is-stably-finite`. These are the only groups in the table that are recorded here as not surjunctive, apart from row 14, which contains them.
11. `torsion-free-nonsofic-hyperbolic-group`. For rows 10 and 11: hyperbolic groups are finitely presented, and a nonelementary hyperbolic group is not simple, because it is SQ-universal (Gromov; Olshanskii;
    Arzhantseva--Minasyan--Osin, arXiv:math/0601590, with the trivial subgroup as the only peripheral one), while a countable simple group has only countably many finitely generated subgroups.
12. `ersoy-nonsofic-tarski-monsters`. Simple: for exponent `p`, a nontrivial proper normal subgroup has order `p`, so its centralizer has finite index and is the whole group; with a further
    element it would generate a subgroup of order `p^2`, which does not exist. In the torsion-free case the groups of Theorem B of the paper are meant.
    Property (T): the groups of Theorem B are quotients of every non-cyclic torsion-free hyperbolic group, and some of those have property (T); see
    `nonsofic-kazhdan-torsion-free-tarski-monster`, which also gives such a monster without Theorem B. Finitely presented: a Tarski monster built as the limit of an infinite sequence of
    proper quotients of hyperbolic groups is not finitely presented, since it would equal one of those hyperbolic groups, and no infinite hyperbolic group is a Tarski monster. Whether the
    groups that Ersoy cites are built that way was not checked, so the entry stays open.
13. `large-brin-groups-have-only-trivial-matrix-models`, `brin-groups-nv-are-kazhdan-for-large-n`. Simple: Brin, Publ. Mat. 54 (2010). Finitely presented: Hennig--Matucci, Pacific J. Math. 257 (2012).
14. Contains the groups of rows 9 and 10.
15. `finitely-presented-sofic-non-mf`, `sofic-implies-linear-sofic-over-every-field`.

In rows 8, 9, 12 and 13 "not residually finite" holds because the group is infinite and simple. In rows 3 to 7, 10 and 11 it follows from "not sofic".

**Checking.** A second agent (`ga-audit`, 2026-12-15) checked the entries of rows 1, 2, 3, 5 and 12 that are argued above and looked through the rest of the second table; it found no wrong
entry. For the older sources in rows 3, 10, 11 and 13 only the arXiv abstracts were opened (math/0509090, math/0601590, 0904.2624, 1105.3714); each states the result used here.

**Left out.** Brin's group 2V: the arguments in this graph are recorded there as research proofs that await independent checking.

## What the table shows

- No group is known here that is not weakly sofic. The entries "open" in that column are the Leavitt unit group, the hyperbolic groups, the Tarski monsters, the Brin groups and row 14.
- Each of the groups that is known to be hyperlinear and not sofic is weakly sofic and MF.
- In the table every class except the sofic groups contains a nonsofic group, and rows 6 and 7 show that linear soficity depends on the field.
- For the nonsurjunctive groups in row 10 no approximation property is decided except the failure of soficity and of linear soficity in one characteristic.
