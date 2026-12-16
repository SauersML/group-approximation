---
rg: 2
id: approximation-classes-have-only-known-inclusions
kind: claim
title: Among five approximation classes only the four known inclusions hold
root: true
distinct_from:
  mf-convention-sofic-separation-map: that compares the different MF conventions with soficity alone; this compares five classes with each other at one MF convention.
  sofic-linear-weakly-sofic-chain-has-a-strict-link: that says one of two links is strict; this asks for every separation.
  every-approximation-class-omits-a-group: that asks for a group outside each class; this asks how the classes sit inside each other.
---

**Root.** Write `S`, `H`, `L`, `W`, `M` for the classes of countable groups that are sofic, hyperlinear, linear sofic over
`C`, weakly sofic, and MF (weak norm-corona convention). The only inclusions between two different classes are those that
follow from

`S <= H`, `S <= L`, `L <= W`.

**This is a test statement, not a prediction.** Every clause is the answer "no" to a natural question. If one of the
missing separations fails, this claim is false, and that failure is a theorem worth having.

**State on 2026-12-15.** There are 20 ordered pairs. Four are inclusions (`S` in `H`, `L`, `W`, and `L` in `W`). For the
other 16:

| Separation | Status | Claim |
|---|---|---|
| `S` not in `M`, hence `H`, `L`, `W` not in `M` | established | `finitely-presented-sofic-non-mf` |
| `M` not in `H`, hence `M` not in `S` | established | `fp-surjunctive-mf-nonhyperlinear-group` |
| `H` not in `S` | established by citation | `hyperlinear-nonsofic-group` |
| `W` not in `H`, hence `W` not in `S` | established | `weakly-sofic-not-hyperlinear` |
| `L` not in `H`, hence `L` not in `S` if it holds | open | `c-linear-sofic-nonhyperlinear-group` |
| `W` not in `L` | established | `weakly-sofic-not-c-linear-sofic` |
| `H` not in `W`, hence `H` not in `L` if it holds | open | `hyperlinear-non-weakly-sofic-group` |
| `M` not in `W`, hence `M` not in `L` if it holds | open | `mf-non-weakly-sofic-group` |

In this table, `H` not in `S`, `M` not in `H`, `W` not in `H` and `W` not in `L`, and what follows from them, rest on unrefereed 2026 papers, which are named in
those claims.

So ten separations are established and six are open. The three open claims in the table settle all six.

## Where the named nonsofic groups sit

Collected 2026-12-15 from claims in this graph. "?" means that nothing recorded here decides the cell; it is not a prediction. All groups in the table
are nonsofic. Nonsoficity and all entries "not in `H`" rest on unrefereed 2026 papers. For the other entries see the claims named.

| Group | `H` | `L` | `W` | `M` | Claims |
|---|---|---|---|---|---|
| Dyadic de Cornulier--Thom group | in | ? | in | in | `nonsofic-hyperlinear-mf-weakly-sofic-group` |
| Rational Jacobi groups modulo the integers in the center, rank at least 5 | in | ? | in | in | arXiv:2612.02968, Theorem C; `central-quotients-of-rf-groups-are-weakly-sofic`; `central-quotients-of-residually-finite-groups-are-mf` for finitely generated subgroups |
| Kun--Thom coset wreaths with lamps `C_2` | not in | ? | in | not in | `weakly-sofic-not-hyperlinear`, `kun-thom-wreath-weak-mf` (resolved negatively) |
| Kun--Thom doubles over `F_2` | not in | ? | in | in | `kt-doubles-are-mf-but-not-hyperlinear`, `residually-finite-doubles-are-weakly-sofic` |
| Elek's elementary group over the group algebra of a double, characteristic 2 | not in | not in | in | not in | `weakly-sofic-not-c-linear-sofic`; for `M`, the attempt below |
| Binary Leavitt unit group | not in | not in | ? | not in | `binary-leavitt-unit-group-is-not-hyperlinear`, `binary-leavitt-units-not-char-zero-linear-sofic`, `binary-leavitt-all-ranks-full-mf-radical` |
| Hyperbolic groups with a one-sided inverse over `F_p` | ? | ? | ? | ? | `direct-finiteness-fails-in-every-positive-char` |

**What the table shows.**

- None of these groups settles an open row as it stands. The first two rows cannot give "`H` not in `W`" or "`M` not in `W`", since they are weakly sofic.
- `c-linear-sofic-nonhyperlinear-group` would follow from an "in" at one of the two "?" in column `L` that stand next to "not in `H`".
- The groups in the last row are the only ones in the table that are recorded here as not surjunctive, and none of their cells is decided. An "in" in
  column `H`, `W` or `M` of that row would settle clause (iii), (ii) or (iv) of `only-soficity-forces-surjunctivity`; an "in" in column `L` would settle (ii).

## Attempts

- **An MF group that is not linear sofic over `C`, from elementary groups over a double: dead (2026-12-15).** Such a group would settle
  "`M` not in `L`". Take a Kun--Thom pair `H < G` of Theorem E over a field of characteristic 2 and `D = G *_H G`. The elementary group
  `EL_m(k[D])` with `k` of characteristic 2 contains the wreath product `(direct sum over G/H of C_2) x| G`, which is not MF by
  `nonsofic-mechanism-mf-classification`. So `EL_m(k[D])` is not MF.
  - *Embedding.* Write `g_1`, `g_2` for the two copies of `g` in `D`. For `y` in `G` put `s_y = y_2 y_1^-1`. It depends only on `yH`,
    and different cosets give different elements, because the two copies of `G` meet in `H`. Also `g_2 s_y g_1^-1 = s_(gy)`.
  - So `g -> diag(g_2, g_1, 1, ..., 1)` permutes the commuting involutions `e_12(s_y)` as `G` permutes `G/H`. These diagonal matrices
    lie in `EL_m(k[D])` for `m >= 3`, because `D` is perfect.
  - *What survives.* An MF group whose failure of linear soficity does not come from a Kazhdan compression with torsion lamps.
