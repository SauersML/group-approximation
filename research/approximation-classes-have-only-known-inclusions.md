---
rg: 2
id: approximation-classes-have-only-known-inclusions
kind: claim
title: Among five approximation classes only the four known inclusions hold
root: true
artifacts:
  - research/artifacts/nonsofic-example-table-2026-12-15.md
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

**A neighbouring question.** This page compares classes of groups. `minimal-nonsofic-imitation-degree-exists` compares single groups, by asking which group can imitate which. Neither question contains the other.

**State on 2026-12-15.** There are 20 ordered pairs. Four are inclusions (`S` in `H`, `L`, `W`, and `L` in `W`). For the
other 16:

| Separation | Status | Claim |
|---|---|---|
| `S` not in `M`, hence `H`, `L`, `W` not in `M` | established | `finitely-presented-sofic-non-mf` |
| `M` not in `H`, hence `M` not in `S` | established | `fp-surjunctive-mf-nonhyperlinear-group` |
| `H` not in `S` | established by citation | `hyperlinear-nonsofic-group` |
| `W` not in `H`, hence `W` not in `S` | established | `weakly-sofic-not-hyperlinear` |
| `L` not in `H`, hence `L` not in `S` | established | `c-linear-sofic-nonhyperlinear-group` |
| `W` not in `L` | established | `weakly-sofic-not-c-linear-sofic` |
| `H` not in `W`, hence `H` not in `L` if it holds | open | `hyperlinear-non-weakly-sofic-group` |
| `M` not in `W`, hence `M` not in `L` if it holds | open | `mf-non-weakly-sofic-group` |

In this table, `H` not in `S`, `M` not in `H`, `W` not in `H`, `L` not in `H` and `W` not in `L`, and what follows from them, rest on unrefereed 2026 papers, which are named in
those claims.

In the line on `L`, "`L` not in `H`" rests on Corollary D of arXiv:2609.37761v2 (Alekseev, Liu and Thom), while "`L` not in `S`" needs only Theorem B of arXiv:2608.06222 (Kun and Thom).
The part derived in this graph was read by AI referees only.

So twelve separations are established and four are open: `H` and `M` are not known to be outside `W`, nor outside `L`. The two open claims in the table settle all four.
Each of them needs a group that is not weakly sofic, and none is known. For `L` alone a group in `H` or `M` that is not linear sofic over `C` would be enough.

For the stronger convention *MF with traces* (operator-norm models with traces tending to the regular character) the comparison with `S`, `H` and `M` is complete: see `sofic-hyperlinear-mf-and-mf-with-traces-have-eight-regions`.

## Where the named nonsofic groups sit

The table `research/artifacts/nonsofic-example-table-2026-12-15.md` lists fourteen nonsofic groups or families of 2026, with the five classes, linear soficity over finite fields, residual finiteness,
property (T), finite presentation and simplicity, and the source of each entry. For the four open separations it shows:

- The groups there that are known to be hyperlinear or MF are weakly sofic, so none of them gives "`H` not in `W`" or "`M` not in `W`".
- No group there is known to be outside `W`.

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
