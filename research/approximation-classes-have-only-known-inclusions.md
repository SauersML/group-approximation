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
| `W` not in `L` | open | `weakly-sofic-not-c-linear-sofic` |
| `H` not in `W`, hence `H` not in `L` if it holds | open | `hyperlinear-non-weakly-sofic-group` |
| `M` not in `W`, hence `M` not in `L` if it holds | open | `mf-non-weakly-sofic-group` |

In this table, `H` not in `S`, `M` not in `H` and `W` not in `H`, and what follows from them, rest on unrefereed 2026 papers, which are named in
those claims.

So nine separations are established and seven are open. The four open claims in the table settle all seven.

**At least one of the first two open rows holds.** Let `K` be a group in `W` and not in `H`. If `K` is in `L`, then `L` is
not in `H`; otherwise `W` is not in `L`. For `F = C` this sharpens `sofic-linear-weakly-sofic-chain-has-a-strict-link`, where
the first alternative is only that `L` is not in `S`.
