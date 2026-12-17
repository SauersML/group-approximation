---
rg: 2
id: gem-one-group-defeats-three-imitations
kind: claim
title: One countable group is not sofic, not hyperlinear and not MF
distinct_from:
  hotel-with-eleven-moves-has-no-matrix-imitation: "That claim is about one explicit group. Here any group will do; the page collects the ways to prove the statement and looks for the shortest one."
  gem-one-group-defeats-all-imitation: "That claim also covers every finite group with every bi-invariant metric, and is open."
---
**Statement.** There is a countable group that is not sofic, not hyperlinear and not MF.

**Status.** Known: it follows from `hotel-with-eleven-moves-has-no-matrix-imitation`, see the route `gem-three-imitations-by-the-hotel`. Groups with these properties were found in 2026 by several authors; the short paper in `notes/short-proof/` names them.

**Why this page exists.** It is the place where shorter proofs are wired in. A new road is a route with this page as its target. The aim is a complete proof on at most three or four pages that a reader of thirteen can retell.

## Attempts

Each road has its own page, with an id that starts with `gem-`.

### Which properties of the hotel does the proof use, and which of them does a sofic group have?
**Why the question.** `G_0 = < u, x, g | g u^2 g^(-1) = u, [x, u^2] = 1 >` contains the three-line seed (`V = <u^2>` lies in `U = <u>`, `g` carries `V` onto `U`, and `x`
commutes with `V` but not with `u`), and it is sofic (`gem-centralizer-seed-forces-metric-growth`). So a proof must use more than the seed. We read
`notes/short-proof/short.tex` line by line. `A` is the group of programs, `A_k` its copy in room `k`, carried there by `p_k sigma`.
Groups 1 and 2 are the sofic groups of `gem-two-sofic-groups-with-most-of-the-hotel`. A program `t`
*runs* `s` in room `k` if `t` is `s_k` times something that commutes with `A_k`.

| property of the hotel | where the proof uses it | `G_0` | group 1 | group 2 |
|---|---|---|---|---|
| (a) each room is a copy of `A` inside `A`, and the copies commute | "Copies are free"; carrying what room `i` sees into room `*` | yes | yes | yes |
| (b) a switch ignores the other rooms | "The average view is quiet" | yes | yes | yes |
| (c) `sigma` and the `p_k` have order 2 | the game is fair; `V^+` beats `X` | no | yes | yes |
| (d) switch and check disagree by a central sign, with 16 patterns | the start (`c` becomes `-1`); "The checks make the labels honest" | no | yes | yes |
| (e) **the mover `p_j` ignores every other room** | twice: the checks hardly move `p_j X`; a program in room `i` does not feel `p_j X` | no | **no** | yes |
| (f) **finitely many programs generate `A`, and one of them with a bounded number of letters runs a program in all rooms** | "Eight programs are enough"; the numbers `K`, `n`, `C`, `lambda`; "Copies are free" | yes, for a trivial reason: `A` is cyclic | yes, for the same reason: `A` is commutative | **no** |
| (g) the programs in `S` have order 2 | projections in "Copies are free" | no | no | yes |

**Never used after the first lemma:** that `sigma A sigma` commutes with `A`, and that `p_j` commutes with the switches in other rooms.
**Never used at all:** that `A` is not amenable, not commutative, or infinite.

**Answer.**
- *(c) and (d) do not separate.* Group 1 has them and is sofic. It is a better test than `G_0`, since it also catches arguments with signs and mirrors.
- *What separates is (e) together with (f).* Each alone is harmless. Group 2 has everything except (f). Group 1 has (f) but neither (e) nor (g). A sofic group with
  (f), a mirror and letters of finite order, but without (e), was known here: `cheap-copying-one-way-in-a-sofic-group`. We did not check (b) and (d) for it. That
  rooms and cheap copies are both needed is also the last section of `one-mirrored-cheap-copy-excludes-matrix-models`.
- *"`U` is not amenable" is a consequence, not the separating hypothesis.* If `A` is not commutative, (a), (f) and (g) force it, for enough rooms and
  if running a program everywhere is a homomorphism, as in the hotel (`proper-actions-make-every-copying-expensive`). If `A` is commutative, (e) and (f) cannot both hold with switches (last section of the page on the two groups).
- *And it is not enough.* In the sofic group of `cheap-copying-one-way-in-a-sofic-group` the group `A` is not amenable and copies itself cheaply. Thompson's
  group V, sofic by a preprint, has rooms and a mirror and is not amenable, but pays about `N` letters for `N` copies (`exact-copying-prices-of-v-and-2v`).

**What this says about shorter proofs.** A proof that uses only (a), (b), (c), (d), (f) is wrong, by group 1. A proof that uses only (a), (b), (c), (d), (e), (g) is
wrong, by group 2. For other groups something weaker may take the place of (f), see `calming-average-excludes-matrix-models`. The part of the present proof that belongs to (f) is "Copies are free", and
(e) is one line in the last section.

**Not settled.** (g) looks like a convenience, but we have not rewritten the lemma without it. Not reviewed: the reading of the paper, and the two groups.
