---
rg: 2
id: hotel-sign-fixes-what-the-programs-fix-in-linear-models
kind: claim
title: In every approximate linear model of the hotel group, over every field, the sign c fixes all but few of the vectors that the programs fix
distinct_from:
  gem-averaging-for-rank-over-a-finite-group: "That corrects one matrix that nearly commutes with a finite group. This is about vectors fixed by the generators of an infinite subgroup of the hotel group."
  gem-empty-hotel-has-no-rank-models: "That is the open question whether rank models exist at all. This is one property that every such model has."
---

**Setting.** `G` is the finitely presented group with ten letters of `hotel-with-eleven-moves-has-no-matrix-imitation` (seven programs `s`, the swaps `sigma`
and `p`, the switch `x`) with the relations for one room, `R`, and `c` is the sign, a central element of `G` of order 2. Let `K` be any field, `V` a finite
dimensional vector space over `K`, and `rho` a homomorphism from the **free** group on the ten letters to `GL(V)`. So the relations need not hold.
Let `D = sum over r in R of rank(rho(r) - 1)`, and let `F` be the space of vectors fixed by `rho(s)` for all seven programs `s`.

**Theorem.** There is a number `C` that depends only on the presentation, not on `K`, `V` or `rho`, such that

    dim F <= dim { v in F : rho(c) v = v } + C D.

So if `rho(c) = -1` and `2 != 0` in `K`, then `dim F <= C D`: in a model with few broken relations the programs have almost no common fixed vectors.
The same holds for every tensor power: if moreover `m` is odd and `n = dim V`, the common fixed vectors of the programs in `V^(tensor m)` have dimension
at most `C m D n^(m-1)`.

**What was known.** For unitary matrices and the Hilbert-Schmidt norm the hotel group has no models at all
(`hotel-with-eleven-moves-has-no-matrix-imitation`, with a Lean proof). Over fields of a fixed positive characteristic other groups without linear
models follow from failures of direct finiteness (arXiv:2611.04599, a preprint). Whether some group has no rank models over fields whose
characteristic tends to infinity, or over `C`, is open as far as we know (`non-weakly-sofic-group-exists`; Arzhantseva and Paunescu, *Linear sofic groups
and algebras*). The argument is the old one for a subgroup that is conjugate into itself, which has the same fixed space as its conjugate, made to
count errors. It is elementary and may be folklore; one web search on 1 January 2027 found no statement of it, which is no evidence of novelty.

**What it does not do.** It gives **no** group that is not linear sofic or not weakly sofic. The regular representation has no fixed vectors and satisfies
the theorem.

The proof is on `hotel-sign-fixes-what-the-programs-fix-in-linear-models-proof`. It was written by an AI agent; no person has checked it.

**Lean.** The theorem (without the sentence about tensor powers) is proved in the package `hotel-sign-linear-models` on the branch
`palomar-packages`, theorem `HotelSignLinearModels.main_result`, with the three standard axioms; it was compiled on GitHub Actions.

## Attempts

**Rank healing and doubling, as a road to a group that is not weakly sofic** (1 January 2027). The plan: repeat the proof for unitary matrices with
ranks. First show that a matrix that almost commutes in rank with the programs is near one that commutes (*healing*), then count copies.

- *Vectors need no healing, and that is the whole theorem above.* Vectors that the generators almost fix contain a large space that they fix exactly,
  the intersection of kernels. The counting then ends after one line, but only for the space `F`, which may well be `0`.
- *So the quiet objects have to be matrices,* as in the unitary proof, where `F` is the commutant and always contains `1`. A commutant of small
  dimension is lost in the errors: on matrices of size `n` the action is exact only up to spaces of dimension about `rank(error) * n`.
- *Rank is not additive over rooms.* For unitary matrices "copies are free" because disturbances from different rooms are orthogonal, so their
  squares add up to at most the disturbance of all rooms together. Ranks do not add. Let `V = K^r tensor K^(n+1)` with basis blocks `0, ..., n`, let
  `s_i` be `-1` on block `i` and `1` elsewhere, and let `x = 1 + (E_10 + ... + E_n0)`. Then `y_i = 1 + E_i0` commutes with `s_k` for `k != i` and with
  the product of all `s_k` except `s_i`, and `rank(s_i y_i - y_i s_i) = r` for every `i`, while `rank(s x - x s) = r` for `s = s_1 ... s_n`. So the
  inequality "sum over rooms <= constant times all rooms together" fails by the factor `n` for these natural choices. It does not show that no other
  choice of `y_i` works: `y_i = 1` does here.
- *When the other rooms form a finite group,* `gem-averaging-for-rank-over-a-finite-group` gives a matrix that commutes with all of them at distance
  at most twice the average defect, and then copies are free with nothing to prove. So for ranks the whole difficulty of "copies are free" is healing
  for the infinite group of programs.
- *Healing alone does not visibly finish.* What it would give is an algebra `Q` of matrices in a limit, isomorphic by a move to an algebra that contains
  16 independent copies of `Q`. Such algebras exist (an increasing union of `2^k x 2^k` matrices). The unitary proof excludes them by a maximal list at
  each finite size, with labels up to `log d^2`. We found no rank version of these labels.
- *What would revive it.* A labelled count for ranks that is exact on the new lists and only approximate in the weights, or a proof of healing together
  with a reason why the commutant of the programs in a model is small.
