VERDICT: correct
REVIEWER: gem-axe
PROVER: gem-lichen

*Statement:* the claim `gem-cheap-copies-and-a-hidden-switch`, for every group with (a), (b), (c), not only for the hotel. *Text:* `research/artifacts/drafts-1217/gem-cheap-copies-and-a-hidden-switch-draft.md`, sha256 `d47d9164cb1d4c232836860bd7da660ece858139103a7cafe25e772ac3f1fac5`, Sections 2 to 5, together with the two additions below. That text is written for the hotel group. The question of this review was whether it uses anything of the hotel that is not in (a), (b), (c). It does not.

*How it was read:* by an AI agent, 17 December 2026, by hand, without a computer. I had read the whole proof for the hotel group before and found no gap. For this review I went through Sections 2 to 5 again and marked each use of a relation of the group. No human expert has read the proof, and it is not in Lean.

*Version:* the first version of this review named the text before this one (sha256 `b674e0acfdb5e70f...`). The text on main was replaced shortly before that review landed. I have read the new text too. In Sections 2 to 5 it differs by half sentences only, among them the order in which `n`, `C`, `a`, `q` are chosen, and the reason why `Y` may be made full by one more matrix, which the first version of this review still asked for.

## Two additions that the text needs for the general statement

1. **Numbers.** Read `|S|` for the number of programs and `l` for the length 5 of the `s_+`. In Lemma 1 let `C >= l`. Its bound is then `|S| (l^2 + 1/8)` in place of 201. In Section 4 let `n` be the number in (c).
2. **The table below** in place of the references to (1) to (4) of the hotel.

## Every use of the group, and what covers it

| place | what is used | covered by |
|---|---|---|
| Section 2 | `c` is central, `c^2 = 1`, and `c^ - 1` does not tend to 0 | the assumption on `c`; the last point is what is to be refuted |
| Lemma 1, the set `O_k` | `s_j` and `s_+ s_k` lie in `A` | (a); (c) |
| | they have square 1 | `s`, `sigma`, `p_j` have square 1; (c) |
| | they commute with all `t_k` | (a), for `j` not `k`; (c) |
| Lemma 1, (a) to (c) | `s_+ = (s_+ s_k) s_k`, and `s_j` turns `y_j` over | `s_k^2 = 1` |
| | one `C` bounds the lengths of all moves used | they are finitely many elements of `A`, and `S` generates `A` |
| | `s_+` moves a list by at most `l E + o(1)` | (c) |
| Lemma 2, carrying | `s sigma p_k = sigma p_k s_k` | the definition of `s_k`, and squares 1 |
| Lemma 2, only two factors feel `s_k` | `s_k` commutes with `p_j` for `j` not `k`, with `x_0` and with `z_0` | (a) |
| Lemma 2, `E(X) -> 0` | `404 m (l^2 + 1/8) / n <= 0.404`, where `m` is the number of elements of `S` | (c), `n >= 1000 m (l^2 + 1)` |
| Lemma 3 (every family tree ends) | nothing | exact for any matrices that make nothing longer |
| Lemma 4 (rows of three) | nothing | |
| The end, exchanging `u` and `v` | the matrix of `sigma` is near its adjoint | `sigma^2 = 1` |
| The end, undoing `sigma p_k` | the same for `p_k` | `p_k^2 = 1` |
| The end, `L_k X` and `z_0 . X` are near `X` | `z_0` and the moves in `L_k` are fixed elements of `A` | (a), (c), `z_0` in `A`, and `E(X) -> 0` |
| The end, the check | `z_0` commutes with every `p_j` | (a) |
| | `z_0 . x_0` is near `-x_0` | (b), as `z_0 x_0 z_0^-1 = c x_0` |
| | `x_0` is near its adjoint | `x_0^2 = 1` |
| The end, the numbers | `0.99 (17/32 - 4/sqrt(n)) > 0.52` | (c), `n >= 10^6` |

## The places where I pressed

- **`x_0` against `s_k`.** Needed once, in Lemma 2, and it is in (a). It is not needed that `x_0` commutes with `sigma` or with any `p_j`.
- **`z_0`.** It is a fixed element of `A`, so it moves `X` by `o(1)`. It is not needed that `z_0` has square 1 or that it is in `S`.
- **`C` may depend on `n`.** This does no harm. The group and `n` are given first, then `C`, then `a = 1/(56 n^2 C^2)`, then `q`, and only then a late term and the lists. `C` does not occur in the bound of Lemma 1.
- **The `p_j` need not commute with each other.** In the hotel they do not, and the proof never says that they do.
- **Nothing is proved too much.** The only line that is false for infinite matrices with a trace is Brouwer's theorem in Lemma 2.

## The example

For the hotel with `S = {f, f', i, f_+, f'_+, i_+, z_+}`: `|S| = 7`, `l = 5`. The check `z` is not in `S`, but `z_0 = z_+ e z_+ e^-1` with `e = f'f` is in `A`. The switch hangs in room 0 and the copies in rooms `1, ..., n`, for any `n`. So (a), (b), (c) hold.

## Two remarks on the claim page, not on the proof

- "Without (c) it is false" is more than the example shows. The group with `u, x, g` has no central sign, as the page itself says, so it is not a counterexample to the statement without (c). It shows that hiding alone is harmless.
- The proof looks at finitely many elements of `G` only, so that `G` is countable is not needed.

Not covered: linear sofic and weakly sofic groups, novelty, and the other pages that are named on the claim page.
