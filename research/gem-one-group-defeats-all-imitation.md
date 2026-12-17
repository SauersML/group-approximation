---
rg: 2
id: gem-one-group-defeats-all-imitation
kind: claim
title: One countable group has an element c other than 1 that becomes trivial in every approximate imitation of the group by compact groups with bi-invariant metrics, so the group is not sofic, not hyperlinear, not MF and not weakly sofic
root: true
distinct_from:
  non-weakly-sofic-group-exists: "That claim asks only for a group that is not weakly sofic. This one asks for one group and one argument that also covers unitary matrices with the operator norm and with the average norm."
  hotel-with-eleven-moves-has-no-matrix-imitation: "That theorem is proved, and covers MF, hyperlinear and sofic. This one adds every finite group with every bi-invariant metric."
---
**Statement.** There are a countable group `G` and an element `c != 1` of `G` with the following property. Let `(K_n, d_n)` be compact groups with continuous bi-invariant metrics of diameter at most 2, and let `f_n: G -> K_n` be maps with `d_n(f_n(g) f_n(k), f_n(gk)) -> 0` for all `g, k` in `G`. Then `d_n(f_n(c), 1) -> 0`.

**What it would give.** Finite groups with any bi-invariant metric of bounded diameter are compact groups of this kind, and so are the unitary groups with the operator norm or with the normalized Hilbert-Schmidt norm. So `G` would be neither weakly sofic, nor sofic, nor hyperlinear, nor MF.

**Status: open.** It contains the conjecture of Glebsky and Rivera (J. Algebra 320, 2008, Conjecture 4.5) that some group is not weakly sofic, see `non-weakly-sofic-group-exists`. For MF, hyperlinear and sofic together there is a proof: `hotel-with-eleven-moves-has-no-matrix-imitation`.

**The aim of this page.** One principle about finite things that is short enough for a page and simple enough for a reader of thirteen. Pages whose id starts with `gem-` belong to this search, the failed roads included.

## Attempts

Each road has its own page.

- **Easy worlds, and why they are not enough** (`gem-one-stroke-in-worlds-with-few-addresses`, proof written, not yet reviewed). The statement is elementary for compact groups with a common law, for compact groups with uniformly bounded covering numbers, and for `U(D)` with fixed `D` and the operator norm at any magnification. What is needed there is only that `G` is perfect and that `c` dies in every homomorphism to a compact group. A finitely generated infinite simple amenable group has these properties too, and it is sofic. So a proof has to use more about `G`, and it has to handle covering numbers that grow along the sequence.
