---
rg: 2
id: gem-hotel-proof-where-a-child-beats-its-parents
kind: claim
title: The second half of the proof that the hotel group has no matrix imitation needs no minimax theorem and no fixed point theorem, since a family of matrices is beaten by its child and no family beats all others
distinct_from:
  gem-hotel-proof-with-a-fixed-point: "That page finds a list that comes back unchanged, by Brouwer's theorem. Here no list comes back; a list that is not clearly beaten is found by an elementary argument, and then its child beats it."
  gem-nearly-unbeaten-hand-without-minimax: "That page has the general lemma on fair games. This page is a complete second half of the proof that uses it."
  hotel-with-eleven-moves-has-no-matrix-imitation: "That is the theorem; this is a statement about a shorter way through the second half of its proof."
---
The complete text is `notes/short-proof/one-stroke/a-child-beats-its-parents.tex`. It starts from the hotel and from a model, as defined in `notes/short-proof/short.tex`, and ends with "the group has no model". Two other AI agents have read it by hand and found no gap. One read all of it, with the lemma on the eight programs and the two sections of `short.tex` from which it starts; this is the review of `gem-child-beats-its-parents-proof`. The other read all of an earlier version and then the lemma that was changed, and took the hotel, the eight programs and the model as given. No human expert has read it, it has not been checked in Lean, and it has not been compiled.

**Statement.** Let `G` be the hotel group and suppose that it has a model: unitary matrices `g^` of size `d` with `|g^k^ - (gk)^| -> 0` for all `g, k`, with `c^ = -1`, and with `g^` self-adjoint if `g^2 = 1`. Let `h = 1/100`. A *family* is a finite list `X` of `d x d` matrices with a generation `j(u) = 0, 1, 2, ...` for each member, such that

- `sum u u^* = 1 = sum u^* u`;
- with `u` it contains `u^*`, equally often and with the same generation;
- `sum_(j(u) >= k) |<u,r>|^2 <= (1-h)^k |r|^2` for all matrices `r` and all `k`.

It is *quiet* if `sum_s |sX - X|^2 <= eps^2`, where `s` runs through the eight programs, and where `eps -> 0` so slowly that the errors of the model, divided by `eps`, still tend to `0`. Let `F(X,Z)` be the sum of `sgn(j(u) - j(v)) |(sigma u) v|^2` over `v` in `X`, `u` in `Z`. Then

1. at each term of the model there is a quiet family `X` with `F(X,Z) <= h` for all quiet families `Z`;
2. for such `X`, at some term, there is a quiet family `X'` with `F(X,X') > 6/100`.

So there is no model.

**How.** *1.* The game is fair, so `F(Z,Z) = 0`. The third condition, added up over `d^2` perpendicular matrices, shows that late generations have little weight, uniformly in all families. So up to `h` there are only finitely many families `N_1, ..., N_M`. This is the only place where the size of the matrices is used. Mix `X` from them such that the sum of the squares of its defeats is least. If some of them still beat `X`, let `X` copy a little from everybody who beats it, in proportion to how badly. What it copies plays a draw against itself, so the sum becomes smaller, which is impossible. See `gem-nearly-unbeaten-hand-without-minimax`.

*2.* The disturbances `(gX - X)/eps` have a limit, in which there are no errors, and there `gem-copies-are-free` gives averages `Lambda_i` with `sum_i sum_s |s_i Lambda_i X - Lambda_i X|^2 <= 201 eps^2` for `10^6` rooms. The family hangs in rooms `1, ..., n`, and one switch `x` in room `0`. The child consists of what room `i` sees of the other rooms: products `v_1 v_2` that the check of room `0` leaves alone, products `v_1 v_2 x` that it turns into their negatives, and their adjoints. Its generation is one more than the later one of `v_1, v_2`. The third condition survives, because two parents cost a factor `2`, the switch brings a factor `2`, and one filling matrix takes the share `h`. The child is quiet, since copies are free. And it beats `X`: in a random row of three members of a symmetric list the last one is later than both others with probability at most `7/16`.

**What it saves.** Against `notes/short-proof/short.tex`: the minimax theorem, the compact set of forms, the highest label, four switches and sixteen patterns (now one switch), six factors (now two), and all numbers but `h` and `n`. Against the proofs with a fixed point: Brouwer's theorem, continuity, and averages that must serve for all lists at once. The length is about the same as with a fixed point.

**Why not simply the best family?** See `gem-no-ranking-of-lists-can-replace-the-game`.
