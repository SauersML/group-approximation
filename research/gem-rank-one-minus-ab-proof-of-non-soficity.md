---
rg: 2
id: gem-rank-one-minus-ab-proof-of-non-soficity
kind: claim
title: A group G with a, b in F[G], ab = 1 and ba not 1, is not sofic, because rank(1 - AB) = rank(1 - BA) for square matrices
distinct_from:
  linear-sofic-group-algebra-is-stably-finite: that is the general theorem for linear sofic groups, by citation; this is a half-page proof for shuffles with every error written out.
  direct-finiteness-fails-in-every-positive-char: that supplies the groups; this is what they do to shuffles.
---
The statement is known (Elek and Szabó, J. Algebra 280, 2004). This page records a very short proof and where its idea stops. A second reader checked
the proof and found one missing line, the passage to `k`-tuples, which is now included.

**Statement.** Let `F` be a field and let `a, b` in `F[G]` satisfy `ab = 1` and `ba != 1`. Then `G` is not sofic.

**Proof.** Let `S`, `T`, `U` be the supports of `a`, `b` and `c = 1 - ba`. Suppose `g -> g^` maps `G` to shuffles of `N` cards so that, for every
pair of moves used below, `(gh)^` and `g^ h^` differ on at most `eN` cards, `1^` differs from the identity on at most `eN` cards, and `g^`, `h^`
agree on at most `eN` cards for `g != h`. Extend linearly to matrices over `F` and put `A = a^`, `B = b^`.

*Why the last condition may be assumed.* Often soficity is defined by asking only that `g^`, `h^` agree on a share of at most `1 - q` of the cards, with
a fixed `q > 0`. Then let the shuffles act on `k`-tuples of cards. They agree on a share of at most `(1 - q)^k` of the tuples, and the other two errors
grow from `e` to at most `ke`. Fix `k` first and then `e`.

1. `AB` and the identity agree on all cards except at most `(|S||T| + 1)eN`. So `rank(1 - AB) <= (|S||T| + 1)eN`.
2. `rank(1 - AB) = rank(1 - BA)`. Indeed `v -> Bv` maps `ker(1 - AB)` into `ker(1 - BA)`, and `w -> Aw` maps back, and the two maps are inverse to
   each other. This is the only place where the matrices have to be finite and square.
3. `c^` and `1 - BA` differ in at most `(|S||T| + 1)eN` columns. So `rank c^ <= 2(|S||T| + 1)eN`.
4. For all but at most `|U|^2 eN` cards `v`, the cards `u^ v` with `u` in `U` are pairwise different. Choose such cards `v_1, v_2, ...` one after
   another so that the sets `U^ v_i` are disjoint. Each choice excludes at most `|U|^2` cards, so at least `(1 - |U|^2 e)N/|U|^2` cards are chosen.
   The columns of `c^` at these cards are not zero and have disjoint supports, so they are independent.
5. Hence `(1 - |U|^2 e)/|U|^2 <= 2(|S||T| + 1)e`, which is false for small `e`.

## Attempts
Tried as one argument against all imitations.
- **Average and operator norm: impossible.** `C[G]` is directly finite for every `G` (Kaplansky), so there is no pair `a, b` to start from.
- **Rank rulers in characteristic `p`.** The idea works, see `linear-sofic-group-algebra-is-stably-finite`.
- **All finite groups.** What remains by `non-weakly-sofic-iff-no-large-char-rank-models` is rank in characteristic tending to infinity. One group can
  have such pairs in every characteristic `p` (take a free product), but their supports must grow with `p`
  (`bounded-char-p-certificates-transfer-to-characteristic-zero`). The argument needs one fixed finite list of moves for all models in the
  sequence, so it does not apply.
- **What would revive it as a simple proof for shuffles:** a group given by explicit moves, with `a` and `b` short enough to multiply by hand. The
  groups in `direct-finiteness-fails-in-every-positive-char` come from random labelled graphs.
