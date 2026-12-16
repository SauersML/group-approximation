---
rg: 2
id: rf-machine-groups-hard-word-problem-large-depth
kind: claim
title: Groups of clocked machines that restart their computation in every round are residually finite, with word problem as hard as any given recursive set and depth function above any given recursive function
distinct_from:
  kms-arbitrarily-hard-fp-rf-groups: that states the hardness theorem of Kharlampovich, Myasnikov and Sapir and its use for complexity classes; this is a full proof of it, together with the depth theorem, that does not use one lemma of the paper which we could not follow in full.
  kms-fp-rf-groups-with-arbitrarily-large-depth: that states the depth theorem of the same paper; this proves it.
  pumped-halting-clocked-minsky-group-is-residually-finite: that proves residual finiteness for the pumped groups; this uses it for the depth function, and proves the simpler case without pumps.
  no-decidable-group-hosts-all-polytime-groups: that builds groups with an easy word problem from machines that restart their computation; this builds residually finite groups with a hard word problem.
---

ESTABLISHED by [[rf-machine-groups-hard-word-problem-large-depth-proof]].

Let `p` be a prime, `X` a recursive set of natural numbers and `f` a recursive function.

1. **(Hard word problem.)** There are a finitely presented residually finite group `G` in the variety `A_p^2 A` and
   words `g_0, g_1, g_2, ...` in its generators such that `g_n = 1` in `G` if and only if `n` is in `X`. The word `g_n` has length at most
   `C(n+1)` and can be written down in time `C(n+1)`. So an algorithm that decides the word problem of `G` in time `T`, with `T`
   non-decreasing, gives an algorithm that decides `X` in time `C*T(C*n) + C*n + C`, where the input `n` is written in unary. (For a
   set of words over an alphabet, coded by numbers, this is a weaker statement, since the numbers are exponentially large.)
2. **(Large depth.)** There is a finitely presented residually finite group `G` in `A_p^2 A` with a finite generating set for which
   the depth function satisfies `rho_G(n) > f(n)` for all `n >= 1`. That is, for each `n` there are two different elements of
   length at most `n` that have the same image under every homomorphism to a group of order at most `f(n)`.
3. One group has both properties.

Groups in `A_p^2 A` are solvable of derived length at most three.

**The idea.** A machine that searches with a clock can be started from any state: if in every round `s` it starts its computation again
and runs it for `s` steps, then wrong contents of its registers do no harm, and it stops from every configuration. This makes the group
residually finite, however long the computation takes. The group element for "`n` coins in a glass" looks like a very long
word, but it is a rational function with poles only at `0, 1` and infinity. Written in partial fractions it is a word of length `O(n)`.

**Credit, and why there is a new proof.** Both theorems are due to Kharlampovich, Myasnikov and Sapir (arXiv:1204.6506v5, Theorems 4.18 and
4.19; printed article, Bull. Math. Sci. 7 (2017), Theorems 4.21 and 4.22). Hardness is the second sentence of Theorem 4.18; the first one is about Dehn functions,
which we do not treat. The proof in arXiv version 5 goes through Theorem 4.17. This uses Lemma 4.14, which we could not follow in full
(see [[kms-group-with-stop-relations-simulates-all-words]]), and the finiteness of certain classes of words, which, as we compute, does not hold for some of the
machines that the theorem allows (see [[finite-class-kms-groups-act-on-regular-rooted-trees]], on Lemma 3.5(a)). The proof here uses the same groups, with the corrected basis and with special machines.
We do not decide whether Theorem 4.17 holds for all machines that it names. We compared with arXiv version 5 only.

DERIVATION
[[rf-machine-groups-hard-word-problem-large-depth-proof]]
