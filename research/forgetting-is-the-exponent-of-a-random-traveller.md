---
rg: 2
id: forgetting-is-the-exponent-of-a-random-traveller
kind: claim
title: "The least forgetting per move is the exponent with which finite worlds can fool a traveller who walks at random; it is at most the speed of the walk times the discovery rate"
distinct_from:
  finite-machines-follow-every-group-but-must-forget: "That defines the forgetting rate F, shows F <= h and that F = 0 exactly for sofic groups. This says what F counts in finite worlds with permutations, and bounds it by the discovery rate."
  finite-worlds-fool-nearly-all-or-exponentially-few: "That defines the discovery rate, for somebody who may go everywhere within a distance. This is about somebody who walks at random, and compares the two."
  a-local-rule-can-tell-infinite-from-finite: "That shows that the discovery rate is the exponent of the error of a traveller who sees a whole ball. Here the traveller sees only what lies near one random path."
---
**Setting** (as in `finite-machines-follow-every-group-but-must-forget`). `Sigma` is a finite set of letters, the letter `s` stands for the element `[s]` of the group `G`, every element of `G` is a product of letters, and `mu` is a probability on `Sigma` with `mu(s) > 0` for all `s`. `F(G,mu)` is the *forgetting rate*: the least entropy that finite machines must lose per move if they follow `G` better and better while random letters come in with the law `mu`.

A *world* is a finite set `Y`, not empty, with one *permutation* for each letter. A place `y` is *`m`-right* if for all words `u`, `v` of at most `m` letters and inverse letters `u y = v y` exactly if `u = v` in `G`. Let

- `a(r)` be the supremum over all worlds of the share of `r`-right places, and `c(G,Sigma) = lim -(1/r) log a(r)` the *discovery rate* (`finite-worlds-fool-nearly-all-or-exponentially-few`);
- `l(mu) = lim |w_n| / n` be the *speed* of the random walk `w_n = [s_n] ... [s_1]`, where `|g|` is the length of `g` in the letters and their inverses.

**The random traveller.** Somebody starts at a place `y` and follows independent random letters with the law `mu` for `n` steps. At each place on the way, the first and the last included, a lamp shows everything within `m` steps. We say that the traveller *notices a mistake* if some place on the way is not `m`-right. (A traveller who also remembers the way and compares distant parts of it would do no better: the worlds in the proof show nothing wrong to this traveller either.) For `0 < e < 1` let `a_mu(n; m, e)` be the supremum over all worlds of the share of places from which this traveller notices nothing with probability at least `1 - e`. Let

    c_mu(e)  =  sup over m of  liminf over n of  -(1/n) log a_mu(n; m, e),

and let `c'_mu(e)` be the same with `limsup`.

**Theorem 1.** For every finitely generated group `G`, every `mu` and every `e` with `0 < e < 1`

    (1 - e) F(G,mu)  <=  c_mu(e)  <=  c'_mu(e)  <=  F(G,mu).

So `F(G,mu)` is the limit of `c_mu(e)` for `e -> 0`.

**Theorem 2.** `F(G,mu) <= l(mu) c(G,Sigma)`.

**Theorem 3.** There is a probability space (a large one, an ultraproduct of finite sets) with a free action of `G` that preserves the measure class, whose measure is `mu`-stationary and has Furstenberg entropy exactly `F(G,mu)`. It is a limit of finite machines.

**In plain words.** A machine that is allowed to forget can follow every group. How much must it forget? And: in a finite world that only pretends to be the group, how rare are the places from which a traveller will probably notice nothing for `n` steps? These are the same question. If the machine must forget `F` per move, then the best worlds have a share of about `e^(-Fn)` of such places, and no world has more. (This is about the exponent, for a lamp that reaches far, and with "probably" close to "certainly".) Forgetting is the price for being put back, again and again, to one of these rare places.

**The dictionary.** For an infinite group the number of elements within `n` steps grows like `e^(wn)`, a random walk spreads over about `e^(hn)` of them, and `h <= l w` (this is called the fundamental inequality; Guivarc'h). For the attempt to imitate the group by something finite the same three letters return: `c` in place of `w`, `F` in place of `h`, and `F <= l c`. We know `c <= w` and `F <= h`. Both `c` and `F` are 0 exactly for sofic groups.

**The three numbers of these pages.** The discovery rate `c`, and the rate `delta` at which an infinite network gives itself away to somebody who looks at a ball, are the same number (`a-local-rule-can-tell-infinite-from-finite`). For a group that is not sofic `F` is another number: if one adds a letter that stands for 1 and is drawn with probability `1 - t`, then `c` does not change, and `F` is at most `t` times what it was. (Use the same machine; the new letter moves nothing.) So `F` cannot be computed from `c` alone. The two are the answers to one question for two travellers: one who may go everywhere within a distance, and one who walks at random.

**A value.** For Deligne's group in genus at least 5 and walks in which the first exponent dominates, `F` is the entropy of the walk on the space of Lagrangian subspaces: `delignes-group-forgets-the-entropy-of-the-lagrangians`.

**What is not claimed.** We know the value of `c` for no group that is not sofic. (For homogeneous networks with amenable symmetries both rates are known: `amenable-networks-betray-themselves-by-one-step`.) We do not know whether `F = l c` can hold for such a group. For the limits of Theorem 1 the order matters: first `n` grows, then `m`, and then `e` tends to 0. Nothing is said here about the probability that the random traveller notices nothing if the start is random too; this probability may fall more slowly than `e^(-Fn)`, since it also counts unlikely walks.

**What is known around it.** Furstenberg entropy and stationary actions: Furstenberg; Nevo and Zimmer. The comparison of entropy, speed and growth: Guivarc'h; Vershik. That an ergodic stationary measure falls along the path of the walk with a fixed exponent, which is its entropy, is standard; the proof uses it in the form of the ergodic theorem. Limits of this kind have been used to find how small Furstenberg entropy can be ([arXiv:2204.11112](https://arxiv.org/abs/2204.11112), of which we have seen only a summary). We have not found a finite counterpart of these facts for groups without finite models. The search was short.
