---
rg: 2
id: amenable-networks-betray-themselves-by-one-step
kind: claim
title: "How fast does a homogeneous network with amenable symmetries give itself away? Exactly by the largest logarithm of its modular function over one step for a traveller who sees everything, and by the mean one for a traveller who walks at random"
distinct_from:
  a-local-rule-can-tell-infinite-from-finite: "That defines the rate delta for every homogeneous network and bounds it from below by the modular function. This computes delta exactly if the symmetries form an amenable group, and the rate for a random traveller too."
  finite-worlds-fool-nearly-all-or-exponentially-few: "That has the same rate, and its value for two families of networks over a tree. Here both are cases of one formula."
  forgetting-is-the-exponent-of-a-random-traveller: "That defines the random traveller for groups. There no exact value is computed for a group that is not sofic. This computes it for networks that are not groups."
---
**Setting.** `Y` is an infinite, connected, locally finite graph, with colours and directions on its edges if one likes. Its symmetries (they keep colours and directions) form the group `Aut(Y)`, and we suppose that they carry each vertex to each other vertex. For vertices `x`, `y` let

    D(x,y) = |Aut(Y)_x y| / |Aut(Y)_y x|:

the number of places to which `y` can be moved while `x` stays fixed, divided by the number of places to which `x` can be moved while `y` stays fixed. This is the *modular function*. It is multiplicative: `D(x,y) D(y,z) = D(x,z)`. It is 1 everywhere for Cayley graphs, and for all limits of finite graphs. Fix a vertex `o` with its `k` neighbours, and let

    MAX  = the largest value of   log D(o,y)  over the neighbours y of o,
    MEAN = the mean value of      log D(o,y)  over the neighbours y of o.

*Finite networks* are finite graphs of the same kind. A place in one of them is `m`-*right* if its ball of radius `m` is isomorphic to the ball of radius `m` in `Y`, with the centre going to the centre.

- `delta(Y) = lim -(1/r) log a(r)`, where `a(r)` is the best share of `r`-right places in a finite network. This is the rate at which `Y` gives itself away to somebody who sees everything up to distance `r` (`a-local-rule-can-tell-infinite-from-finite`).
- For `0 < e < 1` let `a(n; m, e)` be the best share of places in a finite network from which a simple random walk of `n` steps meets only `m`-right places with probability at least `1 - e`.

**Theorem 1 (every homogeneous network).** `delta(Y) >= MAX >= MEAN >= 0`. There is `m_1` such that for all `m >= m_1` and all `e`

    liminf over n of  -(1/n) log a(n; m, e)  >=  MEAN.

`MEAN = 0` only if `D = 1` everywhere, and then `MAX = 0` too.

**Theorem 2 (amenable symmetries).** If `Aut(Y)` is an amenable group, then

    delta(Y) = MAX,       and       lim -(1/n) log a(n; m, e) = MEAN     for all m >= m_1 and all e.

So `e^delta(Y)` is then a rational number, the quotient of two numbers of neighbours.

**Examples.** All these groups are amenable.

| Network | `delta = MAX` | random traveller `= MEAN` | growth rate |
|---|---|---|---|
| tree, one arrow in and `d >= 2` arrows out at each place | `log d` | `(d-1)/(d+1) log d` | `log d` |
| grandparent graph over this tree | `2 log d` | `(2d^2+d-3)/(d^2+d+2) log d` | `2 log d` |
| Diestel-Leader graph `DL(p,q)`, `p >= q >= 2` | `log(p/q)` | `(p-q)/(p+q) log(p/q)` | `log p` |

In the last row the network gives itself away, but more slowly than it could: both numbers are strictly between 0 and the growth rate if `p > q`. For `p = q` they are 0, and `DL(p,p)` is a Cayley graph of a lamplighter group.

**In plain words.** Some networks look the same from every place, and still no finite network can look like them at most of its places. The reason is a flow: go one step in a certain direction, and there are more places ahead than behind. In a finite network such a flow must pile up somewhere. How fast does this show? If the symmetries are amenable, the answer can be read off from one step. Somebody who sees everything within a distance `r` is fooled at a share of about `e^(-MAX r)` of the places, in the best finite network. Somebody who only follows a random walk of `r` steps, with a short lamp, is fooled from about the share `e^(-MEAN r)`. The first number is the maximum, the second is the mean, of the same function on the few neighbours of one place.

**What it means.** For networks with amenable symmetries the flow is the only obstruction to being imitated, and it has no hidden cost. For groups there is no flow, `MAX = MEAN = 0`. A group that is not sofic gives itself away for another reason, and for no such group do we know the two rates, `delta` and that of the random traveller.

**What is not claimed.** That a network with `D` not 1 everywhere is not a limit of finite graphs is old (the mass transport principle; the grandparent graph is due to Trofimov). That for amenable symmetries `D = 1` is enough for being a limit is known as well: then the graph is amenable (Soardi and Woess; Salvatori). The graphs `DL(p,q)` were made by Diestel and Leader as candidates for a homogeneous graph that does not look like any group from far away; Eskin, Fisher and Whyte proved that they are such graphs for `p` not equal to `q`. New, as far as we know, are the exact exponents. The search was short.

For networks whose symmetries are not amenable, `delta` can be larger than `MAX`: this happens for some Cayley graphs of groups that are not sofic (`rigid-graphs-are-limits-iff-their-group-is-sofic`).
