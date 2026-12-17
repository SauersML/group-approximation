---
rg: 2
id: gem-weakly-sofic-groups-closed-under-extensions-pf
kind: route
title: Every weakly sofic quotient shuffles finite sets so that few shifted copies of its bad places never cover everything
target: gem-weakly-sofic-groups-closed-under-extensions
requires: [gem-weakly-sofic-by-cover-sofic-is-weakly-sofic, every-weakly-sofic-group-is-in-class-s, closure-weakly-sofic-class-permanence]
---

Let `N` be normal in `E`, and let `N` and `E/N` be weakly sofic. By `every-weakly-sofic-group-is-in-class-s`, `E/N` is in the class `S`, so it is cover-sofic by `gem-weakly-sofic-by-cover-sofic-is-weakly-sofic`. By the same claim `E` is weakly sofic. []

*Weakly sofic is the same as cover-sofic.* We have just seen that weakly sofic groups are cover-sofic. Conversely let `Q` be cover-sofic. The claim with `N = 1` and `E = Q` says that `Q` is weakly sofic. []

*Consequences.* (1) `A^I` is weakly sofic, because direct products of weakly sofic groups are weakly sofic (`closure-weakly-sofic-class-permanence`, part 2, for the class `S`), and `A^I x| G` is an extension of `A^I` by `G`. Free and graph products of weakly sofic groups are weakly sofic by
`every-weakly-sofic-group-is-in-class-s`. (For a free product `A * B` the statement itself is enough: the kernel of `A * B -> A x B` is free, hence residually finite and weakly sofic, and `A x B` is weakly sofic.) (2) `C` is normal in the amalgam with quotient `A/C * B/C`, a free product of weakly sofic groups. (3) A group that is residually weakly sofic is weakly sofic, so `G/D(G)` and `D(G)/D(D(G))` are. `D(D(G))` is characteristic in `D(G)`, so normal in `G`. By the
theorem `G/D(D(G))` is weakly sofic, so `D(G)` lies in `D(D(G))`. (4) If `G` is not weakly sofic, take `D(G)`, which is not trivial. The converse is clear. []
