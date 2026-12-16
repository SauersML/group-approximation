---
rg: 2
id: fp-simple-sofic-amalgam-of-amenable-groups-proof
kind: route
title: The amalgam for Alt(5) < Alt(6) is finitely presented and simple, and its vertex groups are amenable
target: fp-simple-sofic-amalgam-of-amenable-groups
requires:
  - self-similar-wreath-amalgams-are-fp
  - bounded-automata-groups-are-amenable
  - elek-szabo-amalgams-over-amenable-subgroups-are-sofic
---

Apply `self-similar-wreath-amalgams-are-fp` with `X_+ = {0,1,2,3,4,*}`, `Q = Alt(X_+)`, `P = Alt(X)`, `a = 0`, `b = 1`, `r = (0 2 3)`. Its items 2 and 5 say that `N` is finitely presented, infinite and simple, and that it acts on the 6-regular tree as stated.

**`C = H`.** Let `C` act on the words in `X` by `c(xw) = q(x) c_(q(x))(w)` for `psi(c) = (c_x)_x q`. This is a well-defined action by automorphisms of the rooted tree, by recursion on the length of the word, and `p`, `p'` act as `s`, `s'` for `s = p`. So `H` is the image of `C`. The action is
faithful: let `c` act trivially and be represented by `f in F`. Then `q = 1` and all `c_x` act trivially. If `|f| >= 2`, the `c_x` are represented by shorter elements, so by induction `c_x = 1` for all `x`, and `c = 1`. If `f = p`, then `p = q = 1`. If `f = p'`, the component at `b` is `p`, so `p = 1`. The identification carries `psi` to the map that takes an automorphism to its
root permutation and its sections. So `H` is isomorphic to `H wr Alt(5)` in the way described in the claim, and the two descriptions of `N` agree.

**Amenability.** The states of `s'` are `s'`, `s` and `1`, and on each level at most two of them are nontrivial. So `s` and `s'` are bounded automatic automorphisms, and `H` is amenable by `bounded-automata-groups-are-amenable`. So `H x H` and `W`, a finite extension of `H^6`, are amenable.

**Soficity.** `N` is an amalgam of two amenable, hence sofic, groups over an amenable subgroup. By `elek-szabo-amalgams-over-amenable-subgroups-are-sofic` it is sofic.
