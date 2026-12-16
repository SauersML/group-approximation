---
rg: 2
id: simple-kazhdan-linear-sofic-nonsofic-group
kind: claim
title: Some infinite finitely generated simple group with property (T) is linear sofic over F_2 and neither sofic nor hyperlinear
distinct_from:
  linear-sofic-nonsofic-in-every-characteristic: that has the examples EL_m(k_0[N]), which are not simple; this embeds the one over F_2 in a simple group that is still linear sofic.
  fg-simple-weakly-sofic-nonsofic-group-exists: that asks for a weakly sofic simple group outside the sofic class; this gives one that is linear sofic.
  sofic-groups-embed-in-simple-kazhdan-linear-sofic-groups: that embeds sofic groups in such envelopes; this shows that an envelope of the same kind can fail to be sofic.
---

Let `N` be the sofic group of `linear-sofic-nonsofic-in-every-characteristic`. Let `L = Z/2 wr N` act on `2^N`: `N` by shifts, and the generator of the lamp at `1` by flipping
the coordinate at `1`. Let `R = LC(2^N, F_2) x| L` be the crossed product with the locally constant functions. Then `S = EL_3(R)` is infinite, finitely generated and simple, has
property (T), and is linear sofic over `F_2`; it is not sofic and not hyperlinear.

So `sofic-lamplighter-host-elementary-groups-are-sofic` is false, and so is `fg-simple-weakly-sofic-groups-are-sofic`.

**What it rests on.** The two preprints named in `linear-sofic-nonsofic-in-every-characteristic`, and nodes of this graph on crossed products that were reviewed inside the
project only.
