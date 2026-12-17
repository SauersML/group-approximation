---
rg: 2
id: gem-non-weakly-sofic-from-rank-burnside
kind: route
title: An infinite group of exponent N is not weakly sofic if groups of exponent N with rank models are finite
target: non-weakly-sofic-group-exists
requires: [gem-burnside-for-rank-models-over-finite-fields, gem-weakly-sofic-burnside-is-a-rank-question]
---

Let `N` be as in `gem-burnside-for-rank-models-over-finite-fields`, and let `G` be an infinite finitely generated group of exponent dividing `N`. By that claim every finitely generated group of exponent dividing `N` that is linear sofic over finite fields is finite.
By item 1 of `gem-weakly-sofic-burnside-is-a-rank-question`, every finitely generated weakly sofic group of exponent dividing `N` is then finite. So `G` is not weakly sofic.

The first of the two required claims is open.
