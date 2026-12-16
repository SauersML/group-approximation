---
rg: 2
id: non-linear-sofic-group-via-leavitt-square
kind: route
title: "The finitely presented simple unit group of the tensor square of the binary Leavitt algebra is not linear sofic over C"
target: non-linear-sofic-group
requires: [leavitt-square-units-have-no-unitary-or-rank-models]
---

`U = (L (x) L)^x`, `L = L_(F_2)(1,2)`, is countable, and by item 4 of the required claim it is not `C`-linear sofic. That is the statement of `non-linear-sofic-group` with `F = C`.

This route does not use `kazhdan-commutants-are-internal`. Like every complete route given here over `C`, it uses Elek's step, `char-two-elementary-rank-models-give-unitary-models`.
