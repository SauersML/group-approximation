---
rg: 2
id: outer-extension-hosts-from-boone-higman
kind: route
title: A finitely presented simple host is an extension of itself by the trivial group
target: decidable-groups-embed-in-outer-extensions-of-fp-simple-groups
requires:
  - boone-higman-conjecture
---

Let `G` be finitely generated with solvable word problem.

- If `G` is infinite, the premise gives a finitely presented simple group `S` that contains `G`. It is infinite, and an
  infinite simple group is not abelian. Take `I = S` and `Q = 1`. Then `Q` is finitely presented and `Q -> Out(S)` is
  injective.
- If `G` is finite, embed it in a finite alternating group `S` on at least five points and take `I = S`, `Q = 1`.

The premise is a theorem of OpenAI. The target was meant as a weaker step on the way to it. It is settled with nothing to
gain from proper extensions, that is, from `Q != 1`.
