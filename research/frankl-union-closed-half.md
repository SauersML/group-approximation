---
rg: 2
id: frankl-union-closed-half
kind: claim
root: true
title: Every finite union-closed family with a nonempty member has an element in at least half of its members
---
Statement. Let F be a finite family of finite sets with A ∪ B in F for all A, B in F, and suppose F has a nonempty member. Then some element x satisfies 2 |{A in F : x in A}| >= |F|.

Status, checked by web search on 2026-12-15: open. Largest constant found in place of 1/2: about 0.4042 (Shao and Zhou, https://aixiv.online/abs/2612.04396, December 2026, computer-assisted, unrefereed; the proof was not checked here). Known for families with at least 17/48 of all subsets of the ground set (Long, https://hexagonmath.org/2612.01185, December 2026, unrefereed), after Karpas, https://arxiv.org/abs/1708.01434, who reached 1/2 - c for an unspecified c > 0.

## Attempts

- Dense families: frankl-dense-one-third, with a proved reduction to an inequality on the cube (frankl-boundary-bias) and two proved limits of the method (frankl-shadow-method-third-barrier, frankl-local-union-closure-barrier).
- The entropy method for the constant was read but not improved here; it is open.
