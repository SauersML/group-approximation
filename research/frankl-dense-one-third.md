---
rg: 2
id: frankl-dense-one-third
kind: claim
title: A union-closed family with nonempty union [n] and at least a third of all subsets of [n] has an element in at least half of its members
---
Statement. Let n >= 1 and let F be a union-closed family of subsets of [n] whose union is [n]. If |F| >= 2^n / 3, then some i in [n] lies in at least |F|/2 members of F.

Status: OPEN here. Known with 17/48 = 0.3541... in place of 1/3 (Long, https://hexagonmath.org/2612.01185, December 2026, unrefereed; not checked by us beyond a reading). Searched on 2026-12-15: arXiv, Zenodo and the open web, for union-closed families, Frankl's conjecture and dense families. We found no better density threshold.

The value 1/3 is where the method of Karpas, Wan and Long has to stop: see frankl-shadow-method-third-barrier. See also frankl-local-union-closure-barrier: arguments that use only unions of close pairs fail at small densities.

## Attempts

- Through frankl-boundary-bias. The implication is proved (frankl-dense-one-third-via-boundary-bias); the inequality itself is open in dimension 7 and above, see the attempts listed there.
- Through the size of the external shadow alone. A union-closed family of any density from 1/4 to 1/2 can have external shadow exactly 2^(n-1) (seen in every such size for n = 3, 4, 5), so density alone does not improve Karpas's bound. The argument must use that all biases have the same sign.
- A direct attack on densities between 1/3 and 17/48 is open and was not continued here. The range from 17/48 on is due to C. D. Long.
