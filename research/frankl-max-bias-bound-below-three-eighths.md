---
rg: 2
id: frankl-max-bias-bound-below-three-eighths
kind: claim
title: An explicit lower bound for the edge boundary of a cube subset of density below three eighths in terms of its density and its largest coordinate imbalance
artifacts: [research/artifacts/frankl/max_bias_check.py]
---
Statement. Let ψ: [0,1] -> [0,1] be the continuous nonincreasing function that is linear between the nodes

    x    :  0    1/7   1/4   1/3   1/2   3/5   7/10  4/5   17/20  1
    ψ(x) :  1   .867  .796  .672  .654  .568  .475  .324  .233   0

and let η(β) = (3/16)[ log2(16β) - (1 - 1/(16β)) log2 e ] for β >= 1/16, η(β) = 0 for β <= 1/16; η is nondecreasing. Let A be a nonempty set of k vertices of the n-cube {-1,1}^n with density β = k/2^n < 3/8, and m = max_i |sum_{x in A} x_i|. Then the number of cube edges with exactly one end in A is at least

    k log2(2^n/k) + k( ψ(m/k) - η(β) ).

For β <= 1/16 the term η vanishes, and ψ(x) >= 1-x gives frankl-max-bias-edge-isoperimetry. The present form reaches higher densities; for β > 1/16 it can be smaller than k log2(2^n/k) + k - m when m is near k. For example, for β <= 1/8 and m <= k/2 the excess over k log2(2^n/k) is at least 0.6 k. The proof rests on an exact finite check by a program (least positive margin about 0.0003).
