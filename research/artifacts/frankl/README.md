# Evidence for the dense case of Frankl's conjecture

Small searches. They are evidence, not proof. Notation as in research/frankl-boundary-bias.md: A is a set of k vertices of the n-cube, I + B = 2(|boundary of A| + sum |d_i|)/2^n, and g is the conjectured lower bound for it.

- ib2.c, ib2.out: least I + B found for each size k, against g. n = 3, 4: all sets. n = 5, 6: simulated annealing, so the printed value is an upper bound for the minimum. No value is below g; equality occurs at every even k for n = 4, 5, 6. The range n <= 6 is now proved (research/frankl-boundary-bias-small-cases.md).
- maxform_check.py, maxform_check.out: exact, n = 4. The inequality holds for all sets with k <= 8. The version with the largest |d_i| in place of the sum fails, for k = 7 only.
- mx.c, mx.out: the same max version for n = 2 to 6; a negative entry is a violation at that size. All sets for n <= 4, annealing for n = 5, 6.
- uc.c, uc.out: all union-closed families that contain the empty set, for ground sets of 3, 4 and 5 elements (61, 2480 and 1385552 families). For each size: the least I + B, and the largest number of outside sets covering a member, divided by 2^n. For densities strictly between 1/4 and 1/2 the least I + B is at least 2 here, with equality only for n = 5, k = 9; arbitrary sets go lower (n = 5, k = 10: 1.875).
- tree_counterexample.py, tree_counterexample.out: exact check of the 32-point set in dimension 6 on which the decision-tree statement fails.
- loc4.c, loc4.out: all families on up to 4 elements. For each R: the largest family closed under unions of pairs at distance at most R in which every element is in fewer than half of the members (research/frankl-local-union-closure-barrier.md).
- max_bias_check.py, max_bias_check.out: the finite check (V0)-(V6) used in the proof research/frankl-max-bias-edge-isoperimetry-proof.md, in exact rational arithmetic. This one is part of a proof. Two referees repeated it with programs of their own.
- local_families.py, local_families.out: exact check of the explicit families in research/frankl-local-closure-density-bounds-proof.md.

## Stability for sizes that are powers of two (cube-edge-stability-ellis-conjecture)

These programs are evidence only; the theorem does not use them.

- stability_q5.c, stability_q5.txt: all subsets of the 5-cube of size 4, 8, 16. For each value x of the number of points outside the best subcube of the same size: the least loss e(k) - e(A).
- subcube_correlation_q5.c, subcube_correlation_q5.txt: all subsets of the 5-cube with at most 16 points. The largest part M_r of A in an r-dimensional subcube (2^r >= |A|) against 2^(average inner degree), and the table of least boundaries for each size and largest imbalance.
- subcube_correlation_anneal.c, subcube_correlation_anneal.txt: short random searches in dimensions 6 and 7. In each output line best = 0 (mode 1) or best = 1 (mode 0) means equality; smaller values would be counterexamples, and none was found.

## Notes for sets of at most a quarter of the cube (cube-max-bias-edge-isoperimetry-quarter)

Not reviewed, not continued.

- max_bias_quarter_check.py, max_bias_quarter_table.txt, max_bias_quarter_check.txt: the finite check of the conditions (M), (F), (P), (Q), (R) stated on that page, the table it reads, and its output. Run: python3 max_bias_quarter_check.py max_bias_quarter_table.txt 100
