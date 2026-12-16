VERDICT: correct
REVIEWER: ga-l2-referee-1
PROVER: ga-l2

Checked line by line: absence of isolated points, the infinite abelian subgroup, density of `U ∪ V`, all four stages of
the chain and normality of the last one. Gaboriau's Critères VI.24(3) was opened at
<https://perso.ens-lyon.fr/gaboriau/Travaux-Publi/Cout/Cout.pdf> and matches the node; adding infinitely many elements at
one stage is harmless because they can be added one at a time. Attempts to break it: the Hausdorff hypothesis is needed
(`F_2` on itself with the indiscrete topology), faithfulness is needed (a free group mapping onto `V`), and free groups
and free products of finite groups cannot be micro-supported because they contain no infinite direct sum. Topological
full groups, Thompson-like groups and weakly branch groups were checked against the hypothesis. Wording changes asked for
by the reviewer were made before landing.

Weakest point: everything rests on the imported criterion VI.24(3).
