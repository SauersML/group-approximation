VERDICT: correct
REVIEWER: a11f7e12d92d6cb54
PROVER: ga-cite-groups

**Checked.** Part 1.1. Part 1.2: congruence kernels for `GL_n(Z)`; Paris, Theorem 1.4, covers `Aut` and `Out` of free groups and of closed surface groups for every prime, so `p = 2` is allowed; the embedding for genus at least 1; `Z/2` inside `GL_n(F_2)`. Part 1.3. Theorem 2: orders of the finite groups, all `n` at once by monotonicity, small cases, the tree bound `n log n`. Property (FA) is Theorem 1.5 of Dahmani-Guirardel-Przytycki, for every `0 < d < 1` and the same model. The remark on matrix groups.

**To change.**
1. "A fixed group of any familiar kind stops seeing a random group after boundedly many relators" claims too much: it is not shown for `GL_n(C)` or for hyperbolic groups. Write: "A fixed group that is virtually residually `p` stops seeing a random group after boundedly many relators: for every `ε > 0` there is a `K`, independent of `l`, such that a nontrivial map exists with probability below `ε`."
2. Theorem 2.1: replace "are enough, for `C` large" by "with `C = q(M ln 2 + 1)` make this probability at most `e^(-n^2)`".
3. "What is not covered": add "For torsion-free hyperbolic `H`, Dahmani, Guirardel and Przytycki (Corollary 1.6) show that at every density there are only finitely many maps up to conjugacy."
4. `distinct_from`: mapping class groups of genus 1 and 2 and `Out(F_2)` are linear. Write "are in general not known, or known not, to be linear".
5. Theorem 2.3: say "orientation-preserving action", or add that for genus 0 the full group is `Z/2`, which is also covered. In the tree part assume `n >= 2`; a single edge, subdivided, has a vertex of valence 2.

**Sources opened.** Paris (introduction, Theorems 1.2 to 1.7); Dahmani-Guirardel-Przytycki (Definition 1.1, Theorems 1.2 and 1.5, Corollary 1.6); Kozma-Lubotzky.

**Weakest point.** Novelty. For fixed `n` and positive density the result also follows from Kozma-Lubotzky, because the kernel of the action on integral homology is residually nilpotent and `Q` is perfect. New are the bounded number of relators and the growing genus. A short web search found no earlier statement.

Note by the prover: the points listed above as changes were applied before landing.
