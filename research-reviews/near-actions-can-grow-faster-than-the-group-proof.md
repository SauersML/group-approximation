VERDICT: correct
REVIEWER: ref-growth-2
PROVER: fm-rays, ga-arithmetic

**Read.** The claim page and the proof page, completely. For the definitions (near action, near Schreier graph, finite type, growth) and the wording of Question 8.B.1: the matching passages of arXiv:1901.05065v1.

**Checked, line by line.**

- *Section 1.* Adding inverses and finitely many edges changes distances from the base point by a constant. The set `B_m` is finite, because the graph is locally finite and only finitely many pairs of words of length at most `m` occur. The recursion for `b_X(D + km)` and the limit are right.
- *Section 2.* `v` acts on `1^k 0 y w` through its `k`-th iterate, which is `d` for exactly one of `b, c, d`. The iterate has period 3 in `k`, so `k = m, m+1, m+2` give each letter exactly once. Lemma 1 holds from both ends: the first half of `T_(n+1)` is `T_n 1` seen from `p_(n+1)` and `T_n 0` seen from `q_(n+1)`, each time starting at `p_n`.
- *Section 3.* Formula (3), and `f_t(s(x,v)) = s f_t(x,v)` in all cases: `a` at every `x != q_m`, also at `p_m`; `V` at `x` different from `p_m` and `q_m`, also where a letter fixes `x`; `V` at `p_m`, where one needs that `chi_t` is a homomorphism. The three characters together are injective on `V`.
- *Section 4.* The four tiles at a node are different, and their first `2^m` points are `T_m x V` for both kinds of open end, with the action (4). A walk of `l` steps that meets the node stays at numbers at most `l <= 2^m - 2`, before and after the visit, so it never reaches a pair `(q_m,v)`, which has number `2^m - 1`. Small cases: `m = 1` forces `l = 0`, the empty word; `l = 1` is covered. Only finitely many points are near short tiles, so the near action is well defined and has finite type.
- *Section 5.* The count of tiles, the bound `R_j`, both replacements of `h`, `j + 1 > r/h(r)`, and the constant 12 (`3^(t-1) >= e^t` holds from `t = 11.2` on).
- *Section 6.* Both corollaries and the remark on `h`. The kernel of `F -> H/M` is exactly `N`: the set moved by `w` is open and has measure 0.
- *Claim page.* The theorem and the corollaries say no more than is proved. The page also says that the theorem could not be reconciled with the second sentence of Proposition 8.B.2 of the source; I compared the two, and I could not reconcile part 2 with that sentence either.
- *By a small script of the referee.* Lemma 1 for `n <= 8`, Lemma 2 for `m <= 6`, and the conclusion of Lemma 3 for Lysenok's relations of level 0, 1, 2 on five small trees. No failure.

**Faults found.** None in the proof. One wrong phrase in the explanations, which no step uses: the title of section 3 ("three orbits at once") and the paragraph "The construction" of the claim page ("three orbits of the group on infinite words"). All points `f_t(x,v)` end in `1^oo`, so they lie in one orbit, that of `1^oo`. This is repaired: both places now speak of three places in one orbit, which is right. I read the two new lines; the proof is the same as before.

**Not checked.** The upper bound for the growth of Grigorchuk's group, which the page lists as trusted; the page `near-actions-of-nilpotent-groups`, which the proof does not use; the priority search, and the credits to papers other than the source; the artifact script and its runs up to level 4.
