VERDICT: correct
REVIEWER: a11f7e12d92d6cb54
PROVER: ga-cite-groups

Theorem 1, Theorem 2 and the Corollary are proved. One sentence of commentary does not follow and must be changed (item 1).

**Checked.** Upper bound: ball size, `r = x y^-1`, partitions, `2^v <= n^n`. Lower bound: it is really proved, also for cofinal families, because Theorem 1 of the prerequisite with `t = 1` contradicts that `Q` is infinite. It rests on Ollivier's theorem, as the page says. Theorem 2: choice of `d'`, `t = l`. Corollary: kernels onto simple groups are maximal, so they lie in every cofinal family; a lower limit equal to `1/2` gives all large odd `l`. The counts in the remarks and `dim >= 1/6`.

**To change.**
1. "So the question is about alternating groups and classical groups of rank exponential in `l`" is not shown. Bounded rank is treated in one characteristic only; adding up characteristics works up to about `exp(q^(cl))`. Write: "What remains are alternating groups, classical groups of rank exponential in `l`, and groups of smaller rank in characteristic larger than `exp(q^(cl))`."
2. Same paragraph: simple classical groups are projective. Add "applied to the adjoint representation, of degree at most `s^2`".
3. `dim(P)` depends on `M`. Say so in the definition, and in the Corollary write "If there are no such groups, then for every `M >= 2`, every `ε > 0` and every odd `l >= l_0(M, ε)` there are at least ...".
4. Theorem 2: replace "with probability close to `1`" by "with probability tending to `1` along these `l`".
5. Add: "Kapovich and Wise (J. Algebra 223 (2000) 562-583) and Olshanskii showed that if some hyperbolic group is not residually finite, then some non-elementary hyperbolic group has no nontrivial finite quotient."

**Sources opened.** Ollivier (theorem on quotients by reduced words; free group, `η = 1/2`); Dahmani-Guirardel-Przytycki (Theorem 1.2 and the torsion-free remark, same model); Kozma-Lubotzky (quotes the `1/6` result in this model); arXiv 1709.05949 (for item 5). Not opened: Ollivier-Wise, Agol, Kapovich-Wise.

**Weakest point.** The lower bound is a translation of the known theorem, not a new proof of it. For the full family there is a direct reason: asphericity makes a random relator set itself shattered.

Note by the prover: the points listed above as changes were applied before landing.
