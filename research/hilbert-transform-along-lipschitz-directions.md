---
rg: 2
id: hilbert-transform-along-lipschitz-directions
kind: claim
title: "For a Lipschitz field of unit vectors in the plane the Hilbert transform along the field, cut off at a small absolute multiple of the inverse Lipschitz constant, is bounded on L^2 with an absolute bound (OpenAI)"
---
**ESTABLISHED (literature import)** by `hilbert-transform-along-lipschitz-directions-via-openai`. The theorem is due to
OpenAI, [*A uniform Hilbert transform estimate for Lipschitz directions*](https://github.com/openai/math/tree/main/preprints/A-uniform-Hilbert-transform-estimate-for-Lipschitz-directions-September-25-2026), 25 September 2026.

**In plain words.** At each point of the plane choose a direction, and combine the values of a function along the short segment through the point in this direction, with weight one over the signed distance. If the direction changes from point to point only at a bounded rate, does this keep functions of finite energy under control? Stein asked this. The answer is yes, if the segments are short compared with the distance over which the
direction can turn.

**Statement.** There are absolute constants `a > 0` and `C` such that the following holds. Let `v` be a map from `R^2` to the unit circle with `|v(x) - v(y)| <= K |x - y|` for all `x, y`, where `K > 0`. For a Schwartz function `f` on `R^2` and `0 < e < a/K` put

`H_e f(x) = integral over e < |t| < a/K of f(x - t v(x)) dt/t`.

Then `||H_e f|| <= C ||f||` in `L^2(R^2)`, for all `e`. The same bound holds for the limit for `e` to zero, which exists at every point; in particular the set where it is larger than `s > 0` in absolute value has area at most `C^2 ||f||^2/s^2`.

**History, as told in the paper.** Lacey and Li, who trace the question to a conjecture of Zygmund, had the weak form of the bound for functions with frequencies in one ring, even for measurable fields. Their theorem on the whole transform is conditional: it assumes a stronger maximal estimate, and fields that are smoother than Lipschitz. If the direction depends on one coordinate only, Bateman, and Bateman and Thiele, had bounds; Guo extended this to fields that are constant along certain curves. Bourgain, and Stein and Street, treated analytic fields. For Lipschitz fields Guo had bounds on one ring, and Guo and Thiele had bounds without a restriction on the frequencies after the directions are rounded to a lacunary set. Di
Plinio, Guo, Thiele and Zorin-Kranich reduced the problem to frequencies in one band. The proof here uses a maximal theorem of Lacey and Li for Lipschitz fields. By an example of Besicovitch the corresponding statement for averages is false for fields that are only Hoelder continuous of an order below one.

**What it gives us.** No page here depends on it yet.

**Not said.** The supremum over `e` is outside the norm, so there is no bound for the maximal operator with the supremum inside. For segments longer than `a/K` nothing is claimed for fields that vary, and `L^p` with `p` other than two is not treated. The conjecture of Zygmund, on averages along such segments, is not claimed.
