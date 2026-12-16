---
rg: 2
id: gaussian-propeller-conjecture
kind: claim
title: "However one cuts Gaussian space into finitely many pieces, the squared lengths of their first moments add up to at most 9/(8 pi) (OpenAI)"
---
**ESTABLISHED (literature import)** by `gaussian-propeller-conjecture-via-openai`. The theorem is due to
OpenAI, [*The Gaussian propeller bound in every dimension*](https://github.com/openai/math/tree/main/preprints/The-Gaussian-Propeller-Bound-in-Every-Dimension-September-24-2026), 24 September 2026.

**In plain words.** Cut the plane or a space of any dimension into pieces, and for each piece take the mean position of its points, weighted by the bell curve and by the size of the piece. How far from the centre can these vectors be, if one adds the squares of their lengths? No way is better than to cut the plane like a
propeller into three equal sectors. More pieces and more dimensions do not help.

**Statement.** Let `d >= 1`, let `c` be the standard Gaussian probability measure on `R^d`, and let `A_1, ..., A_k` be a partition of `R^d` into measurable sets. Write `z_i` for the integral of `x` over `A_i` with respect to `c`. Then

```text
|z_1|^2 + ... + |z_k|^2 <= 9/(8 pi).
```

If `d >= 2` and `k >= 3`, three plane sectors of angle `2 pi/3`, times the space of the other `d - 2` coordinates, together with empty sets give equality.

**History, as told in the paper.** The question is from Khot and Naor, in their work on clustering with a positive semidefinite matrix. They settled three pieces, and showed that a best partition can be found in the space spanned by the vectors `z_i`. Heilman, Jagannath and Naor proved the bound in `R^3` for all finite partitions, with the help of a computer; the new proof uses their theorem. Together these two results cover four pieces in every dimension, so the new part is five or more pieces in dimension four or more. Heilman also had a conditional result for three and four pieces.

**What it gives us.** The bound decides how well one can approximate a problem on positive semidefinite matrices: put `N` points into `k` classes so that the sum of the entries `a_ij` with `i` and `j` in the same class is large, where the rows of the matrix add up to zero. For fixed `k >= 3` the random rounding of Khot and Naor reaches the factor `(8 pi/9)(1 - 1/k)` on average. Theorem 6.1 of the paper says that it is NP-hard to
reach any fixed smaller factor with a deterministic algorithm. This part follows a reduction of Khot and Naor and also uses OpenAI's paper on the Unique Games Conjecture. No page here depends on it yet.

**Not said.** The paper does not claim hardness for the factor `(8 pi/9)(1 - 1/k)` itself.
