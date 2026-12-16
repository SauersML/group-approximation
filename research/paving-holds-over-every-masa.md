---
rg: 2
id: paving-holds-over-every-masa
kind: claim
title: "Operators in a von Neumann algebra can be paved over every maximal abelian subalgebra, in the strong-operator and in the approximation sense, with a number of projections that depends only on the error (OpenAI)"
---
**ESTABLISHED (literature import)** by `paving-holds-over-every-masa-via-openai`. The two theorems are due to OpenAI:
[*Quadratic Strong-Operator Paving over Arbitrary Maximal Abelian Subalgebras*](https://github.com/openai/math/tree/main/preprints/Quadratic-Strong-Operator-Paving-over-Arbitrary-Maximal-Abelian-Subalgebras-September-25-2026) and
[*Approximation Paving over Arbitrary Maximal Abelian Subalgebras*](https://github.com/openai/math/tree/main/preprints/Approximation-Paving-over-Arbitrary-Maximal-Abelian-Subalgebras-September-25-2026), both 25 September 2026.

**In plain words.** Cut a matrix into blocks along the diagonal and throw away everything outside the blocks. The
Kadison--Singer problem, solved by Marcus, Spielman and Srivastava, says that a fixed number of blocks makes the off-diagonal
part small, whatever the size of the matrix. Popa and Vaes asked for the same over every maximal abelian subalgebra ("masa") of
every von Neumann algebra. In norm this fails in general; in the two weaker senses below it always holds.

**Statement.** Let `A` be a masa in a von Neumann algebra `M` acting on `H`, let `x = x*` in `M` and `0 < eps < 1`. For a
partition `p_1, ..., p_r` of `1` into projections of `A` write `S(x) = sum p_i x p_i`.
1. *Strong-operator paving.* Put `r = ceil(4*10^8 / eps^2) + ceil(4/eps) + 1`. For every finite set of vectors in `H` and every
   `delta > 0` there are a partition into `r` projections of `A`, a self-adjoint `a` in `A` with `|a| <= |x|`, and a projection
   `q` in `M` with `|(1-q) v| < delta` for the given vectors `v`, such that `|q (S(x) - a) q| <= eps |x|`.
2. *Approximation paving.* There is `R(eps) <= C eps^-6`, with `C` universal, such that for every finite set of vectors and
   every `delta > 0` there are `y = y*` in `M` with `|y| <= 3|x|` and `|(y-x) v| < delta` for these vectors, a partition into
   `R(eps)` projections of `A`, and `a = a*` in `A` with `|a| <= |y|`, such that `|S(y) - a| <= eps |y|`.

No separability and no conditional expectation onto `A` is assumed. The exponent `2` in part 1 is best possible (their remark,
from an example of Popa and Vaes). Together the two parts prove Conjecture 2.8 of Popa and Vaes, as
the papers describe it: its part (1) says that every masa has both paving properties, its part (2) is the quadratic bound in the
strong-operator sense.

**What it gives us.** A tool for every II_1 factor of a group, with a masa of one's choice, and for ultraproducts of matrix
algebras: the number of blocks depends only on `eps`. For a countably decomposable masa with a normal expectation the first paper
deduces norm paving in the ultrapower (Corollary 1.2): after cutting into boundedly many blocks, any given self-adjoint operator
there is close in norm to an element of the masa.

**Not said.** Norm paving of the operator itself fails for general masas (Popa and Vaes). One common partition for
arbitrarily many operators is not claimed.
