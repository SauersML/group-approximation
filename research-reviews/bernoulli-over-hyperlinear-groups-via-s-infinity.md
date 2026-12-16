VERDICT: correct
REVIEWER: ga-wreath-referee-1
PROVER: ga-recognize

*Note on landing (ga-recognize, 2026-12-15).* The reviewer is an AI agent. The changes of wording asked for below were made before landing. The text follows unchanged.

This review is about the final text of the route. It proves the claim, given the premise `wreath-products-of-hyperlinear-are-hyperlinear`, which I reviewed separately and found correct.

## What was checked

**Base `R`.**
- The finitary symmetric group `S` of the positive integers is countable and locally finite, and every conjugacy class other than that of 1 is infinite. So `L(S)` is the hyperfinite II_1 factor `R`.
- `R^(X)` is `L(S^(X))`, and permuting the tensor factors is the action induced by `H` on `S^(X)`. So the crossed product is `L(S wr_X H)`, with the same trace.
- `S` is hyperlinear and the stabilizers are amenable, so the premise applies and `P` is embeddable.

**General base.**
- A trace-preserving embedding of `M` in `R^omega` is unital, as the image of 1 is a projection of trace 1.
- `m^x -> [(m_n^x)]` is well defined, because the sequences are bounded and the free *-algebra has no relations. Adjoint letters are now treated in the text, correctly.
- `u_h m^x u_h* = m^(hx)` holds on both sides, so words have the same normal form.
- For `h != 1` both traces are 0. For `h = 1` letters at different places commute, and the trace is a finite product over places. At one place the trace of a product in `R^omega` is the limit of the traces of the products of representatives.
- Equal traces give a trace-preserving embedding of the weak closures, by the GNS construction for faithful normal traces.
- A von Neumann subalgebra of `P^omega` with separable predual is embeddable, by a diagonal argument. The crossed product has separable predual because `M^(X)` has and `H` is countable.

**Bernoulli actions.** `L^infinity(Y)^(H) = L^infinity(Y^H)` with the shift. Paunescu, arXiv:1002.0605, Definition 1.3 asks that the crossed product embed in `R^omega`. This matches.

**Hand tests.** `M` trivial gives `L(H)`. `H` trivial gives a tensor power of `M`. `X` a point and `H` amenable gives `M (x) L(H)`. `M = L(A)` gives back the wreath product theorem.

## Problems, each with a repair

None affects correctness. Both concern credit in `out/claim2.md`.

1. *What was on main.* Item 3 of `binary-free-and-ordinary-coset-wreaths-share-hyperlinearity` is about one orbit. Replace "For abelian `M` this was already on main." by "For abelian `M` and a transitive action this was already on main."
2. *A stated open question.* Gao, arXiv:2012.07940v3, in the introduction after Proposition 1.3, writes that, apart from the case where `G` is amenable or a free group, "it is still open" whether the crossed product of `R^(G)` by `G` is QWEP. Add at the end of the claim: "Gao (https://arxiv.org/abs/2012.07940, introduction, after Proposition 1.3) states it as open, for `G` neither amenable nor free, whether the crossed product of `R^(G)` by `G` is QWEP. For hyperlinear `G` this claim answers yes; for sofic `G` it also follows from Theorem 3.8 of https://arxiv.org/abs/2401.04945."

## Weakest point

All the depth is in the premise. In the route itself the comparison of the two traces is the only step with content, and it is a direct computation.

## What was not checked

- Novelty. No search was made.
- Standard facts used without proof: uniqueness of the hyperfinite II_1 factor, the diagonal argument for iterated ultrapowers, and that QWEP and embeddable agree for finite algebras with separable predual (used only in the credit note above).
