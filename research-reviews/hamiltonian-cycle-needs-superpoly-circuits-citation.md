VERDICT: correct
REVIEWER: cite-oa-3-reader-11
PROVER: cite-oa-3
READ: 2026-12-16, 15:30

Second reading. The first one, at 15:28, found no fault. Both files were read again in full.

## What changed

- Title: "with an absolute constant c > 0" was added. Right: the theorem has one absolute `c`, and only the threshold depends on the characteristic.

## Right, from the first reading

- `Per_N` with all permutations, fixed points included, and `HC_N` with the permutations that have a single cycle.
- The degree-component border size: Zariski closure over the algebraic closure, components of degree `D` of the outputs, at most `s` gates, gates are binary additions, subtractions and multiplications, variables and scalars are free, no bound on the degree inside the circuit.
- "The number of gates of an exact circuit for `f` is at least `b_F(f)`": true by the definition, since `f` is its own component of degree `D`; the paper also says that the theorem applies to exact circuits.
- The theorem: the threshold depends only on the characteristic, zero included; it holds for every field of that characteristic and every `N` from the threshold on; the exponent is `c (log N)^2/(log log N)^2`; for the permanent only if the characteristic is not 2.
- Title, date, folder and PDF name; both paths are in the list of the commit.
- Lean note 379, read whole: exact circuits, more than `N^C` gates for every `C` beyond a common threshold in each characteristic, the permanent if the characteristic is not 2; it says that the bound of this page is not formalized.
- The pages have no comment and no credit line; this was announced as intended.

## Not checked

The proof was not read. The parts of the introduction on earlier bounds were read, but the page uses nothing from them.
