---
rg: 2
id: tensor-saturation-holds-for-even-spin-groups
kind: claim
title: "For Spin(2n), three weights whose sum lies in the root lattice have a common invariant tensor as soon as some multiple of them has (OpenAI)"
---
**ESTABLISHED (literature import)** by `tensor-saturation-for-even-spin-groups-via-openai`. The theorem is due to
OpenAI, [*Tensor saturation for even spin groups*](https://github.com/openai/math/tree/main/preprints/Tensor-Saturation-for-Even-Spin-Groups-September-24-2026), 24 September 2026.

**In plain words.** Take three representations of a symmetry group and ask whether their product contains a vector that nothing moves. Instead one can ask the same after making all three `N` times larger. The second question is about geometry and is
easier. For the groups that belong to rotations in even dimension both questions have the same answer, except for an obvious condition.

**Statement.** Let `G = Spin(2n)` with `n >= 2`, and let `l`, `m`, `k` be dominant integral weights whose sum lies in the root lattice. Write `V(l)` for the irreducible representation with highest weight `l`. Then for every integer `N >= 1` the
tensor product of `V(l)`, `V(m)` and `V(k)` has a nonzero invariant vector if and only if the one of `V(N l)`, `V(N m)` and `V(N k)` has.

**History, as told in the paper.** For `SL_n` this is the theorem of Knutson and Tao, with other proofs by Derksen and Weyman and by Belkale. Kapovich and Millson stated the conjecture for all simply laced groups. It was known for `Spin(8)`
(Kapovich, Kumar and Millson) and for `Spin(10)` and `Spin(12)` (Kiers). With a factor four, that is, from `N` down to `4`, it was known for all `Spin(2n)` (Kapovich and Millson; Sam). For special orthogonal groups Sam had the factor two. Min proved saturation for the Newell--Littlewood numbers, which are the multiplicities of weights without spin in a stable range.

**What it gives us.** No page here depends on it yet.

**Not said.** The simply laced groups of types `E_6`, `E_7` and `E_8` are not treated.
