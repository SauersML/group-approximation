---
rg: 2
id: foulkes-conjecture-sixth-power-and-stable-range
kind: claim
title: "Foulkes' conjecture holds for sixth powers, and in general if b is at least a(a - 1) (OpenAI)"
---
**ESTABLISHED (literature import)** by `foulkes-conjecture-sixth-power-and-range-via-openai`. The theorem is due to
OpenAI, [*Foulkes' conjecture for the sixth symmetric power*](https://github.com/openai/math/tree/main/preprints/Foulkes-Conjecture-for-the-Sixth-Symmetric-Power-September-25-2026), 25 September 2026.

The second part is in OpenAI, [*Quadratic stabilization of the canonical Foulkes--Howe map*](https://github.com/openai/math/tree/main/preprints/Quadratic-Stabilization-of-the-Canonical-Foulkes-Howe-Map-September-25-2026), 25 September 2026.

**In plain words.** Divide `ab` people into `a` teams of `b`, or into `b` teams of `a`. If `a` is smaller than `b`, there are at least as many divisions of the second kind. Foulkes expected more: the first kind sits inside the second in
a way that respects all renamings of the people (after passing to linear combinations). This is now known for `a = 6`, and for each `a` as soon as `b` is at least `a(a - 1)`.

**Statement.** Let `V` be a complex vector space of finite dimension.
1. For every `b >= 6` there is an injection `Sym^6(Sym^b V) -> Sym^b(Sym^6 V)` that commutes with `GL(V)`.
2. Let `a >= 2` and `b >= a(a - 1)`. Then the canonical map `Sym^b(Sym^a V) -> Sym^a(Sym^b V)` is surjective. So there is an injection `Sym^a(Sym^b V) -> Sym^b(Sym^a V)` that commutes with `GL(V)`.

Foulkes' conjecture asks for such an injection for all `a <= b`. The proof of part 1 uses part 2 for `b >= 30` and a computer calculation for the other `b`.

**History, as told in the papers.** The conjecture was known for `a = 2` (Thrall), `a = 3` (Dent and Siemons), `a = 4` (McKay, with a calculation of Mueller and Neunhoeffer) and `a = 5` (Cheung, Ikenmeyer and Mkrtchyan, with
McKay's theorem), and for `a + b <= 19` (Evseev, Paget and Wildon). For fixed `a` and all large `b` it is a theorem of Brion, who also had a bound for the canonical map that depends on the dimension of `V`. In part 2 the bound does not
depend on the dimension; this answers a question in a text of Landsberg.

**What it gives us.** By Schur--Weyl duality (our translation, but well known) the injection says that the permutation representation of the symmetric group on `ab` letters on the divisions into `a` blocks of size `b` is contained in the one on
the divisions into `b` blocks of size `a`. No page here depends on it yet.

**Not said.** For `a >= 7` and `a < b < a(a - 1)` the papers name no proof of the conjecture, apart from the small cases above. The bound in part 2 is not claimed to be sharp.
