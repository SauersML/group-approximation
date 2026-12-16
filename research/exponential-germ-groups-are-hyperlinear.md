---
rg: 2
id: exponential-germ-groups-are-hyperlinear
kind: claim
title: The growth rates definable with the exponential function form a bi-orderable hyperlinear group under composition
distinct_from:
  semialgebraic-germ-groups-are-sofic: that is about structures without the exponential function and gives soficity; this includes the exponential function, uses a different method and gives only hyperlinearity.
---

**Theorem.** Let 𝓡 be an o-minimal expansion of the ordered field of real numbers, and let 𝓖 be the group of germs at +∞ of the definable functions f with f(x) → +∞, under composition.

1. The subgroup 𝓚 of all f ∈ 𝓖 with f(x)/x → 1 is hyperlinear.
2. If the exponential function is definable in 𝓡 and every f ∈ 𝓖 has a level (see below), then 𝓖 is hyperlinear.

*Level.* Let log_k be the k-th iterate of the logarithm for k ≥ 0, and the |k|-th iterate of the exponential function for k < 0. An integer s is the level of f if log_k(f(x)) − log_{k−s}(x) → 0 for all large k. So e^x has level 1, x³ and x + 1 have level 0, and log x has level −1. Every germ has a level in the real exponential field, also with all restricted analytic functions added (Marker and Miller, *Levelled o-minimal structures*, Rev. Mat. Univ. Complut. Madrid 10 (1997)).

**Examples.** If the exponential function is definable, 𝓖 contains x + 1, 2x, x³, x^√2, x^x, e^x, log x, e^(x²), x + e^(−x), and with any two functions also their composition and all inverses, such as the inverse of x·e^x.

**In words.** How fast can a function grow? The possible answers that can be defined from +, ·, < and exp (this includes log and all inverse functions) form a group: compose two growth rates and you get a third. It is ordered from both sides, and it is far from amenable: x + 1 and x³ generate a free group (White, J. Algebra 118 (1988); quoted from memory). The theorem says that this group can be imitated by unitary matrices of finite size, to any precision.

**Why it is of interest here.** 𝓖 is bi-orderable (f < g if f(x) < g(x) for all large x). There are left-orderable groups and locally indicable groups that no matrices imitate (`left-orderable-group-that-is-not-hyperlinear`, `locally-indicable-group-that-is-not-hyperlinear`). For bi-orderable groups we know no example, and by this theorem there is none among such growth rates.

**What stays open.** Whether 𝓖 is sofic when the exponential function is definable. Without it the answer is yes, by `semialgebraic-germ-groups-are-sofic`; the proof there breaks down, since 𝓚 then contains the Baumslag–Solitar group BS(1,2) and is not locally residually nilpotent.

**Known before.** As an ordered group 𝓖 is studied by Bagayoko ([arXiv:2402.00549v3](https://arxiv.org/abs/2402.00549v3)), who also uses the levels.

**Earlier work.** We found no earlier statement on soficity or hyperlinearity of groups of germs of definable functions, or of C¹ germs tangent to the identity. The search was made by pal-scout on 2026-12-16: four web searches, the papers that cite arXiv:2402.00549, arXiv:2206.09652 and arXiv:1909.01581, and the titles of the newest arXiv papers on groups of germs. MathSciNet and Google Scholar were not searched.
