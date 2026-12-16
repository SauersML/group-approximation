---
rg: 2
id: at-most-three-mubs-in-dimension-six-via-openai
kind: route
title: "OpenAI: an exhaustive certified search excludes a fourth unbiased basis in dimension six"
target: at-most-three-mutually-unbiased-bases-in-dim-six
requires: []
---
**By citation.** OpenAI, [*The maximum number of mutually unbiased bases in dimension six*](https://github.com/openai/math/tree/main/preprints/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026), 24 September 2026, Theorem 1.1 and Corollary 1.3.

> (Computer-assisted.) Under the arithmetic and compiler conditions in Appendix A, the fresh complete execution documented in
> Section 7.5 certifies that there are no four pairwise mutually unbiased orthonormal bases in C^6. Consequently, N(6) = 3.

This is the target, with the same conditions. The run of Section 7.5 ended on 4 October 2026 and took about 75 minutes; the date on
the title page is older. An earlier run of 7 September is mentioned, with the same counts, but the paper does not rely on it. We did
not run the computation.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/266.md)): much weaker, at most five such bases. The bound three is not formalized. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
