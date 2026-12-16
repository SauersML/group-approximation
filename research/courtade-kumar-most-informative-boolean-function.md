---
rg: 2
id: courtade-kumar-most-informative-boolean-function
kind: claim
title: "If n independent fair bits are flipped independently with the same probability, no yes-or-no function of them has more information about the outcome than one bit has (OpenAI; announced earlier by others)"
---
**ESTABLISHED (literature import)** by `courtade-kumar-most-informative-function-via-openai`. The proof cited here is by
OpenAI, [*Sharp binary-information contraction on the discrete cube*](https://github.com/openai/math/tree/main/preprints/Sharp-binary-information-contraction-on-the-discrete-cube-September-24-2026), 24 September 2026.

By the paper, four other preprints of September 2026 announce proofs of the conjecture too. Three of them are dated two or three days earlier than this paper (21 and 22 September); for the fourth the paper gives only the month. See the history.

**In plain words.** Someone throws `n` fair coins and writes down the answer to one yes-or-no question about the result. We do not see this answer. We see only a noisy copy of the coins, in which each coin has been turned over with the same fixed probability, independently of the others. For which question does the noisy copy tell us the most about the answer? The most obvious one is among the best: "did the first coin show heads?" No clever question does better.

**Statement.** Let `X` be uniform on `{-1, 1}^n`, and let `Y` come from `X` by changing each sign independently with probability `e`, where `0 <= e <= 1/2`. For every `f: {-1, 1}^n -> {-1, 1}` the mutual information in bits satisfies `I(f(X); Y) <= 1 - h(e)`, with `h(e) = -e log_2 e - (1 - e) log_2 (1 - e)`. For `n >= 1` the functions `f(x) = x_i` and `f(x) = -x_i` give equality.

The paper proves more: let `U` be a random sign whose probabilities depend on `X` and which, given `X`, is independent of the noise. Let `U'` be a sign with mean zero that is made in the same way from `X_1` alone, with `I(U'; X) = I(U; X)`; for `n >= 1` there is one. Then `I(U; Y) <= I(U'; Y)`.

**History, as told in the paper.** The conjecture is by Kumar and Courtade. It was known for strong noise (Samorodnitsky), and for balanced functions in a larger range (Yu, with help of a computer). Ordentlich, Shayevitz and Weinstein had bounds for balanced functions that are sharp in the limit of strong noise. Pichler, Piantanida and Matz proved the version in which the noisy bits, too, are reduced to one yes or no. The method is that of Chen, Gohari and Nair. Four other preprints announce proofs: Chen, Gohari, Javanmard, Lin, Mirrokni, Nair and Woodruff (arXiv:2609.24931, 21 September 2026, computer-assisted), Ky and Tran (arXiv:2609.24184, 21 September
2026, computer-assisted), Mahdavifar and Beirami (arXiv:2609.26444, 22 September 2026), and Kramer and Saglam (September 2026). By the paper, the stronger statement above also follows from a lemma in the first of them.

**What it gives us.** No page here depends on it yet. OpenAI has another proof of the bound for functions `f`, from a theorem on Hellinger distances: see [[hellinger-conjecture-for-boolean-functions]].

**Not said.** We have not opened the other four preprints. For functions that are not balanced the paper has a smaller bound, but it does not say that this bound is reached.
