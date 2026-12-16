---
rg: 2
id: large-prime-gaps-have-positive-density
kind: claim
title: "For every C a positive proportion of all gaps between consecutive primes is longer than C log p (OpenAI)"
---
**ESTABLISHED (literature import)** by `large-prime-gaps-have-positive-density-via-openai`. The theorem is due to
OpenAI, [*Positive lower density of large prime gaps*](https://github.com/openai/math/tree/main/preprints/Positive-lower-density-of-large-prime-gaps-September-25-2026), 25 September 2026.

**In plain words.** Near a large prime `p` the next prime is on average about `log p` away. Some gaps are much longer. Is a gap of ten or a hundred times the average length a rare exception? No: for each such factor, a fixed share of all gaps is at least so long.

**Statement.** Let `p_n` be the `n`-th prime. For every real `C > 0` there are `c > 0` and `N_0` such that for all `N >= N_0` at least `c N` of the integers `1 <= n <= N` have `p_(n+1) - p_n > C log p_n`.

It follows that the `n` with `p_n/n < p_(n+1)/(n+1)` have positive lower density, which answers a question of Erdos and Prachar.

**History, as told in the paper.** Westzynthius proved that `(p_(n+1) - p_n)/log p_n` is not bounded. Erdos and Rankin, and later Ford, Green, Konyagin and Tao, Maynard, and all five together, had much longer gaps, but not how often gaps of a given multiple of the average occur. Under a uniform form of the conjecture of Hardy and Littlewood on prime tuples, Gallagher derived the full distribution of the
number of primes in short intervals. For small `C` the theorem was known: by the paper, Bazzanella, Languasco and Zaccagnini (2010) have a positive proportion of primes `p` that are followed by a gap longer than `C log p`, for each fixed `C` below `0.579`. They, and Tao, also treat intervals without primes that begin at an arbitrary integer. This is a different count, since a few very long gaps can contain many such intervals. Jha has conditional results on longer intervals.

**What it gives us.** No page here depends on it yet.

**Not said.** The proportion `c` depends on `C`; how it depends on `C` is not stated in the theorem. If the primes follow the law in Gallagher's conditional theorem, the proportion should be `exp(-C)`; this is our remark and not in the paper, and it is not proved.
