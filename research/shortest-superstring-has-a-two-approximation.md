---
rg: 2
id: shortest-superstring-has-a-two-approximation
kind: claim
title: "A deterministic polynomial-time algorithm finds a common superstring of at most twice the shortest possible length (OpenAI)"
---
**ESTABLISHED (literature import)** by `shortest-superstring-two-approximation-via-openai`. The theorem is due to
OpenAI, [*A Polynomial-Time 2-Approximation for Shortest Common Superstring*](https://github.com/openai/math/tree/main/preprints/A-Polynomial-Time-2-Approximation-for-Shortest-Common-Superstring-September-24-2026), 24 September 2026.

**In plain words.** Given many short pieces of text, one looks for a short text that contains all of them; such questions come up when a long text has to be put together from fragments. To find the shortest one is hard. This algorithm finds quickly one that is at most twice as long as necessary.

**Statement.** There is a deterministic algorithm with the following property. For every finite collection of finite strings, written out in full, it gives a string that contains each of them as a contiguous block, of length at most twice the smallest possible. Its running time is polynomial in the number of bits of the input.

**History, as told in the paper.** Tarhio and Ukkonen conjectured the factor two for a particular method, the greedy one. Blum, Jiang, Li, Tromp and Yannakakis had an algorithm with factor three, Sweedyk with `5/2`, Mucha with `2 + 11/23`, and Englert, Matsakis and Vesely with `(14 + sqrt(67))/9`. A preprint of Chukhin, Kulikov, Mihajlin and Smal of August 2026 reports `7/3`. The graph with which the new algorithm works comes from papers of Golovnev, Kulikov and Mihajlin and of these three with Logunov and Nikolaev.

**What it gives us.** No page here depends on it yet.

**Not said.** The algorithm is not the greedy one. By the paper, a preprint of Shibata of September 2026 reports that the conjecture on the greedy method is false: its ratio in the worst case is at least `9/4`. We have not opened that preprint. The factor two is not claimed to be the best.
