---
rg: 2
id: unimodular-random-graphs-need-not-be-local-weak-limits
kind: claim
title: "Aldous's open problem on local weak limits and unimodularity is solved, by others: the answer is no, some unimodular random graphs are not local weak limits of finite graphs"
distinct_from:
  typical-infinite-networks-have-no-finite-models: "That describes how large the set of counterexamples is. This page records the question, who answered it, and what is left of it."
  unimodular-graphs-that-exclude-a-minor-are-limits: "That is a class of graphs for which the answer is yes."
  rigid-graphs-are-limits-iff-their-group-is-sofic: "That is a theorem on single graphs with many symmetries. It gives the second route here."
  openai-leavitt-unit-nonsofic: "That is about a group. Here the subject is random graphs; the group is an input of the second route."
---

**In plain words.** Take a finite network, choose a place in it at random and look around. If the networks grow, what one sees may settle down to a random infinite network. Such a limit is always *fair*: no place in it is preferred as the starting point. The question is whether every fair infinite network comes from finite ones in this way. It does not. This was proved in 2024 by Lewis Bowen, Michael Chapman, Alexander Lubotzky and Thomas Vidick. Since 2026 one can even write such networks down.

## The question

Asked by David Aldous on his page of open problems, "Local Weak Limits and Unimodularity", https://www.stat.berkeley.edu/~aldous/Research/OP/unimodular.html (rated 3.0 in his list; read on 2026-12-16). It goes back to D. Aldous and R. Lyons, *Processes on unimodular random networks* (2007), https://arxiv.org/abs/math/0603062, Question 10.1, and is known as the Aldous--Lyons conjecture.

A random rooted graph, connected and locally finite, is *unimodular* if the expected mass that the root sends out equals the expected mass that it receives, for every rule for sending mass that depends only on the graph. It is a *local weak limit* of finite graphs `G_n` if, for each `r`, the ball of radius `r` around a uniform random vertex of `G_n` converges in distribution to the ball around the root. Every local weak limit of finite graphs is unimodular. Is every unimodular random graph such a limit?

## Statement

**No.** There is a unimodular random rooted graph, infinite, of bounded degree and without any labels, that is not a local weak limit of finite graphs.

## Who answered which part

| What | Who | How sure |
|---|---|---|
| The answer no | L. Bowen, M. Chapman, A. Lubotzky, T. Vidick, *The Aldous--Lyons Conjecture I: Subgroup Tests*, https://arxiv.org/abs/2408.00110 (July 2024), together with L. Bowen, M. Chapman, T. Vidick, *II: Undecidability*, https://arxiv.org/abs/2501.00173 (December 2024). Part I needs a theorem of part II. | Preprints. We found no journal version. |
| An example that is one fixed graph | The first nonsofic group, OpenAI, *Nonsofic groups exist* (August 2026), chapter 3 of https://cdn.openai.com/pdf/ten-proofs-oai.pdf. The Cayley graph of such a group, with its labels, is not a limit of finite labelled graphs. | See `openai-leavitt-unit-nonsofic`. |
| The same without labels | T. Gelander, *Counterexamples to the continuous Aldous--Lyons conjecture*, https://arxiv.org/abs/2610.08581 (October 2026), Corollary 7.1: for all `a, b >= 3` a covering of a finite graph with degrees `a` and `b` that is not a local weak limit. | Preprint. |

The proof of 2024 shows only that an example exists. The authors say that they can name a test which separates the example from all finite graphs, but not the example. The proofs of 2026 give graphs that are determined by a group and its generators.

Aldous's page speaks of graphs, while the papers of 2024 speak of networks with labels, or of random subgroups of a free group. This makes no difference: the citation route of this page shows how to hide the labels in the shape of a graph.

## Is anything on his page left?

**No.** The page asks one question with the answer yes or no, and it is answered. It also refers to the survey of H. Hatami, L. Lovász and B. Szegedy, https://arxiv.org/abs/1205.4356, for the general subject. For the finer notion of convergence studied there (local-global convergence) the answer is no as well, because it implies local convergence.

What one can still ask is *which* unimodular graphs are limits. This is not on his page.

- **Yes** for trees and for graphs with a treelike structure (treeable), and for graphs that fall into finite pieces after a few cuts (hyperfinite), as reported in the next two papers.
- **Yes** for all planar graphs: H. Ishikura, *Tracks on planar complexes and soficity*, https://arxiv.org/abs/2606.08279.
- **Yes** for all graphs that exclude a finite minor. For graphs with one end this is a theorem of O. Solé-Pi, *Minor-excluded graphs and soficity*, https://arxiv.org/abs/2508.06731, who conjectured the general case. It was named as open here until 2026-12-17; see `unimodular-graphs-that-exclude-a-minor-are-limits`, which uses Ishikura's theorem.
- **No** for some graphs with three neighbours at each vertex in which all vertices, and even all directed edges, look alike: `a-cubic-symmetric-graph-is-not-a-limit-of-finite-graphs`. This was named as open here until 2026-12-17.
- **How many are limits?** Among infinite networks of bounded degree the limits are a thin set: `typical-infinite-networks-have-no-finite-models`.

These points are named here so that nobody takes them for the question of Aldous.

**Status (2026-12-16).** Record of the literature by an AI agent. Of the papers of 2024 and of Gelander's paper we read abstracts, introductions and the statements used, not the proofs. For the papers of Ishikura and Solé-Pi we saw only the abstracts and excerpts. Searched: this repository, the titles of OpenAI's manuscripts, and eight web searches.
