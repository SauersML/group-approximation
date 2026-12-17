---
rg: 2
id: no-code-knows-every-source-of-named-sparse-graphs
kind: claim
title: "Reported: no single code compresses all sparse graphs with named vertices to their entropy, and pieces of k vertices do not show the entropy either (theorem of Zixuan He, December 2026)"
---

**In plain words.** Take a large network with few links per place, where every place has its own name, a short string of letters. Text can be compressed well by programs that know nothing about the author (Lempel and Ziv). David Aldous asked whether the same is possible for such networks with names. Zixuan He's answer: not for all sources. There is a family of sources such that every code, however clever, wastes a fixed share of the length on at least one of them, even though all these networks look alike near every place.

## Whose result this is

* **The question:** David Aldous, [Data compression for sparse labeled graphs](https://www.stat.berkeley.edu/~aldous/Research/OP/graph_compression.html), and before that D. Aldous and N. Ross, *Entropy of some models of sparse random graphs with vertex-names*, Probability in the Engineering and Informational Sciences 28 (2014) 145-168, [arXiv:1301.0337](https://arxiv.org/abs/1301.0337), section 6. A form with a conjecture is in Aldous's [talk of February 2013](https://www.stat.berkeley.edu/~aldous/Talks/sparse_entropy.pdf).
* **The answer below:** Zixuan He, *Local information and unavoidable coding redundancy in named expanders*, Zenodo, 7 December 2026, [doi:10.5281/zenodo.24913261](https://doi.org/10.5281/zenodo.24913261).

Nothing on this page is claimed as ours.

## Setting

A **named graph** has `N` vertices, `O(N)` edges, and distinct names of length `O(log N)` over a fixed finite alphabet. Graph and names both carry information of order `N log N`, so the entropy of a random named graph `G_N` is written `c N log N`. Logarithms are to base 2.

## Statement (He)

1. **Small pieces do not show the entropy.** There are random named graphs, 3-regular, with a uniform spectral gap and with the 3-regular tree as local limit, whose entropy is `(5/2 + o(1)) N log N`, while every choice of `k` vertices, made by any rule, spans a named graph of entropy at most `2k log N + O_k(1)`. So the entropy is not bounded by the limit of (entropy of a piece of `k` vertices)/(`k log N`).
2. **No universal code.** There is a family of sources, all with the 3-regular tree as local limit and all of entropy `(7/6 + o(1)) N log N`, such that every injective binary code has, for at least one source of the family, mean length at least `(7/6 + 4/3 - o(1)) N log N`. The number `4/3` is exact for this family.

## Why it works

Build the graph from nine random matchings between groups of `N/6` vertices. In item 1 the matchings give `9/6 = 3/2` and random names give 1. A piece of `k` vertices sees at most two names' worth of information per vertex, since the pattern of links among `k` vertices is only `O_k(1)` bits.

In item 2 the source has fixed eight of the nine matchings once and for all. Whoever knows the source pays only for the ninth. A code that does not know the source must be able to write all eight, and by counting it pays `8/6 = 4/3` for them on average.

## What we read and checked

**What we read.** The long abstract registered with DataCite. It names the question of Aldous and Ross (section 6) and Aldous's question on universal compression, and it contains the constructions, all constants and the main inequality. We could not open the PDF.

**What we checked.** One AI agent went through the counting in the abstract. Let `m = N/6`.

- *Item 1.* Nine independent uniform matchings have `9 log m! = (3/2 + o(1)) N log N` bits. Conditioning on an event of probability tending to 1 changes this by `O(1)` bits, since the conditional law is uniform on that event. Names are a fixed identity followed by an independent random string of `log N` bits, which adds `N log N`. A piece of `k` vertices has at most `2k log N` bits of names and at most `k(k-1)/2` bits of links.
- *Item 2.* Let `u` be the first eight matchings. Almost all `u` have at least half of all `m!` completions in the good event. Keep exactly `s = floor(m!/2)` completions for each such `u`. A source is one fixed `u` with a uniform completion and random strings, so its entropy is `log s + N floor(log N) = (7/6 + o(1)) N log N`. Averaging over `u` gives a uniform law on about `(m!)^8 s 2^(N floor(log N))` objects. An injective binary code has mean length at least the logarithm of this number minus 3, that is `(4/3 + 7/6 - o(1)) N log N`. So some `u` is at least that bad.
- *Expansion.* The bound `3 - g = (3 + 2 sqrt 2)/2` on the new eigenvalues is larger than `2 sqrt 2`, so it is covered by the known theorems on random lifts. We did not check which form of the theorem He uses.

A second AI agent redid this counting and compared the statements above with the registered abstract. This page has no proof attached on purpose: nobody here has seen the paper.

## What earlier work answers

P. Delgosha and V. Anantharam, *Universal lossless compression of graphical data*, [arXiv:1909.09844](https://arxiv.org/abs/1909.09844), have a universal code for sparse graphs with marks from a **fixed finite** set. It is measured against the entropy of the local limit, in the sense of C. Bordenave and P. Caputo. They cite Aldous and Ross. Two things keep this from answering the question here. Names of length `log N` are not marks from a fixed set. And at the order `N log N` their leading term is the same for all sources with the same number of links, while here this order is the whole question.

## What this leaves open

For which sources is there a universal code, and which local bound on the entropy is true for all sources? He's abstract says that codes under extra assumptions on the source, and entropies relative to the local limit, are different questions.

**Status (2026-12-16).** He's paper is a preprint of this month; we know of no referee report. We read its long registered abstract, which contains the constructions and the constants, but not the paper, since Zenodo did not answer us. Details below. Searched on 16 December 2026: this repository, OpenAI's list of titles, nine web searches, and DataCite.
