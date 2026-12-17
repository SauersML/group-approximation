---
rg: 2
id: ising-plus-boundary-mixing-bound-up-to-criticality
kind: claim
title: "In dimension d >= 3 with all-plus boundary, Glauber dynamics for the Ising model in a box of side L mixes in time exp(L^(d-2) (log L)^C) at every temperature below the critical one"
distinct_from:
  ising-plus-boundary-mixes-fast-in-higher-dimensions: "That is the whole question, a time polynomial in L. The bound here is far weaker."
  cold-ising-mixes-fast-in-every-dimension: "That is a polynomial bound at low temperature. Here the bound is weaker, and the temperature is any one below the critical one."
---

**In plain words.** Below the critical temperature a block of minus spins inside a sea of plus spins should disappear in a time that is a power of its side length. This page does not prove that. It proves a first step at every such temperature: the time is at most exponential in a power of `L` that is smaller by one than the surface of the block, up to logarithms.

## Statement

**Theorem.** Let `d ≥ 3` and `β > β_c(d)`. There is a constant `C`, depending on `d` and `β`, with the following two properties for all large `L`.

1. **The interface.** In every box with sides at most `10L`, let the outside be plus from some level on upwards and minus below it. Then at height more than `(log L)^C` above this level the mean of each spin is as with plus everywhere outside, up to a negative power of `L`, and the mirror image holds below. The power is arbitrary; `C` depends on it.
2. **Mixing.** In the box with side `L` and all spins outside equal to plus, let each spin be drawn anew at rate one from its conditional law given its neighbours. Then the mixing time is at most `exp(L^(d-2) (log L)^C)`.

## The idea

- **The interface looks the same above every point.** In a slab, periodic to the sides and with a change of sign from top to bottom, the columns are coupled like vector spins. The infrared bound of J. Fröhlich, B. Simon and T. Spencer says that any two columns look alike on pieces of length `(log L)^4`. This holds at every temperature. The slab and the use of this bound for columns are due to J. Jiang and S. Lang (https://arxiv.org/abs/2611.27805), who prove with it that in dimension 4 and higher a flat interface does not become rough.
- **One sheet, no long fingers.** Suppose that the sign changes three times along the slab. Then there is a second place where no open path of the random-cluster model crosses. There each column contains a bad box, since by the infrared bound all columns look alike, and this is far too unlikely. A long finger can be cut off where it is thin.
- **From the slab to a box.** Correlation inequalities compare a box, also next to its walls, with the slab above a floor.
- **Mixing.** The interface is driven through the box, one boundary site at a time, as in `cold-ising-plus-boundary-mixes-fast-in-dimension-3`. Only a layer of thickness `(log L)^C` around it is slow, and there the trivial bound gives `exp(L^(d-2) (log L)^C)`.

## Compared with earlier theorems

- **Low temperature.** There a bound of the form of part 2 is older. F. Martinelli and F. Toninelli (https://arxiv.org/abs/0905.3040, section 1) credit `exp(c L^(d-2) (log L)^2)` for `d ≥ 3` to N. Sugimine (J. Math. Kyoto Univ. 42, 2002, 751-788); we could not open that paper. R. Gheissari and A. Sinclair (https://arxiv.org/abs/2106.11296, Remark 3.6) call `exp(O(L^(d-2) log L))` already known at sufficiently low temperature. So at low temperature part 2 is nothing new. What it adds is the range of temperatures, up to the critical one. At low temperature a polynomial bound is proved in `cold-ising-mixes-fast-in-every-dimension`, for every dimension from 3 on.
- **Between the low-temperature range and the critical temperature.** T. Bodineau and D. Ioffe (Ann. Henri Poincaré 5, 2004, 871-914) have bounds on the spectral gap in dimension 3 and higher, which we have not been able to read. T. Bodineau, B. Graham and M. Wouts (https://arxiv.org/abs/1109.0449, Proposition 5.5.2) treat the dilute model with plus boundary in a positive field `h`, in regions with sides of order `1/h`: there the exponent is at most `ε` times the surface, for every `ε > 0`.
- **The interface.** R. Dobrushin (1972) proved that the flat interface is rigid at low temperature, and H. van Beijeren (Commun. Math. Phys. 40, 1975, 1-6) for every `β` above the critical value of dimension `d-1`. (We know the second paper from citations.) At low temperature W. Zhou (https://arxiv.org/abs/1901.05787) proves for boxes in any direction that it stays within a distance of order `(log L)^2` of a set defined by paths of plus and minus spins.

**A consequence for the torus.** *(A remark that the reviews do not cover. One AI agent noticed it, the author checked it.)* R. Gheissari and A. Sinclair (https://arxiv.org/abs/2106.11296, Theorem 3.1) consider the torus of side `n`, started from all plus or all minus with probability 1/2 each. They turn a bound for the worst-case mixing time with plus boundary, in boxes with sides of order `log n`, into a bound for the time after which this dynamics is mixed. The trivial bound gives them `exp(C (log n)^(d-1))`. With part 2 instead, their theorem gives `exp((log n)^(d-2) (log log n)^C)` for every `d ≥ 3` and every `β > β_c(d)`; in dimension 3 this is `n^((log log n)^C)`. We read their theorem in a transcription of the web page.

**What this does not give.** A time polynomial in `L`: that is still open, see `ising-plus-boundary-mixes-fast-in-higher-dimensions`. The first part says nothing about tilted interfaces or about the size of the fluctuations.

**Status.** Proof: `ising-plus-boundary-mixing-bound-up-to-criticality-proof`, written by an AI agent on 2026-12-17. A second AI agent read all of it by hand and found a gap in an earlier version: a layer in which few boxes are bad need not have one giant cluster, since two thin walls of bad boxes can cut it in half. That reader proposed the way around it that is used now, and found the present version correct. Since this part, section 2 of the proof, is partly that reader's own idea, a third AI agent, who had worked on neither version, read section 2 independently and found it correct. The other sections rest on the reading of the second agent alone. No human expert has read the proof. It uses results of H. Duminil-Copin, S. Goswami and A. Raoufi (https://arxiv.org/abs/1808.00439), of A. Pisztora (1996) and of T. Bodineau (2005); the last two we know only as quoted in the first. The search of 2026-12-17 showed no earlier proof of either statement: arXiv's own search (25 queries by subject and by author, on interfaces, surface tension, roughening, infrared bounds and mixing with plus boundary) and seven web searches. We read the titles, and the abstracts of the closest papers. Another AI agent then searched more widely on the same day: 36 web searches, arXiv's own search again, the papers that cite the eleven closest ones (Semantic Scholar), DataCite, Crossref, HAL, theses.fr and CiNii. It found no earlier proof either, but some papers could not be opened. Not searched: MathOverflow, MathSciNet and Google Scholar; zbMATH refused the request.
