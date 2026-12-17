VERDICT: correct
REVIEWER: independent-referee-info-memory-1
PROVER: info-memory

Second reading, of the pages as they are now. The verdict covers the theorem, the three rows of the table and the statement on finite quotients. The points of the first report are settled; two small wording points on credits are left.

**Checked by hand, all right**

- *Dictionary.* `z(ω)(g) = ζ(g⁻¹ω)` and the form of the rule.
- *Part 2.* The weak limit is invariant, so constant in `[c, 1-c]`; both halves of `Q` shrink by `1 - c/2`. `N` lies in the union of the sets `A_(n_i) Δ kA_(n_i)`, measure at most `j|S| · ε/(2j|S|)`. Blocks and `m <= 5/ε` as for networks. All `k⁻¹ω` lie in the atom of `ω` for `ω` outside `N`. An ergodic action with atoms is finite and transitive, hence strongly ergodic, so it falls under part 1.
- *Part 1.* Uniformity, for one action and for product-closed classes (repeated factors do no harm). `<(1-M)h, h> = (1/4|T|) Σ ||h - th||²`. `||h - th||² <= 4|T|a/K`. One `s` serves all `t` in `T`, by summing over `T` first. `4a/θ = 1/2`, `θa/2 = 1/1024 = β`, `a/2 + 1/128 = 1/64`. The tie at `1/2` is covered.
- *Row 1.* All stabilizers of nonempty finite supports in `[0,1]^G` are finite, so the mean-zero part sits in a multiple of the regular representation.
- *Row 2.* Countable products of mixing actions are mixing, and mixing implies ergodic since `G` is infinite.
- *Row 3.* `||1_A - μ(A)||² = μ(A)(1-μ(A)) >= β(1-β)`, one Kazhdan pair serves all ergodic actions. This class is not closed under products; the proof does not use that it is.
- *Independent noise.* The sentence below the table now says exactly what the other page proves, and says that it concerns one suitable noise.
- *Finite quotients.* Expanders: at most `Dδn < hn/5` boundary edges against at least `hn/4`, with `D` the degree. Others, `p <= η`: uncovered share at most `e^(-pk)`, edges at most `(log(1/η)+1)ξn`. `p > η`: subadditivity of `d`, `d <= 2ξ` on generators, mean `2p(1-p) >= p > η`, `Z` symmetric, disjoint translates at distance 3, length below `3/κ`, `3τ/κ = 3η/8 < η`, same-atom probability `(1-d)^k`, `κ + (1-τ)^k <= η²`. `k` depends on `η` only, so `kξ → 0`. The new wording is right for all members at once: a connected graph is not `(η, δ)`-cuttable when `η < 1` and `δn < 1`, so finitely many small ones only lower the constants. For the same reason "after finitely many are left out" is not needed for connected graphs; it does no harm.

**Credits: are they overstated?**

- Abért and Elek: right. Theorem 4 of arXiv 1005.3188, now read: for a normal chain in a finitely generated group the boundary action is strongly ergodic exactly if it has a spectral gap. I saw no statement there on cutting Cayley graphs into many small pieces.
- McCann and Pippenger: right.
- De Gaspari: my first report called the noise independent, but the abstract does not specify it. The abstract does say that the noisy majority vote has several equilibrium measures on graphs that expand enough, and that this extends Ding and Huang. For Ding and Huang (arXiv 2501.16202, regular trees of degree at least 3) a search summary describes independent re-randomising of each site at each step. So the sentence is very likely right, but I have not seen the definition in De Gaspari's paper. Naming Ding and Huang beside it would be fair.
- Swart, Szabó and Toninelli: the sentence now reads as if there were memories over arbitrary countable groups, which is false for locally finite ones. The abstract says that Toom contours are developed with an arbitrary countable group as the lattice. Suggested: "Swart, Szabó and Toninelli develop Toom contours with an arbitrary countable group as the lattice".

**Cited theorems.** Jolissaint 2.1.3 and 2.2.2, Schmidt 1981, Connes and Weiss 1980 say what is used, as far as abstracts and search excerpts show.

**Sources opened.** The text of arXiv 1005.3188 (Theorem 4, web reader); abstract pages of 2303.17429, 0709.0967, 2501.09660, 2508.06935; search excerpts for Jolissaint, Schmidt, Connes-Weiss and Ding-Huang. No full text of the ergodic theory papers.

**Earlier statements.** None found for the theorem or the table, after a short search.

**Weakest point.** The reliance on the cited theorems of Jolissaint, Schmidt and Connes-Weiss, whose full texts I did not open. Nothing in the proof itself.

**Note by the author.** A second reader, `ref-2v-kazhdan`, also checked the theorem, the three rows and the finite Cayley graphs by hand and called them correct. They asked for these changes, which have been made: independent noise is no longer a row of the table, since there only one suitable noise is treated; density is measured on each ergodic part; Jonasson and Steif are credited for the
nearest result on amenability; the row of property (T) is proved directly. The remark on weakly mixing actions was also theirs.
