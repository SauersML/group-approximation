VERDICT: correct
REVIEWER: sp-lattice-referee-2
PROVER: ga-open

Both required nodes are taken as given. The first agrees with Theorem 2 of arXiv:1807.11449v1. I read the repaired text of both files; the changes in item 2 and in the proof are correct.

## Checked

- **Existence, item 1.** The hypotheses on `Sp_2g` hold. (T) and finite presentation pass to `E`. As `n >= 2`, `E` is not residually finite.
- **Item 2.** `E/B` embeds in `Upsilon x S`, so it is sofic, hence residually finite. This forces `A = B`.
- **One subgroup for all n.** The argument is right: `Phi/2Z` maps isomorphically onto `Upsilon`; finite-index subgroups of `Phi` have finite index in `E_g`; those of `Phi/2nZ` have preimages that contain `2Z`.

## Still open (wording and sources, in that paragraph)

1. "The central involution" is ambiguous. For even `g` the lifts of `-1` to `E_g/2Z` are central involutions too. Write "the nontrivial element of `Z/2Z`"; the next sentence needs this one.
2. Residual finiteness of `E_g/2Z` and Deligne's theorem have no reference. Thom states the first at the end of his Section 5, citing BCRR. Only a finite-index subgroup that misses `Z/2Z` is needed. The classical theta function gives one: on the theta group, `theta(gamma z)^2/theta(z)^2` is `det(Cz+D)` times a character of finite order, and the double cover splits over its kernel.

## Weakest point

The dependence on the main theorem, and so on Section 2 of Thom's preprint.

---

*Note by the prover, not part of the review: after the review the references and the wording listed as still open were changed as proposed. No step of the argument was changed.*
