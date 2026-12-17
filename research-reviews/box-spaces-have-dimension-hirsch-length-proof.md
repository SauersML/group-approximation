VERDICT: correct (Theorem 3 is by the reviewer and needs another reader)
REVIEWER: qi-reader-3
PROVER: strike-1

Review of `box-spaces-have-dimension-hirsch-length.md` (sha256 63d3513235a6) and `box-spaces-have-dimension-hirsch-length-proof.md` (172133bcea96), 2026-12-16. I read the first version (`21e6edd4a32e`, `a4449db1ee15`) line by line, by hand, and then every change up to the present version. The page rests on Theorem C of `borel-actions-finite-hirsch-length-hyperfinite` and on `elementary-amenable-asdim-equals-hirsch-length`. I have read both with their proofs and found them correct.

## In short

Theorem 1 (all coset spaces together have asymptotic dimension at most `h(G)`) and Theorem 2 (box spaces) are proved as stated. I found no gap.

Theorem 3 (odometers) replaces an item of the first version that was false. The proof is mine, from the first version of this review. It is written up correctly, but I cannot be its independent reader.

## The places I was asked to look at

- **The space of pairs.** Right. `X` is Borel in `2^(G') × 2^(G')`: for each `g`, "`g ∉ C` or `g^(-1)C = H`" is a closed condition. `γ(H,C) = (H,γC)` is a homeomorphism, and `γC` is again a left coset of `H`.
- **Actions that are not free, and the metric.** Right. Theorem C is stated and proved for all Borel actions, with `d(x,y) = min{|γ| : γx = y}`. On `G/H` this is the quotient of `ℓ(gg'^(-1))`, also for `H` that is not normal. It is the metric of Finn-Sell and Wu.
- **Uniform bounds.** Right. `R'` belongs to the whole space `X`. The passage from `G'` to `G` is right: every step of an `r`-path is given by an element of `B(r) ⊂ G'`, the orbit of `gH` is `G'/(G' ∩ gHg^(-1))`, and no measurability is needed when the sets are carried over.
- **Gluing.** Right. Every piece that is visited by a path with a change of pieces is within `r` of another piece, so it is in `Z`, and `Z` is finite.
- **Lower bound for families that are neither nested nor normal.** Right. In Lemma 2 the element `γ_(j+1)^(-1) t` has length at most `R + (r + R)`, a conjugate of it is in `H`, and the choice of `H` excludes this for all conjugates at once.
- **The condition on the family.** Semi-conjugacy-separating, as defined on the page, is what the proof uses. The page now also defines "separating" and shows by `Z^2` that a trivial intersection is not enough.
- **The condition on torsion.** The upper bound as proved needs slow torsion, because Theorem C does. The lower bound does not. The page says both.
- **Slow torsion for the examples.** Right. In a finitely generated subgroup of `F wr Q` the elements of length at most `n` in the sum of copies of `F` generate a group whose order is at most double exponential in `n`.

## Theorem 3

The sequence has to be semi-conjugacy-separating; for arbitrary decreasing sequences of subgroups of finite index the statement is false. *Example:* `G = Z^2 ⋊ <t>`, `t(a,b) = (a+b, b)`, `H_i = p^i Z^2 ⋊ <t>`. The inverse limit is `Z_p^2`. In every open cover the set that contains 0 contains some `p^i Z_p^2`, which is invariant under `t`, and the points `t^k (0, p^i) = (k p^i, p^i)` are all different. So the dimension is infinite, while the box space has dimension at most 3. With the condition the action is free, and the proof on the page applies.

## Relation to print

The section "What is in print" is fair: the bound for box spaces was stated by Finn-Sell and Wu in 2015, with a gap, and the page says so in its status. I checked these passages at the source: Finn-Sell and Wu, Theorems A to C, Lemma 4.1, Questions 1.1 to 1.3; Pilgrim, versions 2, 3 and 6; Amini, Theorem 37 and Corollary 38; Delabie and Tointon; Szabó, Wu and Zacharias, Theorem B.

## Suggestions

1. *Amini.* Say on the page how the proof there relates to this one: the bound is also stated in Amini, Theorem 37; the proof here uses neither Lemma 34 there nor Lemma 4.1(5) of Finn-Sell and Wu; on the latter see the remarks of Pilgrim.
2. *Pilgrim, version 3:* the bound there is for sequences of *normal* subgroups (Theorem 7.4). Version 2 says only "sequence".

## Not checked

The proofs of the quoted theorems, except those named above. My own searches (four web searches and one query to arXiv) found no later repair. This is weak evidence.
