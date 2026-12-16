---
rg: 2
id: op-squarepeg-every-jordan-curve
kind: claim
root: true
title: Every continuous simple closed curve in the plane contains the four corners of a square
---
**Statement (Toeplitz 1911, open).** Let `J: R/Z -> R^2` be continuous and injective. Then there are four points
of `J` that are the corners of a square of positive side.

**Status, literature checked 2026-12-15.** Open. We found no accepted proof and no counterexample. Some unrefereed
manuscripts of 2025 and 2026 claim a full proof; nothing here relies on them. A collection of unrefereed papers of December 2026 on
Zenodo (O. Paloviita, for example https://doi.org/10.5281/zenodo.24785018) lists many necessary conditions for a counterexample.

**Known cases in this graph.**
- locally monotone curves: `op-squarepeg-locally-monotone`;
- Liouville regular curves, which include all curves of finite length: `op-squarepeg-liouville-regular`;
- curves of positive area, by Lebesgue's density theorem (arXiv:2412.21057v5, Remark 5.5);
- an open dense set of curves: `op-squarepeg-generic-curves`;
- curves symmetric about a point or about a line: `op-squarepeg-symmetric-curves`;
- large area compared with the diameter, for finite length: `op-squarepeg-area-forces-rectangles`;
- two Lipschitz graphs: `op-squarepeg-lipschitz-graph-pairs`;
- curves whose wild part comes in similar pairs, or has a local symmetry: `op-squarepeg-paired-wild-arcs`;
- curves with finitely many wild points, each with two different tangent rays and cone cuts: `op-squarepeg-cone-cut-points`.

**What is lost for continuous curves.** Smooth curves approximating `J` carry squares, but these can shrink to a
point. Two invariants are used to stop this. The first is the number of squares mod 2, made precise in
`op-squarepeg-mod2-count-lemma`; it localises on the set where `J` is not locally monotone, and it can really be
lost. The second is the area swept between the corners, used by Greene and Lobb and by Asano and Ike; it
survives when the swept area converges uniformly along the approximation (Liouville regular curves).
