---
rg: 2
id: contractible-cones-bound-the-filling-of-cycles
kind: claim
title: If all asymptotic cones of a group are contractible, its Dehn functions for cycles of every dimension are at most polynomial, because good fillings of spheres give good fillings of cycles
artifacts: []
distinct_from:
  groups-in-which-every-finite-set-has-a-centre: there contractible cones are a consequence of centres; here they are the assumption, and the conclusion is about the volume of fillings of cycles.
---
There are two kinds of higher Dehn functions of a group. Riley fills a k-sphere by a (k+1)-ball and measures the sphere by its volume n and its diameter ℓ. Ji and Ramsey fill a k-cycle by a (k+1)-chain and measure the cycle by its volume only. (Definitions: at the start of the proof.)

**Theorem.** Let N >= 1 and let Γ be a group of type F_(N+1). Suppose that for 1 <= k <= N every k-sphere of volume at most n and diameter at most ℓ has a filling whose volume and diameter are both at most P(n, ℓ), with a polynomial P. Then for 1 <= k <= N the Dehn function of Γ for k-cycles is at most polynomial.

**Corollary.** If all asymptotic cones of a finitely generated group are N-connected, then for 1 <= k <= N its Dehn function for k-cycles is at most polynomial. If they are contractible, this holds for every k >= 1.

*Proof of the corollary.* Use Theorem D of T. R. Riley, *Higher connectedness of asymptotic cones* (Topology 42, 2003), for each k <= N. It says that such a group is of type F_(k+1), and that every k-sphere has a filling with volume at most a n ℓ^α and diameter at most b ℓ; both bounds "are always realisable simultaneously".

**The question.** A. Engel (*Banach strong Novikov conjecture for polynomially contractible groups*, [arXiv:1702.02269](https://arxiv.org/abs/1702.02269), version 3) proves his theorem under a polynomial bound of either kind. After Example 3.2 he writes that it is not clear whether contractible asymptotic cones imply polynomial bounds of the second kind. By the corollary they do.

**The idea.** Take a cycle and a point p near it. Join every vertex of the cycle to p by a path. Over each edge one gets a closed path; fill it by a disc. Over each triangle one gets a sphere made of the triangle, three discs and the point p; fill it by a ball, and so on. Each sphere that appears is small in volume and in diameter, because the previous fillings are. The last fillings, taken together, fill the cycle.

## What was known

- For k >= 3 the filling functions of k-spheres and k-cycles in one variable are equivalent, and for k = 2 cycles can be harder (see Section 1 of Abrams, Brady, Dani and Young, arXiv 1205.0308, and Young, arXiv 0805.0584). The spheres that come from cycles in this way have no bound on their diameter, and Riley's theorem needs one.
- For nilpotent groups G. Pallier (arXiv 2603.25890, March 2026) proves polynomial bounds for cycles. In a footnote he sketches how to get them for k >= 3 from Riley's results, and he writes that for k = 2 the references give no complete proof. (Read in excerpts.)
- We found no general statement. Not every paper that cites Engel was looked at.

## Open

Engel's Question 1 asks whether the two kinds of polynomial bounds are equivalent for groups of type F_∞. The theorem is one direction, under the assumption that volume and diameter are bounded for the *same* filling. For cycles of dimension 1 and 2 the volume bounds alone are enough, since a disc diagram of area A with boundary length n has diameter at most KA + n. The AI reader of the proof has a sketch that this is so in every dimension; it has not been checked.

For the other direction the volumes make no trouble in dimensions k >= 2: there a sphere is as easy to fill by a ball as by a chain. In dimension 1 this fails: Abrams, Brady, Dani and Young (Theorem 1.1) have a finitely presented group in which 1-cycles of length n bound chains of size about n^5, while some loops need discs of exponential area. By an argument of the same reader, not in that paper, their groups are not of type FP_3, so they do not decide the question.
