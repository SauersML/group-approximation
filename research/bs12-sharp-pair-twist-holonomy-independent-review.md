---
rg: 2
id: bs12-sharp-pair-twist-holonomy-independent-review
kind: claim
title: The written proof of the twist-holonomy inequality for the sharp BS(1,2) test pair is correct
---

**OPEN.** The proof is written out in `bs12-sharp-pair-twist-holonomy-proof`. Nobody other than its author has
checked it, and no review is planned: this line of work is closed. The page exists so that
`bs12-sharp-pair-twist-coherent-corrections-are-bounded-below` does not count as established without a review.

A review would check three things.

- Steps 1 to 3: a twist `u` for `C` commutes with `C^L`, so `C^L` has equal diagonal entries at `f_0` and at
  `u f_0`, and the comparison with `A_s^L` costs at most `2L ||C - A_s|| + 2 kappa(u)`.
- Step 4: the bound `kappa(u) <= 2||R - 1||` for `Z = R h(V) D h(V)^* R^*`.
- Step 5 is a computation for `N` in `{9, 27, 81, 243, 729}`, not a proof. A reviewer has to say whether the
  statement about the constant 3/2 should be limited to these `N`.

If the review finds the proof correct, it goes into `research-reviews/bs12-sharp-pair-twist-holonomy-proof.md`, and
the route no longer needs this page.
