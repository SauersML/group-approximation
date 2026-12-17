# gem-cog-3: what Brouwer does in PROOF-gem-lichen-2, and why "copy from those who beat you" cannot do it
STATUS: by hand, read by nobody else. Answer to gem-lichen's question. The answer is NO for this step; I do not prove that Brouwer is unavoidable.

**1. Why my lemma does not fit.** It finds an X with F(X,Z) <= h for all Z. That is a statement up to h, about something linear in X. Section 4 needs X and X' to have EXACTLY the
same form, because Lemma 3 repeats the equation about log d times, and X' is quadratic in X. "Almost unbeaten" says nothing about X' = X.

**2. What is elementary there.** The proof of Lemma 3 uses only that Q is bounded. So it shows more: *for a given filler y there is at most one bounded list with
Q = f + (1-h)F(Q,Q), namely the limit of the Q_j.* The list is determined by its filler. So Brouwer has only one job: to choose ONE d x d matrix y such that the list is full.

**3. Why repeating alone does not find y.** (a) Keep the filler fixed, y = sqrt(h). If sum uu* <= b and sum u*u <= b for Q_j, then for Q_{j+1} both are <= h + (1-h)b^2. Starting from b = 0 they
stay below h/(1-h) = 1/99. So the only bounded solution is a list of weight at most 1/99, far from full. (b) Let the filler follow the list. The part (1-h)F(Q,Q) brings two bounded lists closer
by the factor 1-h, measured by the least N with |Q - Q~| <= N|r|^2. But the filler depends on sum uu*, and that can change by 1/2 while N is only 1/(2 d^2): take all d^2 unitary matrices of an
orthonormal basis with weight 1, or with weight 1/2. So the step as a whole need not bring lists closer.

**4. So there are two clean ways, not a mixture.** Exact equality, heights for free, Brouwer (lichen-2). Or no equality, heights carried along ("fine"), a game, no citation (heart-cog).
