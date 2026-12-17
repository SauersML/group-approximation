# How cert_window.h bounds J(u) from below
Written by an AI agent on 17 December 2026, by hand. NOT YET READ by anybody else. J, the holes, the visible rings and l are defined in
what-the-run-has-to-show.md, section 1, with l constant on time cells.

## 1. Only the masses at the visible rings are needed
From every arrangement a card alone is a simple random walk, and H is harmonic. So E[H(X_tau); E] = E[H(X_t); E] for each event E known at
time t. Let l0, l1, l2 be the values of l without a visible ring, after the first, after the second. Then
   J d/(uD) = A(l0) - B(l0)/D  + sum over (cell i, type k) of  (A(l1)-A(l0)) M^p - (B(l1)-B(l0)) M^c
                               + sum over (i, k, second link e) of  (A(l2)-A(l1)) N^p - (B(l2)-B(l1)) N^c.
M^s = mean of H(card from s) just after the first visible ring, on "it comes in cell i at a link of type k". N^s the same at the second one.
l is constant on each of these events. So lower and upper bounds for M and N are enough, each coefficient takes the one its sign asks for.

## 2. Before the first visible ring (phase A)
Types of the 2D outer links of the pair p,c: k = 0 the parent of p (1 link), 1 the other children of p (D-1), 2 the children of c (D).
State: n_k = number of links of type k that have rung; place of the card: P, C, or O_k = it went out through a link of type k.
* **Fresh link:** the content at its other end comes from the branch behind it. This branch has had no contact with the pair, so the content is
  blocked with chance exactly 1-u, whatever else happened. Visible with 1-u, invisible with u. Exact.
* **Used link** (all its rings so far invisible): each time a free content was put at its other end w. It is still there if no other link of w has
  rung. So the ring is visible with chance at most vis(t) = (1-u)(1-e^{-Dt/d}). This holds given the card's path, if the card is not behind
  this link.
* **Card in O_k:** let x be its H-mass. If no other link of w has rung, it is at w. H at w is Hw. The mean of H grows at most at rate
  g = (D-1)/(dD) for k = 0, and does not grow for k = 1, 2 (section 4). So the part of x at w is at least ret x, ret = e^{-(D/d+g_k)t}; and the part
  of x with "moved" is at most (1-ret)x.
* **Lower system:** a used ring is kept with weight 1-vis if the card is elsewhere; the card comes back with ret; everything else is dropped.
* **Upper system:** a used ring counts as invisible with weight 1. A card in O_k stays with weight 1 AND comes back with weight 1.
  For M a used ring is visible with weight vis; for the card's own link with (1-u)(1-ret).
* **Why "at most vis" is independent of the past:** an invisible ring exchanges two free contents, so the pattern free/blocked in a branch does not
  notice it. Trace the contents back along the rings. What was observed says that certain places were free at time 0, each other place is
  blocked with chance 1-u, independently. So w can be blocked only if another link of w has rung since the last ring of the hole link, and then
  with chance at most 1-u. This also holds if the card was in this branch before and has come back.
* **"Moved" means: since the CARD went out,** not since the last ring of the link. Without the hole link the H-mass of a card that went out at time s
  with mass m is at most m e^{g(t-s)}, and exactly m e^{-D(t-s)/d} of it has not moved. Rings of the hole link only take mass away. At
  every ring of its own link the lower system takes the whole mass x of the card out and lets only ret x return; so this is a lower bound.
* More than 3 used links: only in the upper system, one class, every weight 1.
The exchange of p and c, and every factor by which a ring changes H, are exact.

## 3. After the first visible ring (phase B)
One hole has moved. The holes h1, h2 are not neighbours; between them lies one place, mid, where the blocker now sits. Its links to the holes are
the two OLD links. All 2d hole links ring at total rate 2.
* **Clean** (no invisible ring at all so far): the card is in h1 or h2, exact. A second visible ring at a fresh link: weight exactly 1-u. At an
  old link: mid still holds the blocker or, after one of its d-2 other links has rung, a fresh content or the blocker again; so the weight is
  between 1 - u(1-e^{-(d-2)t/d}) and 1. For given e the integrand is (this weight) x (bracket), and the bracket is linear in a(s) = (1+e^{-2s/d})/2.
  If it is positive at both ends of the cell it is positive in between, and the lower weight is right for both cards; if it is negative at both ends,
  the upper weight is; otherwise p and c get separate lower and upper bounds.
* **Not clean:** every history with an invisible ring before the second visible one. Only the loss is counted:
  (B(l2)-B(l1))_+ N^c + (A(l1)-A(l2))_+ N^p, with upper bounds for N.
  State: q = number of used hole links (0,1,2, and "3 or more" with every weight 1); place = h1, h2, or outside. Outside means one of the
  parts into which the two holes cut the tree: U1 (touches h1 from above), D1, D2 (touch h1, h2 from below), MID (touches both), W (unknown).
  A ring at a hole link is invisible with weight u (then q+1); each used link and each old link gets the extra
  weight 1-u, so 1 in all: a known free content may lie at mid, either from an invisible ring there or because the card itself is behind mid.
  So q has to count the used links that are not old only.
  A card outside always stays with these weights and also returns with weight 1: with the factor 1/D from above the hole, D from below.
* At the first visible ring the used links of a hole that has moved are no longer hole links; those of the other hole stay (this gives q).
  If the first visible ring came at a used link, all weights are 1 from then on.

## 4. Drift of H outside
For a card at y the rates to all d neighbours give mean change 0. Leave out the link to a hole h (its rings are counted separately). The rest gives
-(H(h)-H(y))/d. That is +H(y)(1-1/D)/d if h is a child of y, and -(D-1)H(y)/d if h is the parent. So the growth rate is at most g for each hole
that is a child of y: g in U1, 0 in D1 and D2, in MID g or (k = 1: both holes are children) 2g, in W 2g.

## 5. Numbers
All masses are >= 0 and solve linear systems with constant coefficients on each cell. exp(hQ) = sum over n of a Poisson weight times R^n, R >= 0.
The lower system is computed with rounding down, the upper with rounding up; every constant is widened by 10^-12 in the safe direction,
the rest of the series is added in the upper system. The program stops if the rounding modes do not work.
