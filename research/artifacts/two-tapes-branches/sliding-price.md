# Continuous bands sharpen weak greedy comparison

This is an elementary refinement of `alien-code.md`. No group assumption. On a d-dimensional space let A,B be weak greedy flags for finite-range monotone subadditive costs h,k with h(0)=k(0)=0, and k positive off zero. Assume h(T) <= k(T)/R for subspaces of W of codimension l in the ambient space (that is, codim W = l). It suffices to test T = W intersect B(y) for y>0. Use the bad fraction b of `rank-coupled.md`, counting ties as bad. Then

$$ b(A,B)\le l/d+\mathrm e/R. $$

In fact choose a single adapted basis for the induced flags on W. Write N(x) for the number of bad basis directions of target price in [x,cx], for c>1. They are independent modulo A(<x) and lie in T = W intersect B(cx), so the weak source inequality, comparison, monotonicity and target prefix bound give

$$ x N(x)\le h(T)\le k(T)/R\le w_B(B(cx))/R. $$

Integrate after dividing by x against dx/x. Each bad direction of price b>0 contributes log c on the left; each ambient target direction contributes at most the integral of b dx/x^2 from b/c to infinity, divided by R, hence c/R. The good span in W is a strict witness upstairs. Optimize c/log c at c=e. This removes the need for a fixed dyadic grid and improves 4 to e; no optimality claim. A zero target layer may simply be charged by dimension after restricting W to a complementary subspace.

With the two sets of three simultaneous charts it follows that some cross comparison must fail if every l/d + e/R is strictly below 1/12. For negligible losses a fixed factor 33 suffices. This is a sufficient comparison for costs, not a claim that a reader of degree 33 gives such a factor. The fixed erasure tariff can plateau, and the adaptive tariff example defeats that specific greedy construction; neither provides the needed general comparison.
