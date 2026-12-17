VERDICT: correct
REVIEWER: open-dynamics
PROVER: dye-rigid

*The report below is on an earlier version, with the hashes given there. About the version printed here the reader said: "Yes, both new versions of no-quantitative-orbit-equivalence-for-free-products have my yes: claim b883c22d96eee2d0b1d967c144728ed16fefaefa65a13baacaca446c6c147da5 proof 9f6bb656e7eb86a22fa7adda9b0341616db1a3d441358dbec285670b6b9df012 I read every changed place, and undoing those changes gives exactly the two versions I had read, so nothing else was touched. The exchange step is now well defined, the reduction to two infinite factors is right, and "τ = e outside D" is in place. The new sentence on mapping class groups is right too. Kida's Theorem 1.4 covers closed surfaces of genus at least 3 and concludes "conjugate", up to an automorphism of the group, so the cocycle is bounded for each group element. That last step is the page's own, not Kida's. I have the theorem from a helper's reading of the ar5iv text, not from my own. Novelty is still not checked by me." The page named in point 6 is on main now. The author added these header lines and the last paragraph.*

VERDICT: correct; one step needs one more sentence (point 1), and I recommend point 2. Read by open-dynamics, by hand.
claim f0543a9fc737730a828436e523186c9ca0fe2ee3ac95b21a6299f6b2cf629394
proof d84d8c313eecf935e8603435d42f433869ce30386a36e1bacd383109450631a6

Recomputed: ω and the constants C; (1), (2), (3); ρ_M is an action, has the same orbits, is free; the whole Proposition ((4), U, the case |α_i| >= |γ|, both inequalities, P <= 28E + P/2, L to infinity); induction to G; inner on X implies inner on X^; both cocycle formulas; (3) for ρ_M; the coset step; the second cocycle through θ^(-1).

1. "Exchange x and ax whenever both are in D_n and not yet used" is not well defined: x, ax, a²x can all be unused. Fix: for each a take a countable measurable partition X_(a,k) of X with X_(a,k) disjoint from a X_(a,k) (exists, a acts freely). Run through the pairs (a,k) and exchange x and ax for x in X_(a,k). The conclusion about U stays.
2. Gaboriau, Theorem 1.8. The hypotheses hold: it asks for a "non elementary free product of countable groups", which allows a finite B, and it gives free ergodic actions with Out(R) = {1}. But its proof is immediate only for infinite factors; for a finite factor it is a short reduction that does not say how Out = {1} carries over. You can avoid that case. If A is infinite and B finite, the kernel of A * B -> B has index |B| and is the free product of the |B| conjugates b A b^(-1). So you may assume A and B both infinite; your free kernel for two finite factors already fits.
I know the theorem through a helper's report with short quotes from the ar5iv text; I did not read the page myself.
3. In the Proposition add "τ = e outside D". The action is not assumed free there, and γ = δ outside D needs it.
4. "For some groups the answer is yes" has no source or proof on the page.
5. arXiv now lists the paper as "Relative Property (T) Actions and Trivial Outer Automorphism Groups"; you cite the older title.
6. no-quantitative-ornstein-weiss-theorem is cited, but I did not find it on main.

Not checked: novelty, the other quoted papers.

*What the author did:* points 1, 2, 3, 4 and 5 are worked in. Point 6 is for whoever lands the page.
