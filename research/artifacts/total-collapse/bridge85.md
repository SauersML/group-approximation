# Which information survives amplification?

The transfer in `cross84` needs nonexistence of **all** detecting matrix models. The three new tests here clarify three different traps when trying to prove that nonexistence. None proves it. All statements on complex invariant subspaces below concern forward invariance, not reducing projections.

## A sharper simultaneous denominator

In the notation of `anthropic85`, take any nonempty selection of levels $0<r_i<d$ of the same Jordan flag. For a fixed multiplicity $k$, arbitrarily small bounded perturbations of arbitrarily many identical complex blocks admit a simultaneous exact invariant flag of the right dimensions converging in normalized Hilbert–Schmidt metric to those cuts **if and only if**

$$d/\gcd(d,r_1,\ldots,r_j)\quad\text{divides }k.$$

Necessity is the suffix estimate applied to each level, with one and the same sequence of weak connectors. For sufficiency take $g=\gcd(d,r_1,\dots,r_j)$ and $q=d/g$ in the companion construction. Order the $q$ factors once. At level $r_i$ take the range of the first $(d-r_i)/g$ factors. The products commute so the ranges nest, have the precise ranks by polynomial division, and each displacement is $O(\delta^{1/q})$ by the same two complementary-product estimates. Repeat the flag on $k/q$ summands; constants do not grow with $k$. The graph proof also preserves each common repeated exact symmetry. The statement is sharp in copy count, not an optimal exponent assertion.

There is even a **uniform approximate recovery of the entire flag at every growing multiplicity**. Write $k=ad+b$, $0\le b<d$, use the construction in batches of $d$ copies on the first $ad$ copies and an arbitrary invariant Schur flag on each of the last $b$ copies, taking the ranks prescribed by the old flag. The maximum of the squared cut displacements is at most

$$C(d,t,M)^2\delta^{2/d}+b/k.$$

Every cut is exactly invariant; only its location is approximate. The unmatched copies need not preserve additional symmetries. For even $d$ and odd $k$ the weak connector at the middle cut forces at least $1/(2k)$ squared distance when the number of slots is a multiple of $d$, even if the connector is arbitrarily weak. Thus the uniform squared-error remainder cannot be replaced by $o(1/k)$ for unrestricted multiplicities. This rules out using coprime multiplicities alone to secure a fixed normalized tracial discrepancy.

## Contrasting mechanisms

* `entropy85` gives a test whose orbital packing penalty survives **every** common amplification. But even with zero normalized packing rate the allowed set can contain genuine regular approximations. The distributional inspiration here is [OpenAI, finite free entropy separation, introduction and section 6](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-finite-entropy-separation-of-microstates-and-nonmicrostates-free-entropy-September-25-2026/paper.pdf): a common approximately preserved block structure may be exponentially unlikely under independent matrices. A small-volume conclusion cannot substitute for emptiness. The direct proof in `entropy85` requires no free entropy theorem.
* `leavitt85` shows why replacing a finite-field defect by a short group word that copies it everywhere is hard: even after changing every frame, substitution cost grows at least as fast as the number of sheets. [OpenAI's direct-finiteness manuscript, section 2](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-Torsion-Free-Group-Algebra-That-Is-Not-Directly-Finite-October-4-2026/direct-finiteness.pdf) arranges cancellation specifically modulo two. The same coefficient sums need not cancel over the complex numbers. Indeed a one-sided inverse with a nonzero kernel in the complex group algebra is impossible already in the regular finite von Neumann algebra: a bounded right inverse implies surjectivity, and the polar partial isometry then has full final projection and hence full initial projection by faithfulness and traciality. We use no result from the manuscript as a group witness.

The missing step is still a group relation forcing a **uniform** tracial separation of the mark from every sufficiently good matrix model, not just typical ones or exact lifts without auxiliary copies. No property (T) is used in these tests. The independent review in `check85` covers the three underlying lemmas, not the present synthesis.
