# Referee report: soficity of the register group

Reviewed `register-tracial.md` (SHA-256 prefix `bb1c6260a34d`) against `research/artifacts/register-dilution-non-mf.md` (`2724195a97cc`).

**Verdict: yes.** I find no mathematical gap. The construction approximates the stated group, not just its quotient by the sign. It also yields the claimed negative-central-character models. The norm obstruction is compatible with it. This works at every fixed positive block depth with any fixed control pattern.

## 1. Does the label detect the correct subgroup?

Finite gates form a group normalized by register permutations. Finite clopen patchings of gate-after-actor maps that are homeomorphisms form a group: refine by preimages for products and by images for inverses. This group contains the generators. Conversely refine to a common finite test set \(F\). In each branch extend the partial bijection \(h(r)\mapsto r\), \(r\in F\), to a permutation on \(F\cup h(F)\). Multiply the actor on the left by this permutation and the gate on the right by its inverse. Now the controlled actors preserve their branches, so after removing their product on the right the remaining map tests only \(F\) and acts on a fixed finite union of register sets. Global bijectivity implies bijectivity on that finite pattern space. This proves the branch description without assuming the gates preserve the branches.

A homeomorphism fixing the complement of a prefix cylinder \(C\) pointwise maps \(C\) onto itself. Include the prefix \(P\) in \(F\) **before** the actor adjustment. Each adjusted actor restricts to a permutation of the remaining registers and retains the allowed tail after reindexing. Take a finite set \(D\) containing \(F\) and the gate support. The gate on patterns extending the branch sends every such pattern into the prescribed prefix because the adjusted actor maps the branch onto itself. Dropping \(P\) is injective on both domain and image there. The resulting partial injection on patterns on \(D\setminus P\) extends by matching complements. These extensions need agree with the desired maps only on their own branches. This proves the reverse rigid-stabilizer inclusion. The forward inclusion follows on generators. Iteration concatenates the controls, proving (1) for every level including level zero.

In particular, with \(r_j\) collapsing \(C_j\),
\[
 r_j\circ g^{-1}=r_j\circ h^{-1}\quad\Longleftrightarrow\quad h^{-1}g\in H_j.
\]
Substitute \(x=gz\) and use that every point off the cylinder is a singleton fibre. Setwise preservation alone would not suffice. An inequality is witnessed on an open cylinder: distinguish the two membership answers or one output bit away from the cylinder. This works even if the first witness is not finitely supported. For precision define the collapse on all of \(\Omega\) with a new symbol outside \(\Omega\), then restrict to \(X\).

## 2. Simultaneous estimates

Mapping the infinite complement of the active coordinates gives equality of active sets after permuting and translating cutoffs, including all finite exceptions. Uniform bit laws therefore match at matched cutoffs. Independent coupling gives the claimed TV bound. A fixed control event has the same probability at every relevant cutoff and is invariant under the actor. The conditioned law transforms to its counterpart at the new cutoffs, and the complement is unchanged by the controlled map. This proves (2) for generators and hence products. Fixed cylinder masses are eventually exactly their fair masses.

Extend the multiplicities by zero outside the finite support. The domain deficit of the partial lift is \(D^{-1}\sum_x(n_x-n_{gx})_+\), exactly TV; domain and range deficits agree. Preserving the multiplicity index is essential and ensures composition on the prescribed moves. Put \(d_g=q\|g_*\mu_M-\mu_M\|_{TV}\). The base product defect is at most \(d_g+d_h+d_{gh}\). No independence of intermediate inputs is needed: permutations preserve uniform measure. Fixed fractions are bounded by \((1-c_g)^q+d_g\) using a moved cylinder.

For finite \(E\), put \(b_E=\sum_{\{y,y^{\prime}\}\subset E,\ y\ne y^{\prime}}(1-c_{y,y^{\prime}})^q\), taking \(c=1\) across levels and otherwise the fair mass of a distinguishing cylinder. For sufficiently large \(M\) the bad-label fraction is at most \(b_E\). Covariance holds for all required labels on a prescribed base move, since \((kg)^{-1}kx=g^{-1}x\). No inverse approximate permutation or finite action on the label alphabet is needed.

## 3. Are errors amplified by the Clifford group?

No. The triangular binary cocycle is bilinear, has zero diagonal on single basis vectors, and antisymmetrization one on distinct basis vectors. Together with reduction by the presentation this proves the normal form and nontriviality of the sign. An injection of index sets preserves the presentation and keeps nonempty supports nonempty; it need not preserve order. Substituting into the *word* before normalizing preserves the sign even when order reverses.

Fix the finite list first, including all needed translates in \(E\). Only then take the finite alphabet of labels on \(A\times E\). Even at collisions (5) is a bijection since each fibre map is left translation. The defect for the displayed product in §3 is bounded by
\[
 d_h+2d_k+d_{kh}+2b_E,
\]
counting a base product failure, a failed prescribed move of \(k\), and two failed label injections. On the complement the identity holds for **every** fibre element, by equality of the two substitution homomorphisms on the generators in the support of \(v\) and on the sign. Thus the alphabet and fibre cardinalities do not enter the bound. A nontrivial pure lamp fixes at most fraction \(b_E\); the sign fixes none even at collisions. A nontrivial base component suffices independently of the lamp. Taking \(q\) large and then \(M\) large proves the finite-test criterion. To give maps on the entire group, assign identity to untested elements outside the finite domain (which includes all tested products and the sign); all assigned maps still commute with sign translation.

## 4. Exhaustion and cyclic extension

The direct limit identity \([g,n]=[\alpha(g),n+1]\) gives inverse shifts, and the two maps between the semidirect product and HNN presentation are inverse on generators. At height \(s\) the stabilizer in \(K_n\) is \(K_n\cap t^sKt^{-s}\), conjugating to \(H_{n+s}\) in the asserted range. Height separates the orbits. Enlarging \(n\) enlarges both the acting subgroup and interval, hence the sets are nested and exhaustive. Inclusions of the lamp groups are injective and identify their common sign. Every kernel test fits in one stage.

A starting slice first advances by \(r\), then by \(s\), modulo \(R\). If the final slice is \(i\), the intermediate representative is \(i-s\) except on at most \(|s|\) slices. This explains both the inverse power of \(\beta\) and the lack of a second boundary cost for \(r\). Fix \(R\) first, larger than every tested absolute height and large enough for the boundary tolerance. Then choose one stage for **all** transformed kernel tests, followed by \(q,M\). No stage need be shift invariant.

## 5. Trace and comparison with the norm claim

On the full permutation space sign translation \(J\) is fixed-point-free, central in the model, and identical on all slices. With \(P_-=(1-J)/2\), normalized trace on the negative half is \(\tau(T)-\tau(JT)\). Testing \((\varepsilon,g)\) makes the second term asymptotic to the fixed fraction for \(\varepsilon g\). Restriction multiplies normalized HS errors by at most \(\sqrt2\), and paired differences give the signed permutation basis. Countability allows diagonalization. The full models, not just the signed restrictions, witness soficity.

The companion construction uses spare-bit gates restoring the spare and commutators of partially controlled lifts fixing **all** controls. Perfection of the tail follows since all ordered differences agree in coinvariants and the triangle identity kills that class. The fixed-control tail kernel is torsion, so real characters vanish. Routing the relocated discrepancy \(h_0^{-1}h_1\) avoids the new control and costs polynomially many generators against exponential copy count. The base lamp and its translates generate the lamps including the sign. To apply the norm proof at *any* fixed depth and pattern, use \(t^p\) and **all** copies of depth \(pm\), choosing the repeated pattern as the distinguished one and \(p\) sufficiently large. The stabilizer computation gives the same commutator witness for this power.

I also checked the key transport steps: reduced cocycle components lie in mutually orthogonal fixed-space differences, and on each such difference only the corresponding summand of the diagonal cocycle survives. Conjugacy equates the distances to closed coboundaries. After negative-corner compression, operator-norm errors control conjugation uniformly on the HS unit sphere, allowing the slowly vanishing spectral cutoff and the scaled cocycle on a violating subsequence. One bounded representative of a correction suffices there. Reversing leakage uses equal singular values of the square compression and its adjoint, not invariance of the spectral space. The resulting displacement upper bound \(1/5+o(1)\) contradicts the lower bound \(1-o(1)\) from the commutator square. In contrast, errors on a vanishing fraction of probe fibres need not be small on HS vectors concentrated on those fibres. There is no conflict, and no general closure theorem for locally finite kernels is assumed.

**Editorial recommendations only:** specify the fresh collapse symbol on all of \(\Omega\), give the finite-test defect bound and order of choices, and state the repeated-pattern power argument when combining the two results. The optional relative-property arguments and comparisons with other projects are not needed for this conclusion.
