# Binary defect obstructs approximate Pauli transport in arbitrary matrix models

Partial result only. Source: OpenAI, A Torsion-Free Group Algebra That Is Not Directly Finite, 4 Oct 2026, `atg-1214/39.pdf` SHA256 7950476863f21811aaccb99ab12f24f81741e5077ca290394d029063024aaee8, Thm 1.1, Prop 2.1, §7 (`39.txt` lines 21–26, 142–223, 2127–39). I use its existence assertion, not an independently verified graph instance. Its construction uses counting, planar extraction and cone surgeries, not a Kazhdan lemma. The algebra checks directly: simultaneous right steps preserve gx gy^-1; odd degrees pair off per component except a single even root pair leaving coefficient 1; root protection gives c nonzero. Thus a finitely generated torsion-free H has sums a,b,c in F2[H], ab=1, ac=0, c nonzero. By right translation assume [1]c=1. Write A,B,C for support sets, m=|A||B|.

Take the central product of qubit Pauli groups at sites (h,i) in H×Z: involutions X,Z per site, all commuting except [X_s,Z_s]=z, a common central involution. Semidirect by H×Z acting by left translation; call this finitely generated group Γ. Here z is nontrivial by the representation on finite-support binary configurations with X flips and Z signs. This enlarged group has torsion. For N test sites F×[N], F={1}∪C∪AC.

## Finite statement

Work on q qubits with arbitrary spectator multiplicity r, q≥|F|N. Let P_v be the projective Pauli labeled by v in V=F2^{2q}, tensored with spectator identity, and ω the standard symplectic form. Tested sites are distinct qubits. Let U_g be unitaries for g in A∪B∪AB, U_1=I. Assume normalized HS distance ||U_g U_h−U_{gh}||₂ ≤.01 for g in A,h in B. Assume for g in A, t in C and i≤N the image of X_{t,i} by Ad U_g is within .01 (up to phase) of X_{gt,i}. For each g let p_g be the fraction of v for which Ad U_g(P_v) has normalized HS distance ≤.01 from some projective Pauli, phase free. Then

    min_{g∈A∪B∪AB} p_g ≤ 2^{-N/(18m+6|A|)}.                    (1)

Operator norm success satisfies the same bound. Tolerance does not shrink with N.

### Linear shadows from positive density, despite spectators

Write k=max_g log₂(1/p_g). For each g let S⊂V⊕V be all good (input,output) labels. Each good input has unique output (different labels have projective distance √2). Any two good pairs have matching commutation signs: a sign mismatch gives distance 2 between the signed products versus ≤4(.01) by telescoping. Consequently S spans an isotropic space for Ω=ω⊕ω, contained in a Lagrangian L of dimension d=2q (extend by vectors in its symplectic orthogonal until maximal). The uniform distribution on S has entropy ≥d−k bits inside L.

On Hilbert space K of all matrices with normalized HS inner product write K=⊕_x K_x where K_x=P_x⊗M_r (here P_x denotes qubit part); all summands have equal dimension. Let M=Ad U_g on K and ν(x,y) be the squared Frobenius norm of its block K_x→K_y divided by dim K. Both marginals are uniform. For each (v,w)∈S, M intertwines Ad P_v and Ad P_w to normalized HS error ≤.02 **as maps on K**: multiplication on either side by D has normalized HS norm ||D||₂, and unitary factors do not change it. These two diagonal sign actions differ on a block precisely when Ω((v,w),(x,y))=1. Thus ν-mass of disagreeing blocks ≤.0001.

Let D in L* be the span of linear forms λ with E_S (-1)^λ ≥1/2. Then dim D ≤k/(1−h₂(1/4)) ≤6k. Indeed choose a basis from those forms, extend to a basis of L*, and upper bound joint entropy by the sum of the binary entropies; h₂ is binary entropy in bits. Put R equal to the inverse image of D under t↦Ω(·,t)|_L. Kernel L; hence S⊂L⊂R, dim R≤d+6k. By averaging the sign disagreement bound over S, ν outside R is at most .0004 (each outside block disagrees for >1/4 of S). Uniform marginals imply each projection of R is all V, since a proper subspace has mass ≤1/2. We can therefore write

    (x,y)∈R iff y∈T_g x+E_g,     dim E_g≤6k

with T_g linear by choosing a linear section. For identity take T_1=I, E_1=0. The mask M° retaining precisely the R blocks has operator norm ≤1 on K: average M multiplied left and right by diagonal block signs indexed by the annihilator of R. Its normalized HS error is ≤.02.

For g∈A,h∈B, M°_g M°_h and M°_{gh} differ by ≤.08 in normalized HS (three mask errors plus .02 from the product). Both have norm ≥.96 in that metric by comparison with the respective unitaries. In particular their normalized HS inner product has real part >.9. The blocks of the first are confined to y∈T_g T_h x + E_g + T_g E_h, those of the second to y∈T_{gh} x+E_{gh}. The x with intersecting fibers form a subspace. If proper, each contraction has squared normalized HS norm on those columns ≤1/2, contradicting the inner product by Cauchy–Schwarz. Hence

    rank(T_g T_h − T_{gh}) ≤18k.

This averaging matters: good sets for different generators need not intersect after transport. Composing the partially defined maps would not work.

### Binary defect

On V write L_a=Σ_{g∈A}T_g and similarly L_b, over F2. Since ab=1, rank(I−L_a L_b)≤18mk, hence dim ker L_a≤18mk by square dimensionality. Let e_{t,i} be the X label at the site, and w_i=Σ_{t∈C} e_{t,i}. The w_i are independent. Each good pair lives in its R, so L_a w_i lies in Σ_{g∈A}E_g because ac=0 cancels the site labels. The span of all these images has dimension ≤6|A|k (not multiplied by N). Thus N≤18mk+6|A|k, proving (1).

## Passing from a hypothetical surviving mark

In a norm corona with z surviving, cut by the negative spectral projection of the rounded z; it is nonzero on a subsequence. All designated elements commute with it modulo norm nulls. Compression and polar decomposition then give unitary representatives in this corner. For an HS ultraproduct, a surviving z similarly gives a corner of positive trace and the same argument applies with normalized corner 2-norm (for contraction singular values s, (1−s)^2 ≤ 1−s²). In either case any fixed finite family of tested qubit lamps generates exact M_{2^{|F|N}} in the quotient. To see the coordinate frame, lift the first diagonal matrix unit by spectral rounding and lift each first-column matrix unit as a contraction supported on the right by this projection. Their concatenated row W has W*W asymptotic to identity on its source and WW* asymptotic to identity on the target (unnormalized HS squared errors divided by target dimension in the HS case). Thus source and target dimensions agree eventually in norm, or differ by o(target dimension) in HS by trace. In HS trim source multiplicity so the source fits and omit the o(d) surplus target; polar decomposition, extending the partial isometry across kernels, identifies the source with this adjusted target up to null error. Compress all actors to this target and polar correct as above. This gives a Pauli frame on which all fixed tests hold eventually, with spectator multiplicity unrestricted. Use one N at a time; there is no uniform lift of an infinite tensor product assumed.

Consequently no sequence in these corners can realize all actors by circuits with o(N) non-Clifford Pauli rotations among arbitrary Clifford gates and spectator-only unitaries, in **any** frame extending the lamp frame, even up to .004 normalized HS error. Each rotation forbids at most one binary linear condition on the propagated label (require commutation); at least fraction 2^{-number of rotations} pass all tests, and .004 perturbation gives ≤.008 conjugation error. This concerns the corner in an adapted frame, not arbitrary circuits before compression.

## Independent checks and boundary

* Sanity test for necessity of global transport. A cyclic shift of 2N qubits swapping two N-qubit halves yields an exact finite model of the Z/2 translation on N packets. In the partial N-qubit frame, with the other half treated as spectator, only the identity Pauli transports within .01 by orthogonality: p=4^{-N}. In the extended 2N frame p=1. Thus an individual adapted frame having exponentially small p is fully compatible with genuine exact models; (1) differs by quantifying over *all* extensions.
* In an exact full frame, a product of N single-site π/8 phase gates diag(1,exp(iπ/4)) has p=2^{-N}: only I,Z per site survive since each X or Y gives largest overlap ≤1/√2. Thus replacing the rotation count by sublinear **depth** is invalid.
* A signed scalar complex lift of the direct finiteness defect cannot work: in the regular finite von Neumann algebra a right inverse implies a left inverse (polar decomposition and faithful finite trace). Modulo two, cancellation of double terms is exact; over the complex numbers their positive integer lifts remain. The companion `atg-1214/pre13.tex`, lines 149–196 and Prop. separation, obtains an integer determinant gap via mod-two factorization, not a failure of finite trace identities. Complex matrix models have no known entry integrality constraint.
* Gap: arbitrary unitary microstates need not have large Pauli transport even when they implement every lamp test. No argument here gives a simultaneous frame with success fraction 2^{-o(N)} or excludes models with highly non-Clifford mixing. Hence (1) is not non-MF or nonhyperlinearity.
