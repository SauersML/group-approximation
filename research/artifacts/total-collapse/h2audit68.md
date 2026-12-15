# The multiplier survives all subsequent plateau maps

Pass conditional on the marked plateau identification of `free67-check.md` and its inputs, and the stable Laurent calculation. No inter-stage naturality of the corner construction is required. Homology is integral.

## Superperfectness

For an associative unital ring and m≥5 let T be its rank m Steinberg group, perfect by the bracket with parameter 1. In an arbitrary central extension of T choose lifts of all roots. Lifts of x_ij(a), x_kl(b) with i≠l, j≠k actually commute: express the first up to a central factor as a bracket through an index outside i,j,k,l. Each entry of that bracket commutes with the second modulo the central kernel, hence its bracket is fixed by the second. This includes same-root pairs.

For a chain of four distinct indices take consecutive lifts A,B,C and put D=[A,B], E=[B,C] (commutators ghg⁻¹h⁻¹). Then [D,C]=[A,E]. Indeed ABC=D E C B A=(A E A⁻¹) C D B A since A,C commute. Hence E[D,C]=A E A⁻¹ since D,E commute, and E commutes with [D,C] by the previous paragraph. Thus

    y_ij(a) = [lift x_ir(a), lift x_rj(1)]

is independent of r by using the chain i,r,s,j with parameters a,1,1. The chain with a,b,1 shows [lift x_ir(a),lift x_rj(b)]=y_ij(ab). Additivity follows by lifting a+a′ as a product up to a central factor and expanding the bracket: the resulting y_ij commute with both first-leg lifts. Thus the y satisfy all relations and split the extension. The splitting is unique by perfectness. Applying this to the universal central extension of T (perfect, kernel H₂(T)) proves superperfectness. This does not assert centrality of unstable K₂.

## Stages

Take a sufficiently late cofinal sequence of increasing cutoffs in paired parent plateaux of `discrete67.md`, optionally also inserting expensive packet plateaux. Use the same indexed free group F for both markings and all cutoffs. At stage i let G_i,S_i be its quotients by the respective ordinary truncated normal closures. By `free67-check.md` these are T/H_G,T/H_S for the same T at this stage, with H_G the normal closure of J and H_S=H_G L. Here J is the included Laurent kernel and L the canonical scalar lift of Δ=μ_m(k), m three times the phase count. The scalar groups stabilize: parent lengths form a divisibility chain, intervening packet lengths divide the next parent length and are divisible by the preceding one, and k* is finite. Use the earlier clock and determinant argument for identification with the actual center. The quotient G_i→S_i is the marked quotient because the maps from F use identical join roots. Its kernel is Δ by centrality and matrix detection.

For either H, five-term gives a natural isomorphism H₂(T/H)→H/[T,H]. For G this last group is J and for S it is J × L: the indicated subgroups generate modulo commutators since all conjugates then agree. Evaluation at one choice coordinate, identity on R=k[X,X⁻¹], retracts T onto St_m(R). The retraction sends H into the central subgroup J or J L there, hence kills [T,H], and is identity on the indicated generators. The two subgroups there intersect trivially by matrix projection. Centrality of J is needed only over R (also follows from central symbol generation); L acts trivially by literal diagonal conjugation as in `symbol67-review.md`. In particular [T,H_G]=[T,H_S]. The projection T/[T,H]→T/H is universal by splitting the pullback of any central extension to T and using perfectness for uniqueness.

For the scalar extension alone, five-term only yields right exactness. Injectivity on the left follows by naturality of the preceding calculations under the identity on T and H_G⊂H_S: the map on coinvariants includes J as the first summand. Consequently we have a split short exact sequence

    0 → H₂(G_i) → H₂(S_i) → Δ → 0.

Its final map is the quotient on coinvariants by naturality for T→G_i over S_i. This is a splitting of multipliers, not a splitting of G_i→S_i.

## Connecting maps

Fix a generator α of k* and fixed root-polynomial spellings of constants, including inverses, in F. Put c=[h₁₃(u),h₁₂(α)] as a literal free commutator. It is a true G relator included at all late stages. For N_i=ker(F→G_i) it gives the Hopf class c in (N_i∩[F,F])/[F,N_i]. Lift F→G_i to T by the join marks. By naturality of five-term for this lift, the Hopf class maps to the value of c in H_G/[T,H_G] (use a consistent transgression sign). The constant spellings can use only addition and spare-index products so evaluate exactly on expanded roots. By `symbol67-review.md` the value is {X,α}: exactly one edge carries X. By stable Laurent K₂ for the finite field this generates J≅k*, of order q−1, including the trivial case q=2. Under N_i⊂N_j the Hopf class goes to the very same word class. Thus H₂(G_i)→H₂(G_j) is an isomorphism; no inter-stage lift T_i→T_j has been used.

The squares of scalar extensions commute because both composites agree on F. Each λ in stabilized Δ has a fixed earlier-clock spelling w_λ in F. By short scalar evaluation in `free67-check.md`, it represents L_i(λ) in G_i at every sufficiently late stage (take the maximum over the finite set). Thus the right-hand arrows on Δ are identity. Naturality of the short exact sequences now proves that H₂(S_i)→H₂(S_j) is an isomorphism as well. This does not assume that the displayed stagewise scalar splittings are respected: a shear Δ→k* would not affect the argument. For compatible splittings choose one at the first retained stage and transport by these homology maps.

Finally the union of the increasing free kernels is the full relation kernel in each convention. Filtered colimits commute with integral group homology by the bar complexes (tuples commute with filtered colimits and filtered colimits of abelian groups are exact), or directly by Hopf’s formula. Hence each retained stage maps isomorphically on H₂ to the corresponding limit, giving H₂(G)≅k* and H₂(S)≅k* × Δ, with the natural short exact sequence split. This does not control intermediate off-plateau multipliers or require them to stabilize. The same stage-to-limit conclusion for any other sufficiently late identified plateau follows by including it in such a cofinal sequence.
