# Paired expensive plateau: no discarded factors and first noncentral gap

Use the indexed marks and notation of `equal-profile-audit.md`, 160000n ≤ r and 4r+1 ≤ KU, with the transfer inputs there. Every simple ring factor in every model sees only legal n-words, even without a size bound. This is specific to the hierarchy. No general periodic cylinder bound needed.

## Transfer a chain of bases

At each stage (including earlier cheap ones) write L,U,P,N as in the paired notes. Use the following clopen base indicators at zero:

* E_L is the sum of the six expanded level tile cylinders of length L. E_1=1.
* E_U is the sum for just A and C, thus marks chunk starts.
* E_P is the product of the A tile cylinder at zero and its translate testing position U, thus marks packet starts.
* E_N also has the alternative spelling as the single cylinder of three expanded zero packets, length 3P.

Indeed inductively each expanded tile recognizes its start (trivial at L=1). Then the A,A test fixes packet starts, and the triple occurs only at the parent start since terminal j is nonzero. Each full tile of length N begins with this triple, so recognizes its start. Such a tile is good: a period <N/4 repeats its initial triple internally, impossible. The triple itself is good: a period <3P/4 repeats the initial (U+L)-letter A,A test inside it at an offset <P, impossible. Thus all the above descriptions use literal roots via `shadow-quantitative.md`. Transfer the triple description of E_N and its six-tile description as equal.

For successive bases D,H in L,U,P,N transfer

    E_D = sum_{j=0}^{H/D−1} E_H(jD),     f(t)=u^(−t) f u^t.

Among the indicated aligned trials exactly one hits if at a D-cut, none otherwise. For a root spelling of length a for E_H, the sum costs ≤ (H/D)a +24H by telescoping the translating diagonal words (use a fixed word to the power jD and its inverse). E_L costs ≤480000L, E_U ≤160000L, E_P ≤320000L+48U by one bracket, the alternative E_N ≤240000P. Thus all previous-stage identities, including comparison of the two E_N spellings, individually cost <800000N ≤800000L_current. At the current stage only L to U is needed, cost ≤480000L+160024U. All tests fit r; good words here have lengths ≤2n_current. The same diagonal actions and root injection transfer these as ring identities. Consequently E_U is nonzero in EVERY simple factor by descending contradiction to E_1=1. Also transfer E_U E_U(t)=0 for 0<t<U by a bracket costing ≤640000L+48U.

## Force the clock

On each factor single Euler tour there is now a marker (expanded A or C tile), and no two markers at distance strictly between 0 and U, since all windows involved are shorter than 2n and the projection identities hold. Every 4U-window starting at a marker is good: a period <U would repeat the marker. Hence it is legal by good-word transfer. It contains the next marker at distance U and decodes four actual chunks. Iterating around the cycle yields exactly the U-grid of markers and locally legal four-chunk strings. Some C occurs since there are at most two consecutive A chunks. On the expensive stage no C chunk repeats within the next two chunks (its bit index is unique in each corridor). Thus the tour cannot have any period d<n/2<3U: it would preserve the grid, so d=U or 2U, impossible at that C. If every 2n-window were bad their periodic continuations would agree by overlap and give just such a period. Hence every factor is retained. First-break now gives exact n-legality. In fact forbidden n-word products vanish in C itself by idempotence and nilpotence of the radical.

## Classification below the gap

Put m=3P, z=gcd(m,q−1), F=|PSL_m(k)| and h=1 for S, z for G. Minimum hF^K. Below q^(cP²) times this for any fixed 0<c<9, eventually the models are exactly:

* K individually weighted packets, arbitrary λ_w in k^×;
* target SL_m(k)^K/H, H any subgroup of the scalar centers μ_z^K containing Δμ_z for S, meeting it trivially for G. Order F^K z^K/|H|.

Every factor has dimension aP with sum a≥K. The PSL formula gives an extra factor ≥q^(9P²−O_q(1)) for an extra P-factor or a proper field extension, and ≥q^(18P²−O_q(1)) for a merger (compare each merger to a separate base factors; errors O_q(a) absorbed by a(a−1)). The remaining ring quotient is M_P(k)^K. For c<1, already J≠0 gives a simple bimodule of dimension P² in the last nonzero radical power, hence |Rad Q|≥q^(P²) by one root. For the improved bound see below. With J=0, `radical-audit.md` gives the indicated central quotient, and `plateau-rigidity-audit.md` gives weighted parameters. Z(G)=μ_z follows by evaluating fixed scalar words in arbitrarily late packet models (determinant one forces z), with reverse inclusion by the earlier clock. Thus diagonal conditions are necessary and sufficient by the common-ratio argument. Marks generate the full SL product before quotient by isolated phase-zero lines and ring generation. Marked equivalence fixes each λ_w by ring polynomial tests, and thereafter fixes H by the kernel of evaluation of the same labelled words into the common SL product. No shuffling. Since K log z=o(P²), the entire list eventually fits any such positive c.

## Sharp first multiplier outside the list

Write δ=1 if char k divides m and 0 otherwise. The first outside multiplier over the minimum is

    min( q^(m²−1−δ), F if q>2 else +∞, |PSL_m(q²)|/F ).

For q>2 an extra packet of the same label with distinct weight costs F. The two copies are separated by corner shift polynomial and scalar interpolation, so marks generate the product; keep one SL for G. If q=2 an additional base-field P-factor alone is impossible: a P-factor has only one packet, forced wrap 1, so a duplicate contradicts ring surjectivity onto the product. A degree-two extension costs |PSL_m(q²)|/F. It is realized by changing one wrap to a generator of k₂^× in a degree-two extension, giving the whole extension corner by powers, keeping another SL over k for G. The projective ratio argument still works: all coefficient arrays are over k after transport cancellation, so ratios descend to k. For G the fixed scalar center charge h still applies to all lower bounds. Higher degrees or mergers cost more by the order formula. Do not discard the degree-two candidate by assuming gcd(m,q²−1)≤z²; this need not hold.

For the radical bound in the tight case choose a simple bimodule I in the last nonzero radical power. It is a copy of M_P(k) with left and right actions through two designated factors, possibly equal (the enveloping algebra is a product of full matrix algebras). In EL₃(C) the additive congruence 1+M₃(I) meets the elementary group in a subgroup containing all off-block scalar units with arbitrary coefficients and their conjugates under the reduced SL_m factors. Thus it contains the full m-by-m additive space for distinct factors by independent row and column operations, and at least sl_m for equal factors by conjugation and subtraction (off-diagonals and diagonal differences). Lift this intersection to St₃(C); its image lies in Rad Q. Mod out also by fixed surviving central source scalars for G. The kernel of this last map from St projects into EL₃(C) as a normal subgroup whose intersection with 1+M₃(I) contains no nonzero off-block elementary unit: otherwise its root would be central in Q by centrality of the Steinberg kernel, contradicting a spare-index bracket and root injection. For distinct factors any nonzero invariant additive subgroup contains such a unit by consecutive left and right transvection differences. For equal factors any nonscalar matrix A generates one under additive conjugation differences: in a determinant-one basis take Ae₁=e₂ (choose e₁ not an eigenvector and adjust an unused basis vector). Conjugating by 1+e₁₃ and subtracting gives a matrix supported on row 1 plus −e₂₃. Choose a nonzero vector v in span(e₄,e₅) annihilated by that first row. Conjugating this difference by 1+v e₂ᵀ and subtracting gives −v e₃ᵀ, carried to −e₄₃ by a determinant-one change on span(e₄,e₅). Permute to an off-block position. Hence at most scalars are lost, of dimension δ within sl_m. This proves the multiplier ≥q^(m²−1−δ) independently of h.

Attain it by replacing one wrap by 1+ε over k[ε]/ε², using SL_m over this ring modulo its full scalar center, and keeping a different SL over k for G. Corner generation gives the full dual-number algebra, and elementary matrices generate SL over a local ring by elimination. Reduction has kernel 1+ε sl_m, with q^δ scalar elements in that kernel and all base scalar elements lifting. The same local evaluation works over this ring (invertible transports); injectivity already follows after reduction. This is genuinely outside the central list as the reduced projective product has noncentral solvable kernel, e.g. conjugate an infinitesimal off-diagonal shear by a composable ordinary shear.
