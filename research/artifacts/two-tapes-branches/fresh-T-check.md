# Ordinary 2V — fresh check of the Kazhdan argument

I found no gap in kazhdan-angle §§1–3 assuming the classical simplicity and finite generation. Tiny-geometry works for arbitrary exact unitary representations. I give a shorter route below replacing the general exponential estimate by **linear intrinsic costs for the tests actually used**. This is not formal verification or a priority check.

## Geometry

In a nontrivial planar rectangle partition two leaves spanning different axes would intersect, and one spanning both would exhaust the space. Cut on an axis with no spanning leaf and recurse. Clopens match by subdividing to equal counts (each split adds one); prescribed prefix matches extend when both complements are nonempty. Refining domain rows on a half boundary is enough for restriction of a rigid element, since the image remains in the half by bijectivity. The internal address swap i↔j conjugates copy i to copy j as maps on all tails: initial substitution j→i and final i→j cancel without touching either residual tape, and off j the conjugate is identity. Ambient t^m on R inserts m zeros after the external zero, so it carries the base to the zero copy, not conversely. The marked cycle avoids this copy for m≥2; the transposition inverts it. Complementing all first bits complements finite first prefixes only under conjugation, since tails cancel; t goes to the inverse, and complementing just three bits suffices on the mark.

The cheap diagonal in both source notes survives variable depths. Independently append w,z on both sides of each row (p,q)→(a,b), lengths k−|a| and d−|q| respectively. After renaming the refined rows, (ipu,qv) becomes (pu,q rev(i)v), then (au,b rev(i)v). The full refined output cell is determined here even when a repeats. Its localized inverse baker returns (aiu,bv), the common-k shift gives (au,rev(i)bv), and root inverse shift gives (iau,bv). All powers stay in their respective branches. The four shifts are fixed internal maps, hence intrinsic cost O(m).

Small symbolic check: recursively enumerate both root cuts and all left/right leaf counts, deduplicate sorted partitions and pair every source with every permuted target. I got 1,2,8,39 partitions for n=1,2,3,4 leaves, 36,897 tables total. For every refined row and i in {0,10,011}, execute one-bit moves literally, looking up s in the original table and H in the refined output partition each inverse step, with untouched tails represented by distinct nonbinary sentinels. All 875,955 cases returned the expected strings. This includes non-palindromic addresses and zero depths; not the general proof.

The general cost proof checks out too. Depth h gives n≤4^h by area. Top-down conversion consumes one second bit by the localized inverse baker when needed, preserving both remaining tails. Each rotation reduces the current left count before moving to the next spine node; ≤n² moves, then ≤n² adjacent swaps, and undo target conversion. Localizations cost O(1+n) by reversed insertion after 0 then a possible first-bit flip. Composition intersects compatible intermediate prefixes taking the longer on each tape separately, giving subadditive depth. Grid remainder for a swap is valid, restriction costs at most one extra refinement level. Hence O(n³) table synthesis internally suffices. In the original averaging step involutive g commutes with its restricted swap, so the third test equals the second. All tests fix D pointwise as required.

## Exact local contraction

In tiny-geometry put Z=v, δ=0. For fixed s the A_is are commuting self-adjoint unitaries, so singleton-minus Q_is are mutually orthogonal and Q_is(B_s−I)=P_is(A_is−I). Thus the direct sum norm of P_is z_is is ≤D_m e(v), D_m=O(m); that of z_is itself is ≤H_m e(v) by fixed S-words. No growth bound on H_m is necessary.

At fixed i the P_is are projections, not necessarily commuting across s. Let M_i be their mean and R_i the Cesàro mean of its powers 0 through p−1. For w=R_i* u with ‖u‖=1 the mean squared ‖(I−P_is)w‖ equals ⟨w,(I−M_i)w⟩≤2/p by telescoping. Taking adjoints gives ‖R_i(I−P_is)‖≤√(2|S|/p). All R_i commute with every letter at their own site since they only use other sites. With W_i carrying i to zero, L=t^(−m) mean_i W_i R_i is a finite convex average. Intertwining and Cauchy–Schwarz give

    e(Lv) ≤ 2^(−m/2) [D_m + √(2|S|/p) H_m] e(v).

Freeze m then p for coefficient ≤1/2. No trace or dimension restriction. The original spectral smoothing works as well: d_iR_i intertwines exactly, almost fixed by other copies on v to O_m(ε_p e(v)); pairing against displaced vectors rather than v makes all errors quadratic. Put i rightmost to avoid moving an i-factor across its own displacement.

**Parameter trap:** a tiny local coefficient in one step gives no simultaneous control on ambient averaging lengths. Freeze L first. For ambient P containing S let J be the maximum P-length in its finite support. Then u=L^k v satisfies e(u)≤2^(−k)E(v) and ‖u−v‖≤kJ E(v) by expansion. Do not import the one-step parameter order of the approximation problem.

## Alternative global argument with linear costs

Let D be the other half, A a proper subrectangle of R with nonempty complement in R, and g the prefix swap D↔A. Take P=S∪{g}. This generates G: for any h choose a small proper rectangle U inside R such that g^ε h sends it onto a proper rectangle in R for ε=0 or 1 (shrink to a row with image in R or D). Extend the inverse on that image by c in K. Then c g^ε h fixes U pointwise. Conjugate by a K-chart sending U to A; now it fixes A, so conjugation by g puts it in K. This factors h as claimed. A full half-swap would not give this argument.

Choose B inside R minus A on single rows of each s in S, so each fixes B pointwise or moves it disjointly. For each s shrink about a moved point if one exists; previous properties survive. Shrink so R minus (B union A) and each R minus (B union sB) are nonempty. Append r first-tape bits i to make B_i. Take q_i the actual swap D↔B_i. For moving s let τ_i swap B_i↔sB_i via s.

* q_i has P-length O(1+r): conjugate the fixed swap D↔B by a K-chart mapping B to B_i.
* q_i g q_i swaps B_i↔A, S-length O(1+r): conjugate the fixed swap B↔A by the same chart fixing A.
* τ_i has S-length O(1+r): conjugate the fixed swap B↔sB by a K-chart inserting i in both B and sB. Since s uses a single row here, the pair is matched by s on the tails.

Each chart is a product of r choices from two fixed K-elements inserting one bit after the indicated first prefixes. Extend within R keeping A fixed in the second case. Spare space above permits simultaneous extensions.

Set v_i=q_i u, x_i=(s−I)v_i. Stationary s commutes with q_i, hence ‖x_i‖≤e(u). The extra g moves every v_i by O((1+r)e(u)) by the second bullet. For moving s, τ_i commutes with s by involutivity, and sτ_i fixes D and B_i pointwise, hence commutes with q_i. Thus ‖(s−τ_i)v_i‖=‖(sτ_i−I)u‖≤C(1+r)e(u). For j≠i, τ_i commutes with q_j so ‖(τ_i−I)v_j‖≤C(1+r)e(u). Consequently (I+τ_i)x_i and (I−τ_i)x_j have norms ≤C(1+r)e(u). All ‖x_j‖≤C(1+r+k)E(v) by comparison to v. Split twice the pairing by I±τ_i to bound it by C(1+r)(1+r+k)2^(−k)E(v)².

For Wv the mean of v_i choose k=r. Diagonal terms, off-diagonal terms and stationary cases together give

    E(Wv)² ≤ C(1+r)² 2^(−r) E(v)²,    ‖Wv−v‖ ≤ C(1+r) E(v).

Freeze r large and iterate this same W. The increments form a geometric majorant and the norm limit is invariant since P generates. This proves the desired uniform distance estimate without general table growth or opposite-half smoothing.
