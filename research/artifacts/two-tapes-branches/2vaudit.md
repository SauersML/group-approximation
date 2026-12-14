# Ordinary 2V: diagonal lift and finite test audit

**Pass.** Use common output x depth as well as common input y depth. This allows a single final block rotation, not a branch-dependent rotation. No factorization of switches is needed. All coordinates below are internal to the carrier R, with identity extension understood.

## Linear word length

Take K the full copy of ordinary 2V on R. Simplicity and finite generation of 2V imply a finite generating list S of rectangle switches: the normal closure of any nonidentity switch is the whole group, and each conjugate of a switch splits into finitely many disjoint switches. Indeed refine the two rectangles of the switch by the same tail grid so the conjugator acts by a single prefix substitution on each subrectangle. Paired images are rectangles and the conjugated action there preserves both tails. Express finitely many generators in the normal closure and collect all the switches used. Add the transposition h below.

For **any** fixed s in S refine its table to rows

    (p u, q v) -> (a u, b v),     |q|=d, |a|=k,

where d is the maximum initial input y depth and k the maximum initial output x depth. Extend q and b by the same arbitrary word of length d−|q|, and p and a by the same arbitrary word of length k−|a|, independently in each original row. The refined table remains fixed as m varies.

Let F be the baker (c u,v) -> (u,c v) for one bit c. Let F_{p,q} act by F on the tails inside [p]×[q], trivially elsewhere. Write F^x_k for the product of F_{a,empty} over all length-k a, and F^y_d for the product of F_{empty,q} over all length-d q. Let H be the product of F_{a,b} over all refined output rectangles. All are fixed elements of K (factors within each product have disjoint carriers). For |i|=m and j the reversal of i, read the following operations from top to bottom:

    (i p u, q v)
      (F^y_d)^m      -> (p u, q j v)
      s              -> (a u, b j v)
      H^{-m}         -> (a i u, b v)
      (F^x_k)^m      -> (a u, j b v)
      F^{-m}         -> (i a u, b v).

At the H step the entire output prefix pair is visible, so the choice of b is unambiguous even at variable length. After H there is no need to know the row: the last two operations together rotate x blocks of lengths k,m, leaving y unchanged. Hence the desired diagonal B_s of the 2^m copies costs at most 1+m(|F^y_d|+|H|+|F^x_k|+|F|) in S. In particular D²=Σ_s |B_s|² < N=2^m for sufficiently large fixed m, taking these word lengths, not table sizes.

Take R=[0]×C. A global stable letter t replaces x prefixes 0,10,11 by 00,01,1 respectively, preserving y. Thus t^m s t^{-m} is the copy at internal x prefix 0^m. Internal x prefix permutations conjugate this to each other copy. Choose m≥2; b cycles internal x prefixes 01,10,11, and h swaps two of them. Then b commutes with the zero copy and h inverts b. All copy and conjugator words needed in K exist; only the diagonal words need a length bound. Simplicity of the **ambient** 2V propagates collapse of b to every generator.

## Finite estimate

No error found in `brin.md`. Work with 0<δ≪1, fixed m and constants allowed to depend on the fixed words. At δ=0 use arbitrarily small positive tolerances. Use unnormalized Frobenius space; denote tuple action of W by W′.

* With E=W′d_i−d_jW=O(δ),

      W R_i−R_j W = R_j (d_j* d_j W−W d_i* d_i) R_i / η².

  The middle difference is −d_j* E + (d_j*W′−W d_i*)d_i, with the second parenthesis also O(δ) by taking adjoints and multiplying by unitaries. Thus the resolvent difference is O(δ/η), since ||R_j d_j*|| and ||d_i R_i|| are ≤η/2. The claimed O(δ/η) bound on W′d_i R_i−d_j R_j W follows using bounded ||d_j||. Replacing Wv by v on the right costs O(ηr), not O(r), since ||d_j R_j||≤η/2. This gives both norm comparison and invariance by other copies.
* For a unitary A with (A+I)z=O(δ), (A−I)w=O(e), ||z||,||w||=O(r), unitarity gives 2|⟨z,w⟩|=O(er). For distinct copies apply this to z=y_{is} or z=(A_{is}−I)v and w=y_{js}. Oddness follows from A_{is}²−I=O(δ). In the telescoping product with i last, all preceding factors are from other copies, so moving them across the inner product against y_{is} costs O(e) times the O(r) displacement. Reordering costs O(δ) in operator norm at fixed m.
* Thus ||Y||²=N||y_0||²+O(er) and ||Y||²≤Re⟨Y,Z⟩+O(er), giving N||y_0||²≤D²r²+O(er). Since e/r=2δ^{1/4}, this suffices. Replacing R_0v by v **after** applying the cutoff to U*R_0v costs O(r/η) without division by r. Equality of forward and backward leakage uses finite dimensionality of Q via the square compression; no invariance of Q is assumed.
* Round b in the original matrices. For X=B−B*, both errors on X have rank ≤2 rank(X) and are O(δ) in operator norm, so dividing their Frobenius norms by ||X||_F=√(3 rank(X)) costs only a constant. For x=X/||X||_F, pair against unit v∈Q: 2|⟨x,v⟩|≤||(Ad(h)+I)x||+||(Ad(h)−I)v||, with h included in S. Invariance gives ||(1−Q)U*x||=O(δ/r). Consequently 1−o(1)≤||(1−Q)x||≤||(1−Q)UQ||+O(δ/r)≤D/√N+o(1), impossible. Hence B=I and the unrounded b collapses linearly.
