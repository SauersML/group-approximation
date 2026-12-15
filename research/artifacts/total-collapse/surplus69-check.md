# Surplus columns prove Bass stable range two

Audit passes. For a free homeomorphism T of compact zero-dimensional Hausdorff X and any field k take R=LC(X,k) ⋊ ℤ. In fact for arbitrary A,B,C in R there are P,Q,U,V in R with

    C=(A+CP)U+(B+CQ)V.

The adjusted pair therefore generates exactly AR+BR+CR. Given Aa+Bb+Cc=1 set d=c−Pa−Qb. The new right inverse column has entries a+Ud,b+Vd. Longer rows reduce by using the first two and last entries and leaving the middle unchanged. This is right Bass stable rank ≤2. The anti-involution fixing coefficients and sending u to u⁻¹ gives the left version. Empty X is trivial.

Take ufu⁻¹=f∘T⁻¹. On finitely supported orbit columns at x, u sends e_j to e_{j+1}, and f acts diagonally by f(T^j x). The (j+s,j) entry of ∑ u^s f_s is f_s(T^j x). This jointly detects identities and conversely realizes any uniformly banded family with this covariance and locally constant column at zero.

For common absolute bandwidth D take H=2D+1. Freeness and the clopen basis give a finite clopen cover by sets disjoint from their translates at distances 1 through H−1: separate the first H iterates of each point, pull back and intersect, then take a finite subcover. Starting empty, greedily add each cover member minus all translates of current markers by shifts of absolute value <H. The resulting clopen markers are separated by ≥H and every site is within H−1 of one. Consecutive gaps are therefore in [H,2H−1]. Tile from each marker up to but excluding the next.

On a tile I of length l let E=k^I, F=k^{I+[-D,D]}. Keep all rows of the images of tile inputs. Put M=[A_I B_I]:E²→F, N=C_I:E→F, L=im N, W=im M+L. For K the kernel of M modulo L,

    dim K=2l−dim W+dim L ≥ dim L

since dim W ≤ l+2D ≤ 2l. Choose a surjection S:K→L and a section J:L→E of N onto L. Extend J(S−M restricted to K) linearly from K to Z:E²→E. Then M+NZ maps K onto L and still surjects modulo L onto W/L, so its image is W. Lift N linearly to G:E→E² with (M+NZ)G=N by taking preimages of basis outputs. Write Z=[P_I Q_I] and G=[U_I; V_I]. This works over finite fields too.

Order sites relative to the left marker. For each length and tuple of three rectangular matrices fix these choices once. There are finitely many types since every coefficient has finite image by compactness; the type is clopen data from the next marker and finitely many translated coefficient values. Direct sums of the corresponding square blocks for P,Q,U,V are covariant by construction, with bandwidth ≤2H−2 and locally constant column at zero by bounded marker search. Hence they lie in R. On each tile input all intermediate vectors before applying A,B,C stay on the tile, so the desired identity holds literally by the local calculation. Outputs may cross seams and overlap other windows: no output truncation or independence is needed. Sum on finitely supported inputs and use joint detection. Local right inverses are onto W only, not necessarily F; global unimodularity uses the given witness.

Local HEAD research/subshift-crossed-product-ring-has-bass-stable-rank-at-most-two.md asks this for infinite minimal subshifts over arbitrary fields and separately asks rank one. A periodic orbit would be closed invariant and finite, so the upper bound applies. Rank one and exchange are not settled here. The rolling simple-kazhdan-lef-program-open-problems root and its conjunction list the bound. Keep the stronger question separate if retiring that member.
