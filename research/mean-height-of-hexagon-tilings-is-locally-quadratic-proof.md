---
rg: 2
id: mean-height-of-hexagon-tilings-is-locally-quadratic-proof
kind: route
title: "The squares of the Hahn functions have smooth local averages, so the density of edges is smooth up to a bounded sum; its limit is soft; the right place gives the right slope"
target: mean-height-of-hexagon-tilings-is-locally-quadratic
requires: []
---

*18 December 2026. By hand, by one AI agent. Another AI agent has read it line by line and found it right. In an earlier version they found one clause to repair. The repair is in: Section 3 is written anew with one complex number in place of a matrix, and the inequality behind the derivative in Section 5 is written out. They have read this version, too, and tested the main steps in numbers (Section 8). No person has read any of it.*

**What comes from outside:** the product formula for the number of paths with packed starts (textbook); that a density of the form Δ² times a weight is a determinantal process with a projection kernel (textbook); for the name "limit shape" and for (B): the limit shape theorem of H. Cohn, R. Kenyon, J. Propp, and Theorem 4.4 with Proposition 4.5 of B. Laslier, F. Toninelli, arXiv:1310.5844.

**Least sure of:** (1) the count of the errors in Section 7, the choice of the place; (2) Section 4, the smooth part.

**Conventions.** δ is fixed. C, c > 0 depend on nothing but δ and change from line to line. ε(M) is a function that tends to 0, depends on nothing but δ, and changes in the same way. M is large. *In the bulk* = a, b, c >= δM and inside the ellipse at a distance of at least δM/2 from it. The places in (A) are at a distance of at least δM. So all places at a distance of at most cM from them are in the bulk. "Smooth" = a smooth function of x/M, t/M and 1/M, with all derivatives bounded by constants C.

## 1. One line, one equation

Take a line parallel to the side a, with number t, 0 <= t <= b+c. Its unit steps x run from max(0,t-b) to min(t,c)+a-1. Exactly a of them are edges of the tiling; the others are crossed by lozenges. The edges are the places of a paths that don't meet, start packed, end packed, and go up c times in b+c steps. By the product formula the law of these places is proportional to Π_(i<i') (x_i-x_i')² Π w(x_i),

    w(x) = 1 / [ x! (t+a-1-x)! (c+a-1-x)! (x+b-t)! ].

Let φ_i = w^(1/2) times the orthonormal polynomial of degree i for w (Hahn polynomials). Then

    P(x)  :=  P(the step x is an edge)  =  Sum_(i<a) φ_i(x)²,            H(x') - H(x)  =  Sum_(x <= u < x') (3P(u) - 2).      (1)

With B(x) = (t+a-1-x)(c+a-1-x) and D(x) = x(x+b-t) one has w(x)B(x) = w(x+1)D(x+1). So the matrix

    (Tφ)(x)  =  (B(x)+D(x)) φ(x) - (B(x)D(x+1))^(1/2) φ(x+1) - (B(x-1)D(x))^(1/2) φ(x-1)

is symmetric, and it maps w^(1/2)·(polynomial of degree i) to the same kind, with the leading coefficient times μ_i = i(2a+b+c-1-i). The μ_i increase on the sites of the line. So **T φ_i = μ_i φ_i, and P(x) is the diagonal of the projection 1(T < μ), for any μ between μ_(a-1) and μ_a.**

*Units.* A = T/M², λ_i = μ_i/M², λ = a/M. So λ_a and λ_(a-1) are λ + O(1/M). Write V(x) for the diagonal of A and -β(x) for the entry between x and x+1. In the bulk both are smooth. Let

    cos ω_i(x) = (V(x)-λ_i)/(2β(x)),        ω the same with λ in place of λ_i,        ρ = ω/π.

**In the bulk β >= c and c <= ω <= π-c.** By compactness it is enough that E = 4BD - (B+D-aM)² > 0 inside the ellipse, to leading order. E = 2aM(B+D) - a²M² - (B-D)², and B-D is linear in (x,t), so E = 0 is a conic. On each of the six sides of the hexagon E is minus the square of a linear function (on four of them B or D is 0; on t = 0 it is -((b+c)x-ab)², and in the same way on t = b+c), and its zero lies inside the side. The six zeros aren't on one line, so the conic isn't degenerate. It touches all six sides, so it is the inscribed ellipse, and E > 0 inside. ∎

## 2. The squares are at most C/M

There is ε_0 = ε_0(δ) > 0 such that for |λ_i-λ| <= ε_0 also c <= ω_i <= π-c in the bulk. *Only such i are used from here on.* Write φ for φ_i, ω for ω_i. The equation is

    φ(x+1)  =  2cos ω(x) φ(x) - φ(x-1) + (1/M)·(smooth)·φ(x-1).                                             (2)

Without the last term it keeps the form φ(x)² + φ(x-1)² - 2cos ω φ(x)φ(x-1), which is at least c times φ(x)²+φ(x-1)². With it, and with ω changing by O(1/M), the form changes by a factor 1+O(1/M) in each step. Take an interval of cM steps around x. (It may leave the bulk a little, but it stays at a distance of at least δM/4 from the ellipse. There the same holds with other constants.) The sum of the squares on it is at most 1. So **φ_i(x)² <= C/M in the bulk.**

## 3. The local average of the squares is smooth

Let J be an interval of the line in the bulk. Put the two numbers φ(x), φ(x-1) into one complex number z(x):

    z(x) = (φ(x) - e^(-iω(x)) φ(x-1)) / (2i sin ω(x)),        so    φ(x-1) = 2 Re z(x),   φ(x) = 2 Re( e^(iω(x)) z(x) ).

(Here i in the exponent is the imaginary unit.) By (2)

    z(x+1)  =  e^(iω(x)) z(x)  +  (1/M)( smooth · z(x) + smooth · z̄(x) ).

|z|² <= C/M by Section 2. Let N = |z|², Z = z². Then  φ(x-1)² = 2N(x) + 2 Re Z(x), and

    Z(x+1) = e^(2iω(x)) Z(x) + O(N/M),        N(x+1) = (1 + g(x)/M) N(x) + (1/M) Re( p(x) Z(x) ),      g, p smooth.

(In the second equation terms of the size N/M² are put into g and p, which may depend on 1/M.)
- **Z averages out.** *|e^(2iω)-1| = 2 sin ω >= c, and this is all that is needed.* So Z(x) = (Z(x+1)-Z(x))/(e^(2iω)-1) + O(N/M). Sum by parts: for every χ with |χ| <= C, |Δχ| <= C/M and every interval I in J,   |Sum_I χ Z| <= C/M.
- **N is smooth up to O(1/M²).** Let N*(x) be the solution of N*(x+1) = (1+g/M)N*(x) with N* = N at one place of J. Then N(x) - N*(x) is (1/M) times a sum of Re(pZ) over the places before x, with weights that are products of factors 1+g/M. By the last point, |N - N*| <= C/M² on J. And |N*| <= C/M, |ΔN*| <= C/M², |Δ²N*| <= C/M³.

So for every interval I in J

    Sum_(x in I) φ_i(x)²  =  Sum_(x in I) 2N*_i(x+1)  +  O(1/M).                                             (3)

*How large N* is, is not known, and it isn't needed.*

## 4. All i together

Let F be smooth, 1 below λ-ε_0 and 0 above λ+ε_0, and cut off far below, outside all spectra (they are bounded). Then

    P(x)  =  F(A)(x,x)  +  Sum_i q_i φ_i(x)²,        q_i = 1(i < a) - F(λ_i),   |q_i| <= 1,   q_i = 0 unless |λ_i-λ| <= ε_0.

**The smooth part.** For x in the bulk   F(A)(x,x) = (1/2π) ∫ F(V(x) - 2β(x) cos ξ) dξ + O(1/M),   ξ from -π to π.
*Proof.* Let A act on all of Z, as 0 outside the line. Let A_x be the matrix with the constant entries V(x), β(x) of the place x. The integral is F(A_x)(x,x). By Duhamel, with the Fourier transform F^ of F,

    |F(A)(x,x) - F(A_x)(x,x)|  <=  C ∫ |F^(s)| |s| sup_(|u|<=|s|) || (A-A_x) e^(iuA_x) δ_x || ds.

The entries of A-A_x at the distance d from x are at most C(d+1)/M: for d <= cM because V and β are smooth there, for d >= cM because all entries are bounded. (β isn't Lipschitz near the sides of the hexagon, but these are far away.) And || |X-x| e^(iuA_x) δ_x || <= C|u|, since the commutator of the position X with A_x is bounded. So the difference is at most (C/M) ∫ |F^(s)| (|s|+s²) ds. ∎

There are at most M values of i. So (3) gives: there is a function s on J with

    **Sum_(x in I) P(x) = Sum_(x in I) s(x) + O(1)  for every interval I in J,        |s| <= C, |Δs| <= C/M, |Δ²s| <= C/M².**      (4)

## 5. The limit, and why it is enough to have it softly

**P is close to ρ:   |P(x) - ρ(x)| <= ε(M) in the bulk.** *Proof.* If not, there are shapes and places with M → ∞, x/M, t/M, a/M, b/M, c/M converging, and |P-ρ| >= c'. Shift x to 0. Then A tends, entry by entry and with bounded norms, to a matrix A' with constant entries V, β. So A tends to A' strongly. A' has no eigenvalue, so 1(A < μ/M²) tends strongly to 1(A' < λ). The diagonal of the limit is the share of the ξ with V - 2β cos ξ < λ, and this is ω/π = ρ. Contradiction. ∎

**s is close to ρ:** compare the averages over intervals of length M^(1/2). By (4) and since s and ρ change by O(1/M) in each step, |s-ρ| <= ε(M) + C M^(-1/2).

**So are the first differences.** *A small function with a bounded second derivative has a small first derivative.* Let f = s-ρ, |f| <= ε, |Δ²f| <= C/M². For h steps in one direction,  h|Δf(x)| <= |f(x+h)-f(x)| + Ch²/M²,  so  |Δf(x)| <= 2ε/h + Ch/M².  With h = Mε^(1/2) (we may take ε >= 1/M):   **|Δs - Δρ| <= C ε^(1/2)/M.**

Let ρ' = the derivative of ρ along the line in the variable x/M. Within a distance r of o it changes by O(r/M). So, for segments of the line at a distance of at most r from o,

    Sum_(x_0 <= x < x_0+k) P(x)  =  k s(x_0) + (k²/2M) ρ'(o)  +  O( 1 + ε(M) r²/M + r³/M² ).                 (5)

Write **η = C(1 + ε(M) r²/M + r³/M²)** for errors of this kind.

## 6. From lines to the plane: part (A)

The hexagon looks the same from each side, so all this holds for the three directions e_1, e_2, e_3, with densities P_j → ρ_j.

*The function h̄.* By (1) and Section 5 the differences of H/M between two places of the bulk converge along lattice lines to integrals of 3ρ_j - 2. So there is a function h̄ inside the ellipse with these slopes, and it is smooth. H is the mean of the height, and height/M is bounded and tends to the limit shape in probability. So h̄ is the limit shape. In particular ∂_j²h̄ = 3ρ_j', the derivative in the direction e_j.

Let m_o(y) = (1/2M) D²h̄(o/M)[y-o,y-o] and G = H - m_o. By (1) and (5) *G is affine up to η on each segment of a lattice line in the disk of radius Cr around o.*
On a rhombus along e_1, e_2 with side n = Cr that contains the disk of radius r, write y = o + ue_1 + ve_2, |u|, |v| <= n. Two directions give G = α + α'u + α''v + κuv + O(η): interpolate first in u, then in v. The third direction is the diagonal u = v, as e_1+e_2 = -e_3. There G is affine up to η, so |κ|n² <= Cη. **So G is an affine function A_o up to Cη.** Its slope in the direction e_j is, up to C(η/r + r/M), the average of 3P_j - 2 over the segment of length r from o, so 3ρ_j(o) - 2 up to

    ε_1  :=  C ( ε(M) + r/M + 1/r ).

This is (A). ∎

## 7. The right slope: part (B)

**Shape.** By Theorem 4.4 of arXiv:1310.5844 there is exactly one hexagon with a+b+c = 1 and one place in its ellipse where the limit shape has the slope g and the second derivatives q. (There the height is measured along one axis. This differs from ours by a factor and a linear function.) The pairs (g,q) in (B) form a compact set, so by Proposition 4.5 there the shapes and places do too. So they satisfy the conditions of (A) with some δ' = δ'(δ). Round the sides of the hexagon with a+b+c = M to whole numbers and the place to a lattice point o. By the formula for ρ_j this changes slope and second derivatives of h̄ by O(1/M).

**D²h̄(o/M) is invertible, with |inverse| <= C.** For q solves Σ α_ij q_ij = 0 with a positive matrix α, and q isn't 0. So one eigenvalue of α^(1/2) q α^(1/2) is positive and one is negative, and det q < 0. Compactness gives the bound.

**Neighbours.** For lattice points o', o'' next to each other near o, the functions A_(o') + m_(o') and A_(o'') + m_(o'') are both within Cη of H on a common disk of radius r-1. And m_(o') - m_(o'') is at most C(r/M + r²/M²) <= C there. So the slopes of A_(o') and A_(o'') differ by at most Cη/r. Let S be the slope of A_(o') as a function of o', continued linearly on the triangles of the lattice. So S is continuous, and |S(y) - ∇h̄(y/M)| <= Cε_1 for |y-o| <= cM.

**Brouwer.** Let ε_1 <= c, that is, r >= C and r <= cM and M large. For v in the plane with |v| <= γ := C_1 ε_1 let

    Θ(v)  =  v - D²h̄(o/M)^(-1) ( S(o+Mv) - g ).

As S(o+Mv) = g + D²h̄(o/M)v + O(γ²+ε_1), one has |Θ(v)| <= C(γ²+ε_1) <= γ, if C_1 is chosen large first and then ε_1 is small. Θ is continuous. So it has a fixed point, and there S = g. Let o' be the nearest lattice point. **The slope of A_(o') is g up to Cη/r.** On the disk of radius r this costs Cη.

**Second derivatives.** |o'-o| <= C ε_1 M, so D²h̄(o'/M) differs from q by at most Cε_1, and m_(o') from the wanted quadratic function by at most

    C ε_1 r²/M  =  C ( ε(M) r²/M + r³/M² + r/M )  <=  Cη.

Together H(y) - H(o') is what (B) says up to Cη, for r >= C. For smaller r use r = C: then η <= C for M large. ∎

## 8. Remarks

- *Uniformity* costs nothing here: shapes and places run through a compact set, and each constant is a maximum over it.
- *Where it loses.* Only softness in Section 5 gives ε(M). With the exact size of N* one would get O(1/M), as in arXiv:1310.5844. The Hahn functions also satisfy a three-term equation in i, and the argument of Section 3 for that equation should give it. Not done.
- *Fluctuations.* The bound of Section 2 for i = a and i = a-1 gives a variance of at most C log r for differences of heights at the distance r; see (S3) of `cold-ising-gap-in-dimension-3-power-of-log-proof`.
- *Numbers.* The reader computed four shapes with M = 100 to 1600 numerically, in double precision, five lines each, some of them through ω = π/2. The sum of P-ρ over any interval was at most 0.76 and didn't grow with M. M times the error in (3) was between 4 and 9 with the expected shape 1/(β sin ω_i) and a fitted constant in place of N*, and at most 19 with N* as defined in Section 3. For (A), on whole disks, with M from 400 to 1600 for one shape and from 400 to 800 for the other three, the error was 1.6 to 7 times r³/M². A part of the size ε(M) r²/M couldn't be seen. (B) wasn't tested.
