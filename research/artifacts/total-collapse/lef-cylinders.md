# Linear transvections on long-period cylinders and two LEF growth bounds

2026-12-14. Candidate complete proofs, unreviewed. Targets `subshift-elementary-group-lef-growth-tracks-complexity` and `subshift-elementary-group-lef-growth-at-least-exp-r-squared`. Linear cost for every cylinder is unnecessary.

## Statements

Let X be an infinite minimal subshift, T the left shift, R = LC(X,F_q) crossed with Z, with u f u^(-1) = f composed with T^(-1). Use G = EL_3(R) or S = G/Z(G), marked by the roots x_ij(s) = I+s E_ij for s = 1, u, u^(-1), the letter indicators at position zero and, for nonprime q, a primitive field element. Allow inverses. Write p(n) for complexity and L for Bradford LEF growth in either marking. Then for every n,r >= 1, writing ell = char(F_q),

    log_2 L(500000 n) >= ceil(n/4) p(n)/2 >= n(n+1)/8,
    log_q L(r) < 9 p(4r+1)^4.

One may replace the lower bound's log_2 by log_ell when 500000 n >= ell. Thus both requested conclusions hold (fixed q for the upper bound in natural logarithms), including exp(c r^2) with no dynamical hypotheses beyond infinite minimality. In fact the lower bound retains an extra linear factor times complexity. The upper bound is the known cyclic model, here also justified for the projective quotient.

## 1. Long-period words

A word of length n has period d, 1 <= d <= n, if its symbols agree at every pair of positions distance d apart. Call it good if its least period is >= n/4. Two doubly infinite sequences with periods a,b that agree on a consecutive interval of length >= a+b agree everywhere: the a-periodic sequence satisfies b-shift equality on a consecutive run of at least a positions and hence everywhere, and now both b-periodic sequences agree on b positions. A finite word with period d has a unique d-periodic two-sided continuation.

(i) Every good word of length n > 64 has a good subword of length k = ceil(n/16). Otherwise every consecutive k-window has period < k/4. The periodic continuations of adjacent windows agree on k-1 positions, more than the sum of their periods, so agree globally. The entire word then has period < k/4, impossible.

(ii) At least p(n)/2 of the n-words of X are good. Group the bad ones by the shift orbit of their least-period continuations. Such an orbit of least period d < n/4 accounts for at most d bad words. Take an occurrence of one such word at coordinate zero in x in X. Its d-periodic continuation first disagrees with x to the right at some b >= n: otherwise shifts tending to +infinity along multiples of d converge to a periodic point of X, impossible. For each t in {n-d,...,n-1}, take the length n word of x starting at b-t. It agrees with the corresponding phase of the continuation up to but excluding position t, and disagrees at t, with positions numbered from zero. It cannot have period < n/4: its periodic continuation for any such period would agree on t >= n-d positions with the old phase, hence agree everywhere, contradicting the break. Further, the first floor(n/2) letters uniquely identify the old doubly infinite phase among all periods < n/4 by the same agreement lemma. The first disagreement then identifies t. Thus we obtain d distinct good words, disjointly across the orbits. This proves (ii).

## 2. Linear word length for every good word

Write f_w for the indicator of w starting at position 0. For any subshift, including the full shift, we prove for every good w and every i != j

    |x_ij(f_w)| <= 80000 |w|.

The construction is uniform in w and independent of X and q. In this section all equalities hold in the actual matrix group. Use [a,b] = a b a^(-1) b^(-1). In particular [x_ij(a), x_jk(b)] = x_ik(ab) for distinct indices.

**Costs.** For any two coordinates the block diag(u,u^(-1)) has length <=6: multiply the signed swap x_ij(u)x_ji(-u^(-1))x_ij(u) by the inverse signed swap at 1. With a spare third coordinate, conjugation thus changes x_ij(a) to x_ij(u^s a u^t) for extra cost <=12(|s|+|t|). A word of length between 1 and 2^h, good or not, has cylinder root of length <=25 times 4^h. Indeed, if longer than 2^(h-1), cover by the prefix and suffix of length 2^(h-1) (overlap harmless), shift the latter by its start via u^(-s) f u^s and multiply by a commutator. The max cost obeys B_0=1, B_h <= 4 B_(h-1) + 48 times 2^(h-1), giving B_h <= 25 times 4^h by summing the geometric series. This handles n<=64 for the linear claim (cost <=100 n^2).

**Inductive step.** Let n>64 and k=ceil(n/16). Choose by (i) a good k-subword at start s and let W be its indicator there. The induction bound gives root length <=80000 k + 24n for W. Since two overlapping occurrences of the subword at distance d<k force period d, we have

    W u^d W = 0   for 0 < |d| < k/4.

Partition w into m = ceil(n/64) consecutive blocks of length at most 64 with starts t_1=0 < ... < t_m. Let f_i be block i's indicator at zero and F_i=u^(-t_i) f_i u^(t_i) its indicator at t_i. In coordinates 1,2 use the signed conditional swap

    B_i = [[f_i, 1-f_i], [-(1-f_i), f_i]],

fixing coordinate 3. This is x_12(1-f_i) x_21(-(1-f_i)) x_12(1-f_i), since 1-f_i is idempotent. It costs <=3(1+25 times 64^2). Define

    D(t) = diag(u^(-t), u^(-t), u^(2t)),   E = diag(1,u,u^(-1)),
    M = product (in increasing i from left to right) D(t_i) B_i E D(-t_i).

D(t) costs <=12|t| and E costs <=6. The adjacent D factors telescope to increments, including the final rewind, so

    |M| <= 24 n + m [3(1+25 times 64^2)+6] <= 9700 n,

using m<= n/32. M is block diagonal with upper block A and final entry u^(-m). Its upper block is the product of

    [[F_i, (1-F_i)u], [-(1-F_i), F_i u]].

**No aliasing.** Expand A_11 by index paths from 1 to 1. Each intermediate occurrence of index 2 contributes exactly one positive power of u (the column index of its preceding factor). All other factors have degree zero. Moving powers of u rightwards translates coefficients but never changes degree. The only degree-zero path stays in 1 and contributes product F_i = f_w. All other paths have degree between 1 and m-1, where m-1 < n/64 <= k/4. Hence, by commutativity of degree-zero coefficients and the no-return property,

    W A_11 W = W f_w W = f_w.

In particular this is not a claim that the unfiltered walk itself recognizes the word. A rejected path can return to index 1 but it cannot undo its positive displacement.

**Extraction.** Set H = M x_13(W) M^(-1). Direct multiplication gives

    H = x_13(A_11 W u^m) x_23(A_21 W u^m),
    [x_21(W), H] = x_23(W A_11 W u^m) = x_23(f_w u^m).

Here x_21(W) commutes with the second factor of H. Remove u^m at cost <=12m. Relabelling the three coordinates gives any requested root with no additional cost. The total is at most

    4|M| + 4(80000 k + 24n) + 12m
    <= (38800 + 40000 + 96 + 12)n < 80000 n,

since 4 ceil(n/16) <= n/2. This closes the induction. Crucial to the recurrence is grouping a constant 64 letters into each swap so the displacement budget is smaller than the period of a single recursively produced anchor, used only four times.

## 3. Detecting independent elements in any finite model

Let V be the good n-words appearing in X, J = {0,...,ceil(n/4)-1}. Put

    a_wj = x_12(f_w u^j),     b_wj = x_32(f_w u^j),
    c_v = x_31(f_v),          d_vl = x_21(u^(-l) f_v)

for w,v in V, j,l in J. All have length <= K = 80012 n by Section 2 and the unit costs. The a family commutes internally, as does the b family. Moreover

    [c_v, a_wj] = b_wj if w=v, 1 otherwise,
    [b_vj, d_vl] = c_v if j=l, 1 otherwise.

The first identity uses disjointness of different length n cylinders. The second uses f_v u^(j-l) f_v = 0 when j!=l by goodness, since 0 < |j-l| < n/4. Each c_v is nonidentity and has order ell, also modulo the centre: for any nonzero multiple of its coefficient the commutator with x_12(1) is a nontrivial root in G.

Fix any injective ball-multiplicative map to a finite Q for radius 500000 n. All displayed commutator identities and commutations transport: their relators have generator length <=5K, so every prefix stays in the ball. Use the same symbols for images in Q. We only need nontriviality of c_v, not transport of its order, for the uniform bound.

Precisely, for the uniform bound use exponents 0,1. If two products of images of a_wj with these exponents coincide, divide to get a relation with exponents h_wj in {-1,0,1}. Conjugate by c_v in Q and cancel the original product: since [c_v,a_wj] is either 1 or b_wj and every b commutes with every a (same column, relators length <=4K), this yields product_j b_vj^(h_vj)=1. Next conjugate by d_vl and cancel, using that c_v commutes with b_vj (same row), to get c_v^(h_vl)=1. By injectivity h_vl=0. Thus |Q| >= 2^(|V||J|). This argument acts on the long products **only inside Q**, and does not assume that the map is defined on them in G or S.

For the stronger ell-base bound, one can force the order ell of every c_v using a short root of order ell already in the model once 500000 n >= ell, as follows. The order of the image of x_12(1) then divides ell by transport of the repeated generator relation. Since [c_v,x_12(1)] = b_v0 and b_v0 commutes with x_12(1), the image of b_v0 has ell-th power trivial. The identity [b_v0,d_v0]=c_v and commutation of c_v with b_v0 give the same for c_v. By injectivity c_v has exact order ell. Now allow exponents 0,...,ell-1 in the preceding argument. In particular the uniform statement uses log_2 rather than log_ell unless the field-size condition holds.

Finally p(n)>=n+1: equality p(k+1)=p(k) at any k would give each k-word a unique successor, thus only periodic points by finiteness and two-sidedness; and p(1)>=2. This concludes the two lower bounds.

## 4. Upper bound and scalar check

Use the Rauzy graph with vertices the length 4r words and edges the length 4r+1 words. It is strongly connected by minimality. Order all edges arbitrarily; join each head to the next tail, cyclically, by a shortest path of length at most the number of vertices minus one. The resulting cyclic word y of length N has exactly all length 4r+1 windows of X and

    4r+2 <= p(4r+1) <= N <= p(4r+1) p(4r) <= p(4r+1)^2.

In the matrix ball of radius 2r each entry is a sum of terms f_j u^j with |j|<=2r and coefficients depending on [-2r,2r], by expanding the words and tracking partial shift sums. Evaluate such terms as diagonal window evaluations along the cyclic y times P^j, with P delta_i = delta_(i+1). This linear evaluation is injective on that window space: different exponents give disjoint cyclic diagonals because N>4r, and y sees every window. It preserves products of two radius r matrices by the crossed product formula, since all shifted coefficient windows fit in [-2r,2r]. It preserves identity and inverses on the ball, giving the claimed GL model for G.

For S use PGL instead and choose length <=r lifts. The centre of G consists precisely of those scalar matrices over F_q that belong to G: commuting with all x_ij(1) forces scalar matrix form, and commuting with all x_ij(a) forces the scalar into Z(R). A central crossed-product coefficient at nonzero degree must vanish since no point is fixed by that shift and locally constant functions separate points; the remaining shift-invariant function is constant by minimality. Thus any two lifts differ by a field scalar and yield the same projective value. The same argument gives ball multiplicativity for S even when the product lift is not the chosen lift. Conversely if evaluations differ by a field scalar so do the lifts by linear injectivity; their ratio lies in G and is central. In either case model order is at most |GL_(3N)(F_q)| < q^(9N^2).

## Dead ends and scope

Taking spans of short conjugated roots in the model does not by itself prevent loss of individual cylinders. A reversible walk with unfiltered displacements also fails: successive failed tests can swap back into the accepting coordinate. A single no-return anchor removes every such contribution, and grouping letters avoids paying for as many recursive anchor calls as the ratio of lengths. The proof does not assert linear recognition of every low-period word. E.g. long constant words contain no long-period subanchors. Counting long-period words at the first break of each periodic orbit avoids needing those roots altogether.
