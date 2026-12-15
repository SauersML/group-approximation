# Squared cyclic covers: sharp cubic and polynomial envelopes

Independent combinatorial argument, 2026-12-14. Let X be an infinite minimal two-sided subshift, p its complexity, and C(n) the minimum sum of squared lengths of cyclic words whose periodic repetitions together have exactly L_n(X) as their n-windows. Reducing any power to primitive period is harmless. The results concern C, not lower bounds on arbitrary finite group models.

## Bounds

Write m=p(n), v=p(n-1) (p(0)=1). Then for any integer h>=1,

    C(n) <= min{v²(m-v+1), v (h+v-1) p(n+h-1)/h}.

In particular C(n)<=p(n)^3 and C(n)<=2 p(n)^2 p(2n)/n. If p(t)=O(t^d), then C(n)=O(n^(3d-1)). For every real d>1 there is **one infinite minimal subshift** with that complexity upper bound attaining C(n_i) comparable to n_i^(3d-1) on a subsequence. In fact p(n_i) is comparable to n_i^d and even n_i p(a n_i) is smaller than C(n_i) by at least a constant times n_i^(2d-2) for each fixed integer dilation a>=1. For d=1 the bound is quadratic and sharp. The undilated cubic bound is sharp up to constants uniformly over X on a fixed alphabet; no exponent <3 works even allowing constants depending on X and dilation of the argument (take d arbitrarily large).

**Proof of upper bounds.** The directed Rauzy graph on (n-1)-words with n-words as edges is strongly connected. Cyclic words as above are exactly closed walks covering the edges, and a repeated vertex allows splitting without increasing cost. Thus one may use simple cycles of length at most v. For the first bound, take any inclusion-minimal collection of simple cycles covering the edges. Each has a private edge, so their circulation vectors are linearly independent in dimension m-v+1 (the incidence matrix has rank v-1).

For the second bound let T be the minimum total weight of a circulation with every edge weight at least 1. An optimizer can be integral: perturb around an undirected cycle of fractional edges in either sign until some edge becomes integral, choosing the sign not increasing cost. Such a cycle exists whenever there are fractional edges since no vertex has exactly one fractional incidence. Split the integral circulation into simple directed cycles; hence C<=vT. For each word of length n+h-1 take its path of h edges, close by a shortest return of length at most v-1, and give this walk weight 1/h. Each n-word occurs at each of the h possible offsets in some such word by two-sided extendibility. Counting multiplicity, this covers every edge fractionally at least once. This proves the formula. For h=n use v>=n by Morse-Hedlund.

For perspective, C(n)>=n p(n)/8. Indeed at least half the n-words have least finite period >=n/4 (first-break argument in `lef-cylinders.md`, Section 1); a cyclic word seeing any of these has length >=n/4. To recall the argument: group the short-period words by the orbit of their periodic extensions, of period b<n/4. There are at most b words per orbit. At the first rightward break from that extension in X, which exists by aperiodicity and minimality, take n-windows placing the break at offsets n-b through n-1. The initial floor(n/2) letters identify the entire old phase, since periodic sequences agreeing for at least the sum of their periods coincide (the first sequence satisfies the second period on a full set of residues). Hence these windows have no short period and are distinct across phases or break offsets. This gives the lower bound and in particular sharpness at d=1, e.g. Sturmian X.

## Sharpness of the undilated cubic, uniformly

For n>=4 take K=2^(n-2). Alternate variable strings A w B, w any binary word of length n-2, with the same fixed string R every time. Here R is a linearized binary de Bruijn cycle of order n-1 on the disjoint alphabet {2,3}, i.e. append the initial n-2 symbols, so each (n-1)-word occurs once internally. Use a minimal aperiodic sequence of choices seeing every w (for instance a coding of an irrational circle rotation by K equal half-open intervals, taking an orbit avoiding endpoints). Constant-length concatenation and shift closure give an infinite minimal subshift: uniform recurrence transfers, and marker A makes decoding unique up to the grid.

Every locally n-legal periodic word must follow the same pattern. Indeed each (n-1)-window identifies its offset in the block: inside R by uniqueness, otherwise by the position of A or B since the intervening bit string is shorter than n-1. Adjacent offsets advance by one from legality of the n-window. Each cycle therefore has length a multiple of D=|R|+n and covers at most length/D of the K different words A w B. Thus C(n)>=K D². Yet p(n)=O(K): count internal R windows and A w B, then boundary windows with j symbols of A w B for j=1,...,n-1, at most 2 times 2^(j-1) for each j. As D is comparable to K this is the claimed cubic. This example varies X with n.

## One subshift per polynomial exponent, with a global complexity bound

Fix d>1. Use the same six-letter alphabet {0,1,A,B,C,D} at each level. Level i has six distinct equal-length tiles W_i(s) of length L=L_i, starting with single letters at i=0. Each next tile is written in these letters and expanded by W_i. Choose k>=4 with K=2^k comparable to (kL)^(d-1) and k asymptotic to (d-1) log_2 L as L grows; for example round (d-1)(log_2 L + log_2 log_2 L) upwards for L>=4, with minimum 4, and take k=4 initially. All comparison constants may depend on d. Set b=k+2. In level-i letters form equal-length packets

    P(w) = A w B R,
    R = concatenation of C u D over all k-bit words u in lex order,
    H = |P(w)| = (K+1)b.

Number w from 0 through K-1. A level-(i+1) tile consists of the packets with indices

    0, 0, 0, 1, 2, ..., K-1, j(s),

where j is an injection of the six letters into {1,...,K-1}. Thus L_(i+1)=(K+3)HL. The only run of three zero-index packets starts a tile. Every tile contains all six previous letters and every packet; the six new tiles are distinct.

Take X the intersection of the nested nonempty compact shift-invariant sets of arbitrary bi-infinite concatenations of level-i tiles, allowing all shifts. Each point admits consistent tilings by compactness (expand from arbitrarily high levels). X is minimal: for any factor length t choose L_i>=t. All level-(i+1) tiles have a common prefix and suffix of length >=L_i (the final R is fixed). Hence all t-factors across a level-(i+1) boundary occur across *every* such boundary. All interior t-factors of any level-(i+1) tile occur in every level-(i+2) tile. Thus every factor has bounded gaps in all points.

**Grid recognition.** Every factor of length >=3L_i determines its starting offset modulo L_i in any such tiling. This is trivial initially. At the next step use the previous grid to decode complete level-i symbols (tiles are distinct), obtaining a segment of at least 2(K+3)H letters from a factor of length 3L_(i+1). In it one sees an entire level-(i+1) tile. The letter A identifies packet boundaries, and the triple of zero packets identifies a tile start unambiguously, proving the induction. This also excludes periodic points since every period must be divisible by all L_i.

**Forced cost.** In any packet concatenation every 3b-letter segment determines its offset modulo H. It contains consecutive complete b-chunks, whose starts are marked A or C. Any one complete chunk determines its index within the packet: A at index zero, C u D at the unique position of u in R. Consequently a base-alphabet segment of length (3b+2)L determines its offset modulo HL by the preceding grid lemma and decoding. Set n_i=(3b+2)L+1. On every locally n_i-legal cyclic word the offsets advance by one, by overlapping (n_i-1)-windows. Its length must be a multiple of HL; at each offset zero it sees just one choice of expanded A w B. All K choices must be covered, since their extensions starting at packet boundaries occur in X and the offset is forced. Therefore

    C(n_i) >= K (HL)^2,    p(n_i-1) >= HL.

Since HL is comparable to K n_i and K comparable to n_i^(d-1), this is the desired lower bound.

**Global complexity.** For L<=t<L_(i+1) the following estimates cover the interval, uniformly in i. If t>=HL, an occurrence lies in two consecutive level-(i+1) tiles, giving p(t)<=36 L_(i+1)=O(Kt). If t<=HL it meets at most two consecutive packets. There are O(K) possible adjacent packet pairs by the displayed index list, including tile boundaries. Of the HL possible starting offsets, only O(t+bL) offsets can intersect a variable chunk A w B. Hence

    p(t) <= HL + O(K(t+bL)).

For t>=c bL with any fixed c>0 these estimates give O(Kt)=O(t^d). For L<=t<c bL simply use p(t)<=L 6^(t/L+2) by the level-i grid. Choose c>0 so c log_2 6 < 1/2; since b is asymptotic to (d-1) log_2 L, this gives O(L^d). This completes sharpness on the subsequence and the global upper bound.

## Scope and pitfalls

A single walk obtained by concatenating returns pays quadratically for repeated passage through shared corridors. The right linear optimization is total circulation before decomposing, not a claim that min-cost circulation itself solves the squared objective. Covering only one walk per edge gives the cubic but misses the dilated saving of n. The one-scale de Bruijn example alone does not prove a gap for a fixed X; the nested construction handles this and dilation. The polynomial construction need not have p(t) comparable to t^d at all intermediate scales.

## Optional length floor for matrix models

If the listed cyclic lengths (not necessarily primitive) must all be >=n to avoid shift aliasing, the constrained squared cost is <=80 C(n). Use each primitive orbit at most once in an optimum. For lengths l>=n/4 repeat each word ceil(n/l) times, increasing its squared cost by at most 16. There are at most 2p(n)/n primitive orbits with l<n/4: each has an n-window in X with that periodic continuation, and the first-break construction above now gives distinct windows at all offsets floor(n/2),...,n-1 per orbit. Repeat these to lengths <2n, costing in total at most 8 n p(n)<=64 C(n). Thus a length floor does not spoil any claimed asymptotic bound. For projective evaluations on several blocks keep a single common scalar quotient rather than separately killing independent scalars.

## One X defeating every subcubic exponent after dilation

Keep the nested construction but take k=L+4 at every step instead of the polynomial choice. The recognition, minimality and forced cost proofs are unchanged. For each fixed integer a>=1, eventually a n_i<=HL, so the packet-pair count gives p(a n_i)=O_a(K n_i), while C(n_i)>=K(HL)^2 is bounded below by a constant times K^3 n_i^2. Here n_i is comparable to L² and K=2^(L+4). Thus for this single X and every fixed a and epsilon in (0,3), C(n_i)/p(a n_i)^(3-epsilon) tends to infinity, and even the dilated p(a n_i)^3/n_i bound is attained up to constants depending on a.
