# Ordering identical towers encodes eventual equality in the cost of finite models

Research proof. Inputs for group comparisons: `cycle-equivalence.md`, `weighted-audit.md` and `simple-cycle-gap.md`. We modify the packet construction in `cycle-cost.md`. No additional rigidity theorem is needed.

**Claim.** For each real d>1 there is a family X_z of infinite minimal six-symbol subshifts indexed by binary sequences z, all strongly orbit equivalent, with word complexities comparable *pointwise* by absolute constant factors independent of z and all O_d(t^d). For any fixed finite field the following relations on the indices are exactly eventual equality:

* conjugacy (also flip conjugacy),
* isomorphism of the corresponding rank-three elementary groups, or of the corresponding central quotients,
* equivalence of ordinary LEF growth of either group under constant radius change, even allowing fixed powers of the target order,
* equivalence of mark-generated simple LEF growth of the central quotient under the same convention.

Here equivalence requires comparison in both directions. In particular there are continuum many distinct classes even with those common invariants. We do not claim equality of complexity functions.

## The common hierarchy

Use the alphabet 0,1,A,B,C,D at all levels. Start with six single-letter tiles of length L₀=1. At level i put L=L_i, choose k≥4 so K=2^k is comparable to (kL)^(d−1), using the rounding in `cycle-cost.md`, and b=k+2. Use exactly these same choices for every z. In the level-i alphabet write packets

    A w B A w B R,   w running over all k-bit words,
    H = (K+2)b,   P=HL,   B₀=bL.

R consists of K chunks C u D. If z_i=1 use all k-bit u in order. If z_i=0 repeat the pair with u all-zero and all-one K/2 times. Each letter count is identical in the two corridors. The duplicated variable chunk is intentional. In either variant, number packets by the binary value w. A level-(i+1) tile labelled s consists of packets indexed 0,0,0,1,2,…,K−1,j(s), with j an injection into the nonzero indices fixed independently of z. Expand by level-i tiles. Thus L_(i+1)=(K+3)P. Every new tile contains every old type, and the six tiles are distinct.

Take the nested intersection of shift spaces of arbitrary concatenations of level-i tiles. They are nonempty compact spaces by the finite alphabet and finitely many phases. Every point admits compatible tilings by compactness. They are unique: every word of length 3L determines its level-i phase by induction, starting at level zero. Indeed a word of length 3L_(i+1) decodes enough complete old tiles to contain a whole next tile. A followed b positions later by A marks the first variable chunk of a packet, and a triple of zero packets marks a tile start. These markers do not occur spuriously across a join. The detected start determines phase. Thus the grid and tile types are locally recognizable. No period can be divisible by every L_i. Given any t≤L_i the common initial and final level-i symbols of the next tiles make t-factors straddling a next-tile boundary occur at every such boundary. Interior factors occur inside every tile two levels up. This proves minimality.

## Strong orbit equivalence without a classification import

Code a point by the labels of its tiles containing the origin and the position of each such tile in its parent, choosing the tile on the right at a cut. These are exactly infinite paths through the incidence diagram: each allowed embedding is an occurrence of the smaller label in the parent word. Every finite nested specification occurs because its top tile occurs. Compactness realizes every infinite path. It determines the point: the tile at level i fixes L_i letters, and if an endpoint stays within bounded distance, the adjacent tile has a forced suffix or prefix of length L_(i−1). Thus the clopen coding is a homeomorphism. Moving one step to the right increments the first nonfinal occurrence and resets lower occurrences to the initial path to its new label. There is one all-final path and one all-initial path because every parent starts in A and ends in D; the former shifts to the latter.

Match occurrences preserving both endpoints of every ordered list of children and preserving the child label; this is possible by equal incidence counts and the common endpoints. This path homeomorphism sends the two exceptional paths to their namesakes. Two paths agreeing from some level up differ by the integer difference of their two offsets in the common high tile, so represent points on the same orbit. For every path other than the all-final one, the successor changes only a finite prefix. Its matched image thus differs from the image of the path by a shift locally determined by that finite prefix, using the first nonfinal position. The exceptional successor also stays in the orbit by endpoint matching. The inverse satisfies the identical argument. This gives a strong orbit equivalence, with at most one discontinuity of each forward-step cocycle.

If sequences agree above a finite level, match all higher occurrences identically and replace the lower path by the path to the corresponding tile at exactly the same offset. The resulting homeomorphism commutes with successor, including across the exceptional paths. Thus tail agreement gives a conjugacy.

## Pointwise comparison of word complexity

For L≤t<L_(i+1) let s=floor(t/L). The following bounds have uniform comparison constants for both corridor choices:

    p(t) ≍ L s 2^s               for 1≤s≤k,
    p(t) ≍ K t                   for kL≤t≤P,
    p(t) ≍ KP                    for P≤t<L_(i+1).

Here is why the small-window estimate is uniform. A word of length t touches at most s+2 old tiles, whose labels lie in a string of b-chunks with marker pairs BA, BC, DC or DA across their joins. For s≤k, a segment of s+2≤b consecutive labels has at most two adjacent chunks to consider. For a given position modulo b and given types of the two chunks there are at most 2^(s+2) assignments of bits. Positions that see no marker give only binary strings, and only O(s+1) positions can see a marker. Multiply by L possible base offsets. Conversely, if 5≤s≤k, at each of the L offsets one sees at least s−1 complete labels. Make these straddle the interior BA of the duplicated variable chunk, placing BA in any of s−2 positions. The remaining s−3 bits can be chosen arbitrarily since the suffix and prefix of w are disjoint. Different offsets give different words by grid recognition. For s<5 use p(t)≥t+1 and adjust a uniform constant.

For kL≤t≤P there are O(K) adjacent packet types. At most O(t+2B₀) offsets modulo P meet a variable part, while all other offsets give only one word each. Thus p(t)≤P+O(K(t+2B₀))=O(Kt). For t≥6B₀, t≤P, take the first A of a packet at distance between B₀ and t−2B₀ from the left endpoint. There are order t possibilities and all K choices of w. The first complete A in the decoded strip is that A: the preceding variable part ends a corridor of length KB₀ earlier, and t≤P. Thus the words determine the offset by recognition of the old grid and this marker, and they determine w. For kL≤t<6B₀ use monotonicity from kL. Finally from P to L_(i+1) monotonicity gives the lower bound, and two neighboring next tiles give the upper bound 36 L_(i+1).

For the polynomial envelope at t≥kL use K=O_d((kL)^(d−1)). Below kL use s 2^s=O_d(s^d L^(d−1)): for k/2≤s≤k use the bound on K and for smaller s use 2^(k/2)=O_d(L^(d−1)) eventually. All complexities are pointwise comparable despite the order changes.

## Reading a bit

Take n_i=(5b+2)L+1. With the expensive corridor each length-(n_i−1) window determines offset modulo P. Decode complete old tiles: at least 5b consecutive symbols contain a complete C u D chunk with a uniquely specified position within R. Hence locally legal cycles at this scale advance through all P phases in order. Every choice of the expanded variable word must be seen at phase zero, so T(n_i)≥KP and C(n_i)≥KP² for the minimum one-tour length and squared-list cost respectively. For the latter, each length m contributes at most m/P choices and costs m²≥(m/P)P².

With the cheap corridor and t=ceil(a n_i), any fixed a≥1, eventually KB₀>4t. Shorten R to an integer number of its double chunks, of expanded length between 2t and 2t+2B₀. A t-window touches at most one duplicated variable part and its neighboring context is unchanged from the original; the all-corridor windows also occur since a whole period plus t is available. Thus the list repeating each shortened packet separately covers precisely the t-language. So does a single tour concatenating all shortened packets. Consequently C(t)≤O_a(K n_i²) and T(t)≤O_a(K n_i). These are statements about local legality only, not infinite periodic points of X.

For infinitely many expensive versus cheap discrepancies in one direction, take r_i=160000 n_i. The log orders required on the expensive side are at least KP² for ordinary models and (KP)² for generated simple models, in base two. For any fixed radius dilation the cheap side log orders are respectively O(K n_i²) and O(K² n_i²), with constants allowed to depend on the field and dilation, by the cyclic upper comparisons and monotonicity. Since P is comparable to K n_i, both ratios diverge at least as fast as a constant times K². If two sequences disagree infinitely often some direction occurs infinitely often. This rules out equivalence.

Finally, an isomorphism of finitely generated groups transports ordinary ball models with constant radius distortion by fixed generator words. For generated simple targets use also the inverse generator words: the corresponding recovery relations have bounded length, hence hold in every sufficiently large ball model, so the rewritten marks still generate the target. Conversely a conjugacy or flip induces a crossed-product isomorphism (invert the shift if necessary), hence isomorphisms of both groups. This closes all equivalences. No implication from strong orbit equivalence to group isomorphism is used.
