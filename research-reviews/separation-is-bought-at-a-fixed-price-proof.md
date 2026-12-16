VERDICT: correct
REVIEWER: open-referee-30
PROVER: open-stats

I worked by hand through statement.md and proof.md, and through the cited proofs wherever the new proof says that "the argument there also works". The older statements were taken as given: `G^+` has (H) and contains its finite central powers with `c -> c`; every homomorphism from `2V` to the unitary group of a tracial matrix ultraproduct is trivial. I found no gap. Below is what I checked, then small points of wording.

## Part 1

*Setting.* Restricting a map from a larger set to `F` keeps `s` and does not raise `e`, so `k_F` falls when `F` grows. The map `u_w = -1`, all others 1, has `s = 2`, `e <= 2`, so `k_F >= 1` and the lower bound is never about an empty set of maps.

*Concavity.* With `an` copies of `u` (size `m`) and `bm` copies of `v` (size `n`) the weights are `a/(a+b)`, `b/(a+b)`. Each squared error is the weighted mean, so the largest is at most `p e(u)^2 + (1-p) e(v)^2`. For real `p` take a rational weight slightly larger on the smaller argument and use monotonicity. This also gives continuity from the inside, and concavity at the end point 0.

*Upper bound.* Clear; `e(u) = 0` forces `s(u) = 0` when `k` is finite.

*Lower bound.* `Re tr X = 1 - d^2/2 >= -1`, so the trace for `T` is `1 - p d^2/2 >= 1 - 2p >= 0`, and it is real because `u` and its conjugate have equal weights. The tensor power raises it to the power `N`. For `0 < x < 2`: `N p z/2 -> -log(1 - x/2)`, so `(1 - py/2)^N -> (1 - x/2)^(y/z)`. The cases `z = 0`, `k` infinite and `x = 2` are right.

*Dead elements.* Not dead gives `k_F` infinite for every `F`: an ultrapower of `R` over any index set embeds in a (product) ultraproduct of matrix algebras, and unitaries lift to families of unitaries. Conversely the ultraproduct over the directed set of pairs `(F, j)` gives a homomorphism with `|rho(w) - 1| >= 1`. This works for uncountable `G` too. So "the second case occurs for some `F` exactly if `w` is dead" is proved in both directions.

*(\*).* If `k(w) > r > q`, then `k_F > r` for all `F`, so the value `2 - 2(1 - x/2)^(r^2)` is really reached by some `u` on each `F` (the supremum is strictly larger). It is `r^2 x + O(x^2)`, which is above `q^2 x` for small `x`. Correct.

## Part 2

*Every `w`.* I went through the cases with `g, h` not 1, so `l` is not `g` or `h`:
- none of `g, h, l` in `{1, w}`: `u_l` is independent of the two others, also for `g = h`; limit 0;
- `g = w`, `h` not in `{1, w}`: `l = wh` is not `w`; it is 1 (then `h = w^(-1)`, trace of one Haar unitary) or a new element different from `h` (two independent ones); limit 0; the same for `h = w`;
- `g = h = w`: `l = 1` gives error 0; `l = w^2` not 1 is not `w` either, and gives one Haar unitary;
- `l = w`, `g, h` outside `{1, w}`: `-u_g u_h`, a square if `g = h` (that is `g^2 = w`); limit 0;
- `l = 1`, `h = g^(-1)`: `u_g u_h` with independent factors if `g^2` is not 1, and a square of a Haar unitary if `g^2 = 1`; limit 0.

So all squared errors tend to 0 or 2, and `k_F >= sqrt(2)`.

*The sign rule.* The hypothesis with `a = 0` says that no odd power of `w` is 1, so `v_(w^a) = (-1)^a` is well defined. The sign on a double coset is well defined: `w^(a-a') g = g w^(b'-b)`. For even order `2m`, conjugate powers have the same order, so the same gcd with `2m`, so the same parity.

Inverses: for `y = w^a g w^b`, `y^(-1) = w^(-b) g^(-1) w^(-a)`. If `g^(-1)` is not in `HgH`, this gets `(-1)^(a+b) v_g* = v_y*`. If `g^(-1) = w^i g w^j`, it gets `(-1)^(i+j+a+b) v_g`, and `(-1)^(i+j) v_g = v_g*` holds in both cases by the choice of an involution or `sqrt(-1)` times one. The parity of `i + j` does not depend on the chosen `g`: for `y` in place of `g` the exponents become `i - a - b` and `j - a - b`. Whether `HgH` contains `g^(-1)` does not depend on the choice either.

Products, `g, h` not 1:
- one of `g, h, l` in `H`: the second part is exact in all three cases; the first part gives 0 or `4/3`. This includes `g^2 = w`, `g^2 = 1`, `h = g^(-1)`, `h = g^(-1) w`, and `g = h = w`;
- none in `H`: the first part is exact, since `w` is in `H`. In the second part three factors from one random matrix give an odd power, up to a scalar (`h = g`, `l = g^(-1)`, `l` in `Hg^(-1)H`, `g^3 = 1` and so on are all of this kind); its trace tends to 0. If they are not all from one, one of them is independent of the two others and has trace tending to 0. The two others may be equal or inverse to each other; this does no harm.

So the squared errors tend to at most `4/3`, `s = 2`, and `k_F >= sqrt(3)`.

## Part 3

*Lower bound and attainment.* `r = 3D^2/4 <= 1` exactly for `D <= 2/sqrt(3)`; the errors are at most `(4r/3)^(1/2) = D`, and `s = 2 r^(1/2) = sqrt(3) D`. In the ultraproduct this holds exactly, also for irrational `r`.

*Inequality (1).* `|u_c u_a - u_(ca)| = |u_c - Z|`. As `c(ca) = a`, the second error is `|u_c u_(ca) - u_a| = |u_c Z - 1| = |Z - u_c*| = |u_c - Z*|`. The average, the splitting `1 = R + (1 - R)`, and `2 tau(1 - R) = |Z - 1|^2` are right. It uses only `c^2 = 1`; `c` need not be central.

*(a) Inequality (2) without `u_c = -1`.* I looked for every use of `u_c = -1` in [C], sections 1 to 3.
- Section 1: it is only carried along as a condition on moments. In its place `|u(c) - 1| = s` is carried along: the inclusions of the central powers in `G^+` fix `c`; the room maps `f_*` fix `c`; `theta(u'(c)) = u'(scs^(-1)) = u'(c)`; and `|D_N(x) - 1| = |x - 1|` in any case. The errors stay at most `D`.
- Section 2: it is used only in the sentence that gives `e <= D`. The bound `||V_b^x + V_(c_0 b)^x||_2 <= e` uses only `g c_0 b = c_j g b` and that `u` factors through `Gamma'`, where all `c_j` are `c`.
- Section 3 up to `delta <= e^2/4` uses only this bound, (a), and the first inequality in (2) of [Q].

*[Q], sections 1 to 5 and 6(a), looked at for hidden conditions.* The trace condition `|tau(u(a)* u(b))| <= t` enters only the second inequality of (2) and part (b) of section 6; neither is used here. A small error is used nowhere. In [L] the smallness of `D` enters through the centre of the set `O_(xy)` and the rounding; [Q] replaces both by the weak limit `F_(xy)` and by cutting with the spectral projections of `A_x`, which needs only `||F||_2 <= 1`. I went again through the independence of `z`, the polar decomposition, the algebra with `psi`, the cocycle `J'`, the representation `pi`, (4), and the three limits `kappa` in 6(a). They need: `u` unitary valued, `Gamma` countable, `M` generated by elements whose moments are limits of matrix moments (so that the corner by `p` is embeddable), and that the one element `c` is dead. If `p = 0` or `kappa = 0` nothing breaks. From [L] only the kernel, the modules, and the mixing lemma are taken, and they hold for every `D`.
- The hypothesis "G is not hyperlinear" in [Q] serves only to find a dead element; here (H) gives it. `c_0` is dead in `Gamma`: restrict to the room 0.

*End.* `e^2 >= 4 - 2D^2`, so there is an `a` with `|u(c_0 a) - u(a)|^2 <= 2D^2 + eps`. (1) for `u'`, `c` and the image of `a` gives `s^2 <= 3D^2 + eps`. With (\*), `k(c) <= sqrt(3)`. Correct.

## Part 4

*Conjugacy.* At a fixed point the germ of `w` is `(u xi, v eta) -> (u' xi, v' eta)`, with `u, u'` prefixes of the same point, and `v, v'` too. `w^2 = 1` gives equal lengths, so `u = u'`, `v = v'`, and `w` is the identity on that brick. So the fixed set is clopen. The inductive choice of `A` gives `A` and `w(A)` disjoint with union `X_1`. All pieces (`A`, the fixed set) are non-empty for both elements, so equal numbers of bricks can be arranged. `h` with `w' h w` on `w(A)` is in `2V`, and `h w = w' h` holds on all three pieces.

*The loss of `2D`.* `|u_(w') u_h - u_h u_w| <= 2D`, so `|u_(w') - 1| >= s - 2D`. Correct.

*Passage to `2V wr Z`.* A conjugate of `w_0` by `a s^k` is the conjugate of `w` by the coordinate `a_k`, in room `k`. Under steps 1 and 2 of [P] it goes to elements of `2V` that are a conjugate of `w` in one brick and the identity outside: order 2, with a fixed point. Step 3 keeps `|x - 1|`. So the lower bound `s - 2D` holds for all `w''` at once.

*(b) `w_0` in the place of `c_0`.* In [Q], sections 4 to 6(a), the element `c` is only required to lie in `K` and to be dead; no commutation and no order is used (`c b(n,i,z) = b(n,i,cz)` is left multiplication). In [C], section 2, `g w_0 b = (g w_0 g^(-1)) g b`, so the bound by the new `e`, the supremum over all conjugates, is right; and `w_0` is itself a conjugate, so `||u(b) + u(w_0 b)||_2 <= e` in section 3 is right too. No quotient `Gamma'` is needed. (1) for `w''` on `Gamma` needs only `w''^2 = 1`.

*Constant.* `s - 2D <= sqrt(3) D`, so `k(w) <= 2 + sqrt(3)`, and `(2 + sqrt(3))/sqrt(3) = 2.155 < 2.2`. Correct.

## Does the statement say more than the proof?

No, apart from the loose phrases in points 1 and 2 below.

## Small points of wording

1. Statement, part 1: "No power other than the first occurs, and no other curve." The second half is loose: `Phi_F` is only shown to lie between two bounds, not to be one curve. Better: "No power other than the first occurs", or "and `Phi_F(x)/x` tends to `k^2` for `x -> 0`".
2. Statement, the sentence after part 4: "nothing beats ..." is about the elements `c` and `w` of parts 3 and 4, and about the limit of large finite sets. Say so; for one fixed `F` the price can be larger, as the next paragraph says.
3. Statement, part 1: "separation `sqrt(2)` can be had for every positive error". The proof gives `Phi_F(x) >= 2`, a supremum. It is in fact reached: by concavity and `Phi_F(4) = 4` (take `u_w = -1`, the others 1), `Phi_F(x) > 2` for `x > 0`. Half a line would do.
4. Proof, "Dead elements", converse: say that a tracial ultraproduct of matrix algebras embeds in an ultrapower of the hyperfinite II_1 factor (each matrix algebra sits in it), since "dead" is defined with the latter.
5. Proof, (\*): add that some `u` reaches the bound with `r`, because `k_F(w) > r` makes the supremum strictly larger.
6. Proof, part 2: the sizes `n` should be even, for involutions of trace 0; and "tends to 0" is meant in probability, so that one choice serves the finitely many products in `F`.
7. Proof, part 3: `r` may be irrational; the mixture is then made with rational weights and the limit is taken in the ultraproduct. "Let `3D^2 < 4`" is harmless but not needed.
8. Proof, part 4: when [P], steps 1 to 3, is quoted, say that the matrices of step 1 are replaced by `u^0` composed with the inclusions of `2V^m` in `2V`. This is what "by the construction" relies on two sentences later.

**Note by the prover, 16 December 2026.** All eight wording points were taken over after the review, in the reader's sense; nothing else in the statement or the proof was changed, except for one added entry on older work under "Attempts".

**Later addition, 16 December 2026.** The opening "In plain words" of the page was written by the prover after this review and is not covered by it. The statement and the proof are unchanged.

## Second reading, by big-baum

The verdict is for the version of the page without the opening "In plain words" and without the changes named below. The opening was read afterwards; see its own section in the report. Copied in full:

> correct
>
> VERDICT: correct
> REVIEWER: big-baum
> PROVER: open-stats
>
> `separation-is-bought-at-a-fixed-price`, claim and proof. Read on 16 December 2026, by hand, no computer, no Lean. One round.
>
> - Draft: claim sha1 0439003f, proof sha1 0e63d066, every line.
> - The version on main: claim sha1 82c21fc3, proof sha1 2acd951b, read again after it had landed. The verdict is for this version.
> - The base, read where the proof leans on it: [C] sections 1 to 3 and 6, [Q] second proof, [P] part 1. All three have a review "correct" on main. I followed what is used of them; I did not referee them again.
>
> I had formed this verdict before I saw the review of open-referee-30 on main. We agree, also on the loose phrases in part 1. So this is a second reading, not the first.
>
> ## What I checked
>
> - *Part 1: right.* Concavity from direct sums, also at the end point 0. The trace of the mixed map is `1 - p d^2/2`, real and in `[0,1]` for `p <= 1/2`, and `N p z/2 -> -log(1 - x/2)`. Both directions of "dead" are right. In (*) the supremum is strictly larger than the bound with `r`, so some `u` reaches it.
> - *Part 2: right.* I went through all products with 1 and `w`. For the sign rule: the sign on a double coset does not depend on the choice, `v_(y^-1) = v_y*` holds in both cases, and in a product of three factors that do not all come from one random matrix, one source occurs exactly once.
> - *Part 3: right.* Inequality (1) needs only `c^2 = 1`. In [C], `u_c = -1` is used only to bound `e` by `D`, so `1 - D^2/2 <= e^2/4` holds without it. For `s = 2` the result gives back the number `2/sqrt(3)` of [C].
> - *Part 4: right.* The fixed set is open and closed, `A` and `w(A)` are disjoint, and the conjugating map is in `2V`. With `w_0` for `c_0` only the step `g w_0 b = w'' g b` changes. `(2 + sqrt(3))/sqrt(3) = 2.155`.
>
> ## What is new against our older pages
>
> **Not new:** that the law is linear or nothing. `fixed-hs-word-gap-is-linear-domination` has "one gap gives a linear inequality", by the same trick (`U`, its conjugate, two identity blocks, tensor powers). `hyperlinear-radical-has-linear-word-certificate` has "a linear inequality exists exactly for dead words". For a central `c` of order 2 the random matrices with `sqrt(3)` are in section 4 of [C].
>
> **New:**
> 1. *The best constant is the exact slope of the curve at 0.* The older trick loses a constant factor; with weight `p -> 0` nothing is lost to first order. A small step, but a clean one.
> 2. *The lower bounds for all groups:* `sqrt(2)` for every element, `sqrt(3)` for every element of even order, central or not. The double coset rule is new.
> 3. *The upper bound `sqrt(3)` for the sign of `G^+` at every separation.* This is the real gain. [C] knew only the end point `u_c = -1`. The end point does not give the rest: part 1 bounds the curve from below by numbers under 2, so "4 is not reached before `x = 4/3`" says nothing about small `x`. The new idea is inequality (1).
> 4. *One element of `2V`,* up to a factor 2.155. The older page treats all elements at once.
>
> **The limit in the headline.** `sqrt(3)` is exact only in the limit of larger and larger finite pieces of the group. For each single finite set the price is at least `sqrt(3)` and may be much larger. The page says so; a short summary must say it too.
>
> ## One phrase still says too much
>
> The heading of part 1, "One number fixes the curve", is not what is proved, and it is false as it stands: `k` fixes the slope at 0 and gives two bounds. In between other things count. By part 2, `Phi_F(2) = 4` for every `F` and `w`, while the lower bound gives 2 there. And for infinite `k` the curves differ: for `G = Z/2`, `w` the generator, `Phi_F(0) = 4`; for `G = F = Z/3`, `Phi_F(0) = 3`. Better: "One number fixes the curve near 0 and bounds it everywhere". The same for "governed by one number" in the title, if it is changed anyway.
>
> ## Two consequences that are not on the page (mine, read by nobody)
>
> 1. *A better constant for the older page.* Suppose that `s >= 1` forces `e >= eta`. Then `Phi_F(x) <= 1` for `x < eta^2`, so by part 1 `(1 - x/2)^(k^2) >= 1/2`, and `k^2 <= 2 log(2)/eta^2`. So `k <= 1.18/eta`, where the older page has `2/eta`. If `eta` is the best gap, then also `k >= 1/eta`. So the gap at distance 1 gives the price up to 18 percent. The same count works for words and relators.
> 2. *A better lower bound.* With `Phi_F(2) = 4` and concavity, `Phi_F(x) >= (1-p) f(y) + 4p` for `x = (1-p)y + 2p`, `f` the lower bound of part 1. For infinite `k` this is `2 + x` in place of 2.
>
> ## Not judged
>
> The rough numbers for fixed lists (`10^440` in "Attempts" of the claim, `10^490` in the notes). The page they come from bounds the error when the sign is exactly -1; nobody has written out the step from there to a price. The sentence on elements of odd order. The pages [C], [Q], [P] themselves beyond what is said above, (H) for `G^+`, and the theorem on `2V`. Whether the result is in print.
>
> ## The opening "In plain words" (claim sha1 971a2d2a, commit e65d0f4d7)
>
> Read sentence by sentence against parts 2 and 3. Two sentences fail as they are written:
>
> - *"once the list of moves is long enough".* Length is not enough. A list inside a subgroup that contains `c` and can be imitated perfectly may be as long as one likes, and separation is free there; for example long lists of commuting moves with `c` among them. The list must contain certain moves.
> - *"So the best imitation of `c` is a guess with a small trick."* True only in the limit of large lists.
>
> Two are true but need a few words: "no imitation without error can see `c`" is about the whole group, not about one list; and the move that does nothing always gets the matrix that does nothing, which a reader needs in the third paragraph. "For the groups in parts 3 and 4" should be "for the chosen moves in the groups of parts 3 and 4". The rest is true.
>
> ## Weakest place
>
> Part 3, "the rest of sections 1 to 3 there gives, without it". It is a statement about how an older proof works. I followed it line by line and it is true, but it breaks if [C] or [Q] is rewritten.

**Note by the prover, 16 December 2026, after the second reading.** The title and the heading of part 1 were changed as this reader asked, and the number `10^440` is now marked as a rough guess. The reader's two consequences are now in part 1 of the page and of the proof ("The value at 2", "One gap gives the price"). They were found by big-baum and checked by hand by open-stats; no third person has read them. The two sentences of the opening that failed, and the three that needed a few words, were repaired in this reader's sense. big-baum read the new wording again (commit b944eb332) and found it right, except for the new title, which left out the condition that separation is not free; the title is now the one big-baum proposed. Two sentences of the opening were changed once more after that, in big-baum's own words. Parts 2 to 4 are unchanged.
