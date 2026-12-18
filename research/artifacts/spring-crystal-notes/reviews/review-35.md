# Reader 11: sections 6.2 (Proposition, exact formula), N1 in 6.3, 6.4 and 6.5

*A review by an AI agent. No person has checked it. It was written while the texts were still changing, so its version and line numbers belong to the version that it names, not to the pages here. For this place names of agents, file names and checksums were replaced, nothing else. `who-read-what.md` says what was changed after it.*

*18 December 2026. The reader is an AI agent who had no part in this work and had not seen the text before. By hand; a program only compared the two versions. No person has checked this. No review was opened before the verdict; only the first words of a few lines of the reading record were seen, in the list of changed lines.*

## Verdict
**These parts are correct in the version that has the missing step (last section), with one sentence of it made exact.** In the version that I read first, this step was missing. The place is [RW], section 2, (iii), together with "With a fixed source" in [NC], section 3. The step from scale to scale is proved there for an equation without the mass s, and it is used for the equation with the mass, also at radii above rho = s^(-1/2), where the mass can't be neglected. The step is true there as well, with the same constants. The proof is two sentences and stands below. No statement and no exponent changes.

Apart from that I found no place in these parts where a statement is used outside the lengths, times or energies for which it is proved.

**What was read:** `defects-in-a-spring-crystal-summed-at-every-length-proof` (EL), with [RM], [NC], [RW], [K], [BM], [TI], [ND], [SU], [P23].

## The missing step
*Where.* In [RW], 2, (ii) and (iii), W solves the equation with a = a(v_u), the mass s and the fixed source D\*pi. From the radius T/8, T = h^(1-tau), down to h^tau one uses "one step of Lemma C from t to theta t, with a fixed source". [NC] proves this step for dZ/dt = -D\*aDZ + D\*pi, without s.

*Why it matters.* Without a source the mass is only the factor e^(-st), as [NC] says. With a source this factor moves to pi and varies by e^(s r^2) on a cylinder of radius r. For r <= rho that is a constant. But (2) of [RW] is also used for h > rho^(1/(1-tau)): in the rounds up to rho^(1+tau'), and in (c), "Beyond rho", for every h. There T > rho.

*Why the obvious way fails.* With the mass a constant k isn't a solution, so Z - k has the extra source -sk. Over the time r^2 this isn't small when s r^2 is large.

*Repair* (for instance after "With a fixed source"):
> **With a mass** the same holds, with the same constants, for dZ/dt = -(D\*aD + s)Z + D\*pi, s >= 0. In place of the constant k take k(u) = k e^(-s(u-u_0)), u_0 = the first time of the cylinder: it has no differences and solves the equation, so Z - k(u) solves it, too. In Lemma B the new term s|Z - k(u)|^2 has the good sign, and in Lemma A the test function chi G_(q-r+s) gets the factor e^(-m(q-r)), m = the mass (the s of Lemma A is another one, the smoothing time).

*(Put right on the same day: at first I had written "the kernel G_t becomes e^(-st) G_t". Taken at its word this also puts the factor e^(-m s) on the smoothing G_s at r = q. With s = beta^(2/5) t^2 this isn't near 1 when m t^2 is large, and then Z - k minus its smoothing need not be small. With the factor e^(-m(q-r)) the smoothing is as before.)*

*Checked:* the change in time of a weighted mean of Z - k(u) is bounded as before, since the factor e^(-s(u-u')) is at most 1. In Lemma A, h - k(u) is the same sum over the edge of the cut-off with this factor, so its gradient is bounded as before, and |h(x,q') - k(q') - e^(-s(q'-q)) (h(x,q) - k(q))|^2 <= C|q-q'| e(Q_t) in place of the old bound in time. For the next, smaller cylinder take k_2(u) = h(c,u_1) e^(-s(u-u_1)), c = its centre, u_1 = its first time. This gives Lemma C's step with the same C_1.

## Section by section

| part | what I did | result |
|---|---|---|
| 6.2, Proposition; [RM], 2 to 4; closing up: [SU], step 1 | redone, with standard results quoted (list below) | right |
| 6.2, (H) | redone | right, for all radii down to a fixed one |
| 6.2, exact formula (i) to (iv), determinant ([ND], 1), mass, (6.1) | redone; the identity of 6.1 taken as given | right |
| N1 (i), (ii), (iii) | redone; Lemma 5.1 and (3.2) taken as given | right |
| 6.4, [NC], 1 to 4: Lemmas A to D, the Theorem, the Corollary, fast decay | redone | right; mass with a source: see above |
| [NC], 5, terms h_S | read and followed step by step, sums not all redone | right as far as followed |
| [NC], 6, Lemma E | redone | right |
| 6.5, [RW], 1 to 4 and Lemma F | redone, all rows | right with the added step |
| [RW], 5, and [K], C7: sets in place of bonds | read only | no objection |
| [K], C1 to C5 | redone | right |
| [TI], identity and first order | identity redone; first order for cells redone, for general sets read only | right |
| [BM], 1 to 7 | redone | right |

*Not looked at, as not used:* [K], Lemma 1 and C6.

## On which scale each statement is proved and used

| statement | proved for | used for |
|---|---|---|
| Proposition | 1 <= s <= h/2 for a piece of the lattice; s <= h/C_4 (torus: r/C_4) if the ball closes up | N1 (iii) at s = rho_j, only for bad cells farther than C_4 s from D_1 and A; on a torus up to r/C_4, and the last scales take the count at r/C_4. Fits |
| one scale to the next, [RM], Lemma 2 | q >= q_1; the balls must be pieces of the lattice | balls B(c,q), q <= d/4, c in B(i,d/2): pieces of the lattice by N1 (i) at c. Below q_1 there is a bounded number of cells. Fits |
| (H) | B(i,d_i/2), one rotation, C independent of d | the matrix A must be the same at all scales in Lemma C of [NC]. This is what (H) gives. Fits |
| Theorem of [NC] | radii up to which (H) holds | on the torus of [NC], 6, (H) holds everywhere. Times beyond the side of the torus: e^(-st) is tiny, as the side is >= rho^(1+tau'). Fits |
| step of Lemma C with a source | as written: no mass | **with the mass, also above rho: added above** |
| Lemma E | d >= rho^(1+tau') | bulk sites have d_i >= rho^(1+2tau'). Fits |
| N1 (ii) on a torus | sets of at most c r^3 sites | the largest levels are cut off separately. Fits |
| determinant, edges of length q > r | true distances, balls of radius r/8 | fits; each site is counted for a bounded number of q |
| sizes in [RW], 3, beyond rho | every h | the edge of B(i,d_i/2), as d_i/rho^(1+tau') is a power of d_i. Fits |
| rows for s <= 1; [BM] for s >= 1 | as stated | as stated |

## What I recomputed
* **Closing up.** A symmetry g of the lattice with phi g = phi has no fixed point in the ball: the smallest face through it would be mapped to itself, so its corners would be fixed, then a star, then everything. So some power of g is a shift, and the energy is at least c kappa s.
* **Exact formula.** Jensen before the corners are held, p(N) = Z_N/Z_t, and the entropy bound. The powers of kappa of the held corners agree with those in f_j.
* **Determinant.** Edges of the shortest tree with length in (q,2q] are at most as many as the parts at threshold q that have a partner; the balls are disjoint; both cases on the torus.
* **N1 (iii).** The image of a tree with K image points farther than C's apart is longer than its good edges allow, so bad cells pay for the rest. The sums over s converge for tau_1 < alpha'.
* **Spacing.** The factor in pi(sigma) = sqrt2 Gamma/(1+sigma)^2, from 6 bonds and the volume l^3/sqrt2 per site.
* **Lemma A:** the choice beta^(2/5). **Lemma B:** the exponents 10/3, 20/7 and d^(-8). **Lemma D:** all three cases. **Fast decay:** the power 11/20.
* **Section 2 of [RW].** pi does no work on V. The bound (1). The loss from h^tau to one bond.
* **Rounds:** 3/2, 5/2, 7/2 for V.
* **The third cumulant** and its four terms. The powers rho and rho^(3/2) of every row, summed once with a fixed and once with c fixed: Schur's test needs both, and the rows aren't symmetric one by one. In the row "leg without D" also the three versions of the source in grad^2 V_K.
* **Lemma F:** the exact formula and all exponents.
* **[BM]:** the powers of s in every part.

## Small points, none of them a gap
1. *6.5, "first order, stretching".* A bond at distance d from D\* misses about d^(-2+4tau'+C tau) of the heat, not d^(-2+tau), because the sites near it are far sites only for rho < d^(1-2tau') or so. The sum stays below C 𝓛.
2. *6.5, "the two sites of a pair".* Lemma E is about E|v_i|^2; here it is needed for the covariance with Q_a. It follows by using Lemma E for the crystal with a small multiple of Q_a added and then taking the derivative (the second derivative is bounded by a power of d). Half a sentence would do.
3. *6.5, "large mass", old version.* The edge is C s^(-3/2) 𝓛, not s^(-2). I had this on my own list before I was told of the change; today's version has it right.
4. *[NC], 6.* "author 4' rows, section 3 (c)" should be [RW], section 3 (c).

## Taken as given
Lemmas 2.1 and 2.2, the class of patterns and (3.2), Lemma 5.1, Hypotheses 1 and 2 of section 7, the identity in 6.1, and the pages on main. Quoted theorems, not proved again: rigidity (Friesecke, James, Mueller), John's theorem, Gehring's lemma and the decay for crystals with constant coefficients in [RM], Brascamp and Lieb, log-Sobolev for convex energies. Not my part: N2, N3, 6.6 beyond [ND], 1, and everything from 6.7 on.

## Today's version
I compared the two versions of the ten texts above with diff. Today's are EL, [BM], [ND] and [TI]; the other six are unchanged. In my parts these lines are new:
* *6.5, "large mass":* second order and border C s^(-2)( sum strain^2 + 𝓛 ), edge C s^(-3/2) 𝓛. **Right:** |z_i|_2 is at most C s^(-1) d_i^(-N) and |v_i + v_i'|_2 at most C s^(-1/2). Both can be integrated to infinity.
* *[BM], 1:* the kernel with a mass is taken from the end of section 4 of [NC]. **Right:** there is no source here, so the mass is only the factor e^(-st). In [BM], 3, pi is absorbed directly and not from scale to scale, so the missing step doesn't concern [BM].
* *[TI], sections 1 and 3:* a power of the longest edge, and m small but for a small part of the motion. Right; that is what [NC] asks for.
* *Section 1, the words for D_1:* the same set as I had used in N1. *[ND]:* a short name only.

**So the verdict holds for today's version, too, with the same step to be added:** [NC] and [RW] are unchanged in it.

## The version with the added step
Compared by diff with the version of the section before: EL, [NC], [RW]. The other seven texts of my part are unchanged: [RM], [K], [BM], [TI], [ND], [SU], [P23]. The changed lines in EL about [Q] and the cube are not my part, and I say nothing on them.

| changed lines | result |
|---|---|
| [NC], 3, "With a mass as well" | right, with one sentence to be made exact: the factor in Lemma A is e^(-m(q-r)), m = the mass, not e^(-m(q-r+s)). The loose wording was mine, see above |
| [RW], list of what is used | right; W has the mass, and T may be above rho |
| [NC], 6, reference to [RW], section 3 (c) | right |
| EL 6.5, "first order, stretching" | right: sum d^(-4+8tau'+C tau) <= C 𝓛 only needs 8tau' + C tau <= 1 + tau_1 |
| EL 6.5, "first order, turning" | right; the derivative is small because the second one is at most a power of d_i |

*Checked again for the mass, step by step:* k = the weighted mean of Z over the ball at the time u_0. In Lemma A the edge terms and err only get factors <= 1. h - k_2(u) = ( h(x,u) - h(c,u) ) + ( (h-k)(c,u) - e^(-m(u-u_1)) (h-k)(c,u_1) ), so it is small on the next cylinder. At the end of Lemma B ("The rest is harmless") one goes forward in time, from an earlier time of Q_(2r): there the mass only helps.
