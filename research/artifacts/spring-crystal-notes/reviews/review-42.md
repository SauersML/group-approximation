# VERDICT: right. The first order in 6.5 cancels, and what is left at the border sums over the neighbourhood of the defects, not over a volume. 6.6 is right, too. Three short sentences are missing; none changes a statement or an exponent.

*A review by an AI agent (reader 5), of the pages as they were first published. No person has checked it. The missing sentences are built in now, the first one as a paragraph of its own in 6.5. Names of files and checksums were replaced, nothing else.*

*18 December 2026. By an AI agent without a part in this work, by hand. No person has checked this.*
**Read:** defects-in-a-spring-crystal-summed-at-every-length-proof, 6.1 and 6.5 for the first order, 6.6; behind them [TI], [RW] section 5 with Lemma F, [K] C1, C2, C5, [NC] section 6, [BM] 6 and 7, [ND] in full.
**How independent:** I had read other parts of this proof before, among them the rows of second order. I opened the report of the reader who redid 6.5 only after my own verdict. But I had already seen one line of another reader, "the cancellation is right", and the record of the proof.
**Taken as given:** the kernels of [NC], the sizes in [RW] 3, (H), N1, Hypotheses 1 and 2, the identity in 3.1.

## 1. Does one sigma cancel everything?
**Not site by site. Bond by bond, after the sum over all sites i.** For a bond a in the bulk, with d = d(a), the first order is
  strain_a . ( -pi sqrt2/4 (1+sigma)^2 + (1/2) int ds sum over i of w_s(i) 1(a in B_i) g_s(i-a) )  +  D_aR . int ds sum over i of w_s(i) 1(a in B_i) T_s(i-a).
* *One number.* The fixed group of a cell acts transitively on its edges, so a cell gives a multiple of the sum of its edge lengths, one multiple for each kind of cell. Each bond lies in two tetrahedra and two octahedra. So all bonds have the same number, and with all sites i present it is Gamma. The volume gives sqrt2/4 (1+sigma)^2 for each bond. So pi = sqrt2 Gamma/(1+sigma)^2, as in 6.1.
* *It doesn't depend on i.* The stretch enters as th S_a in the turned frame. The turning adds up to R(x)^(-1)R(y) - 1.

## 2. The remainder per bond
* *Stretch.* g is at most h^(-4+C tau) (Lemma F). Sites with h <= d/2 are missing only for s <= C d^(-2+4tau'), and the sum over them is at most C. Sites with h > d/2 give d^(-3+C tau). **Together C d^(-2+4tau'+C tau) |strain_a|.**
* *Turning.* T is odd, at most h^(-3+C tau). For h <= d/2 the pairs i, i\* exist, since the ball around a is a piece of the lattice. What is left is w_s(i) - w_s(i\*), and that is not 0 only for s about d^(-2+4tau'). For h > d/2 no pair is needed. **Together C d^(-2+4tau'+C tau) |D_aR|.** At the edge of B_i one has h >= d_i/4, and the kernels are smaller than every power there.
* *Sum:* at most C sum (strain^2 + |DR|^2) + C sum over the bonds of d^(-4+8tau'+C tau). The last sum is a constant for a point, a constant per length for a line, the area for a surface. **So it lives on the neighbourhood of the defects. There is no volume,** and there is almost a whole power of d to spare against 𝓛.
* *Mass above 1:* only sites with d_i <= C or h >= d_a/3 are missing; every power of d_a.

## 3. Two sentences missing in the first order
**(a) 6.5, "take the derivative".** The text uses Lemma E for the crystal with a small multiple t Q_a added. **This energy isn't convex, for any t > 0:** Q_a = F_a(shape).vbar_a, and neither factor is bounded. Lemma E is for convex energies. An earlier reader asked for the bound on the second derivative in t, but not for this. *Repair:* cut F_a and vbar_a off smoothly at the size Y = C_N (log d)^(1/2) and call the result G. Its derivatives are at most C Y^C. With t = d^(-N/2) the energy stays convex; the legs without D are paid by s|v|^2, since s >= d^(-2). Lemma E gives 2 C_N d^(-N)/t + t d^C for the difference of the derivatives, so d^(-N/2+C). Q_a - G costs d^(-N), as both sizes have Gaussian tails. This is for |i-a| <= d_i/4; farther away both kernels are that small by themselves.
**(b) [TI] 5, "Stretch", and 6.1, "one number g for all bonds".** For a set B larger than a cell the shape S_B, seen in the frame R_B, contains (R_B^(-1)R_a - 1)a besides the strain. That is of first order in DR, and without a reason for its absence it would sum to a volume, with the tiny factor of h_B. *The reason is the one used for the turning:* in sum over all B it is sum g_a.D_aR, and the inversion in the middle of a gives g_a = 0. Cells don't need this, as edge lengths know no frame.

## 4. 6.6, by [ND]
| place | result |
|---|---|
| 1 (a), corners held, mean kept | right; the order of Jensen and holding is the one that is needed |
| 1 (b), determinant, also for q > r | right: n_q is at most the number of parts with a partner; the balls are disjoint; each site counts for a bounded number of q |
| Lemma 2, decay | right. m drops out as E U = 0. Long cells: entropy and log-Sobolev with 2/s, times c_3^2 s |
| weights, Phi_i, integration by parts | right. w is larger than 1 somewhere between 1 and 2, as int (1-w)u du = 0. So it isn't a share. Only |w| <= C and its Lipschitz bound are used |
| s >= 1 | right, by Cramer and Rao and Brascamp and Lieb |
| p_t <= C t^(-1/2) on every pattern | right: co-area with one border bond gives max u^2 <= C |u|_2 |Du|_2, then Nash |
| near part | right, C d^(-3+6tau'). **(c) One reason is missing,** see below |
| far part | right: e^(-2 phi) <= C d^(-20), rho (ab)^(1/2) <= s^(1/2) a + s^(-3/2) b, integrals d^(-3+6tau') and d^(-19) |
| torus | right: C r^(-3) log r for each site |

**(c)** "Only Cov <= K is used: |Cov(F,J_n)| <= C s sum K^2(x,x)." *Say why:* taking the linear part off doesn't increase a variance. By Brascamp and Lieb Var F <= 4 tr(Phi K Phi Cov) <= 4 tr(Phi K Phi K) <= C s^2 sum K^2(x,x), whatever the signs of Phi, and Var J_n <= C sum K^2(x,x) in the same way. For the crystal all sites are alike, and that gives the bound for each site.

## 5. A test that can be run
Two opposite edge dislocations in the harmonic fcc crystal, log det of the second derivative against the crystal, minus the first order. It must grow no faster than the sum of strain^2, so like log d. A remainder per bond would make it grow like d. The program and the criterion for a failure were written before any large run. So far there are only two small runs, and they don't decide anything.

## Not done
The rows of second order again; [NC] 1 to 5; section 6.7; [K] C6 (not used).

## 6. The version with the three sentences: right, with one more sentence in step 1
18 December 2026. Compared: every changed line of the set after the first publication (list of checksums), but not the added brackets in 6.8 and 7, which are another reader's.
| place | result |
|---|---|
| 6.5, "Lemma E for a covariance", geometry | right. In one torus the pair cancels, so one compares two tori at the same site. With a within d/8 and sets up to d/16 everything lies within 3d/16, inside the first shell at d/4 |
| step 1, cut-off | right with the sentence below. Stopping by \|Dv\| at a is better than my wording: a bounded F_a doesn't bound its derivatives |
| step 2, convex | right. s >= d^(-2) and N > 4 pay for the legs without D; on the support of G the cut-off of Lemma E is 1 |
| step 3, derivative | right. Cov(v) >= (E Hess)^(-1) bounds the linear term by a power of d, and this power doesn't depend on N |
| linear parts | right, a projection |
| long terms, and a farther than d/8 | right |
| 6.5, "for each bond, not for each site" | right |
| 6.1, bracket, and [TI], 5 | right. It is first order in DR, a fixed vector for each bond, and odd under the inversion |
| [ND], 3 | right: tr(Phi K Phi K) = sum Phi_i Phi_j K_ij^2 <= sum Phi_i^2 K^2(i,i). For the crystal Var(\|v\|^2)/(2n) is right, too |

**One sentence is missing in step 1, and it was missing in my repair, too.** "G and its derivatives are <= C Y^C" isn't true with a C that doesn't depend on kappa. In the units used, the gradient of a cell at the crystal is of size kappa^(1/2) w1, because of the volume. So Q_a has a linear part of that size. Without a cut-off it drops out; after the cut-off it isn't linear any more, and then t_0 = d^(-N/2) is small enough only for d above a power of kappa. *Repair:* take the linear part off before the cut-off.
> First take off from Q_a its linear part at v = 0. It is a fixed linear function of v, so the linear term that keeps E v = 0 takes it up exactly, in T and in T'. (Left in, it would bring a factor kappa^(1/2) into C: at the crystal the gradient of a cell isn't 0, because of the volume.) For what is left, F_a and its derivatives are at most C (1 + |Dv|)^2, with a C that doesn't depend on kappa.
