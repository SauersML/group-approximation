VERDICT: section 2 is right, and its constants don't depend on the size of the box. Two repairs are needed around it. (A) Lemmas 1 and 2 don't say that the sizes fall off beyond rho; without that the sums over sites grow with the box. (B) Section 3 (b): the start value for pi is missing, and "absorbed again" doesn't give it. Both repairs are short and written out below. All rows of C4 then hold with the powers of [K]. Nowhere is independence used, and no power of a length is lost except the tau's.

*A review by an AI agent. No person has checked it. It was written while the texts were still changing, so its version and line numbers belong to the version that it names, not to the pages here. For this place names of agents, file names and checksums were replaced, nothing else. `who-read-what.md` says what was changed after it.*

Read: second-order-sums-for-springs-with-moments, all, line by line; heat-kernel-sums-for-a-crystal-of-springs, C1 to C7. By hand, one AI reader, nothing computed, 17 December 2026. Taken as given: the Theorem and Lemma C of rare-soft-cells-leave-the-heat-kernel-of-springs in the bulk (own reading), and (H).

## 1. Section 2
**The equation for the hat:** right. E V = 0 gives E D V = 0, so A may be taken off, and pi_e = E[(a-A)_e D_e V] is a fixed number for each e.
**Step 1, (1): right.** Redone:
- *G = (a-A)y* has moments <= C delta because y is fixed. The V_0 part: C delta R^(3/2-g_0+tau).
- *Neighbouring shells:* L + Hess >= c_0 D\*D, so D S D\* <= 1/c_0 on L^2. No kernel, no loss.
- *r > 8R, late times.* |W(r^2)|_2 is a supremum over start vectors g. For each g the energy of the solution is <= 1/2, and Lemma C gives (r/T)^(5/2-eps) for one piece of length r^2. X belongs to the path and to (i,t), not to g, so the supremum does no harm. (T/r)^2 pieces: (r/T)^(1/2-eps). Right.
- *From r/4 to 4R* and the average over the time R^2: R^(-2) . R delta . (R/r)^(5/2-eps) r = delta (R/r)^(3/2-eps). Right.
- *r < R/8:* S is self-adjoint, the source D\*G(v_t) is random but has moments, pi^r is fixed. Right.
- *Absorbing:* the weights R^(g-3/2) work, as |g - 3/2| <= 3/2 - 2 tau < 3/2 - eps for eps < 2 tau. The constant is about delta/(2 tau - eps), so delta comes after tau and eps.
**Why it is allowed here and not in the rows:** every random factor stands next to a fixed one. The unknown pi comes back in l^2 with the same exponent 2, not with 2q. That is the new point, and it is right.
**Uniform in the box: yes.** Only ratios of radii enter. *One clause to add:* for T larger than the side of the torus e(Q_T) is no longer <= T^(-5). There e^(-sT^2), or the gap of the torus, makes the late pieces tiny.
**Step 2: right.** The mean of |pi|^2 over a ball is <= C delta^2 times E of the mean of |DW|^2 there, so it is absorbed at every scale with a ratio only. The start value at r ~ h: neighbouring shells by energy h^(-3/2) p_h = h^(-g), the others by the Theorem. The loss h^(5 tau/2) at the end occurs once. **Step 3: right.**

## 2. Repair A: the decay beyond rho
The sums of [K] run over sites "within rho". There every kernel carried a factor e^(-c h/rho). Here only the kernels do; Lemmas 1 and 2 give pure powers. On a torus of side 4d, d as large as one likes, sum_i |y-i|^(-3/2) is d^(3/2) and not rho^(3/2). *It doesn't follow at once from the factor of the kernels:* pi solves an equation, and neighbouring shells are coupled without any decay.
**Repair.** Add to Lemmas 1 and 2, for a fixed N:
> "All sizes carry the factor (1 + h/rho^(1+tau'))^(-N)."
*Proof.* Put R^(g-3/2) (1 + R/rho^(1+tau'))^N p_R in place of R^(g-3/2) p_R.
- Neighbouring shells: the weights differ by at most 8^N. So C delta 8^N < 1/2 is needed: **delta comes after N.**
- Far shells, larger radius r <= rho^(1+tau'): the weights are comparable to 1, (1) as it stands.
- Far shells, larger radius r > rho^(1+tau'): use the Theorem. It costs r^tau and gives (1 + r/rho)^(-N') for every N'. As r^tau <= (r/rho)^(tau(1+tau')/tau'), a large N' pays for it.
Step 2, Step 3, (2) and (3) keep the factor, since (1+x)(1+y) >= 1+x+y.
*Consequences.* The sums over sites go up to rho^(1+tau') and lose rho^(C tau'). There is rho^(1/2) to spare. At the edge one needs d much larger than rho^(1+tau'): **so call a site bulk if d_i >= rho^(1+2 tau').** Then the edge gives d^(-c tau' N), N after tau'. Near sites cost d^(-3+6tau') in place of d^(-3+3tau').
*My own remark on the edge* (second addition to review-10.md, place 2 (i)) used the factor of the kernels only. It needs the same line.

## 3. Repair B: section 3 (b), the start value
W = R V(v_(T^2)) + int R D\*pi. Going down from T to h^tau pi is absorbed, right. But at r ~ T one needs n(T) <= h^(-1+C tau) max|V|, and there int R D\*pi is still unknown. By the Theorem it is <= C T^(1+tau) max|pi|, so one gets max|pi| <= C delta h^(C tau)( h^(-1) max|V| + max|pi| ), and delta h^(C tau) isn't small. This is just the loss that section 2 avoids.
**Repair: test the equation of V itself with chi^2 V,** chi = a cut-off in x on B(c,2r), r <= h/8:
> "E<chi^2 V, L V> = sum chi_x^2 E|grad_v V_x|^2 >= 0. And E<chi^2 V, D\*pi> = <chi^2 E V, D\*pi> = 0, **exactly,** because pi is fixed and E V = 0. So
>   E sum_(B_r) DV.aDV <= C r^(-2) E sum_(B_2r) (1+l)|V|^2,
> and the mean of |pi|^2 over B_r is <= C delta^2 r^(-2) max|V_x|_4^2, for all balls in B(e,h/2) without a or i."
(It is the trick of Lemma E in part 11, now for V.) With this, shell by shell around x:
  |int R D\*pi|_q <= C sum over r <= T of r^(-2+tau) r^3 (delta r^(-1) max|V|) <= C delta T^tau max|V|.
So |W|_q <= C T^tau max|V|_(2q), and Lemma B gives n(T/4) <= C T^(-1+C tau) max|V|. Then your step down, and (3) follows. (3) has |V_x|_4 at least on the right side, which |V_x|_(2q) covers for q >= 2.

## 4. The rest of section 3
- *(a):* right. grad V has no pi. Two legs with a D each: int (sqrt t+x)^(-4) (sqrt t+y)^(-4) dt with the fast decay gives (x+y)^(-6). With K: r^(-12+6-1) = r^(-7), root r^(-7/2). m = 7/2, 5/2, 3/2: right.
- *(c):* right. A: -2 -> V -3/2 -> DV -5/2. Q_a: DV -2, V -2, DV -3, V -5/2, DV -7/2. b: DV -3, V -3, DV -4, V -7/2, DV -9/2. The parts of the sum in (2) near a or i are never larger. q is doubled a fixed number of times.

## 5. C4, row by row
In each row all factors are functions of the same v. Inside a factor with several legs all kernels run along the same path. **Everywhere only Hoelder and |E[.|v]|_q <= |.|_q are used, never independence.** Sums redone with the exponents of section 3:
| row | my count | loss |
|---|---|---|
| 1 | rho | tau |
| 2; part pi | rho^(3/2); rho | tau |
| 3 | rho^(3/2) | tau |
| 4, leg D_a; part pi | rho^(3/2); smaller | tau |
| 4, no D: grad V_K . grad V_A | rho | tau |
| 4, no D: grad^2 V_K from D^3 K; from Phi'''' D V_K | rho^(3/2) each | tau |
| 4, no D: grad^2 V_K from Phi''' D grad V_K, three versions | rho^(3/2) each | tau |
| last term | rho^(3/2) | tau |
The parts of grad V with the small factor (sum over e) are smaller in rows 2 and 4; I did these, not every such part of row 4 with three legs.
- *Leg without D:* E F_a Psi = Cov(F_a, Psi), as the hat takes the mean of F_a off. S D_a\*F_a' has the size |z-a|^(-2+tau) by the Theorem. grad^2 V_K needs only what is known by then: no circle. Right.
- With ds ~ rho^(-2): rho^(-1/2 + C tau + C tau') in sum. No logarithm, no length.

## 6. Section 5
C1, C2, C7: right. C5, Lemma F: the right side for grad f contains Df only, and f = S 1_i needs no hat; three factors in the trace. Powers -3 and -7/2: right.
**Terms h_S and pi:** pi then also contains E[B D V], and B isn't local. In (1) the field G = (a-A)y + B^T y leaves the shell, with the weights omega of [NC], 5. Harmless, but one line should say it.

## 7. Order of the constants, with the repairs
w1; tau, tau'; N; eps; theta, beta_\*, delta; then as before.

## Not checked
(H); near sites; the Theorem for a or b next to defects. My two repairs are read by nobody.
