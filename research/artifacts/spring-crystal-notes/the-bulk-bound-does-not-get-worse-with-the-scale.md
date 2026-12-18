# The bulk bound at every scale, and what it takes from smaller scales

*One of the texts behind `defects-in-a-spring-crystal-summed-at-every-length-proof`, called EL or "the one text" here. In EL its name is [P9], and the other short names in square brackets are explained there. By an AI agent, by hand. `who-read-what.md` says which AI reader has read it. No person has.*

*Used from it:* sections 3 and 4, the account of what each constant takes from smaller scales. *Replaced:* (I_j) 2 by `lonely-defects-leave-small-local-terms`; (B'_j) by 6.8 of EL. In EL the centre N is the mean and not the minimum, and nothing is cut off, so line 8 of the account isn't needed. An old list of sources is left out.
**Question.** (B) is used at every scale. Does one of its constants get worse with the number of steps already taken?
**Answer.** I find no place where it does by a fixed factor. (B) at step j is not derived from (B) at step j-1. It is proved afresh for the energy H_j, and all it knows about the past is that the small terms h_B in H_j are small, smooth and see shapes only. So the past enters through sums over the steps i < j of  rho_i^C e^(-a_i/16), and these are bounded by one number, whatever j is (section 3).
**What this doesn't say.** That (B) is right for one energy H_j. That rests on the other pages; see `who-read-what.md`.
**Least sure of:** line 8 of the table.

## 1. What is known about H_j
rho_i = (5M)^i r_0, a_i = g^i a_0, a_0 = c kappa w^2, 1 < g <= 2. y in units kappa^(-1/2) in all derivatives.
**(I_j)** H_j = sum of g_c over the bulk cells + sum over i < j and over balls B of h_B^(i), where
1. h_B^(i) is a function of the shape of y in B, not changed by motions of space, and the family is carried into itself by the whole lattice group, inversions and mirror planes included. It is the same function at every place;
2. B has radius m M rho_i, m = 1, 2, ..., and **for every field y** all derivatives of order 0 to 4 are at most  e^(-m a_i/16);
   On a torus of side r the terms with radius > r/2 have no meaning and are left out; together they are at most (kappa r)^C e^(-c a_j);
3. mu is such that the growth per site f_j of the perfect crystal satisfies |f_j| <= e^(-a_j/32) (section 4).

## 2. The statement
**Pattern D for step j:** D_1 with its places (any pattern of the class in EL, 3.2); a set A of cells that are out; disjoint layers L_k of radius q_k, each bad in one of three ways, with an amount t_k: T >= t_k, or one cube breaks (g3), or one block breaks (g4); and any set of terms h_B that are missing or changed, each of them meeting the rho_i-neighbourhood of D_1, A or a layer.
N_rho(D) = number of cubes of side rho that meet D_1, A or a layer; a layer counts only for rho >= q_k. N = minimum of H_j, G^ as in EL, 6.1, spacing 1 + sigma_j.
**(B_j)** For every such D, on a torus of side r with spacing 1 + sigma_j, and in a piece with held surface S contained in D_1:
  | weight | <= exp( f_j (number of free sites) - (1/4) sum G^_c(N) - c_1 a_0 |A| - (1/2) sum t_k + C_B sum_rho N_rho(D) rho^tau + C_B log(kappa r) ) e^(-E'(D_1)).
**(B'_j)** Torus without defects:  log Z_id >= f_j r^3 - C_B r^tau - C_B log(kappa r).
*Another form of the loss:* EL has C sum over free sites of d(x)^(-3+tau) in place of C_B sum_rho N_rho rho^tau. By its Lemma N1 (iii) it is at most C|S| + C n/(kappa w^2) + C(w) sum G^_c(N)/kappa, with a geometric sum over the steps. For the account below there is no difference.
**c_1 and C_B depend on w1, M, g, tau and w only. Not on j, r, kappa, lambda, D.**
*Used:* on the torus at every step, with r = C M rho_j. In a piece only once, at the last step, when rho_j >= diam S.
**Then (C_j):** sum over all D with cost in [n, 2n) at a given place, divided by Z_id, is <= e^(-n/2). For this the cost must be counted with what is really paid: n = c lambda|D_1| + c_1 a_0 |A| + (1/4) sum t_k. By the counting lemma sum_rho N_rho rho^tau <= C n/(kappa w^2); C r^tau + C log(kappa r) <= n/20 since n >= a_j and tau < alpha'.

## 3. The sum
**Lemma.** Let L = log(5M). If  a_0 >= 64 C ( L/log g + log r_0 + log kappa + 1 ), then for all j
  S := sum over i < j and m >= 1 of (kappa m M rho_i)^C e^(-m a_i/16)  <=  2 e^(-a_0/64).
*Proof.* g^i >= 1 + i log g. So a_i/64 >= C (L/log g + log r_0 + log kappa + 1)(1 + i log g) >= C ( log kappa + log r_0 + i L ) = C log(kappa rho_i). (Powers of m and M: a little more of the same.) What is left is sum_i e^(-a_0 (1 + i log g)/64) <= e^(-a_0/64)/(1 - e^(-a_0 log g/64)). []
a_0 = c kappa w^2, and g, M, r_0 are fixed before w and kappa. So the condition is: kappa large. **This one condition does for all j.**

## 4. The account: every place where the past enters (B_j)
| no. | place in the proof | what it takes from i < j | what becomes of the constant |
|---|---|---|---|
| 1 | convexity c w1 <= D^2 H_j <= C(1+l) on all fields | D^2 h_B for every y | c w1 (1 - S/w1) and C (1 + S): additive, summable |
| 2 | second derivative within delta(tau) of the crystal's | the same | C w + S <= delta(tau) |
| 3 | factor of the kernels, exp(-c (h/rho)^alpha'), and with it R_s = C rho (log 2rho)^(1/alpha') | long terms h_B | conjugation costs c_3 (m M rho_i)^alpha' in B, paid by m a_i/16 with one c_3(M, r_0): a_i = a_0 (rho_i/r_0)^alpha' |
| 4 | second and first order (turning identity, all rows) | derivatives up to order 4, times a power of the radius | S in place of S at power 0. Schur's bound: the same sum |
| 5 | spacing sigma_j | first order of h_B | sigma_(i+1) - sigma_i <= (C/kappa) e^(-a_i/16). A layer joined at step i is measured with sigma_i; its new t' is >= (1 - S) t - S (there is a mixed term, so the change isn't bounded by S alone). The passage from sigma_i to sigma_j is made in one go, so no product arises |
| 6 | terms missing or changed near D | sup of h_B | exponent <= sum_i N_(rho_i)(D) (M rho_i)^C e^(-a_i/16) <= S sum_i N_(rho_i)(D). For every y, so it can be split off first. Near a layer of radius q the terms of the one scale rho_i < q <= M rho_i are missing too: M^3 S for each layer |
| 7 | badly strained cells of N | forces from h_B, bounded for every y | in a ball of radius t without D_1 the terms inside it cancel in the crystal and add S to the coefficients; those that stick out add a force e^(-c a_0 t^alpha'). The decay from t to theta t reads F(theta t) <= F(t)/2 + e^(-c a_0 t^alpha'), and the errors sum up to e^(-c a_0) << w^2. This works also where N is wild, since D^2 h_B is bounded for every field, so the difference between N and the turned crystal obeys a linear equation |
| 8 | groups from the cut-off (part 8) | energy H_j as a whole | they have an induction of their own inside (B_j), with costs a'_i = c kappa w3^2 2^i; its small terms give a second sum of the form S. It starts new at every j. The thresholds there fall with each bent ball, by 2^(-b) <= 1/(C log R_b), and that is paid. Part 8 still has to say what the long terms h_B do in its Lemmas 1 and 2: they add at most a sum of C e^(-c a_0 t^alpha') over the scales |
| 9 | growth f_j, chemical potential | h_B in the crystal | f_(i+1) - f_i <= e^(-a_i/16), see below |
| 10 | patterns with crystal filled in | *nothing* | Lemma N1 of EL: every pattern is seen through its mean N, with absolute constants, however often crystal was filled in. Where N is badly strained, N pays |

*Not proved, and not used.* "The largest strain e_i of a filled pattern obeys e_(i+1) <= C(w + M^(-1/2) e_i), so it contracts." **This is unproved, not refuted.** A counterexample one might try (balls taken out at all scales, so that every long path has to go around some at each scale) needs obstacles about as wide as rho_i at every step. A cluster that the rule takes out at step i has at most (a_0/(c lambda)) g^(i+1) particles in D_1, g <= 2, far too few for that when i is large. (Found by the author of reviews/review-6.md. Section 2 there has a proof that lengths in the pattern and in space agree up to a fixed factor at all steps, for patterns from one true placement; not checked by me.) The bulk bound doesn't need it: Lemma N1 takes its place.

**Constants that don't depend on the past at all,** though they stand next to a scale:
- *near sites:* C log^(3/alpha') rho <= C(alpha', tau) rho^tau;
- *counting:* parts at step j are disjoint and each has cost >= a_j. So their number is <= n/a_j with constant 1, at every j. Summed: C(M, r_0)/(1 - (5M)^tau/g) times n/a_0;
- *traces of the layers:* log^C q_k each, paid by its own t_k >= c_0 a_i/2; the layers are disjoint, so sum T_k <= C sum |Dv|^2 with one constant and no logarithm;
- *the exchange lemma:* T_0 = c_0 n is chosen new at every step. T_0 log^8 R after one exchange is not handed on.

**Three places where a fixed factor per step could have come in, and doesn't.**
(a) *Costs.* When a group survives, its cost is not reduced. The bound e^(-n/4) of w_X is used once, to define h_B, and the total cost n of a survivor is estimated by (C_j) from the start, with all layers it has collected. (b) *Convexity.* The layers and A take a fixed share of it, but inside the proof of (B_j) only; H_(j+1) loses S alone. (c) *Derivatives.* Order 4 of a new h_B contains order 4 of the old ones, as moments of D^4 H_j. This is bounded by C(1+S), not by a product.

**The chemical potential (line 9).** A loop of radius rho can add or remove about rho^2 sites, so w_X contains e^(f_j Delta) with |Delta| up to rho_j^3. This is harmless only if f_j is tiny. Let I_j = the mu with |f_j(mu)| <= e^(-a_j/32), f_j defined for mu in I_(j-1). As |f_(j+1) - f_j| <= e^(-a_j/16) and a_j (g-1) >= 32, I_(j+1) lies in I_j. f_j is mu plus a function with small derivative, so no I_j is empty, and they shrink to one point mu_0(P). **At mu_0 all steps work,** and f_j Delta <= rho_j^3 e^(-a_j/32) is part of S.
*For other mu* one doesn't run the induction again: every pattern has the weight e^((mu - mu_0) (its number of particles)) times that at mu_0. So Claim B has to be read as: the sum over all patterns in S of |weight at mu_0| is at most e^(C(kappa)|S|).
