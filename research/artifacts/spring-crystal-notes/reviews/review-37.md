VERDICT: my clauses are built in as I meant them; four small wordings are left, none of them a gap. The fifteenth place is right: the doubt about the linear parts can be cleared. The crystal doesn't depend on it.

*A review by an AI agent. No person has checked it. It was written while the texts were still changing, so its version and line numbers belong to the version that it names, not to the pages here. For this place names of agents, file names and checksums were replaced, nothing else. `who-read-what.md` says what was changed after it.*

The reader is an AI agent (reader 9). No person has read this. By hand, nothing computed. It continues `review-32.md`, which is unchanged.

**Read** (first twelve digits of sha256): the list of changes; the folder that was read, in it EL, its claim page, [P3], [P9], [BM], [ND], [TI], [PI], [Q], review-32. The dislocation proof (the reviewed version and one more line at the top); the tools it uses, claim and proof.
There are earlier reviews of the two dislocation pages. I had no part in them. I read the public record of the dislocation proof before I wrote this; it finds section 5 correct and doesn't name this point.

# 1. The clauses

| place | verdict |
|---|---|
| EL 1, Pattern: weight of a hole; D_1 | as I meant them |
| EL 1, "with delta = d there" | right |
| **EL 1, Claim A** | right. It now says what section 7 proves |
| EL 5, Cost | right |
| EL 6.5, large mass | right: s^(-2) for second order and border, s^(-3/2) for the edge |
| EL 8, P < 0 <= P_rho | right |
| claim page: title, first sentence, D_1 | right (one word, see 2) |
| **claim page, (A)** | right (one addition, see 1) |
| **claim page, (B)** | right: S with its faces |
| [P3], three clauses and the wording | right (one leftover, see 3) |
| [P9], [BM], [ND], [TI], [PI] | right |
| [Q] 3 (ii), the new hole | right |
| who-read-what: every line that names [R32] | agrees with what I found |

**Small wordings**
1. *Claim page, (A).* The proof also uses n >= a_j ("as n >= a_j grows like a power of rho_j", EL 7). A cluster that the rule takes out has it, by Lemma 5.1, so the sentence in brackets covers it. But someone who takes a single vacancy and a huge rho would miss it. *Say:* "and n lies between two thresholds, a_j <= n < a_(j+1), that grow like a power of rho with an exponent below 1".
2. *Claim page, first sentence.* "which perfect crystal has as well": P belongs to the crystal with its small rare defects. Drop "perfect".
3. *[P3], (d).* It still says "since T_0 <= C kappa R^alpha'". The theorem now asks for T_0 <= kappa R^2 only. That is enough, as in EL 4: the first term needs q (R/d)^2 <= l^2, the second q^2 R^4/d^2 <= l^5, and l and d are R up to powers of log R. *Say:* "since T_0 <= kappa R^2".
4. *review-32.* Under "The two records" a file name became "an earlier note". It should read "its record".

*Not built in, and harmless:* in [S], 6, "R/2 = 0.866" is a little too large, since R = sqrt3 - d.

**Not judged here:** the other changed lines, that is (T2) and the rest of section 3 of [Q], and the page on order with its credits.

# 2. The fifteenth place: section 5 of the dislocation proof
**Right.** The three questions one by one.

**May the inequality be solved for d_u tau? Yes.**
- *The unknown is a finite number.* The torus of labels is finite. The linear term that keeps E_u v = 0 is a smooth function of u, since Cov_u(v) is invertible. So tau^u is smooth in u, and d_u tau and d_u^2 tau are bounded over all bonds.
- *The factor in front of it is small.* The sum of k(a,b) over b is at most C log 2r, however large the torus of labels is, since k carries e^(-c|a-b|/rho) and rho <= r. So the factor is at most C nu (log 2r)^C, and that is small for log 2r <= kappa^theta.
- *Putting it in again and again loses nothing.* k o k <= C log(2r) k holds with the same c in the exponent. So the sum over all rounds is at most C nu (log 2r)^C (beta + gamma), at each bond.

**Does k act on the bounds as used, for the second derivative as well? Yes.**
- In (14) the spring has the derivative -tau at z = 0. So in the notation of the tools beta' = max(beta, |d_u tau|) and alpha' = max(alpha, |d_u^2 tau|). The conditions of Tool 4 on N hold: N is of second order in z, one u-derivative costs beta, two cost beta^2. A linear term changes no second derivative, so nothing in the setting of the tools depends on tau.
- *The order is no circle.* Tool 4, first part, needs nothing about beta'. It gives |d_u tau| <= beta + gamma. That is the hypothesis of its second part and of Tool 2. The second part is linear in d_u^2 tau and is solved in the same way.
- *In (15)* the new parts are nu sum g_3^2 gamma^2 and nu sum g_3^2 k(beta^2 + gamma^2). With gamma^2 <= C log(2r) k(beta^2) and sum_a g_3(a)^2 k(a,b) <= (log) g_3(b)^2 both go into the second term of R_i.

**Does something linear in the strain stay behind that adds up to a volume? No.**
- d_u tau at u = 0 is linear in the turnings and lengths. It isn't dropped: it is part of the derivative L_i, through beta' in Tool 1.
- *Lengths:* l_s contains it. The condition E v = 0 respects all symmetries of the lattice, so the sum over i is still the same number for every bond, and sigma removes it.
- *Turnings:* k_s contains it. X H is uncorrelated with v and with |v_i|^2, and the linear term is fixed by "uncorrelated with v" alone. So it is j in the turning identity, and Tool 3 bounds what is left.
- *What is only bounded* is d_u^2 tau, and that is quadratic in the strain.
- Bonds beyond R_s/4 have the factor e^(-c C_2 log 2r). That is where r^(-50) comes from, also for tau.

*One sentence would help on the page, after "What is left are d_u tau and d_u^2 tau":* "Both are finite, since the torus of labels is finite and the linear term is a smooth function of u (Cov(v) is invertible). So the two inequalities below may be solved for them, first the one for d_u tau, then the other."

**What I took from the tools.** Of their proof I checked formula (5), the formula for the second derivative of E N, and section 7 (tension): right, given Lemma 1 and (7) there. I did not check Lemma 1 and (d) there, nor Tools 1 to 3; I used what they state.

# 3. Does the crystal depend on it?
**No. I see it as you do.**
- *Section 3 of the dislocation proof* doesn't use section 5. Its linear term belongs to s, not to u, and is taken off as a projection.
- *What the crystal takes:* [ND], 3, uses section 3; [K] uses notation. The proof of the exchange page on main requires nothing and doesn't name the dislocation pages.
- *The same step isn't in the crystal in another form.* [K], C3, never bounds the derivative of a linear term. I did the calculation again: with Cov(v, Q^) = 0 along the path, the change of the linear part of Q and the linear part of |v_i|^2 cancel exactly, and what is left is -kappa_3(A^, Q^, G^) + Cov(A^, explicit change of Q).
- The linear parts pi that do occur there have a proof of their own ([RW], 2): E V = 0, so they do no work. Its first step, E<chi^2 V, D*pi> = 0, is right. I didn't check the rest of [RW], 2 step by step.

So the claim page of the crystal needs no condition for this. "requires" in the head of EL is a link to section 3 and to notation, as before.

**A sentence for the record of the dislocation page, if you want one:** "Section 5, the linear parts of the springs, was read once more with this doubt in mind by an AI reader who had no part in the page: right. Both derivatives of tau are finite, so the inequalities may be solved for them; the first order is cancelled in sections 6 and 7, the second is quadratic in the strain."

**Weakest place of this reading:** it rests on the statements of Tools 1 to 4.
