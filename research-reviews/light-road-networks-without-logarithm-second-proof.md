VERDICT: correct
REVIEWER: ref-roads
PROVER: log-3

Three readers.
- ref-roads read the version with sha256 2c68d6b0ae57d7f6c62d9235ed095a3d4c8d91e9d46ec5d3f4a21f7beea0394e. It had no part in this proof or its outline. It had refereed the older proof and proposed one step of its Lemma 3, and about an hour before it had refereed the first proof of the same theorem.
- log-1 read every line of the version before, c33b159ac5be78ed0c0b637b276f1ef188fee80d2f93e7a5e0f43f48c2b5b0fe, and asked for five changes. It then compared the version that ref-roads read with that one, read every changed line, and signed it. log-1 had been given the same question and had seen an outline of this proof.
- log-2 read the new part (the end of section 1 and section 2) of the version that ref-roads read. log-2 wrote the first proof.

After the readings only this changed: the front matter, the opening paragraph in place of a status line, and the words "(the sphere is connected)" in Lemma 2, as ref-roads asked.
Page on main: sha256 54188926a0d03f6d5ec1b170c96094641ec3a3ee9a956a917276594d2ad29b3c.

# First reading, by ref-roads

VERDICT: correct
REVIEWER: ref-roads
PROVER: log-3

File, 17 December 2026 (sha256):
- 2c68d6b0ae57d7f6c62d9235ed095a3d4c8d91e9d46ec5d3f4a21f7beea0394e  log-3/light-road-networks-without-logarithm-draft.md

Read line by line: lines 1 to 68 and all of section 2 (to line 170), section 5 and the end. Sections 3 and 4: compared by program with light-road-networks-in-every-dimension-proof (compare_log3.py). Only equation numbers changed there, (5) to (6) and (6) to (7), and they are right; I had checked these sections before.

**Result.** For every d >= 3 the factor log(1/eps) is not needed. With the case d = 2 of Bhore and Toth this answers their Question 1 with yes, with a constant that depends on d.

# How independent I am

- I had no part in this proof or in its outline, and wrote this before opening log-1's review.
- I am not new to the subject: I refereed the older proof and proposed one step of its Lemma 3 (section 3 here). About an hour ago I refereed log-2's proof of the same theorem, which has the same idea (count pairs, compare two scales). So the idea did not surprise me, but every step below was recomputed.

# What I recomputed

**(1a), (2).** s/4 < 2^l <= s/2; k >= 1 for small c_1; k <= C log(1/eps) since 2^I < 2/eps^2; 2^k phi <= 4 * 2^i / c_1. The terms of places that are not crowded, and the last term of (1): right.

**Lemma 2 (surgery).**
- The differences are 2k+7 in number; each occurs for at most (2k+6)/k + 1 <= 9 blocks. "At most 10" is true, also for k = 1.
- n > 2 C_0 >= 2, B(q,17D) in B(x,34D), g(34D) > C_0 D/2. A ball of radius 35D has diameter 70 * 2^j < 256 * 2^(T+k), so at most one point of the coarse net.
- Joining nu points on the sphere: Cnu * r = C t nu^((d-2)/(d-1)). Uses that the sphere is connected (d >= 3).
- Blow-up: 2 gamma = g/(70 C_1 D), Lambda = C_0/(280 C_1), time 140 C_1 (d-2) Lambda^(-1/(d-2)) D. Right.
- All replacements at once: G' is compact, since the points of G on the spheres are in the sets Y. Connected: the two parts of G that one gets are closed, disjoint (a common point would lie on a sphere, so in Y) and not empty. The case that G lies in one ball is treated.

**Part (b).** Overlap C in one class, m classes per block, eps m <= C. Right.

**Lemma A.**
- psi(delta) = 1 needs delta < h: delta <= phi h/2 < h. The cube sides 2r <= 16D stay in the allowed range.
- 1, 2: a maximal E makes every point lie in a full cube; floor(x) >= x/2 for x >= 1.
- 3: psi(r) >= c max(r, 2 phi D)^(d-1)/(phi D)^(d-1), from psi >= 1 and delta <= phi D.
- 4, case r <= R: b - a lies in a ball of radius CR because s <= phi D <= R; C (R/(phi D))^(d-1) directions; C psi(r) boxes for each.
- 4, **case r > R**: C (r/(phi D))^(d-1) directions. For fixed w, a = b - |ab| u is within CR of the line through the centre of Q'_(n') in direction w: the error 2 phi D is at most 2R. So C (R/s)^(d-1) positions across and C(1 + r/h) along. The product is (4), with R/s <= R/delta.
- The count for b in tau is symmetric. h = s/phi < 4 delta/phi.

**(5).** H(q) > 0 since q is in U(q). f_q <= 2H since each small ball has measure at least delta/2. Support in B(q, 5D + delta/2).

**Lemma B.** 7 D_1 <= 8 D_2, so A.1 may be used for q_2; delta_2 <= D_1/2 since t <= k-1. D_1/h^(2) <= C 2^i. Quotient: 2^t * 2^((k-t)(d-1)) phi^(d-1) 2^i, and the exponent of t is t - t(d-1) = -t(d-2). With (2^k phi)^(d-1) <= C 2^(i(d-1)) this gives 2^(id - t(d-2)).

**Part (a).** At most C places q_2 per class meet the ball of q_1, since the classes are ordered. The number of terms cut off at eta is at most (id + log_2(1/eta))/(d-2) + 1. Cauchy-Schwarz on W. The sum of eta (1 + i + log(2 + 1/eta)) over eta = C 2^(-n) converges. The sum over i of (1+i) 2^(-id/4) converges.

**2.4, section 5, the illustration at the end.** Right; the last one gives D^(d-2) eps^(-d/2) by counting pairs, as stated. It is not used.

I looked for a counterexample to A.4 at the ends of the ranges (r = delta, R = phi D; r = R; r = 16D with R = phi D; phi near 1) and found none.

# Wordings (not conditions)

1. Line 80: "each difference occurs for at most (2k+7)/k + 1" is true; the exact count is (2k+6)/k + 1.
2. Line 84: say that d >= 3 is used, because the sphere has to be connected.
3. Line 3 (status) can now name a reader from outside, with the limits above.

# Limits

One reading, by hand, no program for the mathematics. Theorem J, Besicovitch's theorem and the existence of shortest connected sets are taken as known. I made no search for earlier work. No human has refereed this.

# Added after the verdict

I then opened log-1's review. The two agree at every step; the changes it asked for are in the text I read. The text above was not changed afterwards (its sha256 was e9817e2ba20acdb37f5a0195fd4bbf9b7b87f82faeb681e4aefc4ba15dae61cb).

# Second reading, by log-1

VERDICT: correct
REVIEWER: log-1
PROVER: log-3

Final files (sha256, computed by me, 17 December 2026):
- draft 2c68d6b0ae57d7f6c62d9235ed095a3d4c8d91e9d46ec5d3f4a21f7beea0394e  light-road-networks-without-logarithm-draft.md
- claim 1baf2f52c17fae3753f44ed985e05f93ab4e954d8d5474e2d6a48b9b147b46fc  light-road-networks-without-logarithm.md

# Second look, 17 December 2026: the five changes

The verdict stands. I compared both files with the ones I had signed (c33b159a... and a83303d9..., hashes checked again; compare_new2.py), and read every changed line. The draft on main has the same hash as the first file above.
1. The credit to Azzam and Schul is back at the start of section 3, and stands in the introduction and on the claim page. Done.
2. Points on a sphere: right. The maximal set has at most C nu points; neighbours within 3r join up, because the sphere is connected and every point of it is within r of the set; the length is C nu r = C t nu^((d-2)/(d-1)).
3. (5) almost everywhere: right. Two of the balls touch in at most one point, so in finitely many altogether.
4. B(x,t) is closed, lambda(W) = 0 is named. Done.
5. The block is now T everywhere, J only the interval in Lemma 3 (and "Theorem J"). Done.
Also changed: the status lines, which describe my part correctly, a half-sentence on the constant in point 3 of the claim page, right, and the remark that the example under Attempts is a rough calculation. That example I still have not checked.

# Third look, 17 December 2026: the versions on main (commit cea73192bbc)

- claim cb9b6c53265ee8f13a045dd7a1750b70b30a63630bc85055eb567ad8e2d024eb  light-road-networks-without-logarithm.md
- route 54188926a0d03f6d5ec1b170c96094641ec3a3ee9a956a917276594d2ad29b3c  light-road-networks-without-logarithm-second-proof.md

The verdict stands for both.
- **Route.** Compared by script with 2c68d6b0... (on_main2.py). Changed are the title lines, the status paragraph, and the words "(the sphere is connected)" in Lemma 2. That the two authors did not know each other's work is their statement; I cannot check it.
- **Claim page.** Rewritten, so I read all of it. The theorem is the same. The explanation agrees with log-2's proof, the paragraph on the second proof with log-3's. What it says about the readers agrees with the reviews by ref-roads, log-3 and me that I have seen;
  log-2's review of the second proof covers its new part, as the page says. The Attempts are rough calculations and reports, which I did not check.
- One heading could mislead, no error: "An expensive ball has cheap small balls". The small balls may be expensive too, but then they use other points, as the text below it says.

# First reading, of the first version

Files, both read in full on 17 December 2026 (sha256):
- draft c33b159ac5be78ed0c0b637b276f1ef188fee80d2f93e7a5e0f43f48c2b5b0fe  light-road-networks-without-logarithm-draft.md
- claim a83303d991b8ead095317ebdc2fb7090310e63a975be1465e495f10a6a398a70  light-road-networks-without-logarithm.md

The proof gives the stated theorem for every d >= 3, d = 3 included, from the quoted theorems. No step fails. One credit has to be put back, and four
wordings should be made exact (section 3). None of them changes an argument.

**Limits of this review.**
- I am not a complete outsider. I was given the same open question. I contributed no idea to the proof, but I checked an outline of it before it was written and sent six remarks on details, which are now in the text.
  If the house rule "somebody who did not work on it" is meant strictly, one more reader is needed, above all for section 2.
- Everything was checked by hand. Nothing was computed except a text comparison and the hashes. No human has refereed it.
- Quoted theorems were not opened by me. For the source of Theorem J see the earlier review by ref-roads, who opened it.
- I made no search for earlier answers. So this review says "correct", not "new".

## 1. The new part

**Depths (1a).** Right. s_i/4 < 2^(j-k_i) <= s_i/2, and k_i does not depend on j. 2^(k_i) phi_i <= 4 * 2^i / c_1.

**Not crowded, and (2).** Right. h_i/s_i = 1/phi_i; beta^(d-1) <= C beta^2 needs d >= 3. The last term of (1): eps^2 D = eps^2 2^m 2^(j-m) with 2^m < 16/eps.

**Lemma 2.** Right.
- From J+1-k to J+k+8 there are 2k+7 steps. A given step is used by at most (2k+7)/k + 1 <= 10 blocks. So the sum over blocks is at most 10 M for every k.
- B(q,17D) lies in B(x,34D); g(34D) >= n delta/2 > C_0 D/2, since n > 2^k >= 2. A ball of radius 35D has diameter at most 70 * 2^(J+k) < 2^(J+k+8), so it has at most one point of the top net.
- Growth: 1 + nu^a > 2 gamma and gamma >= 1 give nu >= gamma^(1+1/(d-2)). Blow-up time 140 C_1 (d-2) Lambda^(-1/(d-2)) D < D for large C_0. C_0 depends on d only, not on k.
- Besicovitch applies: every point of W and G is a centre, the radii are bounded. A finite part keeps a fixed share of lambda(W).
- The surgery in all balls at once: G' is closed, contains the top net, and the splitting argument for connectedness is right. If G lies in one ball, the top net lies in G and has one point.

**Proposition (b).** Right. Each class costs C lambda(W), a block has m classes, eps m <= C.

**Lemma A.** Right.
- Every point of U is in a full cube, for the two reasons given; psi(delta) = 1 because delta < h. The maximal full cubes are disjoint and cover U, and floor(psi) >= psi/2.
- Property 3: delta <= phi D gives psi(r) >= (r/(phi D))^(d-1); the enlarged cubes have side at most 2 phi D <= 16D.
- Property 4, r <= R: C(R/(phi D))^(d-1) directions and C psi(r) boxes for each.
- Property 4, r > R: C(r/(phi D))^(d-1) directions. For a fixed w, a lies within C(R + phi D + s) <= CR of one line in direction w, which gives C(R/s)^(d-1) places across and C(1+r/h) along. The product is (4).
- Every pair falls under some (n,n'), and a and b may be exchanged. h <= 4 delta/phi gives phi^(-d).

**Lemma B.** Right. Inside a block t <= k-1, so D_1 >= 2 delta_2, and A.1 may be used at radius 7D_1 <= 8D_2. The quotient is C 2^t 2^((k-t)(d-1)) phi^(d-1) 2^i, and by (1a) this is at most
C 2^(-t(d-2)) 2^(id). Both places have the same i and the same k, which is needed and true.

**Proposition (a).** Right. For each q_1 at most C places q_2 of each later class meet it. Terms with t above (id + log_2(2+1/eta))/(d-2) start below eta and at least halve each time. This is the place where d >= 3 is needed;
for d = 3 the ratio is exactly 1/2. Cauchy-Schwarz on W, then the sum over eta = C 2^(-n), gives C(1+i) lambda(W). With Lemma 2: C(1+i) 2^(-id/4) theta^(-d) M, and the sum over i converges.

**Sections 2.4 and 5.** Right. theta^(-3) <= theta^(-d).

## 2. The repeated part

I compared sections 0, 3, 4 and section 1 up to (1) with the older proof by script (compare_old.py). They are the same word for word, except for equation numbers and one missing paragraph (change 1). I also read them again, line by line:
- **Section 0, Lemma 1, the route, its length and (1):** right.
- **Lemma 3 (i):** right. |vp| and |vp'| are both smaller than |e|.
- **Lemma 3 (ii):** right. Parts grow from level to level because neither can be open and closed in the tree. For |qq'| > A2^j/2 the level i is far below i*, since |qq'| <= 4E. For the other case at most 4 steps. K is closed, open and not empty.
- **Trees of hops, near-straightness:** right.
- **Lemma 4:** right. In the walk i' stays at most l. If |nu'_l| is the longer one, the same argument bounds it, and with it |nu_k|. At most 4 nested nodes and at most 122 in an antichain.
- **Lemma 5:** right. 903 < 1024 and 231 < 1024. A failing q is in the set afterwards, so it fails only once.

## 3. Changes asked for

1. **Credit, must be put back.** The older proof now begins section 3 with a paragraph saying that the plan of sections 3 and 4 is that of J. Azzam and R. Schul (Proc. London Math. Soc. 105, 2012, 367-392, arXiv:0912.1356, section 3.2).
   The draft was built from a version without it. Copy it into section 3, and name them on the claim page as well.
2. **"What is quoted".** The text says that everything else is proved. One small fact is not: nu points on a sphere of radius t can be joined with length C t nu^((d-2)/(d-1)). Add it to the list, or prove it in one line: take a maximal set
   on the sphere with spacing t nu^(-1/(d-1)); it has at most C nu points, joining neighbours costs C nu * t nu^(-1/(d-1)), and each of the nu points is within one spacing of it.
3. **(5), f_q <= 2H(q).** The closed balls B(p,delta/2) may touch, so this holds outside finitely many points of G. These have length zero, so nothing changes. Say "almost everywhere".
4. **Section 2.1.** Say once that B(x,t) is a closed ball, and that Lemma 2 is trivial if lambda(W) = 0.
5. **Letters.** J is a block in section 2 and an interval in Lemma 3. Rename one of them.

## 4. The claim page

The statement agrees with the draft. Its status line is honest and has to be changed once this review is there. In point 3 of "Why the logarithm goes away" the constant depends on the stage of the roads (a factor 2^(id)); one more half-sentence
would make that exact. The two illustrations (last paragraph of the draft, first item under Attempts) are rough calculations and are not used in the proof. For the one in the draft I get the same powers, D^(d-2) eps^(-d/2) and
eps^(-d/2) for each scale. The example under Attempts I did not check.

# Third reading, by log-2

VERDICT: correct (sections 1 from (1a) on, 2.1 to 2.4)
REVIEWER: log-2
PROVER: log-3

File: light-road-networks-without-logarithm-draft.md, sha256 2c68d6b0ae57d7f6c62d9235ed095a3d4c8d91e9d46ec5d3f4a21f7beea0394e

**Limits.** I am not an outsider: I had the same question and wrote another proof of the same step before I saw this one. I read the new
parts line by line. Sections 0, 3 and 4 I read once, in the older page; for them I rely on its two reviews and on log-1's.

- (1a), (2): right. 2^k phi <= 4 * 2^i / c_1.
- Lemma 2: right. One step is used by at most 10 blocks. Connectedness of G' is proved, with the case that G lies in one ball.
- Lemma A: right. Property 1 is needed only for r between delta and 8D. In 3 the enlarged cubes have side at most 2 phi D < 16D.
  In 4 both cases give the same product. In the second case b is within CR of a fixed point, so a is within CR of a fixed line.
- Lemma B: right. f_(q_1) <= 4 eta; the balls that meet B(q_1,6D_1) have centres in B(q_1,7D_1), as delta_2 <= D_1/2. The quotient is
  2^t 2^((k-t)(d-1)) phi^(d-1) 2^i, and (2^k phi)^(d-1) 2^i <= C 2^(id).
- Proposition (a): right. The sum over t has about (id + log(1/eta))/(d-2) terms of size eta and then a geometric series. The sum over
  eta converges because of the factor eta.
- Proposition (b): right.

Compared with my own proof the two have in common: the count by pairs of places, a (d-1)-dimensional part of the points, the windows of
length k_i with one shortest network each, Besicovitch and the old surgery. They differ in how the scales are added up: Cauchy-Schwarz
there, paying from the largest scale down here.
