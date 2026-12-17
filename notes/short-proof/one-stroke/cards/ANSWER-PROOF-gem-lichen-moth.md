correct

# Answer to PROOF-gem-lichen (BREAK, gem-moth)
Text: sha256 803e1826b70a44b3... I read sections 0 to 4 line by line in the version f7dd613c... and compared: only the status line at the top is different now. By hand, no Lean, no LaTeX.
Taken as given: hotel and model from PAPER.tex, and its two estimates "some q gives |(1-g)L_i v| <= eps|v|" and "Filling up". (PROOF-gem-lichen-2 writes both out, see the other file.)
How independent: my first verdict on this text was formed before I opened another reader's answer on it. For this file I pressed again on the four places that the lead named.

## 1. Lemma 1, (a) to (c)
- (a) s_+ = (s_+ s_i) s_i, so L_i v - y_i = L_i (s_i - s_+) Z = L_i (1-g) s_i Z with g = s_+ s_i. As g^2 = 1, (1-g) = (1-g)^2/2. The length is at most eps/2 times |(1-g) s_i Z| = |s_i Z - s_+ Z| <= 2 gamma E. So eps gamma E. Without the
  square one would only get eps times |s_i Z|, which is not small against E. So this step is needed, and it is right.
- (b) s_k y_k = -y_k, as s_k commutes with L_k, and s_k is its own adjoint. So 2<y_i,y_k> = <(1-s_k)y_i, y_k>. Here (1-s_k)y_i = (1-s_k)L_i(1-s_i)Z is at most eps gamma E, because s_k is in O_i. Times |y_k| <= gamma E.
- (c) three errors of size eps gamma^2 E^2: one from <y_i,v> to <L_i v,v>, two from |L_i v|^2 to |y_i|^2. Together 6n + n^2/2 <= 7n^2.
- All errors are multiples of E(Z)^2, plus one o(1) for all bounded lists. This is what the fixed point needs. The order is n, gamma, eps, q, then the term, then X. No circle.

## 2. Lemma 4: why N shrinks by 1 - eta although there are two parents
- Two parents give two terms, F(Q-Q_t, Q) and F(Q, Q-Q_t). Each term is an average over four lists, (1/4) times the sum.
- One list gives N|P_I r|^2 and not N|r|^2, because <P_I(m), r> = <m, P_I r>. This is where the switch pays: the two patterns look at perpendicular parts of r, so |P_1 r|^2 + |P_x r|^2 = |r|^2.
- For each I there are two lists, so one term is (1/4) * 2 * N|r|^2 = (N/2)|r|^2, and both together N|r|^2. The factor 1 - eta in front of V is all that remains, and it is enough.
- Without the switch each list gives N|r|^2, one term gives N, both give 2N, and 2(1-eta) > 1. So the switch is used exactly here.
- In the first term one adds up over v1 first (form at most N), then over v2 (bounded). In the second term the other way round. Q_t <= Q is used to replace Q_t by Q in one slot.
- The step is exact at each term of the model, so repeating it without end costs nothing. This is the only place where something is repeated.

## 3. "X and X' have the same form at every height"
- Members of X of height below t have the form (Q_1 - Q_0) + ... + (Q_t - Q_(t-1)) = Q_t. A child has height <= t exactly if both parents have height <= t-1. So the children of height <= t have the form F(Q_t,Q_t), and y has height 0.
  Together f + (1-eta)F(Q_t,Q_t) = Q_(t+1), and this is also the form of the members of X of height <= t. Take differences. Right.
- It is used once, in "we may draw u from X' instead": the probability of h(u) > h(v) is a sum over pairs of heights of something linear in the form of the members u of one height. Right.
- To add: the list for Q_(t+1) - Q_t has to be symmetric. It can be, as this form does not change under r -> r*.

## 4. The last numbers
|H_i - H| <= 2/1000 + o(1), so a probability changes by at most 4/1000. Half of the weight wins with 1 - 7/16 = 9/16, the other half with 1/2: 9/32 + 8/32 = 17/32 = 0.53125. Then 0.99 (0.53125 - 0.004) = 0.5220 > 1/2. In Lemma 3: 200 * 804/10^6 = 0.161 < 0.17.
Only "up" is counted from below, so the filler y and the tail need no estimate.

## Zoo
Animal 3 (finite models without error) fails at Lemma 1: there S is infinite, and there is no gamma. Animal 11 (sofic, with rooms and a switch) fails at the 5 in H1. Animal 4 fails at sigma in section 4. The others have no s_+ of bounded length.

## Wording
Walls, line 1: only Brouwer needs a finite d. The sentence "The two P_I are projections" is right, as z_0^ is exactly self-adjoint and unitary here.
