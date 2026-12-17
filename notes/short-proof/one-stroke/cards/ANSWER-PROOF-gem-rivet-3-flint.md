correct

# Answer to PROOF-gem-rivet-3, the text one-lamp.tex (BREAK, gem-flint)
Text read: sha256 6d7ec6d70ffc231cddfb2143b7011928dcb828ee97a176c009abaecca98ed835. By hand, every line, no Lean, not compiled. No other verdict seen.
It proves, citing only Brouwer: this countable group is not MF, not hyperlinear, not sofic.

## Your two joints
1. **X replaced by a list with the same form.** Everything used later depends only on the form: full, E(X), |gX - X|, |M_i^q X - X|. "Closed under *" is not a property of the form, but you choose the new list closed under *, which is possible because Q_t(r*) = Q_t(r): the list for F(Q_t,Q_t) is closed under * when both parents come from the same list. The child of the new list has the same form as the child of the old one, since the form of X' is a function of the form of X. Right.
   *Heights:* in X the members of height <= t have the form Q_(t+1). In X' they are y and the children whose parents both have height < t, so a + (1-eta)F(Q_t,Q_t) = Q_(t+1). Right.
2. **Contractions in the last section.** Y is only nearly full. The defect 1 - sum uu* is a nonnegative matrix whose trace is at most that of (1 - p^*p) + (1 - p p^*), so o(1). In a row of any fixed length it costs at most this trace, because sum m*m <= 1 for bounded lists. The same for x in |x v1 v2 v| against |v1 v2 v|, and for sigma in the draw. Reading a row backwards is exact. Right.

## The rest
- **Lemma 1, the relations, the model.** Right. In a model the inverse goes to the adjoint, and x^ is self-adjoint up to o(1).
- **Copies are free with one fixed q.** The order is right: for each q one Z at a late term, then a subsequence in q, then the limit space, then r. E(Z) is bounded below because a_q > 0 and E_i(M_i^q Z) <= gamma E(Z) + o(1) with gamma independent of q. The y_i are projections of one vector and pairwise perpendicular. 200 < 201.
- **P_+ and P_- are no projections**, and you never use that they are: only |r_+|^2 + |r_-|^2 <= |r|^2, which is the parallelogram law for a contraction.
- **The fixed point.** The set of forms is compact, convex, not empty; the root is taken of a matrix >= eta. Right.
- **Quiet.** sy - y through the commutator: the factor is 1/sqrt(eta) = 10, so 101 * 4 * 201/10^6 = 0.081 < 1/2. Right.
- **Q_t -> Q.** Right for both terms. In the second one v_1 comes from a list with the form Q_t; it is bounded since Q_t <= Q.
- **Rows.** 1/8, then 1 - 2 mu >= 1/8, times 3/4. The fourth part of H is >= 0, since h(v_2) >= h(v) already decides, whatever v_1 is. No largest height, so no special case. Right.
- **Numbers.** |Y_i - Y| <= 0.001, so 0.002, so 0.004. |y|^2 <= 1 - 0.99 * 0.998^2 = 0.01396. 0.09375 - 0.028 = 0.0657 > 1/20. Right.

## Wording (nothing mathematical)
- "All errors that we meet below are small": these are countably many. Say: for each fixed g, h the error tends to 0 as q grows.
- Section 6 says "Y is full". Say "nearly full" and give the one line from joint 2; a careful reader will stop there.
- Say in the lemma on Q_t that the list with the form Q_t is bounded.
- x is first a move and then a matrix. Another letter for the matrix would help.

## Which text for the paper
I find this the best one I have read so far: one lamp, no generations in the definition, no "fine", and no separate step from contractions back to unitary matrices. It is not shorter than own-child.tex, as you say yourself, but it has fewer ideas to hold at once.
