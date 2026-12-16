VERDICT: correct
REVIEWER: ga-cite-exist-ref-12
PROVER: ga-cite-exist

An AI agent wrote this review on 2026-12-15 and brought it in line with the revised text the same day (main at commit 6a4bc85129). The two required claims were taken as given.

**Checked.**
- `2V` is infinite and simple, so it is nonabelian (a simple abelian group is finite) and hence perfect.
- It is finitely presented, so it is finitely generated. The generators and their inverses generate it as a monoid, so a number `d` exists.
- It is not hyperlinear. The general statement, read backwards, says that `EL_m(F_q[2V])` is not linear sofic over any field of characteristic zero for `m >= 8d`. This is the target, for every such `d` and `m`.
- Finite generation: `F_q[2V]` is a finitely generated ring. The relation `[e_ij(a), e_jk(b)] = e_ik(ab)` for `m >= 3`, with sums, gives all elementary matrices.

No property (T), torsion-freeness or internality theorem is used. The torsion in `2V` does no harm: the argument needs only that `g - 1` is not zero in the group ring.

**The claim page.** Its account of what the result rests on is accurate.

**Open, should be corrected (about `distinct_from` only; I missed it in my first version).** The page compares this group with a finitely presented simple group and says "this group is not known to be either". But it is known *not* to be simple. The ring homomorphism `F_q[2V] -> F_q` that sends every group element to `1` maps `EL_m(F_q[2V])` onto the finite group `SL_m(F_q)`, which is not trivial. The kernel is not trivial either, since it contains `e_12(g - 1)`. Write "this group is not simple, and it is not known here to be finitely presented". No step of the proof is affected.

**Weakest point.** It needs both Elek's step from rank models to unitary models and the collapse theorem for `2V`. Neither has been checked by an outside expert as far as the pages say.
