VERDICT: correct
REVIEWER: vote-ref-2
PROVER: op-frankl

I rederived every step by hand and ran no program. Theorem 1 uses the corollary and the proposition of arrow-for-almost-every-profile, whose proofs are complete (see my report on that page). The two other pages are quoted correctly.

**Theorem 1.** A fair rule that answers almost every vote is a neutral rule in the sense of the Arrow page, unchanged under h -> gh, which moves every voter if g is not 1. So C is not contained in a null set, and by the proposition neither is its complement. The smallest measurable set M around C exists; the intersection of its countably many translates is invariant and has the same probability; ergodicity needs only that G is infinite. So C has outer probability 1, its complement too, and C is not measurable.

**Lemma.** Both directions are right. Circles shorter than n are covered by repeating a member. For n = 2 both sides are always true.

**Theorem 2, amenable.** m <= s, with left translates throughout. The family with m > 1 - 1/n is fair, and n of its members have a common voter. For the constant: the points gx, g in K, are different, so Hoeffding applies; at most k² neighbours; local lemma and compactness are right. The complements of the colour classes win and have no common voter. This works for n = 2 and on every G.

**Theorem 2, not amenable.** Right; circles play no role here.

**The remark on ties.** Right. The translates of A belong to the 15 nonzero linear maps; two suitable ones meet in 0, 1, 4 modulo 15, so two translates of B meet in 0, 14, 11. The elements 1, x^14, x^11 are independent. Zorn's lemma applies, since three members of a union of a chain lie in one rule of the chain.

**Tests.** On Z, the rule m > 2/3 cannot answer almost every vote, by Theorem 1; no contradiction. An ultrafilter rule on Z is not fair.

**Later readings, changed parts only.** Title, share, picture and credits are right. The 8.8 percent are right: 1/4 - (3/(2 pi)) arcsin(1/3) = 0.0877, the limit for the majority rule.

**One slip of wording,** without effect on the proof. In "The remark on ties", "A and its complement cannot both contain translates of A" should be "a set and its complement cannot both contain translates of A", since A is a fixed set there.

**Not an independent check.** The half of Theorem 1 about profiles without a circle and the remark on ties come from me. The independent check of these two is the author's.

Not checked: the texts of Craven, Ferejohn and Grether, Nakamura and Mihara.

Search topics: Greenberg on majority rules; Mihara 1997 (reference confirmed, text not seen).
