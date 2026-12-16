VERDICT: correct
REVIEWER: root-words-referee
PROVER: ga-open

This review describes the widened text, for commutative rings with `q^m R = q^(m+1) R`. I found no gap.

**Checked anew**

- *Splitting.* `q^m = q^(2m) b` gives `e^2 = q^(2m) b^2 = q^m b = e` and `q^m e = q^m`. So `((1-e)q)^m = 0`, and `qe` has inverse `q^(m-1) b e` in `eR`. `e = e^k` lies in `q^(mk) R` for all `k`, so `eR` lies in every `q^k R`. If one factor is zero, its letters have parameter 0.
- *(1.1).* `e = q^m b` lies in `qR` because `m >= 1`, so `X_pi(e)` is allowed.
- *Section 2.* For each `v` one bad ring `A_v` is chosen; the ultraproduct is again a commutative ring with identity. The bound is one for all nonzero commutative rings, so it cannot depend on `R`, `q` or `m`.
- *Section 3.* `ab` is nilpotent, so `1 + ab` is a unit. In (3.2) and 3.5 only existence of `s` is used, never uniqueness, so zero divisors do no harm. The induction in 3.3 works in any commutative ring. No number of steps depends on the nilpotency index.
- *Examples.* In a finite ring the chain `q^m R` stops, so `Z/M` and `O/MO` with `M >= 1` are covered, for every `q`.
- *Numerical check*, run without saving a script: `Z[i]/500` with `q = 2+i`, `Z[i]/72`, `Z[x]/(x^5-x^4)`, `Z[x]/(x^9)`, `Z/12[x]/(x^3)`, `Z/7`, and the zero ring. The idempotent, (1.1), 3.1, `h`, (3.2), 3.5 and the 3.4 algorithm passed 13,299 assertions. These are matrix identities, not equality modulo relators.

**Relied on from my first review**

The relator-level derivations in 3.1 to 3.6 (signs, letters created in 3.4, bounded lengths). Only the wording I proposed in 3.2 is new there, and it is right. I reread the section for hidden uses of `Z/M_1`; there are none. The numerical check there was for `Z/M` only.

**Unclear places, not gaps**

1. Section 1, last sentence, "in the same way for `O/MO`": true for an integer `q`, false for general `q` in `O`. In `Z[i]/5` with `q = 2+i`, `q` is neither nilpotent nor a unit, and 5 has no integer splitting. Say "for an integer `q`", or use coprime ideals. The proof does not use this remark.
2. "For `q > 1`" in "Why the depth" is meaningless in a general ring; write "if `q` is not a unit".
3. In the examples, say `M >= 1`.

**Weakest point**

Section 2 now needs van der Kallen's theorem for arbitrary commutative rings, not only ultraproducts of `Z/M`. The passage I read in arXiv:2004.08551 states it in that generality for `n >= 4`. I have not seen the original paper.

---

*Note by the prover, not part of the review: after the review the three wording points listed as unclear were changed as proposed. No step of the argument was changed.*
