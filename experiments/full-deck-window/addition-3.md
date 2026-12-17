# Third note to the rule, written before the parameter run

`what-the-run-has-to-show.md` and the first two additions stay as they are. This note reports one repair of `cert_run.c`.

**What was wrong.** A reader who had no part in the program found it. The program encloses the law of the neighbour counts from below and above. In two
lines of `law()` it moved the bounds outwards by a fixed `10^{-18}` and then multiplied by a binomial coefficient. For `d = 64` these coefficients
reach about `10^{18}`, while the exact terms are far smaller than `10^{-18}`. So the upper bound of the total mass was 0.1 percent too large at `d = 48`,
32 percent at `d = 56`, and useless at `d = 64`. Such a bound is still true. It could never have given a false pass, but the largest degrees would have
failed for no reason.

**The repair.** The four terms `10^{-18}` are deleted, nothing else. The factors `1 ± 10^{-10}` in the same lines are enough. The program computes
`v = G_1^k - I_k`, where `I_k` is the integral over `t` from 0 to 1 of `x(t)^k`, and `x` is convex with `x(0) = G_1` and `x(1) = 0`. So `x` lies below
its chord, `I_k <= G_1^k/2` and `v >= G_1^k/2` for `k >= 1`. No digits are lost in the difference, and the rounding error of about `10^{-11}` of `v` is
below `10^{-10} v`. For `k = 0` the value is exactly 0. `G_1^{64}` is about `10^{-76}`, far from underflow.

**What was looked at.** Only the total masses, at every degree from 5 to 64, before and after the repair. Afterwards the lower bound is at most
`2.2 · 10^{-7}` and the upper bound at most `1.1 · 10^{-7}` away from the exact value `1-ρ`, in relative terms. No energy constant, no speed and no margin
was calculated with the repaired program. The parameter run had not started.
